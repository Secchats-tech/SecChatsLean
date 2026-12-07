#!/usr/bin/env node
/**
 * Conformance of a Secure Chats server to the Lean handshake model (Main.lean).
 *
 * Generates random traces of friend requests and acceptances among three users, asks the Lean oracle what
 * the server must reply and store, plays each trace against a running server with freshly registered
 * users, reads the stored rows back through /receive, and compares. Any difference is printed with the
 * trace, and the exit code is non-zero.
 *
 * Model users 0, 1, 2 are three users registered for each trace; a model half H is sent as the cryptoData
 * string "half-H" (the server stores it verbatim and never parses it). Not covered: the janitor's expiry
 * events (a week on the server, not triggerable on demand) and requests to oneself (the server refuses
 * them; the model does not model that, so the generator avoids them).
 *
 * Needs a Secure Chats server you run yourself (never secchats.com: the script registers throwaway users),
 * Node 18 or later and Lean (elan). Run from the repository root:
 *   node conformance/handshake_conformance.js [traces=200] [seed=1] [server=http://127.0.0.1:8085]
 * MODEL=old compares against the rule before the 7 December fix, which must report mismatches.
 */
'use strict';
const { execFileSync } = require('child_process');
const path = require('path');

const TRACES = Number(process.argv[2] || 200), SEED = Number(process.argv[3] || 1);
const SERVER = process.argv[4] || 'http://127.0.0.1:8085';

if (/(^|\.|\/)secchats\.com/i.test(SERVER)) {
  console.error('This script registers throwaway users. Run it against your own server, not secchats.com.');
  process.exit(2);
}
const LEAN_DIR = path.join(__dirname, '..');
const PROTOCOL = 'DH_512/AES_256';

// deterministic generator (mulberry32), so a failing seed can be replayed
function rng(seed) { let a = seed >>> 0; return () => { a = (a + 0x6D2B79F5) >>> 0; let t = a; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }

function genTrace(r) {
  const len = 4 + Math.floor(r() * 8), out = [];
  const pair = () => { const a = Math.floor(r() * 3); let b = Math.floor(r() * 2); if (b >= a) b++; return [a, b]; };
  for (let i = 0; i < len; i++) {
    const [a, b] = pair(), h = 1 + Math.floor(r() * 3);      // few halves, so retries with the same half happen
    out.push(r() < 0.4 ? `post ${a} ${b} ${h}` : `answer ${a} ${b} ${h}`);
  }
  return out;
}

async function post(endpoint, body) {
  const res = await fetch(SERVER + endpoint, { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: typeof body === 'string' ? body : JSON.stringify(body) });
  return { status: res.status, text: await res.text() };
}

async function register() {
  const r = await post('/register', '');
  if (r.status !== 200) throw new Error(`/register ${r.status}: ${r.text}`);
  return JSON.parse(r.text);                                   // { userId, authToken }
}

async function play(trace) {
  const users = [await register(), await register(), await register()];
  const idx = new Map(users.map((u, i) => [u.userId, i]));
  const replies = [];
  for (const line of trace) {
    const [op, a, b, h] = line.split(' '); const A = users[+a], B = users[+b];
    if (op === 'post') {
      const r = await post('/connect', { object: 'FriendRequest', fromUserId: A.userId, authToken: A.authToken, toUserId: B.userId, timestamp: 0, protocol: PROTOCOL, cryptoData: `half-${h}`, fromName: '' });
      replies.push(r.status === 200 ? 'ok' : `HTTP ${r.status}`);
    } else {                                                    // answer REQ ACC H: ACC answers REQ
      const r = await post('/connect2', { object: 'FriendResponse', fromUserId: B.userId, authToken: B.authToken, toUserId: A.userId, timestamp: 0, cryptoData: `half-${h}`, fromName: '' });
      replies.push(r.status === 200 ? 'ok' : r.status === 409 ? 'refused' : `HTTP ${r.status}`);
    }
  }
  // the stored rows, as each user's /receive from the beginning shows them
  const rows = [];
  for (const [i, u] of users.entries()) {
    const r = await post('/receive', { object: 'User', userId: u.userId, name: '', authToken: u.authToken, lastMessageTimestamp: 0 });
    if (r.status !== 200) throw new Error(`/receive ${r.status}: ${r.text}`);
    const n = JSON.parse(r.text);
    for (const fr of n.friendRequests || []) rows.push(`fr ${idx.get(fr.fromUserId)} ${i} ${String(fr.cryptoData).replace('half-', '')}`);
    for (const fr of n.friendResponses || []) rows.push(`resp ${idx.get(fr.fromUserId)} ${i} ${String(fr.cryptoData).replace('half-', '')}`);
  }
  const sortRows = (xs) => xs.filter((x) => x.startsWith('fr ')).sort().concat(xs.filter((x) => x.startsWith('resp ')).sort());
  return replies.concat(sortRows(rows));
}

(async () => {
  const r = rng(SEED), traces = Array.from({ length: TRACES }, () => genTrace(r));
  const input = traces.map((t) => t.join('\n')).join('\n---\n') + '\n---\n';
  const runOracle = (args) => execFileSync('lake', ['env', 'lean', '--run', 'Main.lean', ...args], { cwd: LEAN_DIR, input, encoding: 'utf8', stdio: ['pipe', 'pipe', 'ignore'] })
    .split('---\n').slice(0, TRACES).map((block) => block.split('\n').filter(Boolean));
  // MODEL=old compares the server with the pre-fix rule instead: a check that the harness can fail
  const expectedNew = runOracle([]), expectedOld = runOracle(['old']);
  const expected = process.env.MODEL === 'old' ? expectedOld : expectedNew;
  const sortModel = (xs) => xs.filter((x) => x === 'ok' || x === 'refused').concat(xs.filter((x) => x.startsWith('fr ')).sort(), xs.filter((x) => x.startsWith('resp ')).sort());
  let mismatches = 0, refusals = 0, oldDiffers = 0, events = 0;
  for (let t = 0; t < TRACES; t++) {
    const want = sortModel(expected[t]), got = await play(traces[t]);
    events += traces[t].length; refusals += want.filter((x) => x === 'refused').length;
    if (JSON.stringify(sortModel(expectedOld[t])) !== JSON.stringify(sortModel(expectedNew[t]))) oldDiffers++;
    if (JSON.stringify(want) !== JSON.stringify(got)) {
      mismatches++;
      if (mismatches <= 5) console.log(`MISMATCH trace ${t}:\n  ${traces[t].join('\n  ')}\n  model:  ${want.join(' | ')}\n  server: ${got.join(' | ')}`);
    }
  }
  console.log(`handshake conformance: ${TRACES} traces, ${events} events, ${refusals} expected refusals, ` +
              `${oldDiffers} traces where the pre-fix server would differ; ${mismatches} mismatches (seed ${SEED})`);
  process.exit(mismatches ? 1 : 0);
})().catch((e) => { console.error(e); process.exit(2); });
