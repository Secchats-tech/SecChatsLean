#!/usr/bin/env node
/**
 * Conformance of a Secure Chats server to the Lean delivery model (DeliveryOracle.lean).
 *
 * Each trace registers a sender A and a recipient B, creates two groups G1 and G2 (/register2), and gives B
 * five devices, each with its own cursor, polling the way the clients do (rows newer than the cursor, then the
 * cursor moves to the largest timestamp returned):
 *
 *   device 0, 1   /receive               B's direct mailbox (box 0)       two devices on one ID
 *   device 2      /pollgroups [G1, G2]   both groups with ONE cursor       as the iOS app does
 *   device 3      /pollgroup G1          group 1 (box 1)                   as the browser app does
 *   device 4      /pollgroup G2          group 2 (box 2)
 *
 * A random sequence of posts (A to B by /postmsg, or A into a group by /postgroup) and polls is played
 * against the server, every device polls once more at the end, and the ids each poll returned are compared
 * with what the oracle says that poll must return. The requests are sequential, so this checks the server's
 * delivery rule trace by trace; concurrency is covered by delivery_stress.js.
 *
 * Needs a Secure Chats server you run yourself (never secchats.com: the script registers throwaway users),
 * Node 18 or later and Lean (elan). Run from the repository root:
 *   node conformance/delivery_conformance.js [traces=100] [seed=1] [server=http://127.0.0.1:8085]
 * MUTATE=1 gives the oracle a wrong device (it must report mismatches).
 */
'use strict';
const { execFileSync } = require('child_process');
const path = require('path');

const TRACES = Number(process.argv[2] || 100), SEED = Number(process.argv[3] || 1);
const SERVER = process.argv[4] || 'http://127.0.0.1:8085';

if (/(^|\.|\/)secchats\.com/i.test(SERVER)) {
  console.error('This script registers throwaway users. Run it against your own server, not secchats.com.');
  process.exit(2);
}
const LEAN_DIR = path.join(__dirname, '..');
const DEVICES = [{ d: 0, boxes: [0] }, { d: 1, boxes: [0] }, { d: 2, boxes: [1, 2] }, { d: 3, boxes: [1] }, { d: 4, boxes: [2] }];

function rng(seed) { let a = seed >>> 0; return () => { a = (a + 0x6D2B79F5) >>> 0; let t = a; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }

function genTrace(r) {
  const len = 20 + Math.floor(r() * 20), ev = []; let id = 1;
  for (let i = 0; i < len; i++) ev.push(r() < 0.55 ? `post ${Math.floor(r() * 3)} ${id++}` : `poll ${Math.floor(r() * 5)}`);
  for (const { d } of DEVICES) ev.push(`poll ${d}`);          // everyone polls once more at the end
  return ev;
}

async function post(endpoint, body) {
  const res = await fetch(SERVER + endpoint, { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: typeof body === 'string' ? body : JSON.stringify(body) });
  const text = await res.text();
  if (res.status !== 200) throw new Error(`${endpoint} ${res.status}: ${text}`);
  return text ? JSON.parse(text) : null;
}

async function play(trace) {
  const A = await post('/register', ''), B = await post('/register', '');
  const user = (u) => ({ object: 'User', userId: u.userId, name: '', authToken: u.authToken, lastMessageTimestamp: 0 });
  const G = [null, (await post('/register2', user(A))).groupId, (await post('/register2', user(A))).groupId];
  const cursor = [0, 0, 0, 0, 0], out = [];
  const idOf = (m) => Number(String(m.encContent).slice(1));
  for (const line of trace) {
    const [op, x, y] = line.split(' ');
    if (op === 'post') {
      const box = +x, enc = `m${y}`;
      if (box === 0) await post('/postmsg', { object: 'SendMessage', fromUserId: A.userId, authToken: A.authToken, toId: B.userId, encContent: enc });
      else await post('/postgroup', { object: 'SendMessage', toId: G[box], authToken: A.authToken, fromUserId: A.userId, encContent: enc, timestamp: 0 });
    } else {
      const d = +x; let msgs;
      if (d <= 1) msgs = ((await post('/receive', { ...user(B), lastMessageTimestamp: cursor[d] })) || {}).messages || [];
      else if (d === 2) msgs = ((await post('/pollgroups', { object: 'PollGroups', userId: B.userId, authToken: B.authToken, groupIds: [G[1], G[2]], lastMessageTimestamp: cursor[d] })) || {}).messages || [];
      else msgs = ((await post('/pollgroup', { object: 'PollGroup', userId: B.userId, authToken: B.authToken, groupId: G[d - 2], lastMessageTimestamp: cursor[d] })) || {}).messages || [];
      for (const m of msgs) cursor[d] = Math.max(cursor[d], m.timestamp);
      out.push(['got', d, ...msgs.map(idOf).sort((a, b) => a - b)].join(' '));
    }
  }
  return out;
}

(async () => {
  const r = rng(SEED), traces = Array.from({ length: TRACES }, () => genTrace(r));
  // MUTATE=1 tells the oracle that device 2 reads group 1 only: a check that the harness can fail
  const header = DEVICES.map(({ d, boxes }) => `device ${d} ${(process.env.MUTATE && d === 2 ? [1] : boxes).join(' ')}`).join('\n');
  const input = traces.map((t) => header + '\n' + t.join('\n')).join('\n---\n') + '\n---\n';
  const expected = execFileSync('lake', ['env', 'lean', '--run', 'DeliveryOracle.lean'], { cwd: LEAN_DIR, input, encoding: 'utf8', stdio: ['pipe', 'pipe', 'ignore'] })
    .split('---\n').slice(0, TRACES).map((b) => b.split('\n').filter(Boolean));
  let mismatches = 0, polls = 0, posts = 0, delivered = 0;
  for (let t = 0; t < TRACES; t++) {
    const got = await play(traces[t]);
    posts += traces[t].filter((l) => l.startsWith('post')).length; polls += got.length;
    delivered += got.reduce((n, l) => n + l.split(' ').length - 2, 0);
    if (JSON.stringify(got) !== JSON.stringify(expected[t])) {
      mismatches++;
      if (mismatches <= 3) {
        const i = got.findIndex((g, k) => g !== expected[t][k]);
        console.log(`MISMATCH trace ${t}, poll ${i}: model "${expected[t][i]}", server "${got[i]}"\n  ${traces[t].join(' | ')}`);
      }
    }
  }
  console.log(`delivery conformance: ${TRACES} traces, ${posts} posts, ${polls} polls, ${delivered} deliveries; ${mismatches} mismatches (seed ${SEED})`);
  process.exit(mismatches ? 1 : 0);
})().catch((e) => { console.error(e); process.exit(2); });
