#!/usr/bin/env node
/**
 * Conformance of the browser client's message encoder and decoder to the Lean wire format
 * (SecChatsLean/Json.lean, SecChatsLean/Wire.lean, oracle WireOracle.lean).
 *
 * The browser's functions are taken verbatim from app.js: messageJson (the encoder, which writes 64-bit ids
 * as bare digits) and parseWithLongIds (the decoder, which quotes the two id fields before JSON.parse so
 * that ids above 2^53 survive). No server is involved. For random messages with adversarial strings
 * (quotes, backslashes, every control character, non-ASCII, emoji, U+2028) and ids across the whole signed
 * 64-bit range, it checks:
 *
 *   A  browser encoder -> Lean decoder        the Lean decoder reads exactly the message the browser meant
 *   B  Lean encoder    -> browser decoder     the browser reads exactly the message Lean wrote
 *   C  other clients' escapes -> Lean decoder Gson's = for "=" and similar, iOS's \/ for "/"
 *   D  reordered members and blanks -> Lean decoder
 *   E  ids outside 64 bits -> Lean decoder rejects them
 *
 *   node conformance/wire_conformance.js [messages=500] [seed=1] [app.js path or URL]
 *
 * MUTATE=1 replaces the browser decoder with plain JSON.parse, which must fail check B.
 * The app.js argument defaults to https://secchats.com/app.js (a read of a public file; nothing is sent to
 * the server); give a local path to check another copy.
 */
'use strict';
const { execFileSync } = require('child_process');
const fs = require('fs');
const path = require('path');

const N = Number(process.argv[2] || 500), SEED = Number(process.argv[3] || 1);
const LEAN_DIR = path.join(__dirname, '..');
const APP = process.argv[4] || 'https://secchats.com/app.js';

function rng(seed) { let a = seed >>> 0; return () => { a = (a + 0x6D2B79F5) >>> 0; let t = a; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
const r = rng(SEED), pick = (xs) => xs[Math.floor(r() * xs.length)];

const ALPHABET = ['a', 'Z', '0', ' ', '"', '\\', '/', '=', '<', '>', '&', "'", ':', ',', '{', '}', 'é', '中', '😀', ' ', '\u007f',
  ...Array.from({ length: 32 }, (_, i) => String.fromCharCode(i)), 'messageId', '"messageId":12'];
const str = (max) => Array.from({ length: Math.floor(r() * max) }, () => pick(ALPHABET)).join('');
const EDGE = [-(2n ** 63n), 2n ** 63n - 1n, 0n, -1n, 1n, 2n ** 53n, 2n ** 53n + 1n, -(2n ** 53n) - 1n];
const id64 = () => r() < 0.3 ? pick(EDGE) : BigInt.asIntN(64, BigInt(Math.floor(r() * 2 ** 32)) << 32n | BigInt(Math.floor(r() * 2 ** 32)));
const TYPES = ['TEXT', 'IMG', 'UPDATE', 'EMOJI'];

const hex = (s) => s === '' ? '_' : Buffer.from(s, 'utf8').toString('hex');
const unhex = (h) => h === '_' ? '' : Buffer.from(h, 'hex').toString('utf8');
const opt = (s) => s === undefined ? '~' : hex(s);
const unopt = (h) => h === '~' ? undefined : unhex(h);

async function loadBrowserCodec() {
  const src = /^https?:/.test(APP) ? await (await fetch(APP)).text() : fs.readFileSync(APP, 'utf8');
  const grab = (re) => { const m = src.match(re); if (!m) throw new Error(`not found in app.js: ${re}`); return m[0]; };
  const code = [grab(/const utf8 = new TextEncoder\(\)[^\n]*\n/), grab(/const b64 = \(bytes\)[^\n]*\n/),
                grab(/const parseWithLongIds = [^\n]*\n/), grab(/function messageJson\(f\) \{[\s\S]*?\n    \}\n/)].join('\n');
  const c = new Function(code + '\nreturn { messageJson, parseWithLongIds, b64, utf8 };')();
  if (process.env.MUTATE) c.parseWithLongIds = JSON.parse;        // a decoder that loses ids above 2^53: must fail
  return c;
}

function oracle(lines) {
  return execFileSync('lake', ['env', 'lean', '--run', 'WireOracle.lean'], { cwd: LEAN_DIR, input: lines.join('\n') + '\n', encoding: 'utf8', stdio: ['pipe', 'pipe', 'ignore'], maxBuffer: 1 << 28 })
    .split('\n').filter(Boolean);
}
const msgOf = (line) => {
  const t = line.split(' '); if (t[0] !== 'msg') return line;
  return { fromUserId: unhex(t[1]), fromName: unhex(t[2]), toId: unhex(t[3]), replyTo: t[4], newEmoji: unopt(t[5]), oldEmoji: unopt(t[6]),
           messageId: t[7], type: t[8], content: unopt(t[9]), timestamp: t[10] };
};
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);

(async () => {
  const B = await loadBrowserCodec();
  const failures = [];
  const fail = (check, detail) => { failures.push(check); if (failures.filter((c) => c === check).length <= 3) console.log(`FAIL ${check}: ${detail}`); };

  // random messages, in the browser's field form
  const ms = Array.from({ length: N }, () => {
    const f = { fromUserId: str(12) || 'u', fromName: str(20), toId: str(12) || 't', type: pick(TYPES), messageId: id64().toString() };
    if (r() < 0.6) f.replyToMessageId = id64().toString();
    if (r() < 0.3) f.newEmoji = str(3);
    if (r() < 0.3) f.oldEmoji = str(3);
    if (r() < 0.8) f.text = str(30);
    return f;
  });

  // A: browser encoder -> Lean decoder
  const textsA = ms.map((f) => B.messageJson(f));
  const wantA = ms.map((f, i) => ({ fromUserId: f.fromUserId, fromName: f.fromName || '', toId: f.toId, replyTo: f.replyToMessageId || '0',
    newEmoji: f.newEmoji, oldEmoji: f.oldEmoji, messageId: f.messageId, type: f.type,
    content: typeof f.text === 'string' ? B.b64(B.utf8.encode(f.text)) : undefined, timestamp: textsA[i].match(/"timestamp":(\d+)/)[1] }));
  const gotA = oracle(textsA.map((t) => 'dec ' + hex(t))).map(msgOf);
  gotA.forEach((g, i) => { if (!same(g, wantA[i])) fail('A browser->Lean', `${textsA[i]}\n    Lean read ${JSON.stringify(g)}`); });

  // B: Lean encoder -> browser decoder (content: an arbitrary string, as the decoder does not interpret it)
  const encLines = wantA.map((w) => ['enc', hex(w.fromUserId), hex(w.fromName), hex(w.toId), w.replyTo, opt(w.newEmoji), opt(w.oldEmoji),
    w.messageId, w.type, opt(w.content), w.timestamp].join(' '));
  const textsB = oracle(encLines).map((l) => unhex(l.split(' ')[1]));
  textsB.forEach((t, i) => {
    let o; try { o = B.parseWithLongIds(t); } catch (e) { fail('B Lean->browser', `browser cannot parse ${t}: ${e.message}`); return; }
    const w = wantA[i];
    const got = { fromUserId: o.fromUserId, fromName: o.fromName, toId: o.toId, replyTo: String(o.replyToMessageId), newEmoji: o.newEmoji, oldEmoji: o.oldEmoji,
                  messageId: String(o.messageId), type: o.type, content: o.content, timestamp: String(o.timestamp) };
    if (!same(got, w)) fail('B Lean->browser', `${t}\n    browser read ${JSON.stringify(got)}`);
  });

  // C: other clients' escapes (Gson: = < > & ' as \u00XX; iOS: / as \/), D: reordered members with blanks
  const viaStringify = wantA.map((w) => {
    const o = { object: 'Message', fromUserId: w.fromUserId, fromName: w.fromName, toId: w.toId, replyToMessageId: '#R#', messageId: '#M#', type: w.type, timestamp: '#T#' };
    if (w.newEmoji !== undefined) o.newEmoji = w.newEmoji; if (w.oldEmoji !== undefined) o.oldEmoji = w.oldEmoji; if (w.content !== undefined) o.content = w.content;
    return { o, w };
  });
  const textsC = viaStringify.map(({ o, w }) => JSON.stringify(o)
      .replace(/[=<>&']/g, (c) => '\\u00' + c.charCodeAt(0).toString(16).padStart(2, '0')).replace(/\//g, '\\/')
      .replace('"#R#"', w.replyTo).replace('"#M#"', w.messageId).replace('"#T#"', w.timestamp));
  const textsD = viaStringify.map(({ o, w }) => {
    const keys = Object.keys(o).sort(() => r() - 0.5);
    return ' {\n' + keys.map((k) => `  ${JSON.stringify(k)} : ${k === 'replyToMessageId' ? w.replyTo : k === 'messageId' ? w.messageId : k === 'timestamp' ? w.timestamp : JSON.stringify(o[k])}`).join(' ,\t') + '\n}\r\n';
  });
  oracle(textsC.map((t) => 'dec ' + hex(t))).map(msgOf).forEach((g, i) => { if (!same(g, wantA[i])) fail('C other escapes->Lean', `${textsC[i]}\n    Lean read ${JSON.stringify(g)}`); });
  oracle(textsD.map((t) => 'dec ' + hex(t))).map(msgOf).forEach((g, i) => { if (!same(g, wantA[i])) fail('D reordered->Lean', `${textsD[i]}\n    Lean read ${JSON.stringify(g)}`); });

  // E: ids just outside the 64-bit range are rejected
  const bad = ['9223372036854775808', '-9223372036854775809', '99999999999999999999'];
  const textsE = bad.map((id) => B.messageJson({ fromUserId: 'a', fromName: 'b', toId: 'c', type: 'TEXT', messageId: id, text: 'x' }));
  oracle(textsE.map((t) => 'dec ' + hex(t))).forEach((g, i) => { if (g !== 'invalid') fail('E out of range', `${bad[i]} accepted: ${g}`); });

  // and why the browser cannot use plain JSON.parse for ids
  const lossy = wantA.filter((w) => String(BigInt(Math.trunc(Number(w.messageId)))) !== w.messageId).length;
  console.log(`wire conformance: ${N} messages x 4 directions + ${bad.length} out-of-range ids; ${failures.length} failures (seed ${SEED}, app.js from ${APP})`);
  console.log(`  ids a plain JSON.parse would have changed: ${lossy} of ${N}`);
  process.exit(failures.length ? 1 : 0);
})().catch((e) => { console.error(e); process.exit(2); });
