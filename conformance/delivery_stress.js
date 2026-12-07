#!/usr/bin/env node
/**
 * Does a server lose messages the way SecChatsLean/Delivery.lean predicts?
 *
 * Many senders post to one recipient at once (/postmsg) while the recipient polls /receive the way the
 * clients do: rows newer than its cursor, then the cursor moves to the largest timestamp seen. Afterwards
 * the recipient reads its whole mailbox from cursor 0. A message that is stored but was never returned to
 * the polling recipient is lost for that device (its cursor has passed it); one returned twice is a
 * duplicate. The theorem says neither can happen if every row is stored with a timestamp above every row
 * already stored. The server takes the current millisecond as the timestamp, before storing, outside any
 * lock, so both conditions can fail.
 *
 * Needs a Secure Chats server you run yourself (never secchats.com: the script registers throwaway users
 * and posts hundreds of messages) and Node 18 or later. Run from the repository root:
 *   node conformance/delivery_stress.js [senders=20] [messagesEach=25] [server=http://127.0.0.1:8085]
 */
'use strict';
const SENDERS = Number(process.argv[2] || 20), EACH = Number(process.argv[3] || 25);
const SERVER = process.argv[4] || 'http://127.0.0.1:8085';

if (/(^|\.|\/)secchats\.com/i.test(SERVER)) {
  console.error('This script registers throwaway users. Run it against your own server, not secchats.com.');
  process.exit(2);
}

async function post(endpoint, body) {
  const res = await fetch(SERVER + endpoint, { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: typeof body === 'string' ? body : JSON.stringify(body) });
  return { status: res.status, text: await res.text() };
}
async function register() { const r = await post('/register', ''); if (r.status !== 200) throw new Error('/register ' + r.status); return JSON.parse(r.text); }
const receive = (u, cursor) => post('/receive', { object: 'User', userId: u.userId, name: '', authToken: u.authToken, lastMessageTimestamp: cursor })
  .then((r) => { if (r.status !== 200) throw new Error('/receive ' + r.status + ' ' + r.text); return JSON.parse(r.text).messages || []; });

(async () => {
  const bob = await register();
  const senders = []; for (let i = 0; i < SENDERS; i++) senders.push(await register());
  const sent = new Set(), got = new Map();
  let cursor = 0, polls = 0, done = false, failedPosts = 0;
  const poller = (async () => {
    while (!done) {
      const msgs = await receive(bob, cursor); polls++;
      for (const m of msgs) { got.set(m.encContent, (got.get(m.encContent) || 0) + 1); cursor = Math.max(cursor, m.timestamp); }
      await new Promise((r) => setTimeout(r, 150));
    }
  })();
  await Promise.all(senders.map(async (s, i) => {
    for (let k = 0; k < EACH; k++) {
      const tag = `s${i}-m${k}`;
      const r = await post('/postmsg', { object: 'SendMessage', fromUserId: s.userId, authToken: s.authToken, toId: bob.userId, encContent: tag });
      if (r.status === 200) sent.add(tag); else failedPosts++;
    }
  }));
  done = true; await poller;
  const last = await receive(bob, cursor);                      // one more poll, as the theorem allows
  for (const m of last) got.set(m.encContent, (got.get(m.encContent) || 0) + 1);
  const all = await receive(bob, 0);                             // what the server actually stored
  const stored = new Set(all.map((m) => m.encContent));
  const tsCount = new Map(); for (const m of all) tsCount.set(m.timestamp, (tsCount.get(m.timestamp) || 0) + 1);
  const shared = [...tsCount.values()].filter((n) => n > 1).reduce((a, n) => a + n, 0);
  const lost = [...stored].filter((t) => !got.has(t)), dups = [...got.entries()].filter(([, n]) => n > 1);
  console.log(`sent ${sent.size} (failed posts ${failedPosts}), stored ${stored.size}, received by polling ${got.size} in ${polls} polls`);
  console.log(`rows sharing a millisecond with another row: ${shared}`);
  console.log(`LOST for the polling device: ${lost.length}${lost.length ? ' e.g. ' + lost.slice(0, 5).join(', ') : ''}; duplicates: ${dups.length}`);
  process.exit(lost.length || dups.length ? 1 : 0);
})().catch((e) => { console.error(e); process.exit(2); });
