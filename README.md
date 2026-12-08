# SecChatsLean

Machine-checked properties of the [Secure Chats](https://secchats.com) protocol, in Lean 4, with
conformance suites that check a running server against the same models.

**Scope.** This proves properties of the protocol *design*, stated over models of the server. It does
not prove the server's Java code or the clients' code. The conformance suites check that a running server
behaves like the models on random traces. Confidentiality is covered separately, by symbolic models in
Tamarin (see below).

## What is proven

### Friend handshake: one key per request

Files: `SecChatsLean/Handshake.lean`, `SecChatsLean/HandshakeProofs.lean`.

A friend request carries the requester's Diffie-Hellman public half (`/connect`). The accepter answers with
its own half (`/connect2`), and both derive the channel key.

**`one_key_per_request`.** Start from a pending request and its first acceptance. Every later acceptance
that the server reports as successful, from any device of the accepter, derives the requester's key. The
answer the requester collects still carries the first half. There are two exceptions: a new request on the
same pair, or the server's weekly clean-up deleting the stored answer.

**`old_server_splits`.** The server before 7 December 2026 stored every answer unconditionally. It did not
have this property. If two devices of one user both accepted the same request, both were told "accepted"
but held different keys. **`new_server_refuses`** shows that the same trace is refused on the current
server.

### Message delivery: exactly once

Files: `SecChatsLean/Delivery.lean`, `SecChatsLean/DeliveryMulti.lean`.

Clients read their messages by cursor. They ask for the rows newer than the largest timestamp they have
seen, then move their cursor to the largest timestamp returned. Each device keeps its own cursor, and rows
are not deleted on reading.

**`delivered_exactly_once`.** Suppose the server stores every row with a timestamp above every row already
stored. Then, whatever the interleaving of stores and polls, one more poll leaves the device with every
message exactly once.

**`same_millisecond_loses`, `out_of_order_loses`.** Without that condition, a message can be lost for good.
This happens if two rows share a timestamp, or if a later timestamp is stored first, and a device polls in
between.

**`multi_exactly_once`, `per_box_order_loses`.** The iOS app fetches all its groups with one cursor
(`/pollgroups`). Such a device sees exactly what a single-mailbox device sees (`view_run`), so the result
carries over. But the timestamps must then be ordered across all groups, not just within each one.

### Wire format: messages survive encoding

Files: `SecChatsLean/Json.lean`, `SecChatsLean/Wire.lean`.

Every chat message, reaction, edit and deletion travels as a `Message` JSON object, encrypted with the
channel key.

**`parse_print`.** For the flat JSON objects the protocol uses (values `null`, integers or strings),
parsing a printed object gives back the same object. That holds for every string of Unicode characters,
quotes, backslashes and control characters included, and for every integer. The parser also reads the
escapes other clients write: Gson's `\u003d` for `=`, iOS's `\/`, short escapes, and blanks between
tokens.

**`decode_encode`, `decodeText_printText`.** A `Message` whose ids and timestamp fit in a signed 64-bit
integer survives encoding to JSON text and decoding back unchanged. The decoder reads members in any order,
fills in defaults for missing optional ones, and rejects ids outside the 64-bit range.

All proofs use core Lean only, with no Mathlib. They rely only on Lean's standard axioms: `propext` and
`Quot.sound`, plus `Classical.choice` for some of the counterexamples. There is no `sorry` and no
`native_decide`.

### Confidentiality: Tamarin models

Files: `tamarin/Handshake.spthy`, `tamarin/Groups.spthy`, results in [`tamarin/README.md`](tamarin/README.md).

The attacker is the server together with the whole network, and cryptography is perfect. Tamarin proves
that **once two friends compare the "Verify encryption" code, the server cannot learn their channel key,
unless one of the two devices is stolen**. The same holds, messages included, for friends added in person by
QR code. It also finds the two attacks the design allows. For friends added through the server without a code
comparison, the server can sit in the middle and read everything. This does not apply to friends added in
person by QR code, whose key halves never pass through the server. A stolen device decrypts messages sent before the theft, even on a channel
set up in person, because channel keys never change: there is no forward secrecy. Message-level secrecy and
authenticity after comparing codes, and group key secrecy, are not proved yet.

## What the proofs found on the real server

**Messages could be lost.** The deployed server took the current millisecond as a message's timestamp,
before storing it, outside any lock. Both conditions of the delivery theorem could fail. A stress test with
20 senders posting 25 messages each to one user made the polling device miss 3, 14 and 3 of 500 messages in
three runs (`conformance/delivery_stress.js`). The messages were stored, but the device's cursor had already
passed them. They were never exposed, only missed.

**Two devices could split a friendship.** One user ID on two devices (a phone and the browser app) could
accept the same friend request twice. One device then held a key the friend did not have.

**Both are fixed on secchats.com since 7 December 2026.**

- The server now chooses each timestamp and stores the row under one lock. The timestamp is above every
  stored row, for all message, group, friend-request and invitation rows.
- An accepted friend request is consumed, and a second, different acceptance gets HTTP 409.

The iOS app saves a new friend before the server's answer arrives. So in the two-device case a phone can
still keep a friend entry with the wrong key on that phone, until the app is updated. The server change
protects the requester and the first device.

| Check, on a local build of the server version deployed on secchats.com | Result |
|---|---|
| Handshake conformance, random traces | 650 traces, 0 mismatches |
| Delivery conformance, random traces, five devices per trace | 220 traces, 0 mismatches |
| Delivery stress, 5 × 500 and 2 × 1,000 concurrent messages | 0 lost, 0 duplicates |
| Browser message encoder and decoder against the Lean wire format, 4 directions | 2,600 messages, 0 failures |

The browser client cannot use plain `JSON.parse` for messages. JavaScript numbers hold integers exactly only
up to 2^53, and about four in five random 64-bit message ids would change. So it turns the two id members
into strings by a text substitution before parsing. The wire suite checks that decoder against the proven
codec, and a probe confirmed the substitution cannot reach inside a string such as a name containing
`"messageId":12`.

## Build and check the proofs

Needs [elan](https://github.com/leanprover/elan). It installs Lean 4.14.0 from `lean-toolchain`. The build
takes seconds.

```sh
lake build
grep -rn "sorry\|native_decide" SecChatsLean/ || echo "no sorry, no native_decide"
```

The two oracles print what a server must answer for a trace (formats in `Main.lean` and
`DeliveryOracle.lean`):

```sh
printf 'post 1 2 10\nanswer 1 2 20\nanswer 1 2 30\n' | lake env lean --run Main.lean       # ok ok refused
printf 'post 1 2 10\nanswer 1 2 20\nanswer 1 2 30\n' | lake env lean --run Main.lean old   # ok ok ok
printf 'device 0 0\npost 0 1\npoll 0\npost 0 2\npoll 0\n' | lake env lean --run DeliveryOracle.lean
```

On macOS 26 with Lean 4.14, the native binary from `lake build oracle` is refused by the dynamic loader. The
commands above use the interpreter instead.

## Check the browser client's message codec

No server is needed. The suite reads the public `https://secchats.com/app.js`, takes the browser's own
encoder (`messageJson`) and decoder (`parseWithLongIds`) from it verbatim, and checks them against the Lean
oracle (`WireOracle.lean`). It uses random messages with adversarial strings and ids across the 64-bit range,
in four directions: browser to Lean, Lean to browser, other clients' escapes to Lean, and reordered members
with blanks to Lean.

```sh
node conformance/wire_conformance.js 2000 3                 # messages, seed [, path or URL of app.js]
MUTATE=1 node conformance/wire_conformance.js 50 2          # plain JSON.parse instead: must report failures
```

## Check a server

The suites need a Secure Chats server **that you run yourself**, Node 18 or later, and Lean. They register
throwaway users and post many messages, so they refuse to run against secchats.com. A server built from the
published API ([api.html](https://secchats.com/api.html), or generated as in
[VibeServer](https://github.com/Secchats-tech/VibeServer)) is a natural target. A server that follows the
API as it stood before 7 December 2026 is expected to fail the handshake suite and the stress test. Those
failures are exactly what the suites detect.

```sh
node conformance/handshake_conformance.js 400 2 http://127.0.0.1:8085        # traces, seed, server
node conformance/delivery_conformance.js 200 2 http://127.0.0.1:8085
node conformance/delivery_stress.js 20 25 http://127.0.0.1:8085              # senders, messages each

MODEL=old node conformance/handshake_conformance.js 30 3 http://127.0.0.1:8085   # must report mismatches
MUTATE=1 node conformance/delivery_conformance.js 10 3 http://127.0.0.1:8085     # must report mismatches
```

The last two compare the server with a deliberately wrong model, to show that the suites can fail. The
conformance suites send requests one at a time. The stress test covers concurrency. The server's weekly
clean-up cannot be triggered on demand, so it is not exercised.

## Modelling assumptions

- User IDs, message IDs and Diffie-Hellman public halves are natural numbers. The channel key is a
  symbolic, symmetric function of the two halves.
- The server keeps at most one pending request and one stored answer per ordered pair of users.
- The weekly clean-up appears as events that may delete a request or an answer at any time.
  Authentication, rate limits and requests to oneself are not modelled.
- In the delivery models, timestamps are natural numbers chosen by the server. The 24-hour message
  lifetime is not modelled: a device that polls less often than that misses what expired, by design.

## Plan

1. **Wire format, second part.** Prove the `content` layer (base64 of UTF-8 text) lossless, and model the
   server's request envelopes. The phone apps' own JSON codecs are represented so far only by the escapes
   they write.
2. **Confidentiality, continued.** Close the open Tamarin lemmas (message-level secrecy and authenticity
   after comparing codes, group key secrecy), then model forward secrecy before it ships.
3. **Published claim.** Link the proven properties and the conformance results next to the site's
   published file hashes.

## License

MIT, see [LICENSE](LICENSE).
