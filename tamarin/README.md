# Secrecy and authentication in Tamarin

Symbolic models of Secure Chats in [Tamarin](https://tamarin-prover.com) 1.12 (with Maude 3.5). The attacker
is the server together with the whole network. It reads, drops, replays and forges every message, and it can
claim to be any user. Cryptography is perfect in this model. The 96-bit length of the verification code and
the strength of P-521, AES-GCM and PBKDF2 are outside it.

- `Handshake.spthy`: the friend handshake through the server (ECDH halves), the channel key `h(g^ab)`,
  the "Verify encryption" code comparison, adding a friend in person by QR code, direct messages, and a
  stolen device.
- `Groups.spthy`: groups on top of friend channels taken as given (a good channel's key is secret, an
  unverified channel's key is known to the server), invitations over channels, joining by QR code, group
  messages, and stolen devices.

## Results

Each lemma is proved on its own, for example:

```sh
tamarin-prover --prove=compared_key_secret Handshake.spthy +RTS -N2 -M1200m -RTS
```

Lemmas marked `[reuse]` are assumed by the lemmas after them. Each one is proved separately in the table.

| Lemma | Meaning | Result |
|---|---|---|
| `compared_key_secret` | Once two friends compare codes, the server cannot learn their channel key, unless one of the two devices is stolen | proved (1,324 steps) |
| `in_person_key_secret` | A channel key set up in person is secret unless a device is stolen | proved (28 steps) |
| `secret_after_meeting` | So are the messages on that channel | proved (75 steps) |
| `exponents_secret` | No ECDH exponent ever reaches the attacker | proved (6 steps) |
| `can_verify_and_talk`, `can_talk_after_meeting` | Sanity: the scenarios can run | trace found |
| `secret_without_codes` | Without comparing codes, the server can read messages (it answers each side with its own half) | attack found (8 steps) |
| `stolen_after_meeting_reads_the_past` | No forward secrecy: even on a channel set up in person, a message sent before a device is stolen is readable afterwards | attack found (8 steps) |
| `secret_after_codes`, `authentic_after_codes` | Message secrecy and authenticity after comparing codes | open: the search widens until memory runs out |
| `stolen_device_reads_the_past` | The no-forward-secrecy attack on a channel whose codes were compared | open: no trace within 5 minutes |
| `can_share_a_group` (Groups) | Sanity: a group can be shared | trace found |
| `stolen_member_device_leaks_group_key` (Groups) | One stolen member device exposes the group key, even when every invitation went over a good channel | attack found (3 steps) |
| `group_key_origin`, `group_key_secret`, `group_messages_secret` (Groups) | Group key and messages stay secret when every invitation went over a good channel | open: needs induction over invitations and QR copies |
| `unverified_invite_leaks_group_key` (Groups) | An invitation over an unverified channel hands the group key to the server | open: runs out of memory |

`group_key_origin` is a sources lemma. Tamarin assumes it for the other Groups lemmas, and it is not proved
yet, so the two Groups traces above are found under that assumption.

## Assumptions the proofs need

- **Valid key halves** (restriction `ValidHalf`). A client rejects a friend's public half that is the neutral
  element, or the server could fix the key in advance. The browser imports halves as JWK coordinates, which
  cannot express that point, and WebCrypto rejects points off the curve (checked). For the Java and iOS
  clients this is assumed from their platforms' standard key validation.
- **Two different people** (restriction `Inequality`). Comparing codes or meeting in person involves two
  different users. Comparing a code with oneself proves nothing.

## Running long searches

The open lemmas need guidance (an oracle or a restructured model), not more time. Cap the heap of every
run (`+RTS -M1200m`): unguided searches grow by gigabytes within minutes.
