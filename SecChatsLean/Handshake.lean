/-!
# The friend handshake on the Secure Chats server

A model of the rows the server keeps for the friend handshake (`/connect`, `/connect2`) and of the
events that change them, written to prove one property of the server deployed on 7 December 2026:

> For one friend request, every acceptance the server reports as successful carries the same key half,
> so the requester and every device of the accepter that was told "accepted" hold the same channel key.

and to show, on a concrete trace, that the server before that fix (an unconditional upsert of the answer)
did not have it: two devices on one user ID could both be told "accepted" with different key halves.

## What is modelled, and what is not

* User IDs and Diffie-Hellman public halves are natural numbers. The channel key is a symbolic function
  of the two halves (`key`), symmetric, as ECDH on P-521 is. No cryptographic strength is claimed here:
  secrecy belongs to a separate symbolic model (see the README).
* The server keeps at most one pending request per ordered pair (src → dst) and at most one stored answer
  per ordered pair. The Java code gets that by `upsertMsg` / `answerFriendRequest` (delete, then insert,
  in one transaction), so the state here is a pair of partial functions rather than a list of rows.
* The janitor, which deletes requests and answers after a week, appears as two events that may happen at
  any time (`expireFR`, `expireResp`).
* The cross-send rule of `/connect` (a request towards someone who already asked you is dropped; the
  server only bumps the timestamp of theirs) is modelled; timestamps themselves are not.
-/

namespace SecChats.Handshake

abbrev Uid := Nat
abbrev Half := Nat

/-- The handshake rows on the server. `fr src dst` is the pending request from `src` to `dst` with the
public half `src` sent; `resp acc req` is the stored answer from the accepter `acc` to the requester `req`
with the accepter's public half. -/
structure Server where
  fr   : Uid → Uid → Option Half
  resp : Uid → Uid → Option Half

def Server.empty : Server := ⟨fun _ _ => none, fun _ _ => none⟩

/-- Point update of a two-argument partial function. -/
def upd (f : Uid → Uid → Option Half) (a b : Uid) (v : Option Half) : Uid → Uid → Option Half :=
  fun x y => if x = a ∧ y = b then v else f x y

@[simp] theorem upd_same (f : Uid → Uid → Option Half) (a b : Uid) (v : Option Half) :
    upd f a b v a b = v := by simp [upd]

theorem upd_other (f : Uid → Uid → Option Half) (a b x y : Uid) (v : Option Half)
    (h : ¬ (x = a ∧ y = b)) : upd f a b v x y = f x y := by simp [upd, h]

/-- `/connect`: a friend request from `src` to `dst` carrying `src`'s half. A request towards someone
who already has a request pending towards `src` is dropped (the cross-send rule); otherwise it replaces
any earlier request on the same pair. -/
def Server.postFR (s : Server) (src dst : Uid) (h : Half) : Server :=
  match s.fr dst src with
  | some _ => s
  | none   => { s with fr := upd s.fr src dst (some h) }

/-- A rule for `/connect2`: given the state, the requester, the accepter and the accepter's half, the new
state and whether the server answers "accepted" (HTTP 200) or refuses (HTTP 409). -/
abbrev AnswerRule := Server → Uid → Uid → Half → Server × Bool

/-- `/connect2` before 7 December 2026: the answer is upserted, whatever is stored. -/
def answerOld : AnswerRule := fun s req acc h =>
  ({ s with resp := upd s.resp acc req (some h) }, true)

/-- `/connect2` from 7 December 2026 (one transaction on the server): a pending request is consumed and the
answer stored; with no request
pending, an answer already stored for the pair is kept, and the new one is accepted only if it is the
same (a client's retry); with nothing stored at all the answer is stored, as before. -/
def answerNew : AnswerRule := fun s req acc h =>
  match s.fr req acc with
  | some _ => ({ fr := upd s.fr req acc none, resp := upd s.resp acc req (some h) }, true)
  | none =>
    match s.resp acc req with
    | some h' => (s, h' == h)
    | none    => ({ s with resp := upd s.resp acc req (some h) }, true)

/-- What can happen on the server. -/
inductive Event where
  | postFR     (src dst : Uid) (h : Half)
  | answer     (req acc : Uid) (h : Half)
  | expireFR   (src dst : Uid)
  | expireResp (src dst : Uid)
  deriving Repr, DecidableEq

/-- One event under a given `/connect2` rule; the Boolean is the server's reply (always "ok" except for a
refused answer). -/
def step (rule : AnswerRule) (s : Server) : Event → Server × Bool
  | .postFR src dst h   => (s.postFR src dst h, true)
  | .answer req acc h   => rule s req acc h
  | .expireFR src dst   => ({ s with fr := upd s.fr src dst none }, true)
  | .expireResp src dst => ({ s with resp := upd s.resp src dst none }, true)

/-- A trace of events from a starting state: the final state and each event with the server's reply. -/
def run (rule : AnswerRule) (s : Server) : List Event → Server × List (Event × Bool)
  | [] => (s, [])
  | e :: es => ((run rule (step rule s e).1 es).1, (e, (step rule s e).2) :: (run rule (step rule s e).1 es).2)

/-- The symbolic channel key both sides derive from the two public halves (ECDH is symmetric). -/
def key (a b : Half) : Half × Half := if a ≤ b then (a, b) else (b, a)

theorem key_comm (a b : Half) : key a b = key b a := by
  unfold key
  by_cases h1 : a ≤ b
  · by_cases h2 : b ≤ a
    · have hab : a = b := Nat.le_antisymm h1 h2
      subst hab; rfl
    · simp [h1, h2]
  · have h2 : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_le h1)
    simp [h1, h2]

end SecChats.Handshake
