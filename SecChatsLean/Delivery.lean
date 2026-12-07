/-!
# Message delivery: `/postmsg`, `/postgroup`, `/receive`, `/pollgroup`

A model of one mailbox (a user's direct messages, or one group) and one device reading it, written to state
when the server's delivery rule loses no message and delivers none twice.

The server stores every message as a row with a timestamp it chose, and a device asks for the rows of its
mailbox with a timestamp greater than the largest one it has seen (its cursor): `WHERE to_id = ? AND
timestamp > ?` on the server, the cursor kept by the clients as
`lastMessageTimestamp`. Each device keeps its own cursor and the rows are not deleted on reading, so
devices are independent and one device is enough.

The model lets the server store rows with any timestamps, in any order, between any polls. Then:

* `delivered_exactly_once`: if every row is stored with a timestamp above every row already stored (and
  above 0), a final poll leaves the device holding every message exactly once.
* `same_millisecond_loses` and `out_of_order_loses`: without that condition a message is lost for good,
  on two-row traces. Both happen on the server as deployed: a timestamp is the current millisecond
  (`System.currentTimeMillis`), so two messages can share one, and the servlet takes it before the row is
  stored, outside any lock, so a later timestamp can be stored first.

Not modelled: the janitor's 24-hour expiry (a device that polls less often than that misses what expired,
by design) and message contents.
-/

namespace SecChats.Delivery

structure Msg where
  ts : Nat
  id : Nat
  deriving Repr, DecidableEq

/-- The rows of one mailbox, in the order they were stored, and one device's cursor and the ids of the
messages it has received, in order. -/
structure St where
  rows : List Msg
  cur  : Nat
  got  : List Nat
  deriving Repr, DecidableEq

def St.empty : St := ⟨[], 0, []⟩

/-- The rows a poll returns: those newer than the cursor. -/
def newer (s : St) : List Msg := s.rows.filter (fun m => decide (s.cur < m.ts))

/-- The cursor after reading `ms`: the largest timestamp seen. -/
def maxTs (c : Nat) (ms : List Msg) : Nat := ms.foldl (fun c m => max c m.ts) c

/-- `/receive` or `/pollgroup`: the device takes the newer rows and moves its cursor to the largest
timestamp among them. -/
def St.poll (s : St) : St :=
  { rows := s.rows, cur := maxTs s.cur (newer s), got := s.got ++ (newer s).map (·.id) }

/-- `/postmsg` or `/postgroup`: a row is stored, with the timestamp the server gave it. -/
def St.insert (s : St) (m : Msg) : St := { s with rows := s.rows ++ [m] }

inductive Event where
  | insert (m : Msg)
  | poll
  deriving Repr, DecidableEq

def St.step (s : St) : Event → St
  | .insert m => s.insert m
  | .poll     => s.poll

def St.run (s : St) : List Event → St
  | []      => s
  | e :: es => (s.step e).run es

/-! ## The cursor -/

theorem le_maxTs_init : ∀ (ms : List Msg) (c : Nat), c ≤ maxTs c ms
  | [], _ => Nat.le_refl _
  | m :: ms, c => Nat.le_trans (Nat.le_max_left c m.ts) (le_maxTs_init ms (max c m.ts))

theorem le_maxTs_mem : ∀ (ms : List Msg) (c : Nat) (m : Msg), m ∈ ms → m.ts ≤ maxTs c ms
  | [], _, _, h => absurd h (List.not_mem_nil _)
  | x :: ms, c, m, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_trans (Nat.le_max_right c m.ts) (le_maxTs_init ms _)
    · exact le_maxTs_mem ms _ m h'

theorem maxTs_cases : ∀ (ms : List Msg) (c : Nat), maxTs c ms = c ∨ ∃ m ∈ ms, m.ts = maxTs c ms
  | [], _ => Or.inl rfl
  | x :: ms, c => by
    rcases maxTs_cases ms (max c x.ts) with h | ⟨m, hm, he⟩
    · show maxTs (max c x.ts) ms = c ∨ ∃ m ∈ x :: ms, m.ts = maxTs (max c x.ts) ms
      rw [h]
      by_cases hc : x.ts ≤ c
      · left; exact Nat.max_eq_left hc
      · right; exact ⟨x, List.mem_cons_self _ _, (Nat.max_eq_right (Nat.le_of_lt (Nat.lt_of_not_le hc))).symm⟩
    · exact Or.inr ⟨m, List.mem_cons_of_mem _ hm, he⟩

theorem mem_newer {s : St} {m : Msg} : m ∈ newer s ↔ m ∈ s.rows ∧ s.cur < m.ts := by
  simp [newer, List.mem_filter]

/-! ## The invariant -/

/-- What holds of a mailbox and a device while the server stores rows in timestamp order. -/
structure Inv (s : St) : Prop where
  /-- the cursor is 0 or the timestamp of a stored row -/
  cur_wit : s.cur = 0 ∨ ∃ m ∈ s.rows, m.ts = s.cur
  /-- every row at or below the cursor has been received -/
  seen    : ∀ m ∈ s.rows, m.ts ≤ s.cur → m.id ∈ s.got
  /-- no row above the cursor has been received -/
  unseen  : ∀ m ∈ s.rows, s.cur < m.ts → m.id ∉ s.got
  /-- only stored messages are received -/
  sound   : ∀ i ∈ s.got, ∃ m ∈ s.rows, m.id = i
  /-- nothing has been received twice -/
  got_nd  : s.got.Nodup
  /-- message ids are distinct -/
  ids_nd  : (s.rows.map (·.id)).Nodup

theorem inv_empty : Inv St.empty :=
  ⟨Or.inl rfl, fun _ h => absurd h (List.not_mem_nil _), fun _ h => absurd h (List.not_mem_nil _),
   fun _ h => absurd h (List.not_mem_nil _), List.Pairwise.nil, List.Pairwise.nil⟩

/-- A row the server may store next without breaking delivery: a timestamp above 0 and above every row
already stored, and a new message id. -/
def Fresh (s : St) (m : Msg) : Prop :=
  0 < m.ts ∧ (∀ r ∈ s.rows, r.ts < m.ts) ∧ m.id ∉ s.rows.map (·.id)

theorem inv_insert {s : St} {m : Msg} (hi : Inv s) (hf : Fresh s m) : Inv (s.insert m) := by
  obtain ⟨hpos, habove, hnew⟩ := hf
  have hcur : s.cur < m.ts := by
    rcases hi.cur_wit with h | ⟨r, hr, he⟩
    · rw [h]; exact hpos
    · rw [← he]; exact habove r hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hi.cur_wit with h | ⟨r, hr, he⟩
    · exact Or.inl h
    · exact Or.inr ⟨r, List.mem_append_left _ hr, he⟩
  · intro m' hm' hle
    rcases List.mem_append.mp hm' with h | h
    · exact hi.seen m' h hle
    · rw [List.mem_singleton.mp h] at hle; exact absurd hle (Nat.not_le_of_lt hcur)
  · intro m' hm' hlt
    rcases List.mem_append.mp hm' with h | h
    · exact hi.unseen m' h hlt
    · rw [List.mem_singleton.mp h]
      intro hg
      obtain ⟨r, hr, he⟩ := hi.sound m.id hg
      exact hnew (List.mem_map.mpr ⟨r, hr, he⟩)
  · intro i hg
    obtain ⟨r, hr, he⟩ := hi.sound i hg
    exact ⟨r, List.mem_append_left _ hr, he⟩
  · exact hi.got_nd
  · show ((s.rows ++ [m]).map (·.id)).Nodup
    rw [List.map_append]
    refine List.pairwise_append.mpr ⟨hi.ids_nd, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb heq
    rw [List.mem_singleton.mp hb] at heq
    simp only at heq
    subst heq
    exact hnew ha

theorem newer_ids_nodup {s : St} (hi : Inv s) : ((newer s).map (·.id)).Nodup := by
  have h := List.pairwise_map.mp hi.ids_nd
  exact List.pairwise_map.mpr (List.Pairwise.filter _ h)

theorem inv_poll {s : St} (hi : Inv s) : Inv s.poll := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show maxTs s.cur (newer s) = 0 ∨ ∃ m ∈ s.rows, m.ts = maxTs s.cur (newer s)
    rcases maxTs_cases (newer s) s.cur with h | ⟨m, hm, he⟩
    · rw [h]; exact hi.cur_wit
    · exact Or.inr ⟨m, (mem_newer.mp hm).1, he⟩
  · intro m hm hle
    show m.id ∈ s.got ++ (newer s).map (·.id)
    by_cases hc : s.cur < m.ts
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨m, mem_newer.mpr ⟨hm, hc⟩, rfl⟩)
    · exact List.mem_append_left _ (hi.seen m hm (Nat.le_of_not_lt hc))
  · intro m hm hlt
    have hlt' : maxTs s.cur (newer s) < m.ts := hlt
    have hc : s.cur < m.ts := Nat.lt_of_le_of_lt (le_maxTs_init _ _) hlt'
    exact absurd (le_maxTs_mem (newer s) s.cur m ((mem_newer (s := s)).mpr ⟨hm, hc⟩)) (Nat.not_le_of_lt hlt')
  · intro i hg
    rcases List.mem_append.mp hg with h | h
    · exact hi.sound i h
    · obtain ⟨m, hm, he⟩ := List.mem_map.mp h
      exact ⟨m, (mem_newer.mp hm).1, he⟩
  · show (s.got ++ (newer s).map (·.id)).Nodup
    refine List.pairwise_append.mpr ⟨hi.got_nd, newer_ids_nodup hi, ?_⟩
    intro a ha b hb heq
    obtain ⟨m, hm, he⟩ := List.mem_map.mp hb
    obtain ⟨hmr, hc⟩ := mem_newer.mp hm
    exact hi.unseen m hmr hc (he ▸ heq ▸ ha)
  · exact hi.ids_nd

/-- After a poll the cursor is at or above every stored row. -/
theorem poll_covers (s : St) : ∀ m ∈ s.poll.rows, m.ts ≤ s.poll.cur := by
  intro m hm
  show m.ts ≤ maxTs s.cur (newer s)
  by_cases hc : s.cur < m.ts
  · exact le_maxTs_mem _ _ m (mem_newer.mpr ⟨hm, hc⟩)
  · exact Nat.le_trans (Nat.le_of_not_lt hc) (le_maxTs_init _ _)

/-! ## Delivery -/

/-- A trace in which the server only stores rows that are `Fresh` when stored. -/
def GoodTrace : St → List Event → Prop
  | _, []      => True
  | s, e :: es => (match e with | .insert m => Fresh s m | .poll => True) ∧ GoodTrace (s.step e) es

theorem inv_run : ∀ (es : List Event) (s : St), Inv s → GoodTrace s es → Inv (s.run es)
  | [], _, hi, _ => hi
  | e :: es, s, hi, ⟨he, hrest⟩ => by
    apply inv_run es (s.step e) _ hrest
    cases e with
    | insert m => exact inv_insert hi he
    | poll => exact inv_poll hi

/-- **Exactly once.** If the server stores every message with a timestamp above every message already
stored, then whatever the interleaving of stores and polls, after one more poll the device has received
every stored message, and none twice. -/
theorem delivered_exactly_once (es : List Event) (h : GoodTrace St.empty es) :
    ((St.empty.run es).poll).got.Nodup ∧
    ∀ i, i ∈ ((St.empty.run es).poll).got ↔ i ∈ ((St.empty.run es).poll).rows.map (·.id) := by
  have hi := inv_poll (inv_run es St.empty inv_empty h)
  refine ⟨hi.got_nd, fun i => ⟨fun hg => ?_, fun hr => ?_⟩⟩
  · obtain ⟨m, hm, he⟩ := hi.sound i hg
    exact List.mem_map.mpr ⟨m, hm, he⟩
  · obtain ⟨m, hm, he⟩ := List.mem_map.mp hr
    exact he ▸ hi.seen m hm (poll_covers _ m hm)

/-! ## What goes wrong on the deployed server -/

theorem run_append : ∀ (s : St) (xs ys : List Event), s.run (xs ++ ys) = (s.run xs).run ys
  | _, [], _ => rfl
  | s, e :: xs, ys => run_append (s.step e) xs ys

/-- A poll with nothing newer than the cursor changes nothing. -/
theorem poll_idle (s : St) (h : ∀ m ∈ s.rows, m.ts ≤ s.cur) : s.poll = s := by
  have hn : newer s = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro m hm
    obtain ⟨hr, hc⟩ := mem_newer.mp hm
    exact Nat.not_le_of_lt hc (h m hr)
  simp [St.poll, hn, maxTs]

theorem polls_idle (s : St) (h : ∀ m ∈ s.rows, m.ts ≤ s.cur) :
    ∀ k, s.run (List.replicate k .poll) = s
  | 0 => rfl
  | k + 1 => by
    show (s.step .poll).run (List.replicate k .poll) = s
    show s.poll.run (List.replicate k .poll) = s
    rw [poll_idle s h]; exact polls_idle s h k

/-- **Same millisecond.** Message 1 is stored at 5, the device polls, message 2 is stored at 5 too. No later
poll ever returns message 2. -/
theorem same_millisecond_loses (k : Nat) :
    let s := St.empty.run ([.insert ⟨5, 1⟩, .poll, .insert ⟨5, 2⟩] ++ List.replicate k .poll)
    s.got = [1] ∧ s.rows.map (·.id) = [1, 2] := by
  intro s
  have hrun : s = (St.empty.run [.insert ⟨5, 1⟩, .poll, .insert ⟨5, 2⟩]).run (List.replicate k .poll) :=
    run_append _ _ _
  have hmid : St.empty.run [.insert ⟨5, 1⟩, .poll, .insert ⟨5, 2⟩] = ⟨[⟨5, 1⟩, ⟨5, 2⟩], 5, [1]⟩ := by decide
  rw [hrun, hmid, polls_idle _ (by decide) k]
  exact ⟨rfl, rfl⟩

/-- **Stored out of order.** Two posts take timestamps 5 and 6; the one with 6 is stored first and the device
polls before the one with 5 is stored. No later poll ever returns it. -/
theorem out_of_order_loses (k : Nat) :
    let s := St.empty.run ([.insert ⟨6, 2⟩, .poll, .insert ⟨5, 1⟩] ++ List.replicate k .poll)
    s.got = [2] ∧ s.rows.map (·.id) = [2, 1] := by
  intro s
  have hrun : s = (St.empty.run [.insert ⟨6, 2⟩, .poll, .insert ⟨5, 1⟩]).run (List.replicate k .poll) :=
    run_append _ _ _
  have hmid : St.empty.run [.insert ⟨6, 2⟩, .poll, .insert ⟨5, 1⟩] = ⟨[⟨6, 2⟩, ⟨5, 1⟩], 6, [2]⟩ := by decide
  rw [hrun, hmid, polls_idle _ (by decide) k]
  exact ⟨rfl, rfl⟩

end SecChats.Delivery
