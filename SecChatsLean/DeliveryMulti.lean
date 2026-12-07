import SecChatsLean.Delivery

/-!
# Several mailboxes, one cursor: `/pollgroups`

The iOS app fetches all its groups in one call: `/pollgroups` with the list of group ids and one cursor, which
the server answers with `WHERE to_id IN (...) AND timestamp > ?`, and the app moves that
one cursor to the largest timestamp returned. This file models a server holding rows of many mailboxes and a
device reading a set of them with a single cursor.

* `view_run`: what such a device sees is exactly what a single-mailbox device (`Delivery.lean`) sees when its
  mailbox holds only the rows of the subscribed mailboxes. So the earlier proof applies.
* `multi_exactly_once`: if every row, in any mailbox, is stored with a timestamp above every row already
  stored in any mailbox, the device receives every row of its mailboxes exactly once. That global order is
  what the server gives since 7 December 2026 (one lock and one counter for all rows).
* `per_box_order_loses`: ordering each mailbox on its own is not enough. A row of group 2 stored with a
  smaller timestamp than an earlier row of group 1 is lost for good.

The same holds for a single `/receive` or `/pollgroup` device: it subscribes to one mailbox.
-/

namespace SecChats.Delivery

/-- A row of some mailbox: a user's direct messages or one group. -/
structure BoxMsg where
  box : Nat
  ts  : Nat
  id  : Nat
  deriving Repr, DecidableEq

def BoxMsg.msg (m : BoxMsg) : Msg := ⟨m.ts, m.id⟩

/-- All stored rows, and one device with one cursor and what it has received. -/
structure MSt where
  rows : List BoxMsg
  cur  : Nat
  got  : List Nat
  deriving Repr, DecidableEq

def MSt.empty : MSt := ⟨[], 0, []⟩

/-- The rows a poll of the mailboxes `sub` returns. -/
def mnewer (sub : Nat → Bool) (s : MSt) : List BoxMsg :=
  s.rows.filter (fun m => sub m.box && decide (s.cur < m.ts))

def MSt.poll (sub : Nat → Bool) (s : MSt) : MSt :=
  { rows := s.rows, cur := maxTs s.cur ((mnewer sub s).map BoxMsg.msg),
    got := s.got ++ (mnewer sub s).map (·.id) }

def MSt.insert (s : MSt) (m : BoxMsg) : MSt := { s with rows := s.rows ++ [m] }

inductive MEvent where
  | insert (m : BoxMsg)
  | poll
  deriving Repr, DecidableEq

def MSt.step (sub : Nat → Bool) (s : MSt) : MEvent → MSt
  | .insert m => s.insert m
  | .poll     => s.poll sub

def MSt.run (sub : Nat → Bool) (s : MSt) : List MEvent → MSt
  | []      => s
  | e :: es => (s.step sub e).run sub es

/-- The device's view: a single mailbox holding the rows of the subscribed mailboxes. -/
def view (sub : Nat → Bool) (s : MSt) : St :=
  ⟨(s.rows.filter (fun m => sub m.box)).map BoxMsg.msg, s.cur, s.got⟩

/-- The events the device's view goes through: stores in other mailboxes vanish. -/
def projE (sub : Nat → Bool) : List MEvent → List Event
  | [] => []
  | .insert m :: es => (if sub m.box then [Event.insert m.msg] else []) ++ projE sub es
  | .poll :: es => Event.poll :: projE sub es

theorem newer_view (sub : Nat → Bool) (s : MSt) :
    newer (view sub s) = (mnewer sub s).map BoxMsg.msg := by
  simp only [newer, view, mnewer, List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro m _
  simp [BoxMsg.msg, Function.comp, Bool.and_comm]

theorem view_poll (sub : Nat → Bool) (s : MSt) : view sub (s.poll sub) = (view sub s).poll := by
  show (⟨_, _, _⟩ : St) = ⟨_, _, _⟩
  rw [newer_view]
  simp [view, MSt.poll, List.map_map, Function.comp, BoxMsg.msg]

theorem view_insert (sub : Nat → Bool) (s : MSt) (m : BoxMsg) :
    view sub (s.insert m) = if sub m.box then (view sub s).insert m.msg else view sub s := by
  by_cases h : sub m.box <;> simp [view, MSt.insert, St.insert, List.filter_append, List.filter_cons, h]

theorem view_run (sub : Nat → Bool) :
    ∀ (es : List MEvent) (s : MSt), view sub (s.run sub es) = (view sub s).run (projE sub es)
  | [], _ => rfl
  | .poll :: es, s => by
    show view sub ((s.poll sub).run sub es) = (view sub s).run (Event.poll :: projE sub es)
    rw [view_run sub es (s.poll sub), view_poll]; rfl
  | .insert m :: es, s => by
    show view sub ((s.insert m).run sub es) =
      (view sub s).run ((if sub m.box then [Event.insert m.msg] else []) ++ projE sub es)
    rw [view_run sub es (s.insert m), view_insert, run_append]
    by_cases h : sub m.box <;> simp [h, St.run, St.step]

/-- A row the server may store next: a timestamp above 0 and above every stored row of every mailbox, and a
new message id. -/
def GlobalFresh (s : MSt) (m : BoxMsg) : Prop :=
  0 < m.ts ∧ (∀ r ∈ s.rows, r.ts < m.ts) ∧ m.id ∉ s.rows.map (·.id)

def MGood (sub : Nat → Bool) : MSt → List MEvent → Prop
  | _, []      => True
  | s, e :: es => (match e with | .insert m => GlobalFresh s m | .poll => True) ∧ MGood sub (s.step sub e) es

theorem fresh_view {sub : Nat → Bool} {s : MSt} {m : BoxMsg} (hf : GlobalFresh s m) :
    Fresh (view sub s) m.msg := by
  obtain ⟨hpos, habove, hnew⟩ := hf
  refine ⟨hpos, ?_, ?_⟩
  · intro r hr
    obtain ⟨r', hr', he⟩ := List.mem_map.mp hr
    rw [← he]; exact habove r' (List.mem_filter.mp hr').1
  · intro hm
    obtain ⟨r, hr, he⟩ := List.mem_map.mp hm
    obtain ⟨r', hr', he'⟩ := List.mem_map.mp hr
    have hid : r'.id = m.id := by subst he'; simpa [BoxMsg.msg] using he
    exact hnew (List.mem_map.mpr ⟨r', (List.mem_filter.mp hr').1, hid⟩)

theorem good_view (sub : Nat → Bool) :
    ∀ (es : List MEvent) (s : MSt), MGood sub s es → GoodTrace (view sub s) (projE sub es)
  | [], _, _ => trivial
  | .poll :: es, s, ⟨_, hrest⟩ => by
    show GoodTrace (view sub s) (Event.poll :: projE sub es)
    refine ⟨trivial, ?_⟩
    show GoodTrace ((view sub s).poll) (projE sub es)
    rw [← view_poll]; exact good_view sub es _ hrest
  | .insert m :: es, s, ⟨hf, hrest⟩ => by
    have hv := good_view sub es (s.insert m) hrest
    show GoodTrace (view sub s) ((if sub m.box then [Event.insert m.msg] else []) ++ projE sub es)
    rw [view_insert] at hv
    by_cases h : sub m.box
    · rw [if_pos h] at hv ⊢
      rw [List.singleton_append]
      exact ⟨fresh_view hf, hv⟩
    · rw [if_neg h] at hv ⊢
      rw [List.nil_append]
      exact hv

/-- **Exactly once across mailboxes.** If every row of every mailbox is stored above every row already
stored, a device reading any set of mailboxes with one cursor ends, after one more poll, holding every row
of those mailboxes exactly once. -/
theorem multi_exactly_once (sub : Nat → Bool) (es : List MEvent) (h : MGood sub MSt.empty es) :
    ((MSt.empty.run sub es).poll sub).got.Nodup ∧
    ∀ i, i ∈ ((MSt.empty.run sub es).poll sub).got ↔
      i ∈ (((MSt.empty.run sub es).poll sub).rows.filter (fun m => sub m.box)).map (·.id) := by
  have hview : view sub ((MSt.empty.run sub es).poll sub) = (St.empty.run (projE sub es)).poll := by
    rw [view_poll, view_run]; rfl
  obtain ⟨hnd, hiff⟩ := delivered_exactly_once (projE sub es) (good_view sub es MSt.empty h)
  have hgot : ((MSt.empty.run sub es).poll sub).got = ((St.empty.run (projE sub es)).poll).got := by
    rw [← hview]; rfl
  have hrows : (((MSt.empty.run sub es).poll sub).rows.filter (fun m => sub m.box)).map (·.id)
      = ((St.empty.run (projE sub es)).poll).rows.map (·.id) := by
    rw [← hview]; simp [view, List.map_map, Function.comp, BoxMsg.msg]
  rw [hgot, hrows]
  exact ⟨hnd, hiff⟩

theorem projE_polls (sub : Nat → Bool) : ∀ k, projE sub (List.replicate k MEvent.poll) = List.replicate k Event.poll
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, projE, projE_polls sub k]

/-- **Per-mailbox order is not enough.** A device reads groups 1 and 2 with one cursor. Group 1 gets a row at
10, the device polls, then group 2 gets its first row, at 7: in order within group 2, but below the cursor.
No later poll returns it. -/
theorem per_box_order_loses (k : Nat) :
    let sub := fun b : Nat => b == 1 || b == 2
    let s := MSt.empty.run sub ([.insert ⟨1, 10, 1⟩, .poll, .insert ⟨2, 7, 2⟩] ++ List.replicate k .poll)
    s.got = [1] ∧ (s.rows.filter (fun m => sub m.box)).map (·.id) = [1, 2] := by
  intro sub s
  have hv : view sub s = (St.empty.run [.insert ⟨10, 1⟩, .poll, .insert ⟨7, 2⟩]).run
      (projE sub (List.replicate k .poll)) := by
    show view sub (MSt.empty.run sub _) = _
    rw [view_run]
    have : projE sub ([.insert ⟨1, 10, 1⟩, .poll, .insert ⟨2, 7, 2⟩] ++ List.replicate k .poll)
        = [.insert ⟨10, 1⟩, .poll, .insert ⟨7, 2⟩] ++ projE sub (List.replicate k .poll) := by
      simp [projE, sub, BoxMsg.msg]
    rw [this, run_append]; rfl
  have hp : projE sub (List.replicate k .poll) = List.replicate k .poll := projE_polls sub k
  have hmid : St.empty.run [.insert ⟨10, 1⟩, .poll, .insert ⟨7, 2⟩] = ⟨[⟨10, 1⟩, ⟨7, 2⟩], 10, [1]⟩ := by decide
  rw [hp, hmid, polls_idle _ (by decide) k] at hv
  have hgot : s.got = (view sub s).got := rfl
  have hrows : (s.rows.filter (fun m => sub m.box)).map (·.id) = (view sub s).rows.map (·.id) := by
    simp [view, List.map_map, Function.comp, BoxMsg.msg]
  rw [hgot, hrows, hv]
  exact ⟨rfl, rfl⟩

end SecChats.Delivery
