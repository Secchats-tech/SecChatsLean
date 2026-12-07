import SecChatsLean.Handshake

/-!
# One key per friend request

The theorems behind the server change of 7 December 2026.

* `step_settled`: once a request has been answered (the request consumed, an answer stored), no event that
  does not reopen the pair changes the stored answer, and any further acceptance of that pair the server
  reports as successful carries the same half.
* `run_settled`: the same over any trace of such events.
* `one_key_per_request`: from a pending request, the first acceptance settles the pair; afterwards every
  device the server told "accepted" derived the same channel key as the requester, who reads the stored
  answer. The only events that may change this are a new request on the same pair or the janitor deleting
  the stored answer (`Reopens`).
* `old_server_splits`: the server before the fix fails this on a three-event trace: two acceptances, both
  reported as successful, with different halves, so two different keys.
-/

namespace SecChats.Handshake

/-- The request from `req` to `acc` has been answered with the half `h`: no request is pending on the
pair and the stored answer carries `h`. -/
def Settled (s : Server) (req acc : Uid) (h : Half) : Prop :=
  s.fr req acc = none ∧ s.resp acc req = some h

/-- Events that may legitimately reopen the pair: a new request from `req` to `acc`, or the janitor
deleting the stored answer from `acc` to `req`. -/
def Reopens (req acc : Uid) : Event → Bool
  | .postFR src dst _   => src == req && dst == acc
  | .expireResp src dst => src == acc && dst == req
  | _                   => false

theorem step_settled (s : Server) (req acc : Uid) (h : Half) (e : Event)
    (hs : Settled s req acc h) (hr : Reopens req acc e = false) :
    Settled (step answerNew s e).1 req acc h ∧
    (∀ h', e = .answer req acc h' → (step answerNew s e).2 = true → h' = h) := by
  obtain ⟨hfr, hresp⟩ := hs
  cases e with
  | postFR src dst h0 =>
    have hne : ¬ (req = src ∧ acc = dst) := by
      intro ⟨h1, h2⟩; subst h1; subst h2; simp [Reopens] at hr
    refine ⟨?_, fun _ heq => by cases heq⟩
    simp only [step, Server.postFR]
    split
    · exact ⟨hfr, hresp⟩
    · exact ⟨by dsimp only; rw [upd_other _ _ _ _ _ _ hne]; exact hfr, hresp⟩
  | answer req' acc' h0 =>
    by_cases hpair : req' = req ∧ acc' = acc
    · obtain ⟨h1, h2⟩ := hpair
      subst h1; subst h2
      simp only [step, answerNew, hfr, hresp]
      refine ⟨⟨hfr, hresp⟩, fun h' heq hok => ?_⟩
      cases heq
      simp at hok
      exact hok.symm
    · refine ⟨?_, fun h' heq => by cases heq; exact absurd ⟨rfl, rfl⟩ hpair⟩
      have hne1 : ¬ (req = req' ∧ acc = acc') := fun ⟨a, b⟩ => hpair ⟨a.symm, b.symm⟩
      have hne2 : ¬ (acc = acc' ∧ req = req') := fun ⟨a, b⟩ => hpair ⟨b.symm, a.symm⟩
      simp only [step, answerNew]
      split
      · exact ⟨by simp [upd, hne1, hfr], by dsimp only; rw [upd_other _ _ _ _ _ _ hne2]; exact hresp⟩
      · split
        · exact ⟨hfr, hresp⟩
        · exact ⟨hfr, by dsimp only; rw [upd_other _ _ _ _ _ _ hne2]; exact hresp⟩
  | expireFR src dst =>
    refine ⟨⟨?_, hresp⟩, fun _ heq => by cases heq⟩
    simp only [step]
    by_cases hp : req = src ∧ acc = dst
    · obtain ⟨h1, h2⟩ := hp; subst h1; subst h2; simp
    · dsimp only; rw [upd_other _ _ _ _ _ _ hp]; exact hfr
  | expireResp src dst =>
    have hne : ¬ (acc = src ∧ req = dst) := by
      intro ⟨h1, h2⟩; subst h1; subst h2; simp [Reopens] at hr
    refine ⟨⟨hfr, ?_⟩, fun _ heq => by cases heq⟩
    simp only [step]
    rw [upd_other _ _ _ _ _ _ hne]; exact hresp

theorem run_settled (req acc : Uid) (h : Half) :
    ∀ (es : List Event) (s : Server), Settled s req acc h → (∀ e ∈ es, Reopens req acc e = false) →
      Settled (run answerNew s es).1 req acc h ∧
      ∀ h' ok, (Event.answer req acc h', ok) ∈ (run answerNew s es).2 → ok = true → h' = h := by
  intro es
  induction es with
  | nil => intro s hs _; exact ⟨hs, fun _ _ hm => by simp [run] at hm⟩
  | cons e es ih =>
    intro s hs hq
    have he : Reopens req acc e = false := hq e (List.mem_cons_self e es)
    have hrest : ∀ e' ∈ es, Reopens req acc e' = false := fun e' hm => hq e' (List.mem_cons_of_mem e hm)
    obtain ⟨hs1, hans⟩ := step_settled s req acc h e hs he
    obtain ⟨hsN, hansN⟩ := ih (step answerNew s e).1 hs1 hrest
    refine ⟨hsN, fun h' ok hm hok => ?_⟩
    simp only [run, List.mem_cons] at hm
    rcases hm with hhead | htail
    · simp only [Prod.mk.injEq] at hhead
      obtain ⟨heq, hokeq⟩ := hhead
      exact hans h' heq.symm (hokeq ▸ hok)
    · exact hansN h' ok htail hok

/-- The first acceptance of a pending request is reported as successful and settles the pair. -/
theorem answer_settles (s : Server) (req acc : Uid) (hr h : Half) (hp : s.fr req acc = some hr) :
    (step answerNew s (.answer req acc h)).2 = true ∧
    Settled (step answerNew s (.answer req acc h)).1 req acc h := by
  simp [step, answerNew, hp, Settled]

/-- **One key per request.** From a pending request (the requester's half `hr`), the first acceptance
(half `h`) is followed by any events that neither post a new request on the pair nor expire the stored
answer. Then the stored answer, which the requester collects, still carries `h`, and every acceptance of
that request the server reported as successful, the first included, derived the requester's key. -/
theorem one_key_per_request (s : Server) (req acc : Uid) (hr h : Half) (es : List Event)
    (hp : s.fr req acc = some hr) (hq : ∀ e ∈ es, Reopens req acc e = false) :
    (run answerNew s (.answer req acc h :: es)).1.resp acc req = some h ∧
    ∀ h' ok, (Event.answer req acc h', ok) ∈ (run answerNew s (.answer req acc h :: es)).2 →
      ok = true → key h' hr = key hr h := by
  obtain ⟨_, hset⟩ := answer_settles s req acc hr h hp
  obtain ⟨⟨_, hresp⟩, hans⟩ := run_settled req acc h es _ hset hq
  refine ⟨by simpa [run] using hresp, fun h' ok hm hok => ?_⟩
  simp only [run, List.mem_cons] at hm
  have hh : h' = h := by
    rcases hm with hhead | htail
    · simp only [Prod.mk.injEq, Event.answer.injEq] at hhead
      exact hhead.1.2.2
    · exact hans h' ok htail hok
  subst hh
  exact key_comm h' hr

/-- **The server before the fix splits keys.** A request from 1 to 2 (half 10); device A of user 2 accepts
with half 20, device B of the same user with half 30. Both are told "accepted", the stored answer ends up
being B's, and the two devices hold different keys, so at least one of them cannot talk to user 1. -/
theorem old_server_splits :
    (run answerOld Server.empty [.postFR 1 2 10, .answer 1 2 20, .answer 1 2 30]).2.map (·.2)
        = [true, true, true] ∧
    (run answerOld Server.empty [.postFR 1 2 10, .answer 1 2 20, .answer 1 2 30]).1.resp 2 1 = some 30 ∧
    key 20 10 ≠ key 30 10 := by decide

/-- The same trace on the fixed server: the second device is refused and the first answer stays. -/
theorem new_server_refuses :
    (run answerNew Server.empty [.postFR 1 2 10, .answer 1 2 20, .answer 1 2 30]).2.map (·.2)
        = [true, true, false] ∧
    (run answerNew Server.empty [.postFR 1 2 10, .answer 1 2 20, .answer 1 2 30]).1.resp 2 1 = some 20 := by
  decide

end SecChats.Handshake
