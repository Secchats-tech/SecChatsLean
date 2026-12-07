import SecChatsLean.DeliveryMulti

/-!
# The delivery model as a test oracle

Reads traces on standard input and prints, for each poll, the message ids the server must return. Traces
are separated by a line `---`.

    device D BOX BOX ...   device D reads these mailboxes with one cursor (/receive or /pollgroup: one
                           mailbox; /pollgroups: several)
    post BOX ID            message ID is stored in mailbox BOX
    poll D                 device D polls

Output: one line per poll, `got D ID ID ...` with the ids in increasing order, then `---` after each trace.
Timestamps are the order of storing (1, 2, 3, ...): a server that stamps every row above every stored row,
as the deployed one does since 7 December 2026, behaves like this whatever its actual clock values.
-/

open SecChats.Delivery

partial def readLines (h : IO.FS.Stream) (acc : Array String) : IO (Array String) := do
  let line ← h.getLine
  if line.isEmpty then pure acc else readLines h (acc.push line.trimRight)

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def sortNat (l : List Nat) : List Nat := l.foldl (fun acc x => insertSorted x acc) []

def main : IO UInt32 := do
  let lines ← readLines (← IO.getStdin) #[]
  let mut rows : List BoxMsg := []
  let mut ts := 0
  let mut subs : List (Nat × List Nat) := []          -- device -> mailboxes
  let mut devs : List (Nat × (Nat × List Nat)) := []  -- device -> (cursor, received)
  for l in lines do
    let w := (l.trim.splitOn " ").filter (· ≠ "")
    match w with
    | [] => pure ()
    | ["---"] =>
      IO.println "---"
      rows := []; ts := 0; subs := []; devs := []
    | "device" :: d :: boxes =>
      let some dn := d.toNat? | IO.eprintln s!"bad line: {l}"; return 2
      subs := (dn, boxes.filterMap String.toNat?) :: subs
      devs := (dn, (0, [])) :: devs
    | ["post", b, i] =>
      let (some bn, some iid) := (b.toNat?, i.toNat?) | IO.eprintln s!"bad line: {l}"; return 2
      ts := ts + 1
      rows := rows ++ [⟨bn, ts, iid⟩]
    | ["poll", d] =>
      let some dn := d.toNat? | IO.eprintln s!"bad line: {l}"; return 2
      let some boxes := subs.lookup dn | IO.eprintln s!"unknown device: {l}"; return 2
      let some (cur, got) := devs.lookup dn | IO.eprintln s!"unknown device: {l}"; return 2
      let sub : Nat → Bool := fun b => boxes.contains b
      let s' := MSt.poll sub ⟨rows, cur, got⟩
      let fresh := s'.got.drop got.length
      IO.println (" ".intercalate (s!"got {dn}" :: (sortNat fresh).map toString))
      devs := devs.map (fun (k, v) => if k == dn then (k, (s'.cur, s'.got)) else (k, v))
    | _ => IO.eprintln s!"bad line: {l}"; return 2
  return 0
