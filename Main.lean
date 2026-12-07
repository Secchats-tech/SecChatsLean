import SecChatsLean.Handshake

/-!
# The handshake model as a test oracle

Reads a trace on standard input, one event per line, runs it on the model of the server deployed on
7 December 2026 (`answerNew`), and prints what the real server must answer and store:

    post SRC DST H        a friend request from SRC to DST with half H        (/connect)
    answer REQ ACC H      ACC accepts REQ's request with half H              (/connect2)
    expireFR SRC DST      the janitor deletes the request SRC -> DST
    expireResp SRC DST    the janitor deletes the answer SRC -> DST

Output: one line per event, `ok` or `refused`, then the stored rows among users 0 .. N-1, where N is the
first argument (default 3): `fr SRC DST H` and `resp ACC REQ H`, in that order. `old` (or `--old`) runs the server
before the fix instead. Several traces may be given in one run, separated by a line `---`; the output
of each is followed by a line `---` as well.
-/

open SecChats.Handshake

def parseEvent (line : String) : Option Event :=
  match (line.splitOn " ").filter (· ≠ "") with
  | ["post", a, b, h]     => do pure (.postFR (← a.toNat?) (← b.toNat?) (← h.toNat?))
  | ["answer", a, b, h]   => do pure (.answer (← a.toNat?) (← b.toNat?) (← h.toNat?))
  | ["expireFR", a, b]    => do pure (.expireFR (← a.toNat?) (← b.toNat?))
  | ["expireResp", a, b]  => do pure (.expireResp (← a.toNat?) (← b.toNat?))
  | _ => none

partial def readLines (h : IO.FS.Stream) (acc : Array String) : IO (Array String) := do
  let line ← h.getLine
  if line.isEmpty then pure acc else readLines h (acc.push (line.trimRight))

def main (args : List String) : IO UInt32 := do
  let old := args.contains "--old" || args.contains "old"
  let n := (args.filter (fun a => a ≠ "--old" && a ≠ "old")).head?.bind String.toNat? |>.getD 3
  let lines ← readLines (← IO.getStdin) #[]
  -- split into traces at lines "---"
  let mut traces : Array (Array String) := #[#[]]
  for l in lines do
    if l.trim == "---" then traces := traces.push #[]
    else traces := traces.modify (traces.size - 1) (·.push l)
  if traces.size > 1 && (traces.back?.map (·.all (·.trim.isEmpty))).getD false then traces := traces.pop
  for tr in traces do
    let mut events : Array Event := #[]
    for l in tr do
      if l.trim.isEmpty then continue
      match parseEvent l.trim with
      | some e => events := events.push e
      | none => IO.eprintln s!"cannot parse: {l}"; return 2
    let (s, outs) := run (if old then answerOld else answerNew) Server.empty events.toList
    for (_, ok) in outs do IO.println (if ok then "ok" else "refused")
    for a in List.range n do
      for b in List.range n do
        if let some h := s.fr a b then IO.println s!"fr {a} {b} {h}"
    for a in List.range n do
      for b in List.range n do
        if let some h := s.resp a b then IO.println s!"resp {a} {b} {h}"
    if traces.size > 1 then IO.println "---"
  return 0
