import SecChatsLean.Wire

/-!
# The wire format as a test oracle

Reads lines on standard input and answers each with one line. Strings travel as hex of their UTF-8 bytes,
so that any character, a control character or a quote included, passes untouched; `_` is the empty
string and `~` an absent optional field.

    enc FROM NAME TO REPLYTO NEWEMOJI OLDEMOJI MESSAGEID TYPE CONTENT TIMESTAMP
        -> json HEX           the JSON text the proven encoder writes
    dec HEX
        -> msg FROM NAME TO REPLYTO NEWEMOJI OLDEMOJI MESSAGEID TYPE CONTENT TIMESTAMP
        -> invalid            the proven decoder rejects it
-/

open SecChats.Json SecChats.Wire

def hexOfBytes (b : ByteArray) : String :=
  b.foldl (fun acc x => acc ++ (if x.toNat < 16 then "0" else "") ++ (Nat.toDigits 16 x.toNat).asString) ""

def bytesOfHex (s : String) : Option ByteArray := do
  let cs := s.toList
  if cs.length % 2 ≠ 0 then none
  let rec go : List Char → ByteArray → Option ByteArray
    | a :: b :: rest, acc => do
      let x ← hexVal a; let y ← hexVal b
      go rest (acc.push (UInt8.ofNat (x * 16 + y)))
    | [], acc => some acc
    | _, _ => none
  go cs ByteArray.empty

def strOf (tok : String) : Option (List Char) :=
  if tok = "_" then some [] else do
    let b ← bytesOfHex tok
    let s ← String.fromUTF8? b
    pure s.toList

def tokOf (s : List Char) : String :=
  if s.isEmpty then "_" else hexOfBytes (String.mk s).toUTF8

def optOf (tok : String) : Option (Option (List Char)) :=
  if tok = "~" then some none else (strOf tok).map some

def optTok : Option (List Char) → String
  | none => "~"
  | some s => tokOf s

def intOf (tok : String) : Option Int := tok.toInt?

def typeOf (tok : String) : Option MType := MType.ofName tok.toList

def msgLine (m : Message) : String :=
  " ".intercalate ["msg", tokOf m.fromUserId, tokOf m.fromName, tokOf m.toId, toString m.replyTo,
    optTok m.newEmoji, optTok m.oldEmoji, toString m.messageId, String.mk m.mtype.name, optTok m.content,
    toString m.timestamp]

partial def readLines (h : IO.FS.Stream) (acc : Array String) : IO (Array String) := do
  let line ← h.getLine
  if line.isEmpty then pure acc else readLines h (acc.push line.trimRight)

def answer (line : String) : String :=
  match (line.splitOn " ").filter (· ≠ "") with
  | ["enc", fu, fn, ti, rt, ne, oe, mi, ty, co, ts] =>
    match (do
      let m : Message := ⟨← strOf fu, ← strOf fn, ← strOf ti, ← intOf rt, ← optOf ne, ← optOf oe, ← intOf mi,
        ← typeOf ty, ← optOf co, ← intOf ts⟩
      pure m) with
    | some m => "json " ++ hexOfBytes (String.mk (printText m)).toUTF8
    | none => "error bad enc line"
  | ["dec", hx] =>
    match (do let b ← bytesOfHex hx; String.fromUTF8? b) with
    | some text =>
      match decodeText text.toList with
      | some m => msgLine m
      | none => "invalid"
    | none => "error bad hex"
  | _ => "error unknown line"

def main : IO Unit := do
  for l in ← readLines (← IO.getStdin) #[] do
    if l.trim.isEmpty then continue
    IO.println (answer l.trim)
