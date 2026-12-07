import SecChatsLean.Json

/-!
# The Message wire format

Every chat message, reaction, edit and deletion travels as a `Message` JSON object, encrypted with the
channel key; the server never reads it. This file fixes its schema and proves it lossless:

* `decode_encode`: decoding an encoded message gives it back, for every message whose ids and timestamp fit
  in a signed 64-bit integer (the apps' `long` / `Int64`).
* `decodeText_printText`: the same through the JSON text, combining it with `Json.parse_print`.

The encoder writes the members in the order the browser client writes them and leaves out the optional
ones that are absent (`newEmoji`, `oldEmoji`, `content`). The decoder reads members in any order, takes a
missing `fromName` as empty, a missing `replyToMessageId` or `timestamp` as 0, a missing or `null` optional
string as absent, and rejects a message whose `object` is not `"Message"`, whose `type` is unknown, or
whose ids are outside the 64-bit range.

`content` is carried as the base64 text the apps put there (base64 of the UTF-8 text, or of an image).
-/

namespace SecChats.Wire

open SecChats.Json

inductive MType where
  | text | img | update | emoji
  deriving Repr, DecidableEq

def MType.name : MType → List Char
  | .text => "TEXT".toList
  | .img => "IMG".toList
  | .update => "UPDATE".toList
  | .emoji => "EMOJI".toList

def MType.ofName (s : List Char) : Option MType :=
  if s = "TEXT".toList then some .text
  else if s = "IMG".toList then some .img
  else if s = "UPDATE".toList then some .update
  else if s = "EMOJI".toList then some .emoji
  else none

theorem MType.ofName_name (t : MType) : MType.ofName t.name = some t := by
  cases t <;> decide

structure Message where
  fromUserId : List Char
  fromName   : List Char
  toId       : List Char
  replyTo    : Int
  newEmoji   : Option (List Char)
  oldEmoji   : Option (List Char)
  messageId  : Int
  mtype      : MType
  content    : Option (List Char)
  timestamp  : Int
  deriving Repr, DecidableEq

/-- Fits in a signed 64-bit integer. -/
def Int64Range (i : Int) : Bool := decide (-(2 : Int) ^ 63 ≤ i) && decide (i < (2 : Int) ^ 63)

def Message.Valid (m : Message) : Prop :=
  Int64Range m.messageId = true ∧ Int64Range m.replyTo = true ∧ Int64Range m.timestamp = true

/-! Keys, spelled out as character lists so that comparing two of them is immediate. -/
def kObject : List Char := ['o','b','j','e','c','t']
def kFromUserId : List Char := ['f','r','o','m','U','s','e','r','I','d']
def kFromName : List Char := ['f','r','o','m','N','a','m','e']
def kToId : List Char := ['t','o','I','d']
def kReplyTo : List Char := ['r','e','p','l','y','T','o','M','e','s','s','a','g','e','I','d']
def kNewEmoji : List Char := ['n','e','w','E','m','o','j','i']
def kOldEmoji : List Char := ['o','l','d','E','m','o','j','i']
def kMessageId : List Char := ['m','e','s','s','a','g','e','I','d']
def kType : List Char := ['t','y','p','e']
def kContent : List Char := ['c','o','n','t','e','n','t']
def kTimestamp : List Char := ['t','i','m','e','s','t','a','m','p']
def vMessage : List Char := ['M','e','s','s','a','g','e']

theorem keys_spelled : kObject = "object".toList ∧ kFromUserId = "fromUserId".toList ∧ kFromName = "fromName".toList ∧
    kToId = "toId".toList ∧ kReplyTo = "replyToMessageId".toList ∧ kNewEmoji = "newEmoji".toList ∧
    kOldEmoji = "oldEmoji".toList ∧ kMessageId = "messageId".toList ∧ kType = "type".toList ∧
    kContent = "content".toList ∧ kTimestamp = "timestamp".toList ∧ vMessage = "Message".toList := by decide

def optMember (k : List Char) : Option (List Char) → Obj
  | none => []
  | some s => [(k, .str s)]

def encode (m : Message) : Obj :=
  [(kObject, .str vMessage), (kFromUserId, .str m.fromUserId), (kFromName, .str m.fromName),
   (kToId, .str m.toId), (kReplyTo, .int m.replyTo)] ++
  optMember kNewEmoji m.newEmoji ++ optMember kOldEmoji m.oldEmoji ++
  [(kMessageId, .int m.messageId), (kType, .str m.mtype.name)] ++
  optMember kContent m.content ++ [(kTimestamp, .int m.timestamp)]

def getStr (o : Obj) (k : List Char) : Option (List Char) :=
  match o.lookup k with
  | some (.str s) => some s
  | _ => none

def getInt (o : Obj) (k : List Char) : Option Int :=
  match o.lookup k with
  | some (.int i) => some i
  | _ => none

/-- An integer that may be missing (or `null`): then `d`. -/
def getIntD (o : Obj) (k : List Char) (d : Int) : Option Int :=
  match o.lookup k with
  | none => some d
  | some .null => some d
  | some (.int i) => some i
  | some (.str _) => none

/-- A string that may be missing (or `null`): `some none`; a non-string: `none`. -/
def getOptStr (o : Obj) (k : List Char) : Option (Option (List Char)) :=
  match o.lookup k with
  | none => some none
  | some .null => some none
  | some (.str s) => some (some s)
  | some (.int _) => none

def decode (o : Obj) : Option Message := do
  let obj ← getStr o kObject
  if obj ≠ vMessage then none else
  let fromUserId ← getStr o kFromUserId
  let fromName := (getStr o kFromName).getD []
  let toId ← getStr o kToId
  let replyTo ← getIntD o kReplyTo 0
  let newEmoji ← getOptStr o kNewEmoji
  let oldEmoji ← getOptStr o kOldEmoji
  let messageId ← getInt o kMessageId
  let mtype ← (getStr o kType).bind MType.ofName
  let content ← getOptStr o kContent
  let timestamp ← getIntD o kTimestamp 0
  if Int64Range messageId && Int64Range replyTo && Int64Range timestamp then
    pure ⟨fromUserId, fromName, toId, replyTo, newEmoji, oldEmoji, messageId, mtype, content, timestamp⟩
  else none

/-! Each key of `encode m` looks up its own value: the keys are distinct, so once the optional members are
fixed, the lookup is a computation. -/

local macro "by_eval" m:ident : tactic =>
  `(tactic| (obtain ⟨_, _, _, _, ne, oe, _, _, co, _⟩ := $m; cases ne <;> cases oe <;> cases co <;> rfl))

theorem lk_object (m : Message) : (encode m).lookup kObject = some (.str vMessage) := by by_eval m
theorem lk_fromUserId (m : Message) : (encode m).lookup kFromUserId = some (.str m.fromUserId) := by by_eval m
theorem lk_fromName (m : Message) : (encode m).lookup kFromName = some (.str m.fromName) := by by_eval m
theorem lk_toId (m : Message) : (encode m).lookup kToId = some (.str m.toId) := by by_eval m
theorem lk_replyTo (m : Message) : (encode m).lookup kReplyTo = some (.int m.replyTo) := by by_eval m
theorem lk_newEmoji (m : Message) : (encode m).lookup kNewEmoji = m.newEmoji.map Val.str := by by_eval m
theorem lk_oldEmoji (m : Message) : (encode m).lookup kOldEmoji = m.oldEmoji.map Val.str := by by_eval m
theorem lk_messageId (m : Message) : (encode m).lookup kMessageId = some (.int m.messageId) := by by_eval m
theorem lk_type (m : Message) : (encode m).lookup kType = some (.str m.mtype.name) := by by_eval m
theorem lk_content (m : Message) : (encode m).lookup kContent = m.content.map Val.str := by by_eval m
theorem lk_timestamp (m : Message) : (encode m).lookup kTimestamp = some (.int m.timestamp) := by by_eval m

/-- **Lossless schema.** Decoding an encoded message gives it back, whenever its ids and timestamp fit in
64 bits. -/
theorem decode_encode (m : Message) (hv : m.Valid) : decode (encode m) = some m := by
  obtain ⟨h1, h2, h3⟩ := hv
  have ho : getOptStr (encode m) kNewEmoji = some m.newEmoji := by
    simp only [getOptStr, lk_newEmoji]; cases m.newEmoji <;> rfl
  have ho2 : getOptStr (encode m) kOldEmoji = some m.oldEmoji := by
    simp only [getOptStr, lk_oldEmoji]; cases m.oldEmoji <;> rfl
  have hc : getOptStr (encode m) kContent = some m.content := by
    simp only [getOptStr, lk_content]; cases m.content <;> rfl
  simp only [decode, getStr, getInt, getIntD, lk_object, lk_fromUserId, lk_fromName, lk_toId, lk_replyTo,
    ho, ho2, hc, lk_messageId, lk_type, lk_timestamp, Option.bind, MType.ofName_name, h1, h2, h3,
    ne_eq, not_true_eq_false, if_false, Option.getD, Bool.and_self, if_true, pure]
  simp [h1, h2, h3]

def printText (m : Message) : List Char := print (encode m)

def decodeText (cs : List Char) : Option Message := (parse cs).bind decode

/-- **Lossless on the wire.** The JSON text of a valid message decodes to the message. -/
theorem decodeText_printText (m : Message) (hv : m.Valid) : decodeText (printText m) = some m := by
  simp [decodeText, printText, parse_print, decode_encode m hv]

end SecChats.Wire
