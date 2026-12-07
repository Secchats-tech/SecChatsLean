/-!
# A JSON codec for flat objects

The protocol's messages are flat JSON objects: every value is `null`, an integer or a string. The JSON
codec is written for exactly that, as text (lists of characters), with one theorem:

* `parse_print`: parsing what `print` produced gives back the same object, for every object, every string
  of Unicode scalar values (control characters, quotes and backslashes included) and every integer.

The printer escapes `"`, `\` and the control characters below U+0020 (as `\u00XX`) and writes every other
character as itself, which is what `JSON.stringify`, Gson and Apple's `JSONSerialization` do up to the
choice of escape. The parser accepts more than the printer writes, so that it reads every client: the
short escapes `\" \\ \/ \b \f \n \r \t`, `\uXXXX` for any character of the Basic Multilingual Plane except
the surrogates (Gson writes `=` in base64 padding as `=`), and blanks between tokens. It rejects
`\u` surrogate escapes; none of the clients writes them.
-/

namespace SecChats.Json

inductive Val where
  | null
  | int (i : Int)
  | str (s : List Char)
  deriving Repr, DecidableEq

/-- A flat object: its members in order. -/
abbrev Obj := List (List Char × Val)

/-! ## Printing -/

def hexDigit (d : Nat) : Char := if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

def escape (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c.toNat < 32 then ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
  else [c]

def escAll : List Char → List Char
  | [] => []
  | c :: cs => escape c ++ escAll cs

def printStr (s : List Char) : List Char := '"' :: (escAll s ++ ['"'])

def digitChar (d : Nat) : Char := Char.ofNat (48 + d)

def digits (n : Nat) : List Char :=
  if n < 10 then [digitChar n] else digits (n / 10) ++ [digitChar (n % 10)]
termination_by n
decreasing_by omega

def printInt (i : Int) : List Char :=
  if 0 ≤ i then digits i.toNat else '-' :: digits (-i).toNat

def printVal : Val → List Char
  | .null  => ['n', 'u', 'l', 'l']
  | .int i => printInt i
  | .str s => printStr s

def printMember (m : List Char × Val) : List Char := printStr m.1 ++ ':' :: printVal m.2

def printRest : Obj → List Char
  | [] => ['}']
  | m :: ms => ',' :: (printMember m ++ printRest ms)

def print : Obj → List Char
  | [] => ['{', '}']
  | m :: ms => '{' :: (printMember m ++ printRest ms)

/-! ## Parsing -/

def hexVal (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
  else none

def hex4 (a b c d : Char) : Option Nat := do
  let w ← hexVal a; let x ← hexVal b; let y ← hexVal c; let z ← hexVal d
  pure (((w * 16 + x) * 16 + y) * 16 + z)

def shortEscape (e : Char) : Option Char :=
  if e = '"' then some '"' else if e = '\\' then some '\\' else if e = '/' then some '/'
  else if e = 'b' then some (Char.ofNat 8) else if e = 'f' then some (Char.ofNat 12)
  else if e = 'n' then some (Char.ofNat 10) else if e = 'r' then some (Char.ofNat 13)
  else if e = 't' then some (Char.ofNat 9) else none

/-- The body of a string after its opening quote: the characters (in order) and what follows the closing
quote. `acc` holds the characters read so far, last first. -/
def unesc : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | c :: rest, acc =>
    if c = '"' then some (acc.reverse, rest)
    else if c = '\\' then
      match rest with
      | 'u' :: a :: b :: e :: f :: rest' =>
        match hex4 a b e f with
        | some n => if 0xD800 ≤ n ∧ n < 0xE000 then none else unesc rest' (Char.ofNat n :: acc)
        | none => none
      | e :: rest' =>
        match shortEscape e with
        | some x => unesc rest' (x :: acc)
        | none => none
      | [] => none
    else if c.toNat < 32 then none
    else unesc rest (c :: acc)

def isDigit (c : Char) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57

def digitsValue (ds : List Char) : Nat := ds.foldl (fun a c => a * 10 + (c.toNat - 48)) 0

/-- The leading digits and what follows them. -/
def spanDigits : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if isDigit c then ((c :: (spanDigits cs).1), (spanDigits cs).2) else ([], c :: cs)

/-- A non-negative integer: at least one digit, as many as follow. -/
def parseNat (cs : List Char) : Option (Nat × List Char) :=
  match spanDigits cs with
  | ([], _) => none
  | (ds, rest) => some (digitsValue ds, rest)

def isBlank (c : Char) : Bool := c = ' ' || c = '\n' || c = '\r' || c = '\t'

def skipBlank (cs : List Char) : List Char := cs.dropWhile isBlank

def parseVal (cs : List Char) : Option (Val × List Char) :=
  match cs with
  | 'n' :: 'u' :: 'l' :: 'l' :: rest => some (.null, rest)
  | '"' :: rest => (unesc rest []).map (fun (s, r) => (.str s, r))
  | '-' :: rest => (parseNat rest).map (fun (n, r) => (.int (-(n : Int)), r))
  | _ => (parseNat cs).map (fun (n, r) => (.int n, r))

def parseMember (cs : List Char) : Option ((List Char × Val) × List Char) :=
  match skipBlank cs with
  | '"' :: rest => do
    let (k, r1) ← unesc rest []
    match skipBlank r1 with
    | ':' :: r2 => do
      let (v, r3) ← parseVal (skipBlank r2)
      pure ((k, v), skipBlank r3)
    | _ => none
  | _ => none

/-- Members after the first: `, member` repeated, then `}`. `fuel` bounds the number of members. -/
def parseRest : Nat → List Char → Option (Obj × List Char)
  | 0, _ => none
  | fuel + 1, cs =>
    match cs with
    | '}' :: rest => some ([], rest)
    | ',' :: rest => do
      let (m, r) ← parseMember rest
      let (ms, r') ← parseRest fuel r
      pure (m :: ms, r')
    | _ => none

/-- A whole object, and nothing but blanks after it. -/
def parse (cs : List Char) : Option Obj :=
  match skipBlank cs with
  | '{' :: rest =>
    match skipBlank rest with
    | '}' :: after => if skipBlank after = [] then some [] else none
    | _ => do
      let (m, r) ← parseMember rest
      let (ms, after) ← parseRest cs.length r
      if skipBlank after = [] then pure (m :: ms) else none
  | _ => none

/-! ## Parsing what was printed -/

theorem hexVal_hexDigit : ∀ d, d < 16 → hexVal (hexDigit d) = some d := by decide

theorem digitChar_toNat : ∀ d, d < 10 → (digitChar d).toNat = 48 + d := by decide

theorem unesc_quote (rest acc : List Char) : unesc ('"' :: rest) acc = some (acc.reverse, rest) := by
  rw [unesc.eq_def]; simp

theorem unesc_plain (c : Char) (rest acc : List Char) (h1 : c ≠ '"') (h2 : c ≠ '\\') (h3 : ¬ c.toNat < 32) :
    unesc (c :: rest) acc = unesc rest (c :: acc) := by
  rw [unesc.eq_def]; simp [h1, h2, h3]

theorem unesc_esc_quote (rest acc : List Char) : unesc ('\\' :: '"' :: rest) acc = unesc rest ('"' :: acc) := by
  rw [unesc]; simp [shortEscape]
  all_goals (intro _ _ _ _ _ h; exact absurd h (by decide))

theorem unesc_esc_backslash (rest acc : List Char) :
    unesc ('\\' :: '\\' :: rest) acc = unesc rest ('\\' :: acc) := by
  rw [unesc]; simp [shortEscape]
  all_goals (intro _ _ _ _ _ h; exact absurd h (by decide))

theorem unesc_esc_u (a b e f : Char) (rest acc : List Char) (n : Nat) (hx : hex4 a b e f = some n)
    (hs : ¬ (0xD800 ≤ n ∧ n < 0xE000)) :
    unesc ('\\' :: 'u' :: a :: b :: e :: f :: rest) acc = unesc rest (Char.ofNat n :: acc) := by
  rw [unesc]; simp [hx, hs]

theorem escape_ctrl (c : Char) (h : c.toNat < 32) :
    escape c = ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)] := by
  have h1 : c ≠ '"' := by intro e; subst e; simp at h
  have h2 : c ≠ '\\' := by intro e; subst e; simp at h
  simp [escape, h1, h2, h]

theorem escape_plain (c : Char) (h1 : c ≠ '"') (h2 : c ≠ '\\') (h3 : ¬ c.toNat < 32) : escape c = [c] := by
  simp [escape, h1, h2, h3]

theorem unesc_escAll (s rest acc : List Char) :
    unesc (escAll s ++ '"' :: rest) acc = some (acc.reverse ++ s, rest) := by
  induction s generalizing acc with
  | nil => simp only [escAll, List.nil_append, List.append_nil]; exact unesc_quote rest acc
  | cons c s ih =>
    rw [escAll]
    by_cases hq : c = '"'
    · subst hq
      show unesc ('\\' :: '"' :: (escAll s ++ '"' :: rest)) acc = _
      rw [unesc_esc_quote, ih]; simp
    by_cases hb : c = '\\'
    · subst hb
      show unesc ('\\' :: '\\' :: (escAll s ++ '"' :: rest)) acc = _
      rw [unesc_esc_backslash, ih]; simp
    by_cases hc : c.toNat < 32
    · rw [escape_ctrl c hc]
      have h1 : c.toNat / 16 < 16 := by omega
      have h2 : c.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
      have hx : hex4 '0' '0' (hexDigit (c.toNat / 16)) (hexDigit (c.toNat % 16)) = some c.toNat := by
        simp only [hex4, hexVal_hexDigit _ h1, hexVal_hexDigit _ h2]
        simp [hexVal]; omega
      have hns : ¬ (0xD800 ≤ c.toNat ∧ c.toNat < 0xE000) := by omega
      show unesc ('\\' :: 'u' :: '0' :: '0' :: hexDigit (c.toNat / 16) :: hexDigit (c.toNat % 16) ::
        (escAll s ++ '"' :: rest)) acc = _
      rw [unesc_esc_u _ _ _ _ _ _ _ hx hns, Char.ofNat_toNat, ih]; simp
    · rw [escape_plain c hq hb hc]
      show unesc (c :: (escAll s ++ '"' :: rest)) acc = _
      rw [unesc_plain c _ _ hq hb hc, ih]; simp

theorem digits_all (n : Nat) : ∀ c ∈ digits n, isDigit c = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits]
    split
    · intro c hc
      rw [List.mem_singleton.mp hc]
      simp [isDigit, digitChar_toNat n (by omega)]; omega
    · intro c hc
      rcases List.mem_append.mp hc with h | h
      · exact ih (n / 10) (by omega) c h
      · rw [List.mem_singleton.mp h]
        simp [isDigit, digitChar_toNat (n % 10) (Nat.mod_lt _ (by decide))]; omega

theorem digits_ne_nil (n : Nat) : digits n ≠ [] := by
  rw [digits]; split <;> simp

theorem digitsValue_digits (n : Nat) : digitsValue (digits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits]
    split
    · simp [digitsValue, digitChar_toNat n (by omega)]; omega
    · have h := ih (n / 10) (by omega)
      simp only [digitsValue, List.foldl_append, List.foldl_cons, List.foldl_nil] at h ⊢
      rw [h, digitChar_toNat (n % 10) (Nat.mod_lt _ (by decide))]
      omega

theorem spanDigits_app (ds rest : List Char) (hds : ∀ c ∈ ds, isDigit c = true)
    (hr : ∀ c, rest.head? = some c → isDigit c = false) : spanDigits (ds ++ rest) = (ds, rest) := by
  induction ds with
  | nil =>
    cases rest with
    | nil => rfl
    | cons c cs => simp [spanDigits, hr c rfl]
  | cons d ds ih =>
    have hd : isDigit d = true := hds d (List.mem_cons_self _ _)
    have ih' := ih (fun c hc => hds c (List.mem_cons_of_mem _ hc))
    simp [spanDigits, hd, ih']

theorem parseNat_digits (n : Nat) (rest : List Char) (hr : ∀ c, rest.head? = some c → isDigit c = false) :
    parseNat (digits n ++ rest) = some (n, rest) := by
  unfold parseNat
  rw [spanDigits_app (digits n) rest (digits_all n) hr]
  have hne := digits_ne_nil n
  split
  · rename_i h; simp at h; exact absurd h.1 hne
  · rename_i h; simp only [Prod.mk.injEq] at h; obtain ⟨h1, h2⟩ := h
    rw [← h1, ← h2, digitsValue_digits]

/-- What may follow a printed value: the end of the members or a separator. -/
def Follows (rest : List Char) : Prop := ∃ r, rest = '}' :: r ∨ rest = ',' :: r

theorem follows_not_digit {rest : List Char} (h : Follows rest) :
    ∀ c, rest.head? = some c → isDigit c = false := by
  obtain ⟨r, hr | hr⟩ := h <;> intro c hc <;> subst hr <;> simp at hc <;> subst hc <;> decide

theorem parseVal_printVal (v : Val) (rest : List Char) (hf : Follows rest) :
    parseVal (printVal v ++ rest) = some (v, rest) := by
  cases v with
  | null => simp [printVal, parseVal]
  | str s => simp [printVal, printStr, parseVal, unesc_escAll]
  | int i =>
    simp only [printVal, printInt]
    by_cases hi : 0 ≤ i
    · simp only [hi, if_true]
      have hp := parseNat_digits i.toNat rest (follows_not_digit hf)
      have hhead : ∀ r, digits i.toNat ++ rest ≠ 'n' :: 'u' :: 'l' :: 'l' :: r ∧
          digits i.toNat ++ rest ≠ '"' :: r ∧ digits i.toNat ++ rest ≠ '-' :: r := by
        intro r
        have hd := digits_all i.toNat
        cases hds : digits i.toNat with
        | nil => exact absurd hds (digits_ne_nil _)
        | cons d ds =>
          have hdd : isDigit d = true := hd d (by rw [hds]; exact List.mem_cons_self _ _)
          refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp only [List.cons_append, List.cons.injEq] at h <;>
            rw [h.1] at hdd <;> exact absurd hdd (by decide)
      unfold parseVal
      split
      · rename_i r h; exact absurd h (hhead r).1
      · rename_i r h; exact absurd h (hhead r).2.1
      · rename_i r h; exact absurd h (hhead r).2.2
      · rw [hp]; simp [Int.toNat_of_nonneg hi]
    · simp only [hi, if_false, List.cons_append]
      simp only [parseVal]
      rw [parseNat_digits _ rest (follows_not_digit hf)]
      have hn : (((-i).toNat : Nat) : Int) = -i := Int.toNat_of_nonneg (by omega)
      simp only [Option.map_some']
      rw [hn, Int.neg_neg]

theorem skipBlank_quote (r : List Char) : skipBlank ('"' :: r) = '"' :: r := by
  simp [skipBlank, List.dropWhile, isBlank]

theorem skipBlank_follows {rest : List Char} (h : Follows rest) : skipBlank rest = rest := by
  obtain ⟨r, hr | hr⟩ := h <;> subst hr <;> simp [skipBlank, List.dropWhile, isBlank]

theorem parseMember_print (m : List Char × Val) (rest : List Char) (hf : Follows rest) :
    parseMember (printMember m ++ rest) = some (m, rest) := by
  obtain ⟨k, v⟩ := m
  simp only [printMember, printStr, List.cons_append, List.append_assoc]
  rw [parseMember, skipBlank_quote]
  simp only
  rw [unesc_escAll]
  simp only [List.reverse_nil, List.nil_append, bind, Option.bind]
  have hcolon : skipBlank (':' :: (printVal v ++ rest)) = ':' :: (printVal v ++ rest) := by
    simp [skipBlank, List.dropWhile, isBlank]
  rw [hcolon]
  simp only
  have hv : skipBlank (printVal v ++ rest) = printVal v ++ rest := by
    cases v with
    | null => simp [printVal, skipBlank, List.dropWhile, isBlank]
    | str s => simp [printVal, printStr, skipBlank, List.dropWhile, isBlank]
    | int i =>
      simp only [printVal, printInt]
      split
      · cases hds : digits i.toNat with
        | nil => exact absurd hds (digits_ne_nil _)
        | cons d ds =>
          have hdd : isDigit d = true := digits_all i.toNat d (by rw [hds]; exact List.mem_cons_self _ _)
          have hnb : isBlank d = false := by
            simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hdd
            simp only [isBlank]
            have : d ≠ ' ' ∧ d ≠ '\n' ∧ d ≠ '\r' ∧ d ≠ '\t' := by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> simp at hdd
            simp [this.1, this.2.1, this.2.2.1, this.2.2.2]
          simp [skipBlank, List.dropWhile, hnb]
      · simp [skipBlank, List.dropWhile, isBlank]
  rw [hv, parseVal_printVal v rest hf]
  simp [skipBlank_follows hf]

theorem printRest_follows (ms : Obj) (tail : List Char) : Follows (printRest ms ++ tail) := by
  cases ms with
  | nil => exact ⟨tail, Or.inl rfl⟩
  | cons m ms => exact ⟨_, Or.inr rfl⟩

theorem parseRest_print (ms : Obj) (tail : List Char) :
    ∀ fuel, ms.length < fuel → parseRest fuel (printRest ms ++ tail) = some (ms, tail) := by
  induction ms with
  | nil => intro fuel hf; cases fuel with
    | zero => omega
    | succ f => simp [printRest, parseRest]
  | cons m ms ih =>
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [printRest, List.cons_append, List.append_assoc]
      rw [parseRest]
      simp only
      rw [parseMember_print m _ (printRest_follows ms tail)]
      simp only [bind, Option.bind]
      rw [ih f (by simp at hf; omega)]
      rfl

theorem length_le_printRest : ∀ ms : Obj, ms.length ≤ (printRest ms).length
  | [] => by simp
  | x :: xs => by
    have := length_le_printRest xs
    simp only [printRest, List.length_cons, List.length_append]; omega

/-- **Round trip.** Parsing a printed object gives back the object. -/
theorem parse_print (o : Obj) : parse (print o) = some o := by
  cases o with
  | nil => simp [print, parse, skipBlank, List.dropWhile, isBlank]
  | cons m ms =>
    simp only [print]
    have hb : skipBlank ('{' :: (printMember m ++ printRest ms)) = '{' :: (printMember m ++ printRest ms) := by
      simp [skipBlank, List.dropWhile, isBlank]
    rw [parse, hb]
    simp only
    have hm : skipBlank (printMember m ++ printRest ms) = printMember m ++ printRest ms := by
      simp [printMember, printStr, skipBlank, List.dropWhile, isBlank]
    rw [hm]
    split
    · rename_i after h
      simp [printMember, printStr] at h
    · have hpm := parseMember_print m (printRest ms ++ []) (printRest_follows ms [])
      simp only [List.append_nil] at hpm
      rw [hpm]
      simp only [bind, Option.bind]
      have hpr := parseRest_print ms [] _ (show ms.length < ('{' :: (printMember m ++ printRest ms)).length by
        simp only [List.length_cons, List.length_append]
        have := length_le_printRest ms
        omega)
      simp only [List.append_nil] at hpr
      rw [hpr]
      simp [skipBlank]

end SecChats.Json
