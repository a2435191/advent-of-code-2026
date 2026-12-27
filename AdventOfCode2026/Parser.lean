instance {s : String} : Repr s.Pos where
  reprPrec | ⟨⟨p⟩, _⟩, _ => repr p

deriving instance Repr for String.Slice

inductive Parser.Error
  | empty
  | lastMsg (pos : String.Slice) (message : String) -- TODO
deriving Repr

def Parser α := String.Slice → Except Parser.Error (String.Slice × α)

namespace Parser

def pure (a : α) : Parser α := fun s => .ok (s, a)

def bind (p : Parser α) (f : α → Parser β) : Parser β :=
  fun s =>
    match p s with
    | .error e => .error e
    | .ok (s', a) => 
      match f a s' with
      | .ok (s'', b) => .ok (s'', b)
      | .error _ => .error (.lastMsg s' "bind")

instance : Monad Parser where
  pure := .pure
  bind := .bind

def failure : Parser ε :=
  fun _ => .error .empty

def orElse (p : Parser α) (q : Unit → Parser α) : Parser α :=
  fun s => 
    match p s with
    | .ok (s', a) => .ok (s', a)
    | .error _ =>
      match q () s with
      | .ok (s', a) => .ok (s', a)
      | .error _ => .error (.lastMsg s "orElse")

instance : Alternative Parser where
  failure := .failure
  orElse := .orElse

def lastMsg (loc : String.Slice) (msg : String) : Except Parser.Error (String.Slice × α) :=
  .error (.lastMsg loc msg)

def errHere (msg : String) : Parser α := 
  fun loc => lastMsg loc msg

def char : Parser Char :=
  fun s =>
    if h : s.startPos = s.endPos then
      lastMsg s "Unexpected end of string"
    else
      let nextPos := s.startPos.next h
      .ok (s.sliceFrom nextPos, s.startPos.get h)

def getLoc : Parser String.Slice :=
  fun s => .ok (s, s)

def charP (pred : Char → Bool) (errMsg := "Failed predicate") : Parser { c // pred c } := do
  let c ← char
  if h : pred c then return ⟨c, h⟩
  else errHere s!"{errMsg}: got {c} instead"

def discard : Parser α → Parser Unit :=
  Functor.discard

def expectChar (c : Char) : Parser Unit :=
  discard (charP (· = c) s!"char': expected {c}")

def expect (target : String) : Parser Unit :=
  fun s =>
    match s.dropPrefix? target with
    | .some s' => .ok (s', ())
    | .none => lastMsg s s!"expect: expected {target}"

def digit : Parser (Fin 10) :=
  charP (fun c => '0' ≤ c && c ≤ '9') "Expected char in '0'..'9'" <&> fun ⟨c, h⟩ =>
    ⟨(c.val - '0'.val).toNat, by
      simp at h
      simp [Char.le_def] at *
      rw [UInt32.toNat_sub_of_le _ _ h.left]
      grind⟩

partial def foldl (f : α → String.Slice → Option (String.Slice × α)) (init : α) : Parser α :=
  fun s => .ok (go init s)
where
  go acc s := 
    match f acc s with
    | .none => (s, acc)
    | .some (s', acc') => go acc' s'

def manyRev (p : Parser α) : Parser (List α) :=
  foldl (init := []) fun acc s => 
    match p s with
    | .error _ => .none
    | .ok (s', x) => .some (s', x :: acc)

def many (p : Parser α) : Parser (List α) :=
  (manyRev p) <&> List.reverse

def many1 (p : Parser α) : Parser (List α) := do
  let res ← many p
  match res with
  | [] => errHere "many1: expected nonempty"
  | _ => return res

/-- Interspersed, like ababababa or aba or a. Nonempty -/
def inter1 (p : Parser α) (sep : Parser Unit) : Parser (List α) := do
  let hd ← p
  let tl ← many (p <* sep)
  return hd :: tl

/-- Like inter1 but can be empty (so never fails) -/
def inter (p : Parser α) (sep : Parser Unit) : Parser (List α) :=
  inter1 p sep <|> pure []

def nat0 : Parser Nat :=
  foldl (init := 0) fun acc s =>
    match digit s with
    | .error _ => .none
    | .ok (s', d) => .some (s', 10 * acc + d)

def nonempty (p : Parser α) : Parser α :=
  fun s =>
    match p s with
    | .error e => .error e
    | .ok (s', a) =>
      if s' == s then lastMsg s "Expected nonempty match" else .ok (s', a)

/-- Parse as much as possible to get a nonempty, nonnegative integer -/
def nat : Parser Nat := nonempty nat0

def «end» : Parser Unit := 
  fun s =>
    if s.isEmpty then .ok (s, ()) 
    else lastMsg s "Expected no more chars"

def parse (p : Parser α) (s : String) : Except Error α :=
  match p s with
  | .error e => .error e
  | .ok (_, a) => .ok a

/-- Run `p` and then run `end` --/
def atEnd (p : Parser α) : Parser α :=
  p <* «end»

/-- Parse each line separately --/
def parseLines (ensureAtEnd := true) (lineParser : Parser α) (lines : List String) : Except Error (List α) :=
  List.mapM (parse (if ensureAtEnd then atEnd lineParser else lineParser)) lines

def liftParseToIO : Except Error α → IO α
  | .ok x => return x
  | .error err => 
    let errString := match err with
      | .empty => "<unspecified parse error>"
      | .lastMsg loc msg => s!"Parse error at byte {loc.startInclusive.offset.byteIdx}: {msg}"
    throw (.userError errString)

instance : MonadLift (Except Error) IO where
  monadLift := liftParseToIO

def parseFileLines (ensureAtEnd := true) (lineParser : Parser α) (path : System.FilePath) : IO (List α) := do
  let lines ← IO.FS.lines path
  let parsed := parseLines ensureAtEnd lineParser lines.toList
  liftParseToIO parsed

def parseFileLine (ensureAtEnd := true) (lineParser : Parser α) (path : System.FilePath) : IO α := do
  match ←parseFileLines ensureAtEnd lineParser path with
  | [res] => return res
  | _ => throw (IO.userError "Expected exactly one line")

end Parser
