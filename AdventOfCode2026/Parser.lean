instance {s : String} : Repr s.Pos where
  reprPrec | ⟨⟨p⟩, _⟩, _ => repr p

deriving instance Repr for String.Slice

inductive Parser.Error
  | empty
  | message (loc : String.Slice) (msg : String)
  | alt (loc : String.Slice) (fst : Error) (snd : Error)
  | bind (successLoc : String.Slice) (fail : Error)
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
      | .error e => .error (.bind s e)

instance : Monad Parser where
  pure := .pure
  bind := .bind

def failure : Parser ε :=
  fun _ => .error .empty

def orElse (p : Parser α) (q : Unit → Parser α) : Parser α :=
  fun s => 
    match p s with
    | .ok (s', a) => .ok (s', a)
    | .error e =>
      match q () s with
      | .ok (s', a) => .ok (s', a)
      | .error e' => .error (.alt s e e')

instance : Alternative Parser where
  failure := .failure
  orElse := .orElse

def char : Parser Char :=
  fun s =>
    if h : s.startPos = s.endPos then
      .error (.message s "Unexpected end of string")
    else
      let nextPos := s.startPos.next h
      .ok (s.sliceFrom nextPos, s.startPos.get h)

def getLoc : Parser String.Slice :=
  fun s => .ok (s, s)

def charP (pred : Char → Bool) (errMsg := "Failed predicate") : Parser { c // pred c } := do
  let c ← char
  if h : pred c then return ⟨c, h⟩
  else 
    fun loc => .error (Error.message loc s!"{errMsg}: got {c} instead")

def digit : Parser (Fin 10) :=
  charP (fun c => '0' ≤ c && c ≤ '9') "Expected char in '0'..'9'" <&> fun ⟨c, h⟩ =>
    ⟨(c.val - '0'.val).toNat, by
      simp at h
      simp [Char.le_def] at *
      rw [UInt32.toNat_sub_of_le _ _ h.left]
      grind⟩

--def foldl (f : α → Char → α) (init : α) : Parser α
partial def nat : Parser Nat :=
  fun s => 
    let (s', n) := go 0 s
    if s' == s then
      assert! n = 0
      .error (Error.message s s!"nat read zero valid chars")
    else
      .ok (s', n)
where
  go acc s :=
    match _h : digit s with
    | .error _ => (s, acc)
    | .ok (s', d) => go (10 * acc + d) s'
  
#eval! nat "133"
end Parser
