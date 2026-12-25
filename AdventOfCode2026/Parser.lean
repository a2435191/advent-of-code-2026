inductive Parser.Error
  | empty
  | message (loc : String.Slice) (msg : String)
  | alt (loc : String.Slice) (fst : Error) (snd : Error)
  | bind (successLoc : String.Slice) (fail : Error)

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
  charP (fun c => '0' ≤ c && 'c' ≤ '9') "Expected char in '0'..'9'" <&> fun ⟨c, h⟩ =>
    ⟨(c.val - '0'.val).toNat, by grind only⟩

--def foldl (f : α → Char → α) (init : α) : Parser α

structure Slice_lt (s₁ s₂ : String.Slice) : Prop where
  str : s₁.str = s₂.str
  endExclusive : str ▸ s₁.endExclusive = s₂.endExclusive
  startInclusive: s₁.startInclusive.offset < s₂.startInclusive.offset

def Progress (p : Parser α) : Prop :=
  ∀ s, match p s with | .error _ => True | .ok (s', _) => Slice_lt s s' 

theorem digit_progress : Progress digit := by
  unfold Progress digit charP
  sorry

def nat : Parser Nat :=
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
    | .error e => (s, acc)
    | .ok (s', d) => go (10 * acc + d) s'
termination_by s.endExclusive.offset.byteIdx - s.startInclusive.offset.byteIdx
decreasing_by (
  have := digit_progress s
  have ⟨h₁, h₂, h₃⟩ := _h ▸ this
  have : s'.endExclusive.offset = s.endExclusive.offset := by grind
  simp [this]
  apply Nat.sub_lt_sub_left
  ·   
  · assumption)


  

end Parser
