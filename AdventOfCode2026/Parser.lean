def Parser ε α := String.Slice → Except ε (String.Slice × α)

namespace Parser

def pure (a : α) : Parser ε α := fun s => .ok (s, a)

def bind (p : Parser ε α) (f : α → Parser ε β) : Parser ε β :=
  fun s =>
    match p s with
    | .error e => .error e
    | .ok (s', a) => f a s'

instance : Monad (Parser ε) where
  pure := .pure
  bind := .bind

class Error (ε : Type u) where
  generic : ε
  combine : ε → ε → ε

def failure [Error ε] : Parser ε α :=
  fun _ => .error Error.generic

def orElse [Error ε] (p : Parser ε α) (q : Unit → Parser ε α) : Parser ε α :=
  fun s => 
    match p s with
    | .ok (s', a) => .ok (s', a)
    | .error e =>
      match q () s with
      | .ok (s', a) => .ok (s', a)
      | .error e' => .error (Error.combine e e')

def mkCharParser (err : ε) : Parser ε Char :=
  fun s =>
    if h : s.startPos = s.endPos then
      .error err
    else
      let nextPos := s.startPos.next h
      .ok (s.sliceFrom nextPos, s.startPos.get h)

def char : Parser String Char :=
  mkCharParser "Unexpected end of string"

instance : Error String where
  generic := "<unspecified error>"
  combine e₁ e₂ := s!"{e₁} or {e₂}"

end Parser
