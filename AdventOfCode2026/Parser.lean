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

end Parser
