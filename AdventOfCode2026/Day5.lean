import AdventOfCode2026.Parser
import Std.Data.HashSet.Basic

namespace Day5

abbrev Digit := Fin 10

def Digit.toChar (d : Digit) :=
  Char.mk ('0'.val + d.val.toUInt32) (by grind)
    
inductive Button
  | append : Digit → Button -- [A]
  | mul    : Nat → Button -- [*A]
  | div    : Nat → Button -- [/A]
  | subst  : Digit → Digit → Button -- [A->B], under the assumption that all inputs will have A and B be single digits
  | oct    : Button -- [oct]
  | bksp   : Button -- [bksp]
deriving DecidableEq

namespace Button

def toString : Button → String
  | .append a   => s!"[{a}]" 
  | .mul    a   => s!"[*{a}]"
  | .div    a   => s!"[/{a}]"
  | .subst  a b => s!"[{a}->{b}]"
  | .oct        => "[oct]"
  | .bksp       => "[bksp]"

instance : ToString Button := ⟨toString⟩

section Parser

open Parser

def digit10 : Parser Digit := do
  let a ← nat
  if h : a < 10 then return ⟨a, h⟩ else errHere s!"Expected < 10, got {a} instead"

def parseOne : Parser Button := do
  expect "["
  let b : Button ← 
        (do expect "oct"; return .oct)
    <|> (do expect "bksp"; return .bksp)
    <|> (do expect "*"; let a ← nat; return .mul a)
    <|> (do expect "/"; let a ← nat; return .div a)
    <|> (do 
          let a ← digit10
          let b? ← 
            (do expect "->"; let b ← digit10; return some b)
            <|> (return none)
          return match b? with
          | .none => .append a
          | .some b => .subst a b)
  expect "]"
  return b

def parseMany : Parser (List Button) := 
  let spaces := .discard (many (expect " "))
  inter1 parseOne spaces

def load (filepath : System.FilePath) : IO (List Button) :=
  parseFileLine false parseMany filepath
  
end Parser

/-- Octal digits with least-significant first -/
def toOctalDigits (n : Nat) : List (Fin 8) :=
  (go n []).reverse
where go n acc :=
  if h : n < 8 then ⟨n, h⟩ :: acc
  else go (n / 8) (⟨n % 8, by omega⟩ :: acc)

/-- Number from its decimal digits, with least-significant first -/
def ofDigits : List Digit → Nat :=
  List.foldr (fun d acc => 10 * acc + d) 0

def castOctalDigit : Fin 8 → Digit := Fin.castLE (by decide)

def eval : Button → Nat → Nat 
  | .append a => fun n => 10 * n + a
  | .mul a => (· * a)
  | .div a => (· / a)
  | .subst a b => fun n =>
    let s := ToString.toString n
    let s' := s.map fun c => if c = a.toChar then b.toChar else c
    s'.toNat! -- TODO
  | .oct => fun n => 
    n |> toOctalDigits |> List.map castOctalDigit |> ofDigits
  | .bksp => (· / 10)

def evalMany (buttons : List Button) (init := 0) :=
  buttons.foldl (flip eval) init

end Button

def dedupSorted [LE α] [DecidableLE α] [BEq α] (l : List α) : List α :=
  go (l.mergeSort (le := fun x y => x ≤ y))
where go : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: tl => if x == y then go (y :: tl) else x :: go (y :: tl)

def reachable (buttons : List Button) (fuel : Nat) : List Nat :=
  match fuel with
  | 0 => [0]
  | k + 1 =>
    let reached := reachable buttons k
    reached
      |>.flatMap (fun n => buttons.map fun btn => btn.eval n)
      |> (reached ++ ·)
      |> dedupSorted

def ans₁ (filepath : String) : IO Nat := do
  let buttons ← Button.load ⟨filepath⟩
  return (reachable buttons 3).sum

-- Now with a maximum instead of fuel
def reachable' (maxValue : Nat) (buttons : List Button) : List Nat :=
  (go (maxValue + 1) 0 {}).toList
where
  go (fuel curr : Nat) (visited : Std.HashSet Nat) :=
    match fuel with
    | 0 => visited
    | k + 1 =>
        if curr ∈ visited then visited
        else if curr > maxValue then visited
        else
          --dbg_trace "call {curr}"
          let next := buttons.map (Button.eval · curr)
          next.foldl (init := visited) fun acc nxt =>
            go k nxt (acc.insert curr)

def ans₂ (filepath : String) : IO Nat := do
  let buttons ← Button.load ⟨filepath⟩
  let res := reachable' 9999 buttons
  --println! res.mergeSort
  return res.sum

#eval ans₁ "inputs/day5/main.txt"
#eval ans₂ "inputs/day5/main.txt"

