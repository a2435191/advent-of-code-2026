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

namespace Button

def toString : Button → String
  | .append a   => s!"[{a}]" 
  | .mul    a   => s!"[*{a}]"
  | .div    a   => s!"[/{a}]"
  | .subst  a b => s!"[{a}->{b}]"
  | .oct        => "[oct]"
  | .bksp       => "[bksp]"

instance : ToString Button := ⟨toString⟩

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

def ex₁ : List Button := [.append 9, .mul 9, .div 2, .subst 1 9, .oct, .bksp]

#eval (reachable ex₁ 3).sum

def inp : List Button := [
  .mul 9, .subst 0 3, .div 3, 
  .mul 5, .append 5, .oct, 
  .subst 1 9, .append 9, .bksp
]

#eval (reachable inp 3).sum
