import AdventOfCode2026.Parser
import Std.Data.HashSet.Basic

namespace Day5

abbrev Digit := Fin 10

def Digit.toChar (d : Digit) :=
  Char.mk ('0'.val + d.val.toUInt32) (by grind)
    
inductive Button
  | append : Nat → Button -- [A]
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
  go n []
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

end Button

def reachable (buttons : List Button) : Std.HashSet Nat :=

