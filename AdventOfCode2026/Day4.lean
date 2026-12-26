import AdventOfCode2026.Day2
import AdventOfCode2026.Parser

namespace Day4

abbrev Instruction := Color

deriving instance DecidableEq for Color
deriving instance DecidableEq for Instruction

inductive BarcodePart 
| known (instr : Instruction)
| unknown

def parseBarcodePart : Parser BarcodePart :=
  (Parser.char >>= fun 
    | '?' => return .unknown 
    | _ => fun s => .error (.lastMsg s "Expected `?`")) 
  <|> (.known <$> parseColor)

abbrev Barcode := Array BarcodePart

def parseBarcode : Parser Barcode :=
  List.toArray <$> .many parseBarcodePart

def readInput (file : System.FilePath) : IO (List Barcode) :=
  Parser.parseFileLines true parseBarcode file

def searchForProgram (programLength : Nat) (target : Barcode) (h : programLength ≤ target.size) : Option (Array Instruction) :=
  if programLength = 0 then none
  else Array.ofFnM (n := programLength) fun idx =>
    -- The returned instruction should be the same as each expected part color at idx, idx+programLength, idx+programLength*2, ..., idx+programLength*(k-1), treating unknown (?) as a wildcard
    
    -- max k s.t. idx+programLength*(k-1) < target.size
    let k := (target.size + programLength - idx - 1) / programLength
    have : idx + programLength * (k - 1) < target.size := by
      simp only [k, Nat.mul_sub, Nat.mul_one]
      apply Nat.lt_of_le_of_lt (m := idx + ((target.size + programLength - idx - 1) - programLength))
      · simp only [Nat.add_le_add_iff_left, Nat.sub_le_iff_le_add]
        apply Nat.le_trans (Nat.mul_div_le ..)
        omega
      · omega
    
    let expecteds := (List.finRange k).map (fun (strides : Fin k) => 
      let i := idx + programLength * strides.val
      have : i ≤ idx + programLength * (k - 1) := by 
        unfold i
        simp only [Nat.add_le_add_iff_left]
        apply Nat.mul_le_mul_left
        omega 
      target[i])
    mergeToOne expecteds
where
  mergeToOne (expecteds : List BarcodePart) : Option Instruction :=
    let choice := expecteds.foldlM 
        (fun choice expected => 
          match choice, expected with
          | .unknown, _ => some expected
          | _, .unknown => some choice
          | .known c, .known e =>
            if c = e then some (.known c) else none) 
        BarcodePart.unknown
    -- If still unknown, use an arbitrary color (blue)
    choice <&> (fun | .known c => c | .unknown => .b)

def findFewestInstructions (target : Barcode) : Array Instruction :=
  let res := (List.finRange target.size).firstM 
    fun programLength => searchForProgram programLength.val target (by omega)
  match res with
  | .some arr => arr
  | .none => 
    -- backup: use the entire array, replacing ?'s by an arbitrary color
    target.map fun | .known c => c | .unknown => .y

-- TODO rename others
def ans₁ (filepath : String) := do
  let barcodes ← readInput ⟨filepath⟩
  return barcodes
    |>.map (fun barcode => (findFewestInstructions barcode).size)
    |>.sum

def ans₂ (filepath : String) := do
  let barcodesRaw ← readInput ⟨filepath⟩
  let bigBarcode : Barcode := barcodesRaw.toArray.flatten
  return (findFewestInstructions bigBarcode).size

#eval ans₁ "inputs/day4/main.txt"
#eval ans₂ "inputs/day4/main.txt"
