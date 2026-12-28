import AdventOfCode2026.Parser
import Std.Data.HashMap.Basic

namespace Day7

inductive Location 
| exact : Nat → Nat → Location
| relative : Int → Int → String → Location
| between : String → String → Location
deriving Repr

namespace Location

partial def find (lookup : String → Option Location) 
    : Location → Option (Nat × Nat) 
  | .exact x y => some (x, y)
  | .relative Δx Δy name => do
      let l ← lookup name
      let (x, y) ← find lookup l
      if x + Δx ≥ 0 && y + Δy ≥ 0 then
        return ((x + Δx).toNat, (y + Δy).toNat)
      else panic! ".relative instruction does not point to NN-integer coordinate: {Δx},{Δy} from {name}"
  | .between name₁ name₂ => do
      let l₁ ← lookup name₁
      let l₂ ← lookup name₂
      
      let (x₁, y₁) ← find lookup l₁
      let (x₂, y₂) ← find lookup l₂

      if (x₁ + x₂) % 2 = 0 && (y₁ + y₂) % 2 = 0 then
        return ((x₁ + x₂) / 2, (y₁ + y₂) / 2)
      else
        panic! ".between instruction does not point to NN-integer coordinate: between {name₁} and {name₂}"

def find' (lookup : String → Option Location) (name : String) : Option (Nat × Nat) :=
 lookup name >>= find lookup

end Location

section Parser

open Parser

def parseName : Parser String :=
  many1 (charP Char.isUpper) <&> 
    fun chars => String.ofList (chars.map Subtype.val)

def parsePlusMinusInt : Parser Int := 
      (expectChar '+' *> nat <&> Int.ofNat)
  <|> (expectChar '-' *> nat <&> fun n => -(n : Int))

def parsePair (sep : String) (p : Parser α) : Parser (α × α) := do
  let fst ← p
  expect sep
  let snd ← p
  return (fst, snd)

def parseLocExact : Parser Location := do
  expect " is at "
  let (x, y) ← parsePair "," nat
  return .exact x y

def parseLocRelative : Parser Location := do
  expect " is "
  let (Δx, Δy) ← parsePair "," parsePlusMinusInt
  expect " from "
  let name ← parseName
  return .relative Δx Δy name

def parseLocBetween : Parser Location := do
  expect " is between "
  let (name₁, name₂) ← parsePair " and " parseName
  return .between name₁ name₂

def parseLine : Parser (String × Location) := do
  let name ← parseName
  let location ← parseLocExact <|> parseLocRelative <|> parseLocBetween 
  return (name, location)

def read (filepath : System.FilePath) : IO (List (String × Location)) :=
  parseFileLines true parseLine filepath

end Parser

def shovel := "SHOVEL"

def ans₁ (filepath : String) : IO (Nat × Nat) := do
  let parsed ← read ⟨filepath⟩
  let map := Std.HashMap.ofList parsed
  let some coords := Location.find' map.get? shovel 
    | throw (.userError "ans₁: no shovel found")
  return coords

#eval ans₁ "inputs/day7/main.txt"
