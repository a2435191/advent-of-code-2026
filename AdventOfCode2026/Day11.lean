import AdventOfCode2026.Parser
import AdventOfCode2026.Util

namespace Day11

inductive Op 
  | add : Int → Op    -- acc = acc + X
  | revSub : Int → Op -- acc = X - acc
deriving Repr

inductive Cond
  | none            -- no conditional
  | lt : Int → Cond -- if acc < X
  | gt : Int → Cond -- if acc > X
deriving Repr

structure Instr where
  op : Op
  cond : Cond
deriving Repr

section Parser

open Parser
open Functor

def parseLiteral : Parser Int := do
  let hasNeg ← (mapConst true (expectChar '-')) <|> (return false)
  let n := Int.ofNat (←nat)
  return if hasNeg then -n else n

def parseOp : Parser Op := 
      (expect "acc = acc + " *> parseLiteral <&> .add)
  <|> 
    (do 
       expect "acc = "
       let n ← parseLiteral
       expect " - acc"
       return .revSub n)

-- Errors if no conditional
def parseCond : Parser Cond := do
  expect "if acc "
  let isLt ← (mapConst true (expect "<")) <|> (mapConst false (expect ">"))
  expect " "
  let n ← parseLiteral
  return (if isLt then .lt n else .gt n)

def parseInstr : Parser Instr := do
  let op ← parseOp
  let cond ← ((expect " " *> parseCond) <|> return .none)
  return { op, cond }

def read (filepath : System.FilePath) : IO (List Instr) :=
  parseFileLines true parseInstr filepath

end Parser

def Cond.satisfied : Cond → Int → Bool
  | .none => fun _ => true
  | .lt n => (· < n)
  | .gt n => (· > n)

def Op.eval : Op → Int → Int
  | .add n => (· + n)
  | .revSub n => (n - ·)

def Instr.eval (instr : Instr) : Int → Int := fun acc =>
  if instr.cond.satisfied acc then instr.op.eval acc 
  else acc -- no-op

def evalProgram (program : List Instr) (initialAcc : Int) : Int :=
  program.foldl (flip Instr.eval) initialAcc

def itemNumber := 2026

def ans₁ (filepath : String) : IO Int := do
  let program ← read ⟨filepath⟩
  let id := evalProgram program itemNumber
  return id

def Op.preimage (op : Op) (output : Int) : Int :=
  match op with
  | .add n => output - n    -- old + n = output, solve for old
  | .revSub n => n - output -- n - old = output

/-- The preimage of `Instr.eval` --/
def Instr.evalRev (instr : Instr) (output : Int) : List Int :=
  -- the input if this instruction didn't execute, just the output itself (preimage of a no-op)
  let condFalsePreimage := output
  let condFalsePossible := !instr.cond.satisfied condFalsePreimage

  let condTruePreimage := instr.op.preimage output
  let condTruePossible := instr.cond.satisfied condTruePreimage

  --dbg_trace "{condFalsePossible} {condTruePossible}"

  (if condFalsePossible then [condFalsePreimage] else []) ++
  (if condTruePossible  then [condTruePreimage ] else [])

def evalProgramRev (programRev : List Instr) (output : Int) : List Int :=
  --dbg_trace "call {programRev.length} {output}"
  match programRev with
  | [] => [output]
  | instr :: before => 
    let inputs := instr.evalRev output -- one of these needs to be output by `List.reverse before`
    inputs.flatMap (evalProgramRev before) |> dedupSorted

def ans₂ (filepath : String) : IO Int := do
  let program ← read filepath
  --println! program.length
  let ids := evalProgramRev program.reverse itemNumber
  println! ids
  return ids.length

--#eval ans₁ "inputs/day11/main.txt"
--#eval ans₂ "inputs/day11/main.txt"
