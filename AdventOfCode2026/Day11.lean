import AdventOfCode2026.Parser

namespace Day11

inductive Op 
  | add : Int → Op    -- acc = acc + X
  | revSub : Int → Op -- acc = X - acc

inductive Cond
  | none            -- no conditional
  | lt : Int → Cond -- if acc < X
  | gt : Int → Cond -- if acc > X

structure Instr where
  op : Op
  cond : Cond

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

def parseCond : Parser Cond := do
  expect "if acc "
  let isLt ← (mapConst true (expect "<")) <|> (mapConst false (expect ">"))
  expect " "
  let n ← parseLiteral
  return (if isLt then .lt n else .gt n)

def parseInstr : Parser Instr := do
  let op ← parseOp
  expect " "
  let cond ← parseCond
  return { op, cond }

def read (filepath : System.FilePath) : IO (List Instr) :=
  parseFileLines true parseInstr filepath

end Parser

def Instr.eval (instr : Instr) : Int → Int := fun acc =>
  let condOk := match instr.cond with
    | .none => true
    | .lt n => acc < n
    | .gt n => acc > n
  if !condOk then acc -- no-op
  else
    match instr.op with
    | .add n => acc + n
    | .revSub n => n - acc

