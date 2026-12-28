import AdventOfCode2026

def main (args : List String) : IO Unit := do
  println! "Starting Day 11"
  let [file] := args | throw (.userError "Supply one filename please")
  let res₁ ← Day11.ans₁ file
  println! "ans₁: {res₁}"
  let res₂ ← Day11.ans₂ file
  println! "ans₂: {res₂}"
