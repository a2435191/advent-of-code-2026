def freqs (nums : List Nat) (tableSize := 1000) : Array Nat :=
  List.foldl (Array.modify · · Nat.succ) (Array.replicate tableSize 0) nums

def read (filename : String) : IO (List Nat) := do
  let lines ← IO.FS.lines ⟨filename⟩
  let parsed ← lines.mapM fun line => 
    match String.toNat? line with 
    | some n => pure n 
    | none => throw (IO.userError line)
  return Array.toList parsed

def sortedFreqs nums :=
  let freqs := freqs nums
  -- Includes non-occurring elements
  let raw := List.mergeSort (List.range 1000) (le := (freqs[·]! ≤ freqs[·]!))
  List.filter (freqs[·]! ≥ 1) raw

def product := List.foldl Nat.mul 1

def ans₁ filename := do
  let nums ← read filename
  -- most frequent 3
  return sortedFreqs nums
  |>.reverse
  |>.take 3 
  |> product

def ans₂ filename := do
  let nums ← read filename
  return sortedFreqs nums
  |>.take 3
  |> product

#eval ans₁ "inputs/day1.txt"
#eval ans₂ "inputs/day1.txt"
