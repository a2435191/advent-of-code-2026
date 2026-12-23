abbrev tableSize := 1000

def freqs (nums : List Nat) (tableSize := tableSize) : Array Nat :=
  List.foldl (Array.modify · · Nat.succ) (Array.replicate tableSize 0) nums

theorem freqs_size {tableSize} : (freqs nums tableSize).size = tableSize := by
  unfold freqs
  apply List.foldlRecOn (motive := fun arr => Array.size arr = tableSize)
  · apply Array.size_replicate
  · intros; rwa [Array.size_modify]

def sortedFreqs nums :=
  let freqs := freqs nums
  have : freqs.size = tableSize := freqs_size
  -- Includes non-occurring elements
  let raw := List.mergeSort (List.finRange tableSize) (le := (freqs[·] ≤ freqs[·]))
  raw|>.filter (freqs[·] ≥ 1) |>.map Fin.val 

def product := List.foldl Nat.mul 1

def read (filename : String) : IO (List Nat) := do
  let lines ← IO.FS.lines ⟨filename⟩
  let parsed ← lines.mapM fun line => 
    match String.toNat? line with 
    | some n => pure n 
    | none => throw (IO.userError line)
  if !parsed.all (· < tableSize) then throw (IO.userError "Too big for table size")
  else return Array.toList parsed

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
