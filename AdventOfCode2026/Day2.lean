import AdventOfCode2026.Parser

inductive Color | r | o | y | g | b | v
deriving Repr

abbrev Color.count := 6

def Color.toFin : Color → Fin Color.count
  | r => 0 | o => 1 | y => 2 | g => 3 | b => 4 | v => 5

def Color.ofFin : Fin Color.count → Color
  | 0 => r | 1 => o | 2 => y | 3 => g | 4 => b | 5 => v

def dist (cur nxt : Color) : Nat :=
  let cur := cur.toFin.val
  let nxt := nxt.toFin.val
  if nxt ≤ cur then (nxt + Color.count) - cur else nxt - cur

def parseColor : Parser Color := do
  match (←Parser.char) with
  | 'r' => return .r
  | 'o' => return .o
  | 'y' => return .y
  | 'g' => return .g
  | 'b' => return .b
  | 'v' => return .v
  | c => fun loc => .error (.lastMsg loc s!"parseColor: got {c}")

instance : ToString Color where
  toString
  | .r => "r"
  | .o => "o"
  | .y => "y"
  | .g => "g"
  | .b => "b"
  | .v => "v"

def totalDist (program : List Color) (start : Color := .r) :=
  let (totalDistance, _) := List.foldl
      (fun (acc, cur) nxt => (acc + dist cur nxt, nxt))
      (0, start)
      program
  totalDistance

def read (filename : String) : IO (List Color) :=
  Parser.parseFileLine true (Parser.many1 parseColor) ⟨filename⟩
  
def ans₁ (filename : String) : IO Nat := do
  let program ← read filename
  return totalDist program

@[reducible] def RemainingStore := Vector Nat Color.count

namespace RemainingStore

def empty : RemainingStore := Vector.replicate _ 0

def get (store : RemainingStore) (c : Color) :=
  store[c.toFin]

def incr (c : Color) : RemainingStore → RemainingStore :=
  fun counts => counts.modify c.toFin Nat.succ

def decrFurthestPossible (c : Color) (store : RemainingStore) : RemainingStore × Option (Color × Nat) :=
  let res := List.finRange Color.count
    |>.filter (store[·] ≥ 1)
    |>.map (fun cand => (cand, dist c (Color.ofFin cand))) -- this is kind of dumb but readable
    |>.foldl (init := none) fun acc (cand, candDist) =>
      match acc with
      | .none => some (cand, candDist)
      | .some (bestSoFar, bestDistSoFar) => 
        if candDist > bestDistSoFar then
          some (cand, candDist)
        else some (bestSoFar, bestDistSoFar)
  
  match res with
  | .none => (store, none)
  | .some (best, bestDist) => 
    (store.modify best.val Nat.pred, some (Color.ofFin best, bestDist))

end RemainingStore

/-- Rearranged for more distance (greedily) --/
def rearrangedProgram (program : List Color) (start : Color := .r) : List Color × Nat :=
  open RemainingStore in
  let remainingStore := program.foldl (init := empty) (flip incr)
  let (_, rearrangedRev, totalDist) := go (List.length program) remainingStore start [] 0
  (List.reverse rearrangedRev, totalDist)
where
  go fuel store cur accMoves accDist :=
    match _ : RemainingStore.decrFurthestPossible cur store with
    | (store', .none) =>
      assert! store' = RemainingStore.empty
      (RemainingStore.empty, accMoves, accDist)
    | (store', .some (move, dist)) =>
      assert! fuel > 0 -- easiest way to show termination
      go (fuel - 1) store' move (move :: accMoves) (dist + accDist)



def ans₂ (filename : String) : IO Nat := do
  let program ← read filename
  let (_rearranged, dist) := rearrangedProgram program
  -- println! "{rearranged}"
  return dist

#eval ans₁ "inputs/day2/main.txt"
#eval ans₂ "inputs/day2/main.txt"


