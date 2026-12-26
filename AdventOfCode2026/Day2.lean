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

def RemainingStore.get (store : RemainingStore) (c : Color) :=
  store[c.toFin]

def RemainingStore.decr (store : RemainingStore) (c : Color) :=
  store.modify c.toFin Nat.pred

def RemainingStore.decr

#eval ans₁ "inputs/day2.txt"


