import AdventOfCode2026.Parser

inductive Tile | tree | ground
deriving DecidableEq

def tileParser : Parser Tile := do
  match ←Parser.char with
  | '#' => return .tree
  | '.' => return .ground
  | c => fun pos => .error (.lastMsg pos s!"parseTile: expected `#` or `.`, got `{c}`")

def rowParser : Parser (Array Tile) :=
  (Parser.many1 tileParser) <&> List.toArray


structure Grid where
  width : Nat
  rows : Array (Vector Tile width)

def parseGrid (filename : System.FilePath) : IO Grid := do
  let lines ← IO.FS.lines filename
  let rows ← monadLift <| lines.mapM (Parser.parse rowParser)
  
  if _ : rows.size = 0 then throw (.userError "parseGrid: got no rows")
  else
    let width := rows[0].size
    let rows ← rows.mapIdxM fun i row =>
      if h : row.size = width then return ⟨row, h⟩
      else
        throw (.userError s!"parseGrid: row {i} has size {row.size}, but first row has size {width}")
    return { width, rows }

abbrev Grid.height (g : Grid) := g.rows.size

abbrev Grid.Coord (g : Grid) := Fin g.height × Fin g.width

/-- Axis-aligned rectangles with trees at their vertices and upper-left vertex `p`. This returns the opposite corners -/
def rectsWithVertex (g : Grid) (p : g.Coord) : List g.Coord :=
  let (y, x) := p
  if g.rows[y][x] = .tree then 
    List.finRange g.width
      |>.filter (· > x)
      |>.filter (g.rows[y][·] = .tree)
      |>.flatMap (fun x₂ =>
        let y₂s := List.finRange g.height
          |>.filter (· > y)
          |>.filter (fun y₂ => g.rows[y₂][x] = .tree && g.rows[y₂][x₂] = .tree)
        y₂s.map (fun y₂ => (y₂, x₂)))
  else []

def _root_.Fin.foldNatFn (n : Nat) (fold : Nat → Nat → Nat) (init : Nat) (f : Fin n → Nat) : Nat := 
  List.finRange n
  |>.map f
  |>.foldl fold init

def _root_.Fin.addNatFn (n : Nat) (f : Fin n → Nat) := Fin.foldNatFn n (· + ·) 0 f

def _root_.List.product (l₁ : List α) (l₂ : List β) :=
  l₁.flatMap fun a => l₂.map (a, ·)

/-- Returns corner coords -/
def rects (g : Grid) : List (g.Coord × g.Coord) :=
  List.product (List.finRange g.height) (List.finRange g.width)
  |>.flatMap fun coord => (rectsWithVertex g coord).map (coord, ·)

def squares (g : Grid) : List (g.Coord × g.Coord) :=
  (rects g).filter fun (ul, lr) => (lr.1 - ul.1).val = (lr.2 - ul.2)
  
/-- Number of axis-aligned squares with trees at their vertices -/
def nSquares (g : Grid) : Nat :=
  -- dbg_trace (squares g)
  List.length (squares g)

def ans₁ (filename : String) : IO Nat := do
  let grid ← parseGrid ⟨filename⟩
  return nSquares grid

#eval do
  for i in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] do
    let ans ← ans₁ s!"inputs/day3/ex{i}.txt"
    println! ans

--#eval ans₁ "inputs/day3/main.txt"
