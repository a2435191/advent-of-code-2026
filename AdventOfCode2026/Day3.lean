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

/-- Axis-aligned squares with trees at their vertices and upper-left vertex `p` -/
def AASquaresWithVertex (g : Grid) (p : g.Coord) : List g.Coord :=
  let (y, x) := p
  if g.rows[y][x] = .tree then 
    List.finRange g.width
      |>.filter (fun x₂ => x₂ > x)
      |>.filter (fun x₂ => g.rows[y][x₂] = .tree)
      |>.filterMap (fun x₂ =>
        let s := x₂.val - x.val -- side length
        -- Need it to fit in the other direction too
        if h : s + y < g.height then
          some (Fin.mk (s + y) h, x₂)
        else none)
      |>.filter (fun (y₂, _) => y₂ > y)
      |>.filter (fun (y₂, _) => g.rows[y₂][x] = .tree)
      |>.filter (fun (y₂, x₂) => g.rows[y₂][x₂] = .tree) -- check corner
  else []

def _root_.Fin.foldNatFn (n : Nat) (fold : Nat → Nat → Nat) (init : Nat) (f : Fin n → Nat) : Nat := 
  List.finRange n
  |>.map f
  |>.foldl fold init

def _root_.Fin.addNatFn (n : Nat) (f : Fin n → Nat) := Fin.foldNatFn n (· + ·) 0 f

def _root_.List.product (l₁ : List α) (l₂ : List β) :=
  l₁.flatMap fun a => l₂.map (a, ·)
 
/-- Number of axis-aligned squares with trees at their vertices -/
def nSquares (g : Grid) : Nat :=
  Fin.addNatFn g.height fun y =>
    Fin.addNatFn g.width fun x =>
      (AASquaresWithVertex g (y, x)).length

def ans₁ (filename : String) : IO Nat := do
  let grid ← parseGrid ⟨filename⟩
  return nSquares grid

#eval do
  for i in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] do
    let ans ← ans₁ s!"inputs/day3/ex{i}.txt"
    println! ans

#eval ans₁ "inputs/day3/main.txt"
