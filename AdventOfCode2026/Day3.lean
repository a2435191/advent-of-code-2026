import AdventOfCode2026.Parser
import AdventOfCode2026.Util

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

/-- Whether a square with all tree vertices arises from vertex `p` and side vector `(Δy, Δx)`, with `p` being the uppermost and then leftmost vertex. `Δx ≠ 0` because otherwise we would double-count axis-aligned squares -/
def formsSquare (g : Grid) (p : g.Coord) (Δy Δx: Nat) : Bool :=
  let (y₀, x₀) := p
  if g.rows[y₀][x₀] = .tree && Δx > 0 then
    let isTree (y x : Int) :=
      if _ : 0 ≤ y && y < g.height && 0 ≤ x && x < g.width then
        have ⟨_, _⟩ : y.toNat < g.height ∧ x.toNat < g.width := by grind
        g.rows[y.toNat][x.toNat] = .tree
      else false
    let (y₁, x₁) : Int × Int := (y₀ + Δy, x₀ + Δx)
    let (y₂, x₂) : Int × Int := (y₁ + Δx, x₁ - Δy)
    let (y₃, x₃) : Int × Int := (y₂ - Δy, x₂ - Δx)
    isTree y₁ x₁ && isTree y₂ x₂ && isTree y₃ x₃
  else false

def allOffsets (g : Grid) (p : g.Coord) : List (Nat × Nat) :=
  let (y₀, x₀) := p
  -- The square is formed from 
  -- (y₀, x₀), (y₀ + Δy, x₀ + Δx), (y₀ + Δy + Δx, x₀ + Δx - Δy), (y₀ + Δx, x₀ - Δy)
  -- All of these have to be in [0, height) × [0, width)
  -- The second and fourth coordinates let us (partially) filter Δy and Δx separately
  let Δys := (List.range g.height).filter fun Δy => 
      y₀ + Δy < g.height && x₀.val ≥ y₀
  let Δxs := (List.range g.width).filter fun Δx =>
      x₀ + Δx < g.width && y₀ + Δx < g.height
  List.product Δys Δxs

def axisAlignedOffsets (g : Grid) (p : g.Coord) : List (Nat × Nat) :=
   (List.product [0] (.range (g.width - p.2)))

-- Upper-left coord, offset to get next vertex
def squares (offsetsFn : (g : Grid) → g.Coord → List (Nat × Nat)) (g : Grid) : List (g.Coord × (Nat × Nat)) :=
  (List.product (.finRange g.height) (.finRange g.width))
  |>.filter (fun (y₀, x₀) => g.rows[y₀][x₀] = .tree)
  |>.flatMap (fun p =>
    let offsets := offsetsFn g p
    offsets
    |>.filter (fun (Δy, Δx) => formsSquare g p Δy Δx)
    |>.map (fun offset => (p, offset)))
  
/-- Number of axis-aligned squares with trees at their vertices -/
def numAxisAlignedSquares (g : Grid) : Nat :=
  List.length (squares axisAlignedOffsets g)

def numSquares (g : Grid) : Nat :=
  List.length (squares allOffsets g)

def ans₁ (filename : String) : IO Nat := do
  let grid ← parseGrid ⟨filename⟩
  return numAxisAlignedSquares grid

def ans₂ (filename : String) : IO Nat := do
  let grid ← parseGrid ⟨filename⟩
  return numSquares grid

#eval do
  for i in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] do
    let ans ← ans₂ s!"inputs/day3/ex{i}.txt"
    println! ans

#eval ans₁ "inputs/day3/main.txt"
#eval ans₂ "inputs/day3/main.txt"
