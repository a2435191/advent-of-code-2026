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

