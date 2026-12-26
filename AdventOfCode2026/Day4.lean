import AdventOfCode2026.Day2
import AdventOfCode2026.Parser

abbrev Instruction := Color

deriving instance DecidableEq for Color
deriving instance DecidableEq for Instruction

inductive BarcodePart 
| known (instr : Instruction)
| unknown

def parseBarcodePart : Parser BarcodePart :=
  (Parser.char >>= fun 
    | '?' => return .unknown 
    | _ => fun s => .error (.lastMsg s "Expected `?`")) 
  <|> (.known <$> parseColor)

abbrev Barcode := Array BarcodePart

def parseBarcode : Parser Barcode :=
  List.toArray <$> .many parseBarcodePart

def readInput (file : System.FilePath) : IO (List Barcode) :=
  Parser.parseFileLines true parseBarcode file
  

