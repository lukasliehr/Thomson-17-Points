import T17.PackedRows_0
import T17.PackedRows_1
import T17.PackedRows_2
import T17.PackedRows_3
import T17.PackedRows_4
import T17.PackedRows_5
import T17.PackedRows_6
import T17.PackedRows_7
import T17.PackedRows_8
import T17.PackedRows_9
import T17.PackedV34Columns
import Mathlib.Tactic.FinCases

namespace T17.V34Batch
open T17.Packed T17.Packed.Bern T17.Trees CAP

def a : Fin 10 → ℤ := ![1568438714, 1224744871, 1157583690, 1210784869, 1157583690, 836660026, 729383301, 836660026, 836660026, 836660026]
def b : Fin 10 → ℤ := ![2000000001, 1887961865, 1870181236, 1845437559, 1828923839, 1157583691, 1157583691, 1113552873, 1100000001, 1058300525]

def location (p : Pair) := slot 4 0x6261410146200224106266616116622005210161610011666601404000666621226660010262206101066460022101016106202222260230066116160022662036161168 p.val

theorem locations : ∀ p : Pair, location p < 10 := by decide +kernel

def cell (p : Pair) : Fin 10 := ⟨location p, locations p⟩

theorem cells (i : Fin 10) :
    checkRows (fun j k => unpack (colData i.val (match k with | none => 0 | some l => l.val + 1)) j)
      (a i) (b i) = true := by
  fin_cases i
  · exact rows_0
  · exact rows_1
  · exact rows_2
  · exact rows_3
  · exact rows_4
  · exact rows_5
  · exact rows_6
  · exact rows_7
  · exact rows_8
  · exact rows_9

theorem table_rows (p : Pair) :
    checkRows (table.coeff p) (a (cell p)) (b (cell p)) = true :=
  cells (cell p)

end T17.V34Batch
