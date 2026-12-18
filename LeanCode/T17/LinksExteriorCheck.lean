import T17.ExteriorBoxes
import T17.LinksSound
import T17.Labels

/-! Which geometric inequality is sufficient for each endpoint of each
pair in the stationary comparison, for all 33 records. -/
namespace T17.Labels
open CAP.Enum
noncomputable section

def targetBox (i j : Vertex) := Exterior.box (Exterior.orbit (order.symm i) (order.symm j))

def lowOK (s : Nat) (i j : Vertex) (n : ℤ) : Bool :=
  decide (n ≤ -1445000) ||
  ((decide (n ≤ 476850) && augmented s i j) ||
  ((decide (n ≤ -1130279) && !(Links.common s i j).isEmpty) ||
   (decide (n ≤ -1082000) && (Links.common s i j).any
      (fun u => (Links.common s i j).any (fun v => u != v)))))

def starOK (r : Row) (i j : Vertex) : Bool :=
  Links.fans.any fun f => (f.graph == r.graph) && (List.finRange 3).any (fun k =>
    joins (f.left k, f.right k) i j &&
    (edge r.additions f.center (f.left k) || edge r.additions f.center (f.right k)))

def highOK (r : Row) (i j : Vertex) (n : ℤ) : Bool :=
  decide (1060630 ≤ n) ||
  ((decide (578000 ≤ n) && edge diagonals i j) ||
  ((decide (476850 ≤ n) && !augmented r.additions i j) ||
  ((decide (-332350 ≤ n) && (!augmented r.additions i j && (Links.common r.additions i j == []))) ||
   (decide (50575 ≤ n) && starOK r i j))))

def outerOK (r : Row) (i j : Vertex) : Bool :=
  (i == j) || (lowOK r.additions i j (targetBox i j).lo && highOK r i j (targetBox i j).hi)

set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

theorem exterior_checked : allList (fun r => allPairs (outerOK r)) targets = true := by
  decide +kernel

end
end T17.Labels

