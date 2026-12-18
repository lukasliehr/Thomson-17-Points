import T17.GroupRunG30Single
import T17.SpeedShifted

namespace T17.GroupRun.G30Costs
open Trees Grouped Speed
noncomputable section

def shiftedCosts := static Nat.add (runP Offset.shifted V34.adapted)
theorem shifted_spec : Spec shiftedCosts V34.adapted slots mask word := Offset.spec known

theorem shifted_verify {ops : List (Op ℕ)}
    (hp : ops.all (Speed.verify shiftedCosts mask word) = true) :
    ops.all (Fast.Catalog.good ⟨V34Batch.colData, slots⟩) = true :=
  Speed.all_good (f:=shiftedCosts) (L:=V34.adapted) (u:=⟨V34Batch.colData,slots⟩)
    (m:=mask) (w:=word) (ops:=ops) V34.valid shifted_spec hp

theorem shifted {a b : ℕ} {f : Fragment} {s t : List ℕ}
    {en : Bool} {ops : List (Op ℕ)}
    (hf : layout f a b ops = true)
    (hp : ops.all (Speed.verify shiftedCosts mask word) = true)
    (hs : straight 83 ops s = some t) :
    Piece G30.R.data en f a b s t :=
  single_piece (ops := ops) one hf (shifted_verify (ops := ops) hp) hs

end
end T17.GroupRun.G30Costs
#print axioms T17.GroupRun.G30Costs.shifted
