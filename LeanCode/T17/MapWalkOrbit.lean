import T17.MapWalkPivot
import T17.MapWalkVerdictIso

/-! Proof for every reverse branch, using a checked representative
when the fixed parent graph has an automorphism fixing its past marks. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset T17.Screen5
namespace T17.Maps.Walk

theorem joinOrbit_ok {xs : List Pair} {P : Catalog} {k : ℕ} {C : Cell} {J : Journal}
    (h : joinBy P k C J xs = true) (hxs : Routes (keysOf P.packets) k C xs) :
    LocalBy (keysOf P.packets) (k+1) C :=
  let ⟨e,hi⟩ := Bool.and_eq_true_iff.mp h
  pivot (fun {q q'} => verdict_rename (q := q) (q' := q'))
    (CurrentBy.ofHandles (Hybrid.read_ok P J)
      (fun he => by rw [he] at e;contradiction)) hi hxs

end T17.Maps.Walk
#print axioms T17.Maps.Walk.joinOrbit_ok
