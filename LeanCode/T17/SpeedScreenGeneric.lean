import T17.SpeedGeneric
import T17.SpeedScreenColumns

noncomputable section
namespace T17.Speed.Sc5

theorem of_generic {q : Plus → UnitCost → Unrolled} {s m w : ℕ} (h : Generic q s m w) :
    Spec (q Nat.add (runP payment adapted)) adapted s m w :=
  h Nat.add (runP payment adapted)

end T17.Speed.Sc5

