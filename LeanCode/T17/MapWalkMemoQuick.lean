import T17.MapWalkBetweenFast
import T17.MapWalkMemo
noncomputable section
open CAP T17.Drawing T17.Labels T17.Screen5
namespace T17.Maps.Walk
variable {k : ℕ} {C D : Cell} {w : Code} {P : Catalog} {J : Journal}

def memoQuick (P : Catalog) (C D : Cell) (w : Code) (J : Journal) :=
  fastBetween C D w && !(Nat.beq (leafCheck (Hybrid.readJournal P J) C.state 1) 0)

theorem memoQuick_ok (h : memoQuick P C D w J = true)
    (reuse : LocalBy (keysOf P.packets) k D) : LocalBy (keysOf P.packets) k C :=
  let ⟨hf,hr⟩ := Bool.and_eq_true_iff.mp h
  memo_ok (P := P) (D := D) (w := w) (J := J)
    (Bool.and_eq_true_iff.mpr ⟨quick_transfer hf,hr⟩) reuse

end T17.Maps.Walk
#print axioms T17.Maps.Walk.memoQuick_ok
