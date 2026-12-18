import T17.RankSmall
import T17.MatrixWiden

/-! Use the proof of widening correctness in place of repacking 289 slots. -/
noncomputable section
namespace T17.Rank.Fast.Bin

def guarded (s : Small) := Nat.blt s.Z (Nat.shiftLeft 1 9248) && s.withPacked (quick s.Z)

set_option exponentiation.threshold 10000 in
theorem guarded_sound {s : Small} (h : guarded s = true) : verify s = true :=
  let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  Bool.and_eq_true_iff.mpr ⟨Small.faith ((Nat.blt_eq.mp h1).trans_eq (Nat.one_shiftLeft 9248)),h2⟩

theorem discard_guarded {r : List Small} (h : CAP.Enum.allList guarded r = true) :
    Discards (r.map Small.graph) :=
  discard ((CAP.Enum.allList_iff _ _).mpr fun w hw =>
    guarded_sound ((CAP.Enum.allList_iff _ _).mp h w hw))

end T17.Rank.Fast.Bin

