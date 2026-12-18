import T17.RankDebt
import T17.MatrixWiden

/-! The closing comparison in the two-sided unsigned representation. -/
noncomputable section
namespace T17.Rank.Fast.Bin
open CAP Labels Matrix
open scoped Matrix

def packedTest (z : ℕ) (r : Packed) : Bool :=
  usable r.B && (usable r.Z && (usable r.Y && (sym r.Z &&
  (decide (0 < r.h) && (decide (0 ≤ r.threshold) && (productOK r &&
  (bot r && (topRow r && Nat.blt (negative r.z r.threshold.toNat) (positive r.graph z)))))))))

theorem verified {z : ℕ} {r : Packed} (h : packedTest z r = true)
    (hZ : ∀ i j, raw r.Z i j = value z i j) : quick z r = true := by
  simp only [packedTest, quick, Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  obtain ⟨hb,hz,hy,hs,ht,hu,hm,hL,hD,hN⟩ := h
  exact ⟨hb,hz,hy,hs,ht,hu,hm,hL,hD,compare hZ hu hN⟩

def wire (s : Small) :=
  Nat.blt s.Z (Nat.shiftLeft 1 9248) && s.withPacked (packedTest s.Z)

set_option exponentiation.threshold 10000 in
theorem wire_sound {s : Small} (h : wire s = true) : Record.Eliminated s.graph :=
  let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  have haf := Small.faith ((Nat.blt_eq.mp h1).trans_eq (Nat.one_shiftLeft 9248))
  have hp := (Small.withPacked_eq (packedTest s.Z) s).symm.trans h2
  have he : ∀ i j, raw s.toPacked.Z i j = value s.Z i j := Small.expand_eq haf
  quick_sound (verified hp he) he

theorem discard_wire {r : List Small} (h : CAP.Enum.allList wire r = true) :
    Discards (r.map Small.graph) :=
  fun _ hq =>
    let ⟨w,hw,he⟩ := List.mem_map.mp hq
    he ▸ wire_sound ((CAP.Enum.allList_iff _ _).mp h w hw)

end T17.Rank.Fast.Bin

