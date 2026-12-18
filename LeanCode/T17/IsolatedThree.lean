import T17.IsolatedBoxes
import T17.ExteriorThree

/-! The narrow certificate has no force multipliers or extra potentials. -/
namespace T17.Isolated
noncomputable section
open Finset
open T17.Inner (pairs triples shareSum shares Triple account rootMixed rootPair)
open T17.Exterior (Certificate)

def target : ℝ := 106.050599771028708902

def PairValid (C : Certificate) (i j : I) : Prop :=
  ∀ u ∈ Set.Icc (cell i j).lower (cell i j).upper,
    (∑ k, if i ≠ k ∧ j ≠ k then C.share i j k u else 0) + C.R i j u + C.Z i j u ≤
      (Real.sqrt (2 - 2*u))⁻¹ + C.eps i j

def TripleValid (C : Certificate) (i j k : I) : Prop :=
  ∀ u ∈ Set.Icc (cell i j).lower (cell i j).upper, ∀ v ∈ Set.Icc (cell i k).lower (cell i k).upper,
    ∀ t ∈ Set.Icc (cell j k).lower (cell j k).upper, 0 ≤ 1 + 2*u*v*t - u^2 - v^2 - t^2 →
    C.c i j k + C.M i j k u v t ≤ C.share i j k u + C.share i k j v + C.share j k i t

structure Valid (C : Certificate) : Prop where
  pair : ∀ i j, i < j → PairValid C i j
  triple : ∀ i j k, i < j → j < k → TripleValid C i j k
  bound : target ≤ triples C.c - C.C0 - C.Z0 - pairs C.eps

theorem energy_bound (C : Certificate) (hv : Valid C) {Y : Config} (ha : admissible Y) (hc : boxes Y) :
    target ≤ energy Y := by
  have hp (i j : I) (hij : i < j) := hv.pair i j hij _ (hc _ _ hij.ne)
  have ht (i j k : I) (hij : i < j) (hjk : j < k) :=
    hv.triple i j k hij hjk _ (hc i j hij.ne) _ (hc i k (hij.trans hjk).ne) _ (hc j k hjk.ne)
      (CAP.ThreePoint.gram_nonneg (Y i) (Y j) (Y k) (ha.2 i) (ha.2 j) (ha.2 k))
  have hr := (C.rooted Y).pos ha
  have hd (i j : I) : Real.sqrt (2 - 2 * gram Y i j) = ‖Y i - Y j‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (Y i - Y j)), norm_sub_sq_real, ha.2, ha.2]
    exact congrArg Real.sqrt (by
      simp only [gram]
      ring)
  have ha' := account (Y := Y) (fun i j k => C.share i j k (gram Y i j))
    (rootMixed ((C.rooted Y).S Y)) C.c (fun _ _ _ => 0)
    (rootPair ((C.rooted Y).S Y)) (fun i j => C.Z i j (gram Y i j)) (fun _ _ => 0) C.eps
    _ _ hr (C.Z_nonneg ha)
    (fun i j hij => by simpa only [shareSum, add_zero, hd, C.R_real ha] using hp i j hij)
    (fun i j k hij hjk => by simpa only [C.M_real, shares, add_zero] using ht i j k hij hjk)
  exact hv.bound.trans (by
    rw [C.C0_real ha]
    simpa only [show triples (fun _ _ _ => 0) = 0 by simp [triples],
      show pairs (fun _ _ => 0) = 0 by simp [pairs], add_zero] using ha')


end
end T17.Isolated
