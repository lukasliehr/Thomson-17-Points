import T17.InnerBox
import T17.InnerRoots

/-! Reduction of C13 to the scalar pair and triple certificates. -/
noncomputable section
namespace T17.Inner
open Finset
open scoped RealInnerProductSpace

def cell (Y : Config) : Prop := ∀ i j : I, i ≠ j → gram Y i j ∈ Set.Icc (lo i j) (hi i j)

def relabel (Y : Config) : Config := Y ∘ referenceIndex.symm

theorem relabel_congruent (Y : Config) : congruent (relabel Y) Y :=
  ⟨LinearIsometryEquiv.refl ℝ V, referenceIndex.symm, fun _ => rfl⟩

theorem in_cell {Y : Config} (ha : admissible Y)
    (hb : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hn : nearTable (gram Y) referenceTable 0.179999) : cell (relabel Y) :=
  fun i j hij => by
    have h := abs_real_inner_le_norm (relabel Y i) (relabel Y j)
    have hc := admissible_congruent (relabel_congruent Y) ha
    rw [hc.2, hc.2, one_mul] at h
    exact covered hij (abs_le.mp h).1
      (hb _ _ (referenceIndex.symm.injective.ne hij))
      (by simpa [referenceTable, relabel, gram] using hn (referenceIndex.symm i) (referenceIndex.symm j))

def loss (Y : Config) (i j : I) := -(gram Y i j - centre i j)^2 / 2500

theorem penalty_sum {Y : Config} (ha : admissible Y) :
    pairs (loss Y) = -gapSq (gram Y) centre / 2500 := by
  have hs : ∀ i j, loss Y i j = loss Y j i := by
    intro i j
    rw [loss, loss, gram, gram, real_inner_comm (Y i) (Y j), centre_sym]
  have h := Packed.split_sum (loss Y) hs
  have hdiag : ∀ i, loss Y i i = 0 := fun i => by
    simp [loss, gram, ha.2, centre_self]
  have hv : (∑ i, ∑ j, loss Y i j) = -(∑ i, ∑ j, (gram Y i j - centre i j)^2) / 2500 := by
    simp only [loss, div_eq_mul_inv, ← sum_mul, sum_neg_distrib]
  simp only [hdiag, sum_const_zero, zero_add] at h
  change Packed.pairs (loss Y) = -((∑ i, ∑ j, (gram Y i j - centre i j)^2) / 2) / 2500
  linarith only [h,hv]

def target : ℝ := 106.050404796892983531

theorem of_cell {Y : Config} (ha : admissible Y)
    (h : target ≤ energy (relabel Y) + pairs (loss (relabel Y))) : penalized Y := by
  refine ⟨fun i j => centre (referenceIndex i) (referenceIndex j),
    fun i j => centre_near _ _, ?_⟩
  rw [energy_congruent (relabel_congruent Y), penalty_sum (admissible_congruent (relabel_congruent Y) ha)] at h
  have he : gapSq (gram (relabel Y)) centre =
      gapSq (gram Y) (fun i j => centre (referenceIndex i) (referenceIndex j)) := by
    unfold gapSq
    exact congrArg (· / 2) (Fintype.sum_equiv referenceIndex.symm _ _ fun i =>
      Fintype.sum_equiv referenceIndex.symm _ _ fun j => by simp [gram, relabel])
  simpa only [target, he, neg_div, ← sub_eq_add_neg] using h

/-- Coefficients may depend on all three labels. For the diagonal slot
of a rooted feature the argument is the inner product one. -/
structure Certificate where
  count : ℕ
  rank : ℕ
  amp : I → Fin count → Fin rank → I → ℝ → ℝ
  z : Packed.Factors 8
  zscale : ℝ
  zscale_pos : 0 ≤ zscale
  share : I → I → I → ℝ → ℝ
  c : Triple
  eps : Products

namespace Certificate
variable (C : Certificate)

def rooted (Y : Config) : Roots :=
  ⟨C.count, C.rank, fun i m r j => C.amp i m r j (gram Y i j)⟩

def S (i j k : I) (u v t : ℝ) : ℝ :=
  ∑ m, ∑ r, C.amp i m r j u * C.amp i m r k v * Q m u v t

def R (i j : I) (u : ℝ) : ℝ :=
  C.S i j j u u 1 + C.S i i j 1 u u + C.S i j i u 1 u +
  C.S j i i u u 1 + C.S j j i 1 u u + C.S j i j u 1 u

def M (i j k : I) (u v t : ℝ) : ℝ :=
  C.S i j k u v t + C.S i k j v u t + C.S j i k u t v +
  C.S j k i t u v + C.S k i j v t u + C.S k j i t v u

def Z (i j : I) (u : ℝ) : ℝ :=
  C.zscale * 2 * ∑ k, (Packed.gram C.z k i j : ℝ) * Packed.leg (k.val + 1) u

def Z0 : ℝ := C.zscale * Packed.traceZ C.z
def C0 : ℝ := ∑ i, C.S i i i 1 1 1

def PairValid (i j : I) : Prop :=
  ∀ u ∈ Set.Icc (lo i j) (hi i j),
    (∑ k, if i ≠ k ∧ j ≠ k then C.share i j k u else 0) + C.R i j u + C.Z i j u ≤
      (Real.sqrt (2 - 2*u))⁻¹ + (-(u - centre i j)^2 / 2500) + C.eps i j

def TripleValid (i j k : I) : Prop :=
  ∀ u ∈ Set.Icc (lo i j) (hi i j), ∀ v ∈ Set.Icc (lo i k) (hi i k),
    ∀ t ∈ Set.Icc (lo j k) (hi j k), 0 ≤ 1 + 2*u*v*t - u^2 - v^2 - t^2 →
    C.c i j k + C.M i j k u v t ≤ C.share i j k u + C.share i k j v + C.share j k i t

structure Valid : Prop where
  pair : ∀ i j, i < j → C.PairValid i j
  triple : ∀ i j k, i < j → j < k → C.TripleValid i j k
  bound : target ≤ triples C.c - C.C0 - C.Z0 - pairs C.eps

theorem C0_real {Y : Config} (ha : admissible Y) : C.C0 = rootConst ((C.rooted Y).S Y) := by
  simp [C0, rootConst, Roots.S, rooted, gram, ha.2, S]
  rfl

theorem R_real {Y : Config} (ha : admissible Y) (i j : I) :
    C.R i j (gram Y i j) = rootPair ((C.rooted Y).S Y) i j := by
  simp only [R, S, gram, rootPair, rooted, Roots.S, real_inner_self_eq_norm_sq, ha.2,
    one_pow, real_inner_comm (Y i) (Y j)]
  rfl

theorem M_real (Y : Config) (i j k : I) :
    C.M i j k (gram Y i j) (gram Y i k) (gram Y j k) =
    rootMixed ((C.rooted Y).S Y) i j k := by
  simp only [M, S, gram, rootMixed, rooted, Roots.S,
    real_inner_comm (Y i) (Y j), real_inner_comm (Y i) (Y k), real_inner_comm (Y j) (Y k)]
  rfl

theorem Z_nonneg {Y : Config} (ha : admissible Y) :
    0 ≤ C.Z0 + pairs (fun i j => C.Z i j (gram Y i j)) := by
  have hp := mul_nonneg C.zscale_pos (Packed.trace_bound C.z ha le_rfl)
  simpa only [Z0, Z, pairs, Packed.pairs, Packed.charge, gram, mul_add,
    mul_assoc, mul_sum, mul_ite, mul_zero] using hp

theorem energy_bound (hv : C.Valid) {Y : Config} (ha : admissible Y) (hc : cell Y) :
    target ≤ energy Y + pairs (loss Y) := by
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
    (rootPair ((C.rooted Y).S Y)) (fun i j => C.Z i j (gram Y i j)) (loss Y) C.eps
    _ _ hr (C.Z_nonneg ha)
    (fun i j hij => by simpa only [shareSum, loss, hd, C.R_real ha] using hp i j hij)
    (fun i j k hij hjk => by simpa only [C.M_real, shares, add_zero] using ht i j k hij hjk)
  exact hv.bound.trans (by
    rw [C.C0_real ha]
    simpa only [show triples (fun _ _ _ => 0) = 0 by simp [triples], add_zero] using ha')

end Certificate

theorem of_certificate (C : Certificate) (hv : C.Valid) {Y : Config} (ha : admissible Y)
    (hb : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hn : nearTable (gram Y) referenceTable 0.179999) : penalized Y :=
  of_cell ha (C.energy_bound hv (admissible_congruent (relabel_congruent Y) ha) (in_cell ha hb hn))

end T17.Inner

