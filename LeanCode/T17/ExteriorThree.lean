import T17.ExteriorForm

/-! # The ten-degree three-point bound on the exterior box

The pair and triple comparisons apply to arbitrary scalar products in
the boxes, with the extra Gram determinant condition for triples. The
roots and zonal factors are given directly as squares.
-/
namespace T17.Exterior
noncomputable section
open Finset T17.Inner
open scoped RealInnerProductSpace

structure Certificate where
  count : ℕ
  rank : ℕ
  amp : I → Fin count → Fin rank → I → ℝ → ℝ
  z : Packed.Factors 10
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
  ∑ m, ∑ r, C.amp i m r j u * C.amp i m r k v * T17.Inner.Q m u v t

def R (i j : I) (u : ℝ) : ℝ :=
  C.S i j j u u 1 + C.S i i j 1 u u + C.S i j i u 1 u +
  C.S j i i u u 1 + C.S j j i 1 u u + C.S j i j u 1 u

def M (i j k : I) (u v t : ℝ) : ℝ :=
  C.S i j k u v t + C.S i k j v u t + C.S j i k u t v +
  C.S j k i t u v + C.S k i j v t u + C.S k j i t v u

def Z (i j : I) (u : ℝ) : ℝ :=
  C.zscale * 2 * ∑ k, (Packed.gram C.z k i j : ℝ) * legendre (k.val + 1) u

def Z0 : ℝ := C.zscale * Packed.traceZ C.z
def C0 : ℝ := ∑ i, C.S i i i 1 1 1

def PairValid (i j : I) : Prop :=
  ∀ u ∈ Set.Icc (cell i j).lower (cell i j).upper,
    (∑ k, if i ≠ k ∧ j ≠ k then C.share i j k u else 0) + C.R i j u + C.Z i j u ≤
      (Real.sqrt (2 - 2*u))⁻¹ + pairAt i j u + C.eps i j

def TripleValid (i j k : I) : Prop :=
  ∀ u ∈ Set.Icc (cell i j).lower (cell i j).upper, ∀ v ∈ Set.Icc (cell i k).lower (cell i k).upper,
    ∀ t ∈ Set.Icc (cell j k).lower (cell j k).upper, 0 ≤ 1 + 2*u*v*t - u^2 - v^2 - t^2 →
    C.c i j k + C.M i j k u v t ≤ C.share i j k u + C.share i k j v + C.share j k i t + tripleAt i j k u v t

structure Valid : Prop where
  pair : ∀ i j, i < j → C.PairValid i j
  triple : ∀ i j k, i < j → j < k → C.TripleValid i j k
  bound : bottom ≤ triples C.c - C.C0 - C.Z0 - pairs C.eps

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
  have hp := mul_nonneg C.zscale_pos (ztrace_pos C.z ha)
  simpa only [Z0, Z, pairs, zpair, gram, mul_add,
    mul_assoc, mul_sum, mul_ite, mul_zero] using hp

theorem energy_bound (hv : C.Valid) {Y : Config} (ha : admissible Y) (hc : boxes Y) :
    bottom ≤ energy Y + pairs (pairExtra Y) + triples (tripleExtra Y) := by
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
    (rootMixed ((C.rooted Y).S Y)) C.c (tripleExtra Y)
    (rootPair ((C.rooted Y).S Y)) (fun i j => C.Z i j (gram Y i j)) (pairExtra Y) C.eps
    _ _ hr (C.Z_nonneg ha)
    (fun i j hij => by simpa only [shareSum, pair_eq ha hij.ne, hd, C.R_real ha] using hp i j hij)
    (fun i j k hij hjk => by simpa only [C.M_real, shares, triple_eq ha hij hjk] using ht i j k hij hjk)
  exact hv.bound.trans (by
    rw [C.C0_real ha]
    exact ha')

end Certificate


end
end T17.Exterior
