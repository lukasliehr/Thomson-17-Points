import T17.ExteriorZonal

/-! Scalar pullbacks for the radial corrections on pair and triple boxes. -/

namespace T17.Exterior
noncomputable section
open Finset T17.Inner

def radial (i k : I) (b : Bool) (m : Mode) (u : ℝ) :=
  let a := fit (orbit i k) b m
  (∑ n ∈ range 11, (a.coeff n : ℝ) * (2-2*u)^n) / a.den

def diagonalAt (i k : I) (u : ℝ) :=
  multiplier i k false u * radial i k false .d u +
  multiplier i k true u * radial i k true .d u

def mixAt (i k j : I) (u s v : ℝ) :=
  multiplier i j false s * ((v-s) * radial i k false .p u + (s/2) * radial i k false .f u) +
  multiplier i j true s * ((v-s) * radial i k true .p u + (s/2) * radial i k true .f u)

def pairAt (i k : I) (u : ℝ) :=
  (diagonalAt i k u + diagonalAt k i u) -
    ((u - (cell i k).base)^2 / 10000 + (cell i k).penalty * (u - (cell i k).center)^2)

def tripleAt (i j k : I) (u v t : ℝ) :=
  (mixAt i j k u v t + mixAt j i k u t v) +
  (mixAt i k j v u t + mixAt k i j v t u) +
  (mixAt j k i t u v + mixAt k j i t v u)

theorem radial_eq {Y : Config} (ha : admissible Y) (i k : I) (b : Bool) (m : Mode) :
    radial i k b m (gram Y i k) = evalFit Y i k b m :=
  have he : 2 - 2 * gram Y i k = (r Y i k)^2 := by linarith only [chord_eq ha i k]
  by simp only [radial, he, evalFit, Fit.value]

private theorem gram_comm (Y : Config) (i k : I) : gram Y k i = gram Y i k :=
  real_inner_comm (Y i) (Y k)

theorem diagonal_eq {Y : Config} (ha : admissible Y) {i k : I} (hik : i ≠ k) :
    diagonalAt i k (gram Y i k) = diag Y i k := by
  simp only [diagonalAt, radial_eq ha, diag, mixed, poly, applyForce, if_neg hik, project,
    beq_self_eq_true, if_true]

theorem mix_eq {Y : Config} (ha : admissible Y) {i k j : I} (hij : i ≠ j) (hkj : k ≠ j) :
    mixAt i k j (gram Y i k) (gram Y i j) (gram Y j k) = mixed Y i k j := by
  simp only [mixAt, radial_eq ha, mixed, poly, applyForce, if_neg hij, project,
    beq_eq_false_iff_ne.mpr hkj, Bool.false_eq_true, if_false]

theorem pair_eq {Y : Config} (ha : admissible Y) {i j : I} (hij : i ≠ j) :
    pairAt i j (gram Y i j) = pairExtra Y i j :=
  have rev : diagonalAt j i (gram Y i j) = diag Y j i :=
    (congrArg (diagonalAt j i) (gram_comm Y j i)).trans (diagonal_eq ha hij.symm)
  by simp only [pairAt, rev, diagonal_eq ha hij, pairExtra, sym, penalty, sqerr]

theorem triple_eq {Y : Config} (ha : admissible Y) {i j k : I}
    (hij : i < j) (hjk : j < k) :
    tripleAt i j k (gram Y i j) (gram Y i k) (gram Y j k) = tripleExtra Y i j k :=
  have hik := hij.trans hjk
  by
    rw [tripleAt, tripleExtra, shares, mixedPair, mixedPair, mixedPair,
      ← mix_eq ha hik.ne hjk.ne, ← mix_eq ha hjk.ne hik.ne,
      ← mix_eq ha hij.ne hjk.ne', ← mix_eq ha hjk.ne' hij.ne,
      ← mix_eq ha hij.ne' hik.ne', ← mix_eq ha hik.ne' hij.ne']
    rw [gram_comm Y i j, gram_comm Y i k, gram_comm Y j k]


end
end T17.Exterior
