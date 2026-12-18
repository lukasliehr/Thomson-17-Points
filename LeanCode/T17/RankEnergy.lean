import T17.RankMatrix
import T17.PackedEnergy

/-!
# Section 10, real lower bounds for the histogram and rank screens
The input `hist` is the inequality obtained by charging the triple
comparison to its pairs. The rank screen uses η = 1/100.
-/
noncomputable section
namespace T17.Rank
open scoped Matrix RealInnerProductSpace
open Matrix Finset
open T17.Packed (pairs split_sum)

def matrixOf (Y : Config) : Points := Matrix.of fun i k => Y i k
def G (Y : Config) : Table := matrixOf Y * (matrixOf Y)ᵀ

theorem gram_apply (Y : Config) (i j : Label) : G Y i j = ⟪Y i,Y j⟫ := by
  simp [G, matrixOf, Matrix.mul_apply, PiLp.inner_apply, mul_comm]

variable {Y : Config} {B Z : Table} {σ g c τ : ℝ} {a : Label → ℝ}
variable {p m : Label → Label → ℝ}

theorem gram_one (hy : admissible Y) (i : Label) : G Y i i = 1 := by
  simp [gram_apply, hy.2]

private theorem trace_product (hy : admissible Y) (hz : Z.IsSymm) :
    trace (Z * G Y) = trace Z + 2 * pairs (fun i j => Z i j * G Y i j) :=
  have hs : (G Y).IsSymm := gram_symm _
  calc
    _ = ∑ i, ∑ j, Z i j * G Y i j :=
      sum_congr rfl fun i _ => by
        simp only [diag_apply, Matrix.mul_apply (M := Z), hs.apply]
    _ = _ := by
      rw [split_sum _ (fun i j => by rw [hz.apply i j, hs.apply i j])]
      simp only [gram_one hy, mul_one, Matrix.trace, diag_apply]

private theorem trace_gram (hy : admissible Y) : trace (G Y) = 17 := by
  simp [Matrix.trace, gram_one hy, Label]

private theorem trace_square (hy : admissible Y) :
    trace (G Y * G Y) = 17 + 2 * pairs (fun i j => (G Y i j)^2) := by
  simpa only [trace_gram hy, sq] using!
    trace_product hy (Z := G Y) (gram_symm _)

private theorem trace_shift (hy : admissible Y) (hz : Z.IsSymm) (σ : ℝ) :
    trace ((Z + σ • (1 : Table)) * G Y) =
      trace Z + 2 * pairs (fun i j => Z i j * G Y i j) + σ * 17 := by
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul, smul_eq_mul,
    trace_gram hy, trace_product hy hz]

/-- Supports are tested only at the allowed pairs. -/
theorem pairs_mono (hm : ∀ i j : Label, i < j → m i j ≤ p i j) : pairs m ≤ pairs p :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    if h : i < j then by simpa [h] using hm i j h else by simp [h]

/-- Section 10.1, a strict discard via a table with downward-rounded entries. -/
theorem table_exclusion (hist : c + pairs p ≤ energy Y - U)
    (hmin : ∀ i j : Label, i < j → m i j ≤ p i j) (h : 0 < c + pairs m) :
    U < energy Y :=
  sub_pos.mp (h.trans_le ((add_le_add le_rfl (pairs_mono hmin)).trans hist))

def supports (Y : Config) (Z : Table) (p m : Label → Label → ℝ) : Prop :=
  ∀ i j : Label, i < j → m i j ≤ 100 * p i j - (G Y i j)^2 + 2 * (Z i j * G Y i j)

theorem supports.total (hm : supports Y Z p m) :
    pairs m ≤ 100 * pairs p - pairs (fun i j => G Y i j^2) +
      2 * pairs (fun i j => Z i j * G Y i j) :=
  have he : pairs (fun i j => 100 * p i j - (G Y i j)^2 + 2 * (Z i j * G Y i j)) =
      100 * pairs p - pairs (fun i j => G Y i j^2) + 2 * pairs (fun i j => Z i j * G Y i j) := by
    simp only [pairs, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      if h : i < j then by simp [h] else by simp [h]
  (pairs_mono hm).trans_eq he

/-- Section 10.2. The coefficient a i is a nonnegative upper bound on the
row ratio, or any value for which the upper matrix inequality holds. -/
theorem rank_bound (hy : admissible Y) (hist : c + pairs p ≤ energy Y - U)
    (hm : supports Y Z p m) (hz : Z.IsSymm) (hg : 0 < g)
    (hB : PosSemidef (B * Bᵀ - g • (1 : Table)))
    (hD : PosSemidef (g • diagonal a - B * (Z + σ • (1 : Table)) * Bᵀ)) (ht : 0 ≤ τ) :
    100 * c + pairs m + trace Z - 17 / 2 + 17 * σ - top (fun i => a i^2) τ / 2 ≤
      100 * (energy Y - U) :=
  have hr : 2 * trace ((Z + σ • (1 : Table)) * G Y) ≤
      trace (G Y * G Y) + top (fun i => a i^2) τ := trace_bound hg hB hD ht (matrixOf Y)
  by linarith only [hist, hm.total, trace_shift hy hz σ, trace_square hy, hr]

end T17.Rank
