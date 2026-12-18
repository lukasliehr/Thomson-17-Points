import T17.RankLegendre
import T17.InnerAccount

/-! Positive zonal part and trace correction for all 18 degrees. -/
noncomputable section
namespace T17.Rank.Zonal
open Finset Separation
open scoped RealInnerProductSpace

abbrev Weights := Fin 18 → ℝ

def total (z : Weights) (t : ℝ) := ∑ k, z k ^ 2 * (leg k).val t
def mass (z : Weights) := ∑ k, z k ^ 2

theorem total_one (z : Weights) : total z 1 = mass z := by
  simp [total, mass, Formula.one (leg_ok _)]

theorem positive (z : Weights) {Y : Config} (ha : admissible Y) :
    0 ≤ ∑ i, ∑ j, total z (gram Y i j) :=
  have hk (k : Fin 18) : 0 ≤ ∑ i, ∑ j, z k ^ 2 * (leg k).val (gram Y i j) := by
    simpa only [one_mul] using!
      ((Formula.psd (leg_ok k) ha).scale (sq_nonneg (z k))) (fun _ => 1)
  (sum_nonneg fun k _ => hk k).trans_eq (Packed.rotate_sum _).symm

theorem charge (z : Weights) {Y : Config} (ha : admissible Y) :
    0 ≤ 17 * mass z + Inner.pairs (fun i j => 2 * total z (gram Y i j)) :=
  let k := fun i j => total z (gram Y i j)
  have h (i j) : k i j = k j i := congrArg (total z) (real_inner_comm _ _)
  have hd : ∑ i, k i i = 17 * mass z := by
    simp [k, gram, ha.2, total_one]
  have ht : Inner.pairs (fun i j => 2 * total z (gram Y i j)) = 2 * Packed.pairs k := by
    simp only [Inner.pairs, Packed.pairs, k, mul_sum, mul_ite, mul_zero]
  by simpa only [ht, Packed.split_sum k h, hd] using! (show 0 ≤ ∑ i, ∑ j, k i j from positive z ha)

end T17.Rank.Zonal

