import T17.Exterior
import T17.InnerRoots
import T17.SeparationH9
import T17.SeparationH10

/-! The ten zonal forms of the exterior certificate. Lean4CAP covers
the first eight degrees. The last two use the same addition identities
as the pair-separation argument. -/
namespace T17.Exterior
noncomputable section
open Finset

def legendre (n : ℕ) (u : ℝ) : ℝ :=
  if n = 9 then Separation.p9 u else if n = 10 then Separation.p10 u else Packed.leg n u

theorem legendre_one (n : ℕ) : legendre n 1 = 1 := by
  norm_num [legendre, Separation.p9, Separation.p10, Packed.leg_one]

theorem legendre_psd {Y : Config} (ha : admissible Y) (n : ℕ) (hn : n ≤ 10) :
    Separation.PosKernel (fun i j => legendre n (gram Y i j)) :=
  if h₉ : n = 9 then by simpa [legendre, h₉] using Separation.p9_psd ha
  else if h₁ : n = 10 then by simpa [legendre, h₁] using Separation.p10_psd ha
  else by
    simp only [legendre, if_neg h₉, if_neg h₁]
    exact fun a => Packed.zonal_nonneg ha (k := n) (by omega) a

def zpair (F : Packed.Factors 10) (i j : I) (u : ℝ) :=
  ∑ k, (Packed.gram F k i j : ℝ) * legendre (k.val+1) u

theorem zpair_symm (F : Packed.Factors 10) (Y : Config) (i j : I) :
    zpair F i j (gram Y i j) = zpair F j i (gram Y j i) :=
  sum_congr rfl fun _ _ => by simp [Packed.gram, mul_comm, gram, real_inner_comm (Y i) (Y j)]

theorem zpair_pos (F : Packed.Factors 10) {Y : Config} (ha : admissible Y) :
    0 ≤ ∑ i, ∑ j, zpair F i j (gram Y i j) :=
  have h : ∀ k : Fin 10, 0 ≤ ∑ i, ∑ j,
      (Packed.gram F k i j : ℝ) * legendre (k.val+1) (gram Y i j) :=
    fun k => by
      simp only [Packed.gram, Int.cast_sum, Int.cast_mul, sum_mul]
      rw [Packed.rotate_sum]
      exact sum_nonneg fun t _ => legendre_psd ha (k.val+1) (by omega) (fun i => F.row k t i)
  (sum_nonneg fun k _ => h k).trans_eq (Packed.rotate_sum _).symm

theorem ztrace_pos (F : Packed.Factors 10) {Y : Config} (ha : admissible Y) :
    0 ≤ (Packed.traceZ F : ℝ) + 2 * T17.Inner.pairs (fun i j => zpair F i j (gram Y i j)) :=
  let f := fun i j => zpair F i j (gram Y i j)
  have e : ∑ i, f i i = (Packed.traceZ F : ℝ) := by
    simp [f, zpair, Packed.traceZ, gram, ha.2, legendre_one]
  have hf : 0 ≤ ∑ i, ∑ j, f i j := zpair_pos F ha
  by simpa only [Packed.split_sum f (zpair_symm F Y), e] using! hf


end
end T17.Exterior
