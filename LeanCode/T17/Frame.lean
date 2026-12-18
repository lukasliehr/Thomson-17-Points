import T17.Procrustes
import T17.Minimizer

/-! The two estimates of Section 3.1 in the coordinates of Theorem 1.1. -/
noncomputable section
namespace T17
open scoped RealInnerProductSpace
open Finset

abbrev Products := Fin 17 → Fin 17 → ℝ

def gram (P : Config) : Products := fun i j => ⟪P i, P j⟫

/-- For symmetric tables with equal diagonal this counts each unordered pair once. -/
def gapSq (A B : Products) : ℝ := (∑ i, ∑ j, (A i j - B i j)^2) / 2

def mass (d : Config) : ℝ := ∑ i, ‖d i‖^2

def frameLower (P : Config) (ρ : ℝ) : Prop :=
  ∀ v : V, ρ * ‖v‖^2 ≤ ∑ i, ⟪P i, v⟫^2

def gauge (P d : Config) : Prop :=
  ∀ k l : Fin 3, ∑ i, d i k * P i l = ∑ i, d i l * P i k

theorem inner_sq_le (v w : V) : ⟪v,w⟫^2 ≤ ‖v‖^2 * ‖w‖^2 := by
  simpa only [real_inner_self_eq_norm_sq, sq] using real_inner_mul_inner_self_le v w

theorem gram_sq_le (d : Config) :
    ∑ i, ∑ j, ⟪d i,d j⟫^2 ≤ mass d ^ 2 :=
  calc
    _ ≤ ∑ i, ∑ j, ‖d i‖^2 * ‖d j‖^2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => inner_sq_le _ _
    _ = _ := by simp only [mass, sq (∑ i, ‖d i‖^2), sum_mul_sum]

theorem mass_nonneg (d : Config) : 0 ≤ mass d := sum_nonneg fun _ _ => sq_nonneg _

theorem gram_map (Y : Config) (g : V ≃ₗᵢ[ℝ] V) : gram (g ∘ Y) = gram Y :=
  funext fun i => funext fun j => g.inner_map_map (Y i) (Y j)

namespace Align
open Matrix
theorem dot_inner (x y : V) : dot x.ofLp y.ofLp = ⟪x,y⟫ := by
  simp [dot, PiLp.inner_apply, mul_comm]

theorem image_inner (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A ∈ orthogonalGroup (Fin 3) ℝ)
    (x y : V) : ⟪A.toEuclideanLin x, A.toEuclideanLin y⟫ = ⟪x,y⟫ :=
  let he : Aᵀ * A = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hA
  let hl : dotProduct (A.mulVec x.ofLp) (A.mulVec y.ofLp) = dotProduct x.ofLp y.ofLp := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, he, one_mulVec]
  (dot_inner _ _).symm.trans (hl.trans (dot_inner x y))

def asIsometry (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A ∈ orthogonalGroup (Fin 3) ℝ) :
    V ≃ₗᵢ[ℝ] V :=
  (A.toEuclideanLin.isometryOfInner (image_inner A hA)).toLinearIsometryEquiv rfl

theorem exists_aligned (P Y : Config) :
    ∃ g : V ≃ₗᵢ[ℝ] V, gauge P (g ∘ Y) ∧
    ∀ u : Fin 3 → ℝ, 0 ≤ ∑ k, ∑ l, u k * u l * (∑ i, g (Y i) k * P i l) :=
  let ⟨A, hA, hs, hp⟩ := exists_align (fun i => (Y i).ofLp) (fun i => (P i).ofLp)
  ⟨asIsometry A hA, hs, hp⟩

theorem gauge_sub {P Z : Config} (h : gauge P Z) : gauge P (Z - P) :=
  fun k l => calc
    _ = (∑ i, Z i k * P i l) - ∑ i, P i k * P i l := by simp [sub_mul, sum_sub_distrib]
    _ = (∑ i, Z i l * P i k) - ∑ i, P i l * P i k :=
      congrArg₂ (· - ·) (h k l) (sum_congr rfl fun _ _ => mul_comm _ _)
    _ = _ := by simp [sub_mul, sum_sub_distrib]

theorem sum_frame {P : Config} {ρ : ℝ} (hf : frameLower P ρ) (d : Config) :
    ρ * mass d ≤ ∑ i, ∑ j, ⟪P i, d j⟫^2 :=
  calc
    _ = ∑ j, ρ * ‖d j‖^2 := mul_sum _ _ _
    _ ≤ ∑ j, ∑ i, ⟪P i, d j⟫^2 := sum_le_sum fun j _ => hf (d j)
    _ = _ := sum_comm

theorem aligned_bounds {P Z : Config} {ρ : ℝ} (hf : frameLower P ρ)
    (hs : gauge P Z) (hp : ∀ u : Fin 3 → ℝ,
      0 ≤ ∑ k, ∑ l, u k * u l * (∑ i, Z i k * P i l)) :
    ρ * mass (Z-P) ≤ 3 * gapSq (gram Z) (gram P) ∧
    mass (Z-P) * (ρ - mass (Z-P)/2) ≤ gapSq (gram Z) (gram P) :=
  let c := fun (Q : Config) (i : Fin 17) => (Q i).ofLp
  have pr := procrustes (c P) (c Z) hs hp
  have eq : dsub (c Z) (c P) = c (Z-P) := rfl
  have m := sum_frame hf (Z-P)
  have b := gram_sq_le (Z-P)
  have e : gapSq (gram Z) (gram P) = (∑ i, ∑ j, (⟪Z i,Z j⟫ - ⟪P i,P j⟫)^2)/2 := rfl
  by
    simp only [eq, c, dot_inner] at pr
    exact ⟨by linarith only [pr.1, m, e], by linarith only [pr.2, m, b, e]⟩

end Align

/-- A04. Orthogonal alignment at a frame with lower bound ρ. -/
theorem alignment {P : Config} {ρ : ℝ} (hf : frameLower P ρ) (Y : Config) :
    ∃ g : V ≃ₗᵢ[ℝ] V, gauge P (g ∘ Y - P) ∧
      ρ * mass (g ∘ Y - P) ≤ 3 * gapSq (gram Y) (gram P) ∧
      mass (g ∘ Y - P) * (ρ - mass (g ∘ Y - P)/2) ≤ gapSq (gram Y) (gram P) :=
  let ⟨g, hs, hp⟩ := Align.exists_aligned P Y
  ⟨g, Align.gauge_sub hs, by simpa only [gram_map] using Align.aligned_bounds hf hs hp⟩

end T17

