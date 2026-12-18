import T17.RankDomains
import T17.BernGram
import T17.RankRadialTest

/-! Actual Gram triples live in the two intervals and the Gram cone. -/
noncomputable section
namespace T17.Rank
open Labels
open scoped RealInnerProductSpace

structure Side where
  e : Bool
  t : ℝ

def side (q : ℕ) (Y : Config) (i j : Label) : Side := ⟨edge q i j, gram Y i j⟩

def Side.allowed (x : Side) : Prop :=
  if x.e then (33:ℝ)/100 ≤ x.t ∧ x.t ≤ (734:ℝ)/1000
  else -1 ≤ x.t ∧ x.t ≤ (33:ℝ)/100

def Side.normArg (x : Side) :=
  if x.e then (1000*x.t - 532) / 202 else (1000*x.t + 335) / 665

def Side.bonus (x : Side) (s : Shares) (y w : Side) :=
  Poly.value (s.share x.e.toNat (y.e.toNat + w.e.toNat)) x.normArg / 2^49

variable {q : ℕ} {Y : Config} {i j k : Label}

theorem side_swap (q : ℕ) (Y : Config) (i j : Label) : side q Y i j = side q Y j i :=
  congrArg₂ Side.mk (edge_swap _ _ _) (real_inner_comm _ _)

theorem allowed_of (ha : admissible Y) (hr : contactGraph Y q)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (h : i ≠ j) : (side q Y i j).allowed :=
  if he : edge q i j = true then
    by simpa only [Side.allowed, side, he, if_true] using!
      And.intro ((hr i j h).mpr he) ((hc i j h).trans_eq (show (0.734:ℝ) = 734/1000 by norm_num))
  else by simpa [Side.allowed, side, Bool.eq_false_iff.mpr he, gram] using!
    And.intro (gram_lower ha i j) (le_of_not_ge fun h' => he ((hr i j h).mp h'))

theorem chord_of (ha : admissible Y) (hr : contactGraph Y q)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (h : i ≠ j) :
    Radial.goodChord (edge q i j) ‖Y i - Y j‖ ∧ ‖Y i - Y j‖^2 = 2 - 2 * gram Y i j :=
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (ha.1.ne h))
  have he : ‖Y i - Y j‖^2 = 2 - 2 * gram Y i j :=
    by linarith only [show 1 - ‖Y i - Y j‖^2 / 2 = gram Y i j from Packed.chord_inner ha i j]
  have hm := allowed_of ha hr hc h
  ⟨⟨hn, by
    cases ht : edge q i j <;>
      simp only [Side.allowed, side, ht, Bool.false_eq_true, if_false, if_true] at hm <;>
      norm_num [Radial.minSq, Radial.maxSq] <;> constructor <;> linarith only [he, hm.1, hm.2]⟩, he⟩

theorem mixed_abs (ha : admissible Y) (i j k : Label) :
    |gram Y j k - gram Y i j * gram Y i k| ≤ 1 :=
  let v := Y j - gram Y i j • Y i
  have he : ⟪v,Y k⟫ = gram Y j k - gram Y i j * gram Y i k := by
    simp only [v, gram, inner_sub_left, real_inner_smul_left]
  have hv : ‖v‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    simp only [v, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (Y i) (Y j), norm_smul,
      Real.norm_eq_abs, ha.2, mul_one, sq_abs, gram]
    nlinarith only [sq_nonneg ⟪Y i,Y j⟫]
  he ▸ ((abs_real_inner_le_norm v (Y k)).trans (by simpa [ha.2] using hv))

theorem side_bonus (s : Shares) (hc : ValidCounts q) (hij : i < j) (k : Label) :
    s.bonus q Y i j k =
      (side q Y i j).bonus s (side q Y i k) (side q Y j k) :=
  let ⟨_, _, he, _, _⟩ := hc.decode hij
  have harg : Poly.arg (pairType q i j) (G Y i j) = (side q Y i j).normArg := by
    cases hh : edge q i j <;> simp [hh] at he
    · simp [Poly.arg,Poly.offset,Poly.slope,he,side,Side.normArg,hh,gram_apply,gram]
    · simp [Poly.arg,Poly.offset,Poly.slope,show ¬ pairType q i j < 35 by omega,
        side,Side.normArg,hh,gram_apply,gram]
  by rw [Shares.bonus, harg]; rfl

end T17.Rank

