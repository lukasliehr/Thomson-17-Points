import T17.ExteriorProjection

namespace T17.Exterior
noncomputable section

private theorem scalar_mul {m M a b t e : ℝ} (hM : |m| ≤ M)
    (h : |a-b| ≤ tiny + e * t^2) :
    m*a - m*b ≤ M * tiny + M * e * t^2 :=
  calc
    _ = m * (a-b) := (mul_sub ..).symm
    _ ≤ |m * (a-b)| := le_abs_self _
    _ = |m| * |a-b| := abs_mul _ _
    _ ≤ M * (tiny + e * t^2) := mul_le_mul hM h (abs_nonneg _) ((abs_nonneg m).trans hM)
    _ = _ := by ring

theorem scalar_diag {m M a b t e : ℝ} (hM : |m| ≤ M) (hm : M ≤ 1/4)
    (h : |a-b| ≤ tiny + e * t^2) :
    m*a - m*b ≤ tiny + M * e * t^2 :=
  (scalar_mul hM h).trans (add_le_add_left
    (mul_le_of_le_one_left (show 0 ≤ tiny by norm_num [tiny]) (hm.trans (by norm_num))) _)

theorem scalar_mix {m M A B a b v s H S t p f : ℝ}
    (hM : |m| ≤ M) (hm : M ≤ 1/4)
    (hH : |v-s| ≤ H) (hh : H ≤ 2)
    (hS : |s| ≤ S) (hs : S ≤ 1)
    (h₁ : |A-a| ≤ tiny + p * t^2) (h₂ : |B-b| ≤ tiny + f * t^2) :
    m*((v-s)*A + s/2*B) - m*((v-s)*a + s/2*b) ≤
      tiny + M * (H * p + S * f / 2) * t^2 :=
  have hmp : |m * (v-s)| ≤ M*H :=
    (abs_mul _ _).trans_le (mul_le_mul hM hH (abs_nonneg _) ((abs_nonneg m).trans hM))
  have hb : |s/2| ≤ S/2 := by
    simpa [abs_div] using div_le_div_of_nonneg_right hS (by norm_num : (0:ℝ) ≤ 2)
  have hmf : |m * (s/2)| ≤ M*(S/2) :=
    (abs_mul _ _).trans_le (mul_le_mul hM hb (abs_nonneg _) ((abs_nonneg m).trans hM))
  have hu : M * (H + S / 2) ≤ 1 := by
    nlinarith only [((abs_nonneg m).trans hM), hm, hh, hs]
  have ht := mul_le_of_le_one_left (show 0 ≤ tiny by norm_num [tiny]) hu
  by linarith only [ht, scalar_mul hmp h₁, scalar_mul hmf h₂]

end
end T17.Exterior
