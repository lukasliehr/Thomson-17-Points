import T17.ExteriorCharge
import T17.LinksCenters

namespace T17.Exterior
noncomputable section

private theorem center_checks : ∀ q : Fin 14,
    |(box q).cen| ≤ 10^9 ∧ |(box q).old| ≤ 2^40 ∧
    |(box q).cen * 2^40 - (box q).old * 10^9| ≤ 2^40 := by decide +kernel

private theorem center_check (q : Fin 14) :
    |(box q).center| ≤ 1 ∧ |(box q).base| ≤ 1 ∧
    |(box q).center - (box q).base| ≤ 1/10^9 :=
  have hc : |((box q).cen : ℝ)| ≤ 10^9 := by exact_mod_cast (center_checks q).1
  have hb : |((box q).old : ℝ)| ≤ 2^40 := by exact_mod_cast (center_checks q).2.1
  have hd : |((box q).cen : ℝ) * 2^40 - ((box q).old : ℝ) * 10^9| ≤ 2^40 := by
    exact_mod_cast (center_checks q).2.2
  by
    simp only [Box.center, Box.base, abs_le] at *
    exact ⟨⟨by linarith only [hc], by linarith only [hc]⟩,
      ⟨by linarith only [hb], by linarith only [hb]⟩,
      ⟨by linarith only [hd], by linarith only [hd]⟩⟩

private theorem change_center {s a b : ℝ} (hs : |s| ≤ 1)
    (h : |a| ≤ 1 ∧ |b| ≤ 1 ∧ |a-b| ≤ 1/10^9) :
    (s-a)^2 / 10000 - (s-b)^2 / 10000 ≤ 4*tiny :=
  have hm : |a + b - 2*s| ≤ 4 := by
    rw [abs_le] at hs ⊢
    constructor <;> linarith only [hs, abs_le.mp h.1, abs_le.mp h.2.1]
  have hd := mul_le_mul h.2.2 hm (abs_nonneg _) (by norm_num)
  have hz := (le_abs_self ((a-b)*(a+b-2*s))).trans ((abs_mul _ _).trans_le hd)
  by linarith only [hz, show tiny = 1/(10:ℝ)^13 from rfl]
def penalty (Y : Config) (i k : I) :=
  (gram Y i k - (cell i k).base)^2 / 10000 + (cell i k).penalty * sqerr Y i k

theorem penalty_lower {Y : Config} (hb : boxes Y) {i k : I} (hik : i ≠ k) :
    sqerr Y i k / 10000 + (cell i k).penalty * sqerr Y i k - 4*tiny ≤ penalty Y i k :=
  have hs := (size_bound (hb i k hik)).trans (frac_size_le i k)
  have h := change_center hs (center_check (orbit i k))
  by
    unfold penalty sqerr cell
    linarith only [h]

theorem gap_lower {Y : Config} (hD : 0.302^2 < gapSq (gram Y) referenceTable) :
    0.0912 < gapSq (gram Y) centers :=
  by linarith only [gap_transfer (gram Y) centers referenceTable, centers_near.bound, hD]

end
end T17.Exterior
