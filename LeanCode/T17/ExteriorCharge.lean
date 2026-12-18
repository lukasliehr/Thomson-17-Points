import T17.ExteriorRange
import T17.ExteriorEstimate

/-! # Error at a fixed charged pair

The order of indices is root `i`, charged pair `ik`, marked point `j`.
The sign of each multiplier is unrestricted. Error bounds use the
absolute value of the complete multiplier.
-/

namespace T17.Exterior
noncomputable section
open Finset


def exactFit (Y : Config) (i k : I) (m : Mode) : ℝ :=
  m.target (gram Y i k) (r Y i k)

def evalFit (Y : Config) (i k : I) (b : Bool) (m : Mode) : ℝ :=
  (fit (orbit i k) b m).value (r Y i k)

def applyForce (Y : Config) (i k j : I) (b : Bool) (vals : Mode → ℝ) : ℝ :=
  if i = j then 0 else multiplier i j b (gram Y i j) *
    project (gram Y i j) (gram Y j k) (k == j) vals

def poly (Y : Config) (i k j : I) (b : Bool) : ℝ :=
  applyForce Y i k j b (evalFit Y i k b)

def force (Y : Config) (i k j : I) (b : Bool) : ℝ :=
  applyForce Y i k j b (exactFit Y i k)

def sqerr (Y : Config) (i k : I) : ℝ :=
  (gram Y i k - (cell i k).center)^2

private theorem n_pos : (0:ℝ) < N := by norm_num [N]
private theorem q_pos : (0:ℝ) < Q := by norm_num [Q,N]

private theorem factor_diag (w d n q : ℕ) (hn : 0 < (n:ℝ)) (hq : 0 < (q:ℝ)) :
    ((w * 2 * n * d : ℕ) : ℝ) / ((q * (2*n*2^52) : ℕ) : ℝ) = (w / (q:ℝ)) * (d / (2:ℝ)^52) := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

private theorem factor_mix (w h p s f n q : ℕ) (hn : 0 < (n:ℝ)) (hq : 0 < (q:ℝ)) :
    ((w * (2*h*p + s*f) : ℕ) : ℝ) / ((q * (2*n*2^52) : ℕ) : ℝ) =
      (w / (q:ℝ)) * ((h / (n:ℝ)) * (p / (2:ℝ)^52) + (s / (n:ℝ)) * (f / (2:ℝ)^52) / 2) := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add]
  field_simp

private theorem cost_diag {i k : I} (hik : i ≠ k) (b : Bool) :
    cost i k k b / (R : ℝ) =
      fracW i k b * (fit (orbit i k) b .d).beta := by
  simp only [cost, if_neg hik, if_true]
  exact factor_diag _ _ N Q n_pos q_pos

private theorem cost_mix {i k j : I} (hij : i ≠ j) (hkj : k ≠ j) (b : Bool) :
    cost i k j b / (R : ℝ) = fracW i j b *
      (fracN (Hspan i k j) * (fit (orbit i k) b .p).beta +
        fracN (size (cell i j)) * (fit (orbit i k) b .f).beta / 2) := by
  simp only [cost, if_neg hij, if_neg hkj]
  exact factor_mix _ _ _ _ _ N Q n_pos q_pos

private theorem err_diag {Y : Config} (ha : admissible Y) (hb : boxes Y)
    {i k : I} (hik : i ≠ k) (b : Bool) :
    poly Y i k k b - force Y i k k b ≤ tiny + cost i k k b / (R : ℝ) * sqerr Y i k :=
  let h := scalar_diag (multiplier_bound i k b (hb i k hik)) (fracW_le i k b)
    (fit_bound ha hb hik b .d)
  by simpa only [poly, force, applyForce, evalFit, exactFit, project, beq_self_eq_true,
    if_true, if_neg hik, cost_diag hik, sqerr, cell] using h

private theorem err_mix {Y : Config} (ha : admissible Y) (hb : boxes Y)
    {i k j : I} (hik : i ≠ k) (hij : i ≠ j) (hkj : k ≠ j) (b : Bool) :
    poly Y i k j b - force Y i k j b ≤ tiny + cost i k j b / (R : ℝ) * sqerr Y i k :=
  let h := scalar_mix (multiplier_bound i j b (hb i j hij)) (fracW_le i j b)
    (span_bound (hb j k hkj.symm) (hb i j hij)) (frac_span_le i k j)
    (size_bound (hb i j hij)) (frac_size_le i j)
    (fit_bound ha hb hik b .p) (fit_bound ha hb hik b .f)
  by simpa only [poly, force, applyForce, evalFit, exactFit, project, beq_eq_false_iff_ne.mpr hkj,
    Bool.false_eq_true, if_false, if_neg hij, cost_mix hij hkj, sqerr, cell, Hspan] using h

theorem err_one {Y : Config} (ha : admissible Y) (hb : boxes Y)
    {i k : I} (hik : i ≠ k) (j : I) (b : Bool) :
    poly Y i k j b - force Y i k j b ≤ tiny + cost i k j b / (R : ℝ) * sqerr Y i k :=
  if hij : i = j then by simp [poly, force, applyForce, hij, cost, tiny]
  else if hkj : k = j then hkj ▸ err_diag ha hb hik b
  else err_mix ha hb hik hij hkj b

def accum (v : I → I → I → Bool → ℝ) (i k : I) : ℝ :=
  ∑ j, (v i k j false + v i k j true)

theorem err_row {Y : Config} (ha : admissible Y) (hb : boxes Y)
    {i k : I} (hik : i ≠ k) :
    accum (poly Y) i k - accum (force Y) i k ≤
      34 * tiny + bill i k / (R : ℝ) * sqerr Y i k :=
  have h : ∀ j, (poly Y i k j false + poly Y i k j true) -
      (force Y i k j false + force Y i k j true) ≤
        2*tiny + (cost i k j false + (cost i k j true : ℝ)) / R * sqerr Y i k :=
    fun j => by
      rw [add_div, add_mul]
      linarith only [err_one ha hb hik j false, err_one ha hb hik j true]
  have hz := sum_le_sum (s := univ) fun j _ => h j
  by
    simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_div, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul] at hz
    simpa only [accum, bill, Nat.cast_sum, Nat.cast_add, sum_add_distrib,
      show (↑(17:ℕ) : ℝ) * 2 = 34 by norm_num] using hz

theorem sqerr_comm (Y : Config) (i k : I) : sqerr Y k i = sqerr Y i k := by
  rw [sqerr, sqerr, cell, cell, orbit_comm i k, gram, gram, real_inner_comm (Y i) (Y k)]

private theorem charge_fraction (x y b n q : ℕ) (hn : 0 < (n:ℝ)) (hq : 0 < (q:ℝ)) (h : x + y ≤ b * (q * (2 * n))) :
    (x : ℝ) / ((q*(2*n*2^52) : ℕ):ℝ) + y / ((q*(2*n*2^52) : ℕ):ℝ) ≤ b / (2:ℝ)^52 :=
  have he : (x : ℝ) + y ≤ (b : ℝ) * (q * (2 * (n:ℝ))) := by exact_mod_cast h
  by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    linarith only [he]

theorem err_pair {Y : Config} (ha : admissible Y) (hb : boxes Y)
    {i k : I} (hik : i ≠ k) :
    (accum (poly Y) i k + accum (poly Y) k i) -
      (accum (force Y) i k + accum (force Y) k i) ≤
      68 * tiny + (cell i k).penalty * sqerr Y i k :=
  have pc : (bill i k : ℝ)/R + bill k i/(R:ℝ) ≤ (cell i k).penalty :=
    charge_fraction _ _ _ N Q n_pos q_pos (charge_ok i k hik)
  have h₁ := err_row ha hb hik
  have h₂ := err_row ha hb hik.symm
  have h₃ := mul_le_mul_of_nonneg_right pc (show 0 ≤ sqerr Y i k from sq_nonneg _)
  by
    rw [sqerr_comm Y i k] at h₂
    linarith only [h₁,h₂,h₃]

end
end T17.Exterior
