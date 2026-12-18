import T17.ExteriorCost

/-! Real bounds from the integer charges. -/
namespace T17.Exterior
noncomputable section

def fracN (n : ℕ) : ℝ := n / (N : ℝ)
def fracW (i j : I) (b : Bool) : ℝ := W i j b / (Q : ℝ)
def multiplier (i j : I) (b : Bool) (s : ℝ) : ℝ :=
  (wt i j b : ℝ) / 2^52 * (if b then s - (cell i j).center else 1)

private theorem raw {x : ℝ} {l u : ℤ} (hl : (l : ℝ) ≤ x) (hu : x ≤ u) :
    |x| ≤ (max l.natAbs u.natAbs : ℕ) :=
  have h₁ : |(l : ℝ)| ≤ (max l.natAbs u.natAbs : ℕ) := by simp
  have h₂ : |(u : ℝ)| ≤ (max l.natAbs u.natAbs : ℕ) := by simp
  abs_le.mpr ⟨(neg_le_neg h₁).trans ((neg_abs_le _).trans hl),
    hu.trans ((le_abs_self _).trans h₂)⟩

private theorem scaled {x : ℝ} {l u : ℤ} (hl : (l : ℝ) ≤ x * 1445000)
    (hu : x * 1445000 ≤ u) :
    |x| ≤ fracN (max l.natAbs u.natAbs * 10^9) :=
  have h := raw hl hu
  by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1445000)] at h
    simp only [fracN,N,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    linarith only [h]

theorem size_bound {x : Box} {s : ℝ} (hs : s ∈ Set.Icc x.lower x.upper) :
    |s| ≤ fracN (size x) :=
  scaled ((div_le_iff₀ (by norm_num : (0:ℝ) < 1445000)).mp hs.1)
    ((le_div_iff₀ (by norm_num : (0:ℝ) < 1445000)).mp hs.2)

theorem span_bound {x y : Box} {s v : ℝ} (hs : s ∈ Set.Icc x.lower x.upper)
    (hv : v ∈ Set.Icc y.lower y.upper) :
    |s-v| ≤ fracN (spanB x y) :=
  have hl := sub_le_sub hs.1 hv.2
  have hu := sub_le_sub hs.2 hv.1
  have hl' : ((x.lo - y.hi : ℤ) : ℝ) ≤ (s-v) * 1445000 := by
    simp only [Box.lower, Box.upper] at hl
    rw [Int.cast_sub]
    linarith only [hl]
  have hu' : ((x.hi - y.lo : ℤ) : ℝ) ≥ (s-v) * 1445000 := by
    simp only [Box.lower, Box.upper] at hu
    rw [Int.cast_sub]
    linarith only [hu]
  have e : (x.lo - y.hi).natAbs = (y.hi - x.lo).natAbs := by
    rw [← neg_sub, Int.natAbs_neg]
  by simpa only [spanB, e, max_comm (x.hi-y.lo).natAbs] using scaled hl' hu'

private theorem shift_bound {x : Box} {s : ℝ} (hs : s ∈ Set.Icc x.lower x.upper) :
    |s - x.center| ≤ fracN (shift x) :=
  have hl : ((x.lo * 10^9 - x.cen * 1445000 : ℤ) : ℝ) ≤ (s - x.center) * N := by
    norm_num [Box.center, N]
    linarith only [show (x.lo : ℝ) / 1445000 ≤ s from hs.1]
  have hu : ((x.hi * 10^9 - x.cen * 1445000 : ℤ) : ℝ) ≥ (s - x.center) * N := by
    norm_num [Box.center, N]
    linarith only [show s ≤ (x.hi : ℝ) / 1445000 from hs.2]
  (le_div_iff₀ (by norm_num [N] : (0:ℝ) < N)).mpr
    (by simpa only [shift, abs_mul, abs_of_pos (show (0:ℝ) < N by norm_num [N])] using raw hl hu)

theorem multiplier_bound (i j : I) (b : Bool) {s : ℝ}
    (hs : s ∈ Set.Icc (cell i j).lower (cell i j).upper) :
    |multiplier i j b s| ≤ fracW i j b :=
  have h := shift_bound hs
  by
    norm_num [multiplier, fracW, W, Q, fracN, N, abs_mul, abs_div] at *
    cases b <;> simp [abs_mul, abs_div]
    · exact le_of_eq (by ring)
    · linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (wt i j true : ℝ))]

theorem fracW_le (i j : I) (b : Bool) : fracW i j b ≤ 1 / 4 :=
  have h : (W i j b : ℝ) * 4 ≤ Q := by exact_mod_cast weight_ok i j b
  (div_le_div_iff₀ (by norm_num [Q,N] : 0 < (Q : ℝ)) (by norm_num)).mpr (by simpa using h)

theorem frac_size_le (i j : I) : fracN (size (cell i j)) ≤ 1 :=
  (div_le_one (by norm_num [N] : 0 < (N : ℝ))).mpr (Nat.cast_le.mpr (size_ok _))

private theorem span_ok : ∀ x y : Fin 14, spanB (box x) (box y) ≤ 2*N := by decide +kernel

theorem frac_span_le (i k j : I) : fracN (Hspan i k j) ≤ 2 :=
  (div_le_iff₀ (by norm_num [N] : 0 < (N : ℝ))).mpr (by
    exact_mod_cast span_ok (orbit j k) (orbit i j))

end
end T17.Exterior
