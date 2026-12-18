import T17.ExteriorCharge
import T17.InnerAccount

/-! # Matching the ordered force sum with the pair and triple corrections -/
namespace T17.Exterior
noncomputable section
open Finset T17.Inner

private theorem zero_column {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (i j : I) (b : Bool) : ∑ k, (if i = k then 0 else force Y i k j b) = 0 :=
  if hij : i = j then by simp [force, applyForce, hij]
  else
    have h := congrArg (multiplier i j b (gram Y i j) * ·) (project_zero ha hs hij)
    by simpa only [force, applyForce, exactFit, if_neg hij, mul_sum, mul_ite, mul_zero] using! h

private theorem zero_row {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (i : I) : ∑ k, (if i = k then 0 else accum (force Y) i k) = 0 :=
  have he : ∀ k, (if i = k then 0 else accum (force Y) i k) =
      ∑ j, ((if i = k then 0 else force Y i k j false) +
        (if i = k then 0 else force Y i k j true)) :=
    fun k => if h : i = k then by simp [h] else by simp [accum, h]
  by
    rw [sum_congr rfl (fun k _ => he k), sum_comm]
    exact sum_eq_zero fun j _ => by rw [sum_add_distrib, zero_column ha hs, zero_column ha hs, add_zero]

def sym (f : Products) (i j : I) := f i j + f j i

theorem pairs_sym (f : Products) : pairs (sym f) =
    ∑ i, ∑ j, if i = j then 0 else f i j :=
  let g := fun i j => if i = j then 0 else f i j
  have h : ∀ i j, i < j → sym f i j = g i j + g j i :=
    fun i j h => by simp [g, sym, h.ne, h.ne']
  have hd : ∑ i, g i i = 0 := by simp [g]
  have hx : pairs (sym f) = pairs (fun i j => g i j + g j i) :=
    le_antisymm (pairs_mono (fun _ _ hlt => (h _ _ hlt).le))
      (pairs_mono (fun _ _ hlt => (h _ _ hlt).ge))
  hx.trans (by simpa only [pairs, hd, zero_add] using (sum_diag_cross univ g).symm)

theorem zero_forces {Y : Config} (ha : admissible Y) (hs : stationary Y) :
    pairs (sym (accum (force Y))) = 0 :=
  (pairs_sym _).trans (sum_eq_zero fun i _ => zero_row ha hs i)

def mixed (Y : Config) (i k j : I) : ℝ := poly Y i k j false + poly Y i k j true

def diag (Y : Config) (i k : I) : ℝ := mixed Y i k k

def mixedPair (Y : Config) (i k j : I) : ℝ := mixed Y i k j + mixed Y k i j

private theorem accum_split (Y : Config) {i k : I} (_hik : i ≠ k) :
    accum (poly Y) i k = diag Y i k + shareSum (mixed Y) i k :=
  have h : ∀ j, mixed Y i k j =
      (if k = j then diag Y i k else 0) +
      (if i ≠ j ∧ k ≠ j then mixed Y i k j else 0) :=
    fun j => if hj : k = j then by simp [hj, diag]
      else if hi : i = j then by simp [hi, hj, mixed, poly, applyForce]
      else by simp [hi, hj]
  calc
    _ = ∑ j, ((if k = j then diag Y i k else 0) +
        (if i ≠ j ∧ k ≠ j then mixed Y i k j else 0)) := sum_congr rfl fun j _ => h j
    _ = _ := by simp [shareSum, sum_add_distrib]

theorem poly_split (Y : Config) :
    pairs (sym (accum (poly Y))) =
      pairs (sym (diag Y)) + triples (shares (mixedPair Y)) :=
  have h : ∀ i k, i < k →
      sym (accum (poly Y)) i k = sym (diag Y) i k + shareSum (mixedPair Y) i k :=
    fun i k hik => by
      rw [sym, accum_split Y hik.ne, accum_split Y hik.ne', sym]
      simp only [shareSum, mixedPair, ite_add_zero, sum_add_distrib, and_comm]
      ring
  have hz : pairs (sym (accum (poly Y))) =
      pairs (fun i k => sym (diag Y) i k + shareSum (mixedPair Y) i k) :=
    le_antisymm (pairs_mono fun _ _ he => (h _ _ he).le)
      (pairs_mono fun _ _ he => (h _ _ he).ge)
  by simpa only [pairs_add, share_identity] using hz

theorem exact_gap {Y : Config} (ha : admissible Y) :
    pairs (sqerr Y) = gapSq (gram Y) centers :=
  have h : ∀ i j, (if i = j then 0 else sqerr Y i j) = (gram Y i j - centers i j)^2 :=
    fun i j => if he : i = j then by simp [he, gram, ha.2, centers]
      else by simp only [centers, if_neg he, sqerr, cell]
  have hj : sym (sqerr Y) = fun i j => sqerr Y i j + sqerr Y i j :=
    funext fun i => funext fun j => congrArg (sqerr Y i j + ·) (sqerr_comm Y i j)
  have hs := pairs_sym (sqerr Y)
  by
    rw [hj, pairs_add] at hs
    simp only [h] at hs
    exact (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr ((mul_two _).trans hs)

theorem pairs_sub (f g : Products) :
    pairs (fun i j => f i j - g i j) = pairs f - pairs g := by
  simp only [pairs, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp

theorem pairs_scale (f : Products) (c : ℝ) :
    pairs (fun i j => f i j / c) = pairs f / c := by
  simp only [pairs, sum_div]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp

theorem pairs_constant_le {x : ℝ} (hx : 0 ≤ x) :
    pairs (fun _ _ => x) ≤ 289 * x :=
  calc
    _ ≤ ∑ _ : I, ∑ _ : I, x :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> first | exact hx | exact le_rfl
    _ = _ := by norm_num [← mul_assoc]

end
end T17.Exterior
