import T17.RankScheme

/-! Transfer the signed approximation errors to all six ordered terms
of a triple, then collect them as a single comparison. -/

noncomputable section
namespace T17.Rank.Scheme

open T17.Inner Labels

def prepared (D : Scheme) : Prop := ∀ e, Radial.certified e (D.a e)

variable {D : Scheme} {Y : Config} {q : ℕ}

structure Inputs (D : Scheme) (q : ℕ) (Y : Config) : Prop where
  checks : D.prepared
  graph : contactGraph Y q
  adm : admissible Y
  cap : ∀ i j, i ≠ j → gram Y i j ≤ 0.734

theorem Inputs.radial (h : D.Inputs q Y) {i j : Label} (hij : i ≠ j) :
    Radial.Valid (D.a (edge q i j)) ‖Y i - Y j‖ (gram Y i j) :=
  let ⟨hc,he⟩ := chord_of h.adm h.graph h.cap hij
  Radial.sound (h.checks _) hc he

theorem Inputs.pair (h : D.Inputs q Y) : (D.model q Y).pairClaim Y :=
  fun _ _ hij => (h.radial hij.ne).cost

private theorem force_error {u x y x' y' b e : ℝ}
    (hu : |u| ≤ 1) (hx : |x| ≤ b) (hy : |y - y'| ≤ e)
    (he : x' = x * (y' * u)) : u*x*y - b*e ≤ x' :=
  have h1 : |u*x| ≤ b := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hu (abs_nonneg x)).trans
      ((one_mul _).trans_le hx)
  have h2 : |u*x*(y-y')| ≤ b*e := by
    rw [abs_mul]
    exact mul_le_mul h1 hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  by linarith only [he, (abs_le.mp h2).2]

theorem Inputs.corner (h : D.Inputs q Y) {i j k : Label} (hij : i ≠ j) (hik : i ≠ k) :
    (D.model q Y).mixed Y i j k ≤ D.term (side q Y i j) (side q Y i k) (side q Y j k) :=
  have ht : D.correction (side q Y i j) (side q Y i k) (side q Y j k) ≤
      mixedForce Y (D.weights q Y) i j k :=
    force_error (mixed_abs h.adm i j k) (h.radial hij).amplitude
      (h.radial hik).error (mixed_eq Y (D.weights q Y) hij)
  by
    simp only [Model.mixed, model, Pi.sub_apply, D.root q Y i j k hij hik, term]
    exact sub_le_sub_left ht _

theorem Inputs.mixed_bound (h : D.Inputs q Y) {i j k : Label}
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    rootMixed ((D.model q Y).mixed Y) i j k ≤ D.mixed (side q Y i j) (side q Y i k) (side q Y j k) :=
  have h1 := h.corner a b
  have h2 := h.corner b a
  have h3 := h.corner a.symm c
  have h4 := h.corner c a.symm
  have h5 := h.corner b.symm c.symm
  have h6 := h.corner c.symm b.symm
  by
    simp only [side_swap q Y j i, side_swap q Y k i, side_swap q Y k j] at h2 h3 h4 h5 h6
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5) h6

theorem Inputs.complete (h : D.Inputs q Y) (hv : ValidCounts q)
    (hP : ∀ i j k, i < j → j < k →
      0 ≤ D.slack (side q Y i j) (side q Y i k) (side q Y j k)) :
    (D.model q Y).tripleClaim Y D.s q := by
  intro i j k hij hjk
  have hik := hij.trans hjk
  have ht := hP i j k hij hjk
  have hm := h.mixed_bound hij.ne hik.ne hjk.ne
  simp only [shares, D.pair_eq q Y h.adm i j hij.ne, D.pair_eq q Y h.adm i k hik.ne,
    D.pair_eq q Y h.adm j k hjk.ne, side_bonus _ hv hij, side_bonus _ hv hik, side_bonus _ hv hjk,
    side_swap q Y j i, side_swap q Y k i, side_swap q Y k j]
  unfold slack at ht
  rw [show (D.model q Y).c = D.c from rfl]
  linarith only [ht,hm]

end T17.Rank.Scheme

