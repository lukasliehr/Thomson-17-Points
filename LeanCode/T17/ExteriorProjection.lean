import T17.ExteriorData
import T17.Stationary

/-! # Fit estimates on point configurations and the projected equations -/
namespace T17.Exterior

noncomputable section
open scoped RealInnerProductSpace
open Finset

def r (Y : Config) (i j : Fin 17) := ‖Y i - Y j‖

theorem chord_pos {Y : Config} (ha : admissible Y) {i j : Fin 17} (hne : i ≠ j) :
    0 < r Y i j := norm_pos_iff.mpr (sub_ne_zero.mpr (ha.1.ne hne))

theorem chord_eq {Y : Config} (ha : admissible Y) (i j : Fin 17) :
    gram Y i j = 1 - (r Y i j)^2 / 2 := by
  rw [r, norm_sub_sq_real, ha.2, ha.2, gram]
  ring

private theorem fit_apply (q : Fin 14) (b : Bool) (m : Mode) {t z : ℝ} (hz : 0 < z)
    (ht : t = 1 - z^2 / 2) (hb : t ∈ Set.Icc (box q).lower (box q).upper) :
    |(fit q b m).value z - m.target t z| ≤
      tiny + (fit q b m).beta * (t - (box q).center)^2 :=
  let w := witness q b m
  let x := box q
  have h : w.check x m = true := fits_verified q b m
  have hl : (x.lo : ℝ) / 1445000 ≤ t := hb.1
  have hu : t ≤ (x.hi : ℝ) / 1445000 := hb.2
  have hc := Bool.and_eq_true_iff.mp h
  have hc' := Bool.and_eq_true_iff.mp hc.1
  have hm := Bool.and_eq_true_iff.mp hc'.1
  have hm' := Bool.and_eq_true_iff.mp hm.1
  have h₁ : (w.a.lo : ℝ)^2 * 1445000 ≤ (2890000 - 2*x.hi) * 2^120 := by
    exact_mod_cast of_decide_eq_true hc'.2
  have h₂ : (2890000 - 2*(x.lo : ℝ)) * 2^120 ≤ (w.a.hi : ℝ)^2 * 1445000 := by
    exact_mod_cast of_decide_eq_true hc.2
  have hle : w.a.lo / (2:ℝ)^60 ≤ z :=
    le_of_sq_le_sq (by linarith only [hu, ht, h₁]) hz.le
  have hge : z ≤ w.a.hi / (2:ℝ)^60 :=
    le_of_sq_le_sq (by linarith only [hl, ht, h₂]) (by positivity)
  have he := w.a.sound hm'.1 hz ht hle hge
  by
    change |w.a.value z - m.target t z| ≤ tiny + w.a.beta * (t - x.center)^2
    simpa only [of_decide_eq_true hm'.2, Fit.center, of_decide_eq_true hm.2, Box.center] using he

theorem fit_bound {Y : Config} (ha : admissible Y) (hb : boxes Y)
    {i k : Fin 17} (hik : i ≠ k) (b : Bool) (m : Mode) :
    |(fit (orbit i k) b m).value (r Y i k) - m.target (gram Y i k) (r Y i k)| ≤
      tiny + (fit (orbit i k) b m).beta * (gram Y i k - (box (orbit i k)).center)^2 :=
  fit_apply _ _ _ (chord_pos ha hik) (chord_eq ha _ _) (hb i k hik)

def project (s v : ℝ) (diag : Bool) (a : Mode → ℝ) : ℝ :=
  if diag then a .d else (v-s) * a .p + (s/2) * a .f

private theorem projection_aux {r : ℝ} (hr : 0 < r) (s v : ℝ) :
    (v-s) * (r⁻¹)^3 + (s/2) * r⁻¹ =
      (r⁻¹)^3 * (v - s * (1 - r^2 / 2)) := by
  field_simp
  ring

theorem project_true {Y : Config} (ha : admissible Y) {i j k : Fin 17}
    (hij : i ≠ j) (hik : i ≠ k) :
    project (gram Y i j) (gram Y j k) (k == j)
      (fun m => m.target (gram Y i k) (r Y i k)) =
      (r Y i k)⁻¹^3 * tangentProduct Y i j k :=
  if e : k = j then
    by simpa only [e, project, beq_self_eq_true, if_true, Mode.target, r, gram]
      using (force_diag ha hij).symm
  else
    by simpa only [project, beq_eq_false_iff_ne.mpr e, Bool.false_eq_true, if_false,
      Mode.target, tangentProduct, ← chord_eq ha i k, gram]
      using projection_aux (chord_pos ha hik) (gram Y i j) (gram Y j k)
/-- The projected equation in the exact radial basis used by the force fits. -/
theorem project_zero {Y : Config} (ha : admissible Y) (hs : stationary Y)
    {i j : Fin 17} (hij : i ≠ j) :
    ∑ k, (if i = k then 0 else
      project (gram Y i j) (gram Y j k) (k == j)
        (fun m => m.target (gram Y i k) (r Y i k))) = 0 :=
  let f := fun k => (r Y i k)⁻¹^3 * tangentProduct Y i j k
  have hz : ∑ k, f k = 0 := by
    simpa [f, r] using directed_force hs i j
  (sum_congr rfl fun k _ => if e : i = k then by simp [e, r] else
    (if_neg e).trans (project_true ha hij e)).trans hz

end
end T17.Exterior
