import T17.Stationary
import T17.Symmetry
import T17.HeightAdmissible

/-!
# A03, stationarity of the critical ring family
All first variations of the 17 rows are tangent. Equivariance under the
explicit order-twenty group reduces the force equations to three rows.
-/
noncomputable section
namespace T17.Pentagon

open DihedralGroup Finset Filter
open scoped RealInnerProductSpace Topology

variable {h : ℝ}

private theorem map_term (g : Iso) (x y : V) :
    g (forceTerm x y) = forceTerm (g x) (g y) := by
  rw [forceTerm, forceTerm, map_smul, map_sub, map_smul, ← g.map_sub x y,
    g.norm_map, g.inner_map_map]

private theorem map_force (hx : admissible (X h)) (u : Group5) {i j : Fin 17}
    (he : ρ u (X h i) = X h j) :
    ρ u (rowForce (X h) i) = rowForce (X h) j :=
  have hm (k : Fin 17) := maps_X h u (X h k) ⟨k, rfl⟩
  let σ : Fin 17 → Fin 17 := fun k => (hm k).choose
  have hs (k) : X h (σ k) = ρ u (X h k) := (hm k).choose_spec
  have hi : Function.Injective σ := fun k l hk =>
    hx.1 ((ρ u).injective ((hs k).symm.trans ((congrArg (X h) hk).trans (hs l))))
  let e := Equiv.ofBijective σ ⟨hi, Finite.injective_iff_surjective.mp hi⟩
  calc
    _ = ∑ k, ρ u (forceTerm (X h i) (X h k)) := map_sum _ _ _
    _ = ∑ k, forceTerm (X h j) (X h (e k)) := sum_congr rfl fun k _ =>
      by rw [map_term, he, show X h (e k) = _ from hs k]
    _ = _ := e.sum_comp (fun k => forceTerm (X h j) (X h k))

private def velocity (h : ℝ) : Config := fun j => deriv (fun t => X t j) h

private theorem dRad (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt rad (-h / rad h) h :=
  let hpos : 0 < 1 - h^2 := Real.sqrt_pos.mp (rad_pos hh)
  let d := (((hasDerivAt_id' h).fun_pow 2).const_sub 1).sqrt hpos.ne'
  d.congr_deriv (by simp [rad]; ring)

private theorem dOuter (hh : h ∈ Set.Ioo (0 : ℝ) 1) (b : Flip) (i : Idx) :
    HasDerivAt (fun t => X t (outer b i)) ((-h / rad h) • R i + sign b • P) h := by
  simpa only [X_outer, mul_one] using!
    ((dRad hh).smul_const (R i)).fun_add (((hasDerivAt_id' h).const_mul (sign b)).smul_const P)

private theorem dPole (h : ℝ) (b : Flip) :
    HasDerivAt (fun t => X t (pole b)) 0 h := by
  simpa only [X_pole] using! hasDerivAt_const h (sign b • P)

private theorem dMid (h : ℝ) (i : Idx) :
    HasDerivAt (fun t => X t (mid i)) 0 h := by
  simpa only [X_mid] using! hasDerivAt_const h (-R i)

private theorem dX (hh : h ∈ Set.Ioo (0 : ℝ) 1) (j : Fin 17) :
    HasDerivAt (fun t => X t j) (velocity h j) h := by
  rcases label_cases j with ⟨b,rfl⟩ | ⟨b,i,rfl⟩ | ⟨i,rfl⟩
  · exact (dPole h b).differentiableAt.hasDerivAt
  · exact (dOuter hh b i).differentiableAt.hasDerivAt
  · exact (dMid h i).differentiableAt.hasDerivAt

private theorem velocity_tangent (hh : h ∈ Set.Ioo (0 : ℝ) 1) (j : Fin 17) :
    ⟪X h j, velocity h j⟫ = 0 :=
  have hm : (fun t => ‖X t j‖ ^ 2) =ᶠ[𝓝 h] (fun _ => (1 : ℝ)) :=
    eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioo 0 1, Ioo_mem_nhds hh.1 hh.2, fun _ hx => by simp [X_norm hx]⟩
  have hd := (hasDerivAt_const h (1 : ℝ)).congr_of_eventuallyEq hm
  (mul_eq_zero.mp ((dX hh j).norm_sq.unique hd)).resolve_left two_ne_zero

private theorem outer_rotate (h : ℝ) (b : Flip) (i : Idx) :
    ρ (r i, b) (X h (outer 1 0)) = X h (outer b i) := by
  simp [X_outer, ρ_P, ρ_R, perm, smul_smul, mul_comm]

private theorem outer_velocity (hh : h ∈ Set.Ioo (0 : ℝ) 1) (b : Flip) (i : Idx) :
    ρ (r i, b) (velocity h (outer 1 0)) = velocity h (outer b i) := by
  simp [velocity, (dOuter hh 1 0).deriv, (dOuter hh b i).deriv, ρ_P, ρ_R, perm]

private theorem outer_force (hx : admissible (X h)) (b : Flip) (i : Idx) :
    ρ (r i, b) (rowForce (X h) (outer 1 0)) = rowForce (X h) (outer b i) :=
  map_force hx _ (outer_rotate h b i)

private theorem outer_pairing (hh : h ∈ Set.Ioo (0 : ℝ) 1) (hx : admissible (X h))
    (b : Flip) (i : Idx) :
    ⟪rowForce (X h) (outer b i), velocity h (outer b i)⟫ =
    ⟪rowForce (X h) (outer 1 0), velocity h (outer 1 0)⟫ := by
  rw [← outer_force hx b i, ← outer_velocity hh b i, LinearIsometryEquiv.inner_map_map]

private theorem only_one_value {f : Fin 17 → ℝ} {a : Fin 17} (hs : ∑ j, f j = 0)
    (hv : ∀ j, f j = 0 ∨ f j = f a) : f a = 0 :=
  have hq : ∑ j, f j ^ 2 = 0 :=
    calc
      _ = ∑ j, f a * f j :=
        sum_congr rfl fun j _ => (hv j).elim (fun he => by simp [he]) (fun he => by rw [he, sq])
      _ = _ := by rw [← mul_sum, hs, mul_zero]
  sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (f i))).mp hq a (mem_univ a))

/-- The ten outer meridian contributions are equal. All remaining terms vanish. -/
private theorem outer_critical (hc : critical h) (hx : admissible (X h)) :
    ⟪rowForce (X h) (outer 1 0), velocity h (outer 1 0)⟫ = 0 :=
  have hs := (hasDerivAt_energy (Z := X) hx (dX hc.1) (velocity_tangent hc.1)).unique hc.2
  only_one_value (f := fun j => ⟪rowForce (X h) j, velocity h j⟫) (a := outer 1 0) hs
    (fun j => by
      rcases label_cases j with ⟨b,rfl⟩ | ⟨b,i,rfl⟩ | ⟨i,rfl⟩
      · exact Or.inl (by simp [velocity, (dPole h b).deriv])
      · exact Or.inr (outer_pairing hc.1 hx b i)
      · exact Or.inl (by simp [velocity, (dMid h i).deriv]))

private theorem fixed_meridian {v : V} (he : ρ (sr 0, 1) v = v) : v 1 = 0 :=
  have ht : -(v 1) = v 1 := by
    simpa [dot, Y] using (show ⟪v, -Y⟫ = ⟪v, Y⟫ by
      simpa only [he, ρ_REF_Y] using (ρ (sr 0, 1)).inner_map_map v Y)
  by linarith

private theorem fixed_equator {v : V} (he : ρ (r 0, flip) v = v) : v 2 = 0 :=
  have ht : -(v 2) = v 2 := by
    simpa only [he, ρ_P, sign_flip, neg_one_smul, inner_neg_right, dot_P] using (ρ (r 0, flip)).inner_map_map v P
  by linarith

private theorem fixed_rotation {v : V} (he : ρ (r 1, 1) v = v) (hy : v 1 = 0) : v 0 = 0 :=
  have ht : v 0 * C 1 = v 0 := by
    simpa [dot, R, hy] using (show ⟪v, R 1⟫ = ⟪v, R 0⟫ by
      simpa [he, ρ_R, perm] using (ρ (r 1, 1)).inner_map_map v (R 0))
  (mul_eq_zero.mp (show v 0 * (C 1 - 1) = 0 by rw [mul_sub, ht, mul_one, sub_self])).resolve_right
    (by linarith [C_one_bounds.2])

private theorem zero_of_coord {v : V} (hx : v 0 = 0) (hy : v 1 = 0) (hz : v 2 = 0) :
    v = 0 := by
  simpa only [hx, hy, hz, zero_smul, zero_add] using decomp v

private theorem pole_zero (hx : admissible (X h)) : rowForce (X h) (pole 1) = 0 :=
  have hy := fixed_meridian (map_force hx (sr 0, 1) (i := pole 1) (j := pole 1)
    (by simp [X_pole, ρ_P]))
  have ha := fixed_rotation (map_force hx (r 1, 1) (i := pole 1) (j := pole 1)
    (by simp [X_pole, ρ_P])) hy
  have hz : (rowForce (X h) (pole 1)) 2 = 0 := by
    simpa [X_pole, dot, P] using rowForce_tangent hx (pole 1)
  zero_of_coord ha hy hz

private theorem mid_zero (hx : admissible (X h)) : rowForce (X h) (mid 0) = 0 :=
  have hy := fixed_meridian (map_force hx (sr 0, 1) (i := mid 0) (j := mid 0)
    (by simp [X_mid, ρ_R, perm]))
  have hz := fixed_equator (map_force hx (r 0, flip) (i := mid 0) (j := mid 0)
    (by simp only [X_mid, map_neg, ρ_R, perm, add_zero]))
  have ha : (rowForce (X h) (mid 0)) 0 = 0 := by
    simpa [X_mid, dot, R] using rowForce_tangent hx (mid 0)
  zero_of_coord ha hy hz

private theorem outer_zero (hc : critical h) (hx : admissible (X h)) :
    rowForce (X h) (outer 1 0) = 0 :=
  let v := rowForce (X h) (outer 1 0)
  have hy := fixed_meridian (map_force hx (sr 0, 1) (i := outer 1 0) (j := outer 1 0)
    (by simp [X_outer, ρ_R, ρ_P, perm]))
  have ht : rad h * v 0 + h * v 2 = 0 := by
    simpa [v, X_outer, dot, R, P] using rowForce_tangent hx (outer 1 0)
  have hv : v 0 * (-h / rad h) + v 2 = 0 := by
    simpa [v, velocity, (dOuter hc.1 1 0).deriv, dot, R, P] using outer_critical hc hx
  have hr := rad_pos hc.1
  have he : v 0 * (-h) + v 2 * rad h = 0 := by
    simpa only [add_mul, mul_assoc, div_mul_cancel₀ _ hr.ne', zero_mul] using
      congrArg (fun s => s * rad h) hv
  have hu : rad h ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (Real.sqrt_pos.mp hr).le
  have hx0 : v 0 = 0 := by linear_combination rad h * ht - h * he - v 0 * hu
  have hz0 : v 2 = 0 := by simpa only [hx0, zero_mul, zero_add] using hv
  zero_of_coord hx0 hy hz0

theorem row_zero (hc : critical h) (j : Fin 17) :
    rowForce (X h) j = 0 :=
  let hx := X_admissible hc.1
  by
    rcases label_cases j with ⟨b,rfl⟩ | ⟨b,i,rfl⟩ | ⟨i,rfl⟩
    · exact (map_force hx (r 0, b) (i := pole 1) (j := pole b)
        (by simp [X_pole, ρ_P])).symm.trans (by rw [pole_zero hx, map_zero])
    · exact (outer_force hx b i).symm.trans (by rw [outer_zero hc hx, map_zero])
    · exact (map_force hx (r i, 1) (i := mid 0) (j := mid i)
        (by simp only [X_mid, map_neg, ρ_R, perm, add_zero])).symm.trans
        (by rw [mid_zero hx, map_zero])

end T17.Pentagon

namespace T17

/-- At every critical height the trial configuration is stationary for all
tangent variations, including those that break pentagonal symmetry. -/
theorem stationary_X {h : ℝ} (hc : critical h) : stationary (X h) :=
  Pentagon.row_zero hc

end T17
