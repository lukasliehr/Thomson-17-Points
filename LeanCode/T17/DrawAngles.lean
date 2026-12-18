import T17.DrawRay
import T17.ScreenDomainTurns
import Mathlib.Tactic.Module

noncomputable section
namespace T17.Draw
open T17.Drawing T17.Counts T17.Screen5 T17.Angle T17.Angle.Azimuth Real Submodule
open scoped RealInnerProductSpace

def east : V := !₂[1,0,0]
def north : V := !₂[0,1,0]

theorem by_axes (u : V) : u = u 0 • east + u 1 • north + u 2 • pole := by
  ext i
  fin_cases i <;> simp [east,north,pole]

theorem detGram (x y z : V) : vol x y z ^ 2 =
    ⟪x,x⟫ * ⟪y,y⟫ * ⟪z,z⟫ + 2 * ⟪x,y⟫ * ⟪x,z⟫ * ⟪y,z⟫ -
    ⟪x,x⟫ * ⟪y,z⟫^2 - ⟪y,y⟫*⟪x,z⟫^2 - ⟪z,z⟫*⟪x,y⟫^2 := by
  simp only [Packed.inner_xyz,vol]
  ring

theorem nonzero_det (g : V ≃ₗᵢ[ℝ] V) : vol (g pole) (g east) (g north) ≠ 0 := by
  have h := detGram (g pole) (g east) (g north)
  simp only [g.inner_map_map] at h
  exact fun he =>
    have h' : (0:ℝ)^2 = 1 * 1 * 1 + 2 * 0 * 0 * 0 - 1 * 0^2 - 1 * 0^2 - 1 * 0^2 := by
      rw [he] at h
      simpa [Packed.inner_xyz,pole,east,north,EuclideanSpace.norm_eq,
        Fin.sum_univ_three] using! h
    by norm_num at h'

theorem det_axes (z a b : V) (p q r s t u : ℝ) :
    vol z (p•a+q•b+r•z) (s•a+t•b+u•z) = vol z a b * (p*t-q*s) := by
  simp [vol]
  ring

theorem det_iso (g : V ≃ₗᵢ[ℝ] V) (x y : V) :
    vol (g pole) (g x) (g y) =
      vol (g pole) (g east) (g north) * (x 0*y 1-x 1*y 0) := by
  have hx : g x = x 0 • g east + x 1 • g north + x 2 • g pole := by
    simpa only [map_add,map_smul] using congrArg g (by_axes x)
  exact
    have hy : g y = y 0 • g east + y 1 • g north + y 2 • g pole := by
      simpa only [map_add,map_smul] using congrArg g (by_axes y)
    by rw [hx,hy,det_axes]

theorem phase_sin (x y : V) :
    ‖xy x‖ * ‖xy y‖ * sin ((xy y).arg - (xy x).arg) = x 0*y 1 - x 1*y 0 := by
  rw [Real.sin_sub, mul_sub]
  rw [mul_comm (sin _),mul_comm (cos (xy y).arg),
    mul_mul_mul_comm ‖xy x‖ ‖xy y‖, mul_mul_mul_comm ‖xy x‖ ‖xy y‖,
    Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg,Complex.norm_mul_sin_arg,
    Complex.norm_mul_cos_arg]
  rfl

structure Chart (Y : Config) (c : L) where
  angle : L → ℝ
  project : ∀ i j, gram Y i j =
    prodAt (gram Y i c) (gram Y j c) (angle i - angle j)
  direction : ∀ i j, Adj Y c i → Adj Y c j →
    0 < sin (angle j - angle i) → 0 < vol (Y c) (Y i) (Y j)

theorem raw_axes {Y : Config} (ha : admissible Y) (hc : Crossing.Separated Y)
    {c : L} (g : V ≃ₗᵢ[ℝ] V) (hg : g (Y c) = pole) :
    (∀ i, g (Y i) 2 = gram Y i c) ∧
    (∀ i, Adj Y c i → 0 < ‖xy (g (Y i))‖) := by
  have h (i) : g (Y i) 2 = gram Y i c :=
    (z_coord _).symm.trans (by rw [← hg,g.inner_map_map,gram,real_inner_comm])
  exact ⟨h,fun i hi =>
    norm_pos_iff.mpr (Complex.normSq_pos.mp
      (by rw [radial ((g.norm_map _).trans (ha.2 i)), h i]; nlinarith [hc _ _ (adj_ne hi).symm,adj_bound (back hi)]))⟩

theorem det_phase {Y : Config} {c : L} (g : V ≃ₗᵢ[ℝ] V) (hg : g (Y c) = pole) (i j : L) :
    vol (Y c) (Y i) (Y j) =
    vol (g.symm pole) (g.symm east) (g.symm north) *
      (‖xy (g (Y i))‖ * ‖xy (g (Y j))‖ *
        sin ((xy (g (Y j))).arg - (xy (g (Y i))).arg)) := by
  rw [phase_sin,← det_iso,← hg,g.symm_apply_apply,g.symm_apply_apply,g.symm_apply_apply]

theorem mkChart {Y : Config} (ha : admissible Y) (hc : Crossing.Separated Y)
    (c : L) : Nonempty (Chart Y c) := by
  let g := reflection (ℝ ∙ (Y c-pole))ᗮ
  have hg : g (Y c) = pole := reflection_sub ((ha.2 c).trans pole_unit.symm)
  exact
    let φ := fun i => (xy (g (Y i))).arg
    let ⟨hz,hr⟩ := raw_axes ha hc g hg
    have h (i j) : gram Y i j = prodAt (gram Y i c) (gram Y j c) (φ i-φ j) := by
      simpa only [hz,g.inner_map_map,gram,φ] using
        polar_product ((g.norm_map _).trans (ha.2 i)) ((g.norm_map _).trans (ha.2 j))
    (lt_or_gt_of_ne (nonzero_det g.symm)).elim
      (fun hneg => ⟨⟨fun i => -φ i,fun i j => by rw [h i j,prod_at_neg],
        fun i j hi hj he => by
          rw [det_phase g hg]
          exact mul_pos_of_neg_of_neg hneg (mul_neg_of_pos_of_neg (mul_pos (hr i hi) (hr j hj))
            (by rw [show -φ j - -φ i = -(φ j-φ i) by ring, Real.sin_neg] at he; exact neg_pos.mp he))⟩⟩)
      (fun hpos => ⟨⟨φ,h,fun i j hi hj he =>
        lt_of_lt_of_eq (mul_pos hpos (mul_pos (mul_pos (hr i hi) (hr j hj)) he))
          (det_phase g hg i j).symm⟩⟩)


theorem positive_of_sin (x y : ℝ) (h : 0 ≤ sin (x-y)) : Screen5.positive x y := by
  rcases sign_delta x y with he|he
  · exact he
  · have hm := sin_nonneg_of_mem_Icc (show delta x y ∈ Set.Icc 0 π from
      ⟨delta_nonneg x y,delta_pi x y⟩)
    exact ⟨(cos_delta x y).symm,by linarith only [hm,h,he.2,Real.sin_neg (delta x y)]⟩

theorem three_angles {x y z : ℝ} (hx : Screen5.positive x y)
    (hy : Screen5.positive y z) (hz : Screen5.positive x z)
    (hg : cos (x-z) < 1) : delta x y + delta z y = delta x z := by
  have he := Same.chain hx hy
  have hlt : delta x y + delta y z < 2*π :=
    lt_of_not_ge fun h =>
      hg.not_ge ((show cos (x-z) = 1 by
        rw [he.1,show delta x y + delta y z = 2*π from
          by linarith [delta_pi x y,delta_pi y z],cos_two_pi]).ge)
  exact
    have hm : delta x y + delta y z ≤ π :=
      le_of_not_gt fun h =>
        have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt)
          (by linarith : 2*π - (delta x y + delta y z) < π)
        have hh := sin_nonneg_of_mem_Icc (show delta x z ∈ Set.Icc 0 π from
          ⟨delta_nonneg x z,delta_pi x z⟩)
        by rw [Real.sin_two_pi_sub] at hs; linarith only [he.2,hz.2,hs,hh]
    by
      rw [delta_swap z y]
      exact (Real.arccos_cos (add_nonneg (delta_nonneg x y) (delta_nonneg y z)) hm).symm.trans
        (congrArg Real.arccos he.1.symm)

theorem Chart.directed {Y : Config} {c : L} (φ : Chart Y c) (s : Seed Y)
    {i j : L} (hi : Adj Y c i) (hj : Adj Y c j) (hne : i ≠ j)
    (ho : s.orient c j i) : Screen5.positive (φ.angle i) (φ.angle j) := by
  refine positive_of_sin _ _ (le_of_not_gt fun h => ?_)
  exact
    have hg : 0 < sin (φ.angle j - φ.angle i) := by
      rw [← neg_sub, Real.sin_neg]; exact neg_pos.mpr h
    have he := (s.orient_pos _ _ _).mpr (s.keeps _ _ _ (φ.direction i j hi hj hg))
    by rw [s.orient_swap (adj_ne hj) (adj_ne hi) hne.symm,ho] at he; contradiction

theorem Chart.cos_gap {Y : Config} {c : L} (φ : Chart Y c) (hc : Crossing.Separated Y)
    {i j : L} (hi : Adj Y i c) (hj : Adj Y j c) (hne : i ≠ j) :
    cos (φ.angle i - φ.angle j) < 1 := by
  have ht (i : L) (h : Adj Y i c) : gram Y i c ∈ Set.Icc Angle.a Angle.b :=
    ⟨(show Angle.a = 0.33 by norm_num [Angle.a]).le.trans (adj_bound h),
      (hc _ _ (adj_ne h)).trans_eq (by norm_num [Angle.b])⟩
  exact (cos_le_of_product (ht _ hi) (ht _ hj)
    ((φ.project i j).ge.trans ((hc i j hne).trans_eq (by norm_num [Angle.b])))).trans_lt
      (by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt L_mem.1.le L_mem.2)
end T17.Draw
