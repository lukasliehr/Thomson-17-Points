import T17.Labels
import T17.LinksSound
import Mathlib.Tactic.Linarith

/-! Section 7. Cauchy bounds from common contacts. -/
namespace T17.Labels
open scoped RealInnerProductSpace
noncomputable section

theorem cs_bound {x y z : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {L D : ℝ}
    (hl : 0 ≤ L) (hd : 0 < D) (hu : L ≤ ⟪x + y, z⟫) (hz : ‖z‖ ^ 2 ≤ D) :
    L ^ 2 / (2 * D) - 1 ≤ ⟪x,y⟫ :=
  have h1 : L ≤ ‖x+y‖ * ‖z‖ := hu.trans (real_inner_le_norm _ _)
  have h2 := pow_le_pow_left₀ hl h1 2
  have h3 : L ^ 2 ≤ ‖x+y‖ ^ 2 * D :=
    h2.trans ((mul_pow _ _ _).le.trans (mul_le_mul_of_nonneg_left hz (sq_nonneg _)))
  have h4 : ‖x+y‖ ^ 2 = 1 + 2 * ⟪x,y⟫ + 1 := by
    simpa only [hx, hy, one_pow] using norm_add_sq_real x y
  sub_le_iff_le_add.mpr ((div_le_iff₀ (mul_pos (by norm_num) hd)).mpr
    (by nlinarith only [h3, congrArg (fun t => t * D) h4]))

theorem one_neighbor {x y u : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hu : ‖u‖ = 1)
    (hx' : 33 / 100 ≤ ⟪x,u⟫) (hy' : 33 / 100 ≤ ⟪y,u⟫) :
    -7822 / 10000 ≤ ⟪x,y⟫ :=
  have h1 : 66 / 100 ≤ ⟪x+y,u⟫ := by
    linarith only [hx',hy',show ⟪x+y,u⟫ = ⟪x,u⟫ + ⟪y,u⟫ from inner_add_left x y u]
  le_trans (by norm_num)
    (cs_bound hx hy (by norm_num) (by norm_num : (0:ℝ) < 1) h1 (by simp [hu]))

theorem two_neighbors {x y u v : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hc : ⟪u,v⟫ ≤ 734 / 1000)
    (hx1 : 33 / 100 ≤ ⟪x,u⟫) (hy1 : 33 / 100 ≤ ⟪y,u⟫)
    (hx2 : 33 / 100 ≤ ⟪x,v⟫) (hy2 : 33 / 100 ≤ ⟪y,v⟫) :
    -1082 / 1445 ≤ ⟪x,y⟫ :=
  have h1 : 132 / 100 ≤ ⟪x+y,u+v⟫ := by
    simp only [inner_add_left,inner_add_right]
    linarith only [hx1,hx2,hy1,hy2]
  have h2 : ‖u+v‖ ^ 2 ≤ (3468:ℝ) / 1000 := by
    nlinarith only [hc,norm_add_sq_real u v,hu,hv]
  le_trans (by norm_num)
    (cs_bound hx hy (by norm_num) (by norm_num) h1 h2)

end
end T17.Labels

