import T17.SymmetryPentagon

/-! The faithful action of the order twenty group on three-space. -/

noncomputable section
open scoped RealInnerProductSpace
open DihedralGroup

namespace T17.Pentagon

abbrev Flip := Multiplicative (ZMod 2)

def sign (b : Flip) : ℝ := if b = 1 then 1 else -1
theorem sign_sq (b : Flip) : sign b ^ 2 = 1 := by unfold sign; split <;> norm_num
@[simp] theorem sign_one : sign 1 = 1 := by simp [sign]

def flip : Flip := Multiplicative.ofAdd 1
theorem flip_ne : flip ≠ 1 := by decide
@[simp] theorem sign_flip : sign flip = -1 := if_neg flip_ne

theorem flip_cases (b : Flip) : b = 1 ∨ b = flip :=
  (by decide : ∀ b : Multiplicative (ZMod 2), b = 1 ∨ b = flip) b

theorem sign_mul (b d : Flip) : sign (b * d) = sign b * sign d := by
  rcases flip_cases b with rfl | rfl <;> rcases flip_cases d with rfl | rfl <;>
    simp [show flip * flip = 1 by decide]

def lin (i : Idx) (m z : ℝ) : V →ₗ[ℝ] V where
  toFun x := !₂[C i * x 0 - S i * x 1, m * (S i * x 0 + C i * x 1), z * x 2]
  map_add' x y := by ext k; fin_cases k <;> simp <;> ring
  map_smul' a x := by ext k; fin_cases k <;> simp <;> ring

theorem lin_inner (i : Idx) {m z : ℝ} (hm : m^2 = 1) (hz : z^2 = 1) (x y : V) :
    ⟪lin i m z x, lin i m z y⟫ = ⟪x, y⟫ := by
  simp [dot, lin]
  linear_combination (x 0 * y 0 + x 1 * y 1) * cs_sq i +
    (S i * x 0 + C i * x 1) * (S i * y 0 + C i * y 1) * hm + x 2 * y 2 * hz

def orth (i : Idx) {m z : ℝ} (hm : m^2 = 1) (hz : z^2 = 1) : Iso :=
  let l := (lin i m z).isometryOfInner (lin_inner i hm hz)
  LinearIsometryEquiv.ofSurjective l
    ((LinearMap.injective_iff_surjective (f := l.toLinearMap)).mp l.injective)

theorem orth_app (i : Idx) {m z : ℝ} (hm : m^2 = 1) (hz : z^2 = 1) (x : V) :
    orth i hm hz x = lin i m z x := rfl

def act (u : Group5) : Iso :=
  match u.1 with
  | r i => orth i (m := 1) (by norm_num) (sign_sq u.2)
  | sr i => orth i (m := -1) (by norm_num) (sign_sq u.2)

def perm (d : DihedralGroup 5) (i : Idx) : Idx :=
  match d with
  | r k => k + i
  | sr k => -(k + i)

theorem perm_mul (d e : DihedralGroup 5) (i : Idx) :
    perm (d*e) i = perm d (perm e i) := by
  cases d <;> cases e <;> simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, perm] <;> abel

theorem act_P (u : Group5) : act u P = sign u.2 • P := by
  rcases u with ⟨d,b⟩; cases d <;> ext i <;> fin_cases i <;> simp [act, orth_app, lin, P]

theorem act_R (u : Group5) (i : Idx) : act u (R i) = R (perm u.1 i) := by
  rcases u with ⟨d,b⟩; cases d <;> ext k <;> fin_cases k <;>
    simp [act, orth_app, lin, R, perm, C_add, S_add, C_neg, S_neg] <;> ring

def ρ : Group5 →* Iso where
  toFun := act
  map_one' := iso_ext_R (by rw [act_P]; simp) (fun i => by
    rw [act_R]; change R (0 + i) = R i; simp)
  map_mul' u v := iso_ext_R
    (by change act (u * v) P = act u (act v P)
        rw [act_P, act_P, map_smul, act_P, Prod.snd_mul, sign_mul, smul_smul, mul_comm])
    (fun i => by change act (u * v) (R i) = act u (act v (R i))
                 rw [act_R, act_R, act_R, Prod.fst_mul, perm_mul])

theorem ρ_P (u : Group5) : ρ u P = sign u.2 • P := act_P u
theorem ρ_R (u : Group5) (i : Idx) : ρ u (R i) = R (perm u.1 i) := act_R u i

theorem ρ_REF_Y : ρ (sr 0, 1) Y = - Y := by
  change act (sr 0, 1) Y = -Y
  ext k; fin_cases k <;> simp [act, orth_app, lin, Y]

theorem ρ_injective : Function.Injective ρ :=
  (injective_iff_map_eq_one ρ).2 fun ⟨d,b⟩ h =>
    have hp : sign b = 1 := by
      simpa [P, h] using congrArg (fun v : V => v 2) (ρ_P (d,b)).symm
    have hm (i : Idx) : perm d i = i := R_injective (by rw [← ρ_R (d,b), h]; rfl)
    have hb : b = 1 := (flip_cases b).resolve_right (fun he => by rw [he,sign_flip] at hp; norm_num at hp)
    have hd : d = 1 := by
      cases d with
      | r k => exact (by rw [show k = 0 by simpa [perm] using hm 0, r_zero])
      | sr k =>
        have hk : k = 0 := by simpa [perm] using hm 0
        have hn : -(1 : Idx) = 1 := by simpa [perm, hk] using hm 1
        exact False.elim ((by decide : -(1 : Idx) ≠ 1) hn)
    Prod.ext hd hb


theorem residual (g : Iso) (hp : g P = P) (hx : g (R 0) = R 0) :
    g = 1 ∨ g = ρ (sr 0, 1) :=
  have hz : g Y 2 = 0 := by
    simpa [hp, Y] using g.inner_map_map Y P
  have hx' : g Y 0 = 0 := by
    simpa [dot, R, Y] using (show ⟪g Y, R 0⟫ = ⟪Y, R 0⟫ by rw [← hx, g.inner_map_map, hx])
  have hy : (g Y 1) ^ 2 = 1 := by
    have t := g.inner_map_map Y Y
    rw [dot, dot, hx', hz] at t
    simpa [pow_two, Y] using t
  have e : g Y = g Y 1 • Y := by simpa only [hx', hz, zero_smul, zero_add, add_zero] using decomp (g Y)
  (sq_eq_one_iff.mp hy).elim
    (fun h => Or.inl (iso_ext hp hx (by rw [e, h, one_smul]; rfl)))
    (fun h => Or.inr (iso_ext
      (by rw [hp, ρ_P]; simp)
      (by rw [hx, ρ_R]; simp [perm])
      (by rw [e, h, neg_one_smul, ρ_REF_Y])))

theorem in_range_ρ (g : Iso) (b : Flip) (i : Idx) (hp : g P = sign b • P)
    (hx : g (R 0) = R i) : g ∈ Set.range ρ :=
  let a : Group5 := (r i,b)
  let k := ρ a
  have kp : k P = g P := (ρ_P a).trans hp.symm
  have kx : k (R 0) = g (R 0) := by rw [hx]; simp [k, a, ρ_R, perm]
  have rp : (k⁻¹ * g) P = P := by
    change k.symm (g P) = P; rw [← kp, k.symm_apply_apply]
  have rx : (k⁻¹ * g) (R 0) = R 0 := by
    change k.symm (g (R 0)) = R 0; rw [← kx, k.symm_apply_apply]
  (residual _ rp rx).elim
    (fun h => ⟨a, (inv_mul_eq_one.mp h)⟩)
    (fun h => ⟨a * (sr 0, 1), by rw [map_mul, ← h]; exact mul_inv_cancel_left k g⟩)

end T17.Pentagon

