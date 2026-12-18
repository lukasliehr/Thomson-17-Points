import T17.AngleGap
import T17.Basic
import T17.PackedEnergy
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Azimuth coordinates with a unit vector as the polar axis. -/
namespace T17.Angle.Azimuth
open Real Submodule
open scoped RealInnerProductSpace
noncomputable section

def xy (x : V) : ℂ := ⟨x 0,x 1⟩

def pole : V := !₂[0,0,1]

theorem pole_unit : ‖pole‖ = 1 := by
  simp [pole, EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem z_coord (x : V) : ⟪pole,x⟫ = x 2 := by
  simp [pole, Packed.inner_xyz]

theorem radial {x : V} (hx : ‖x‖ = 1) : Complex.normSq (xy x) = 1-(x 2)^2 := by
  rw [Complex.normSq_apply, xy]
  exact show x 0*x 0 + x 1*x 1 = 1-(x 2)^2 by linarith only [Packed.unit_xyz hx]

theorem polar_product {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪x,y⟫ = prodAt (x 2) (y 2) ((xy x).arg - (xy y).arg) := by
  rw [Packed.inner_xyz, prodAt, ← radial hx, ← radial hy,
    Real.sqrt_mul (Complex.normSq_nonneg _), ← Complex.norm_def, ← Complex.norm_def, Real.cos_sub]
  rw [mul_add, mul_mul_mul_comm ‖xy x‖ ‖xy y‖, mul_mul_mul_comm ‖xy x‖ ‖xy y‖,
    Complex.norm_mul_cos_arg, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg,
    Complex.norm_mul_sin_arg]
  exact add_comm _ _

/-- Every point uses the same polar axis. The phase at the polar axis may
be arbitrary because its tangent radius vanishes. -/
theorem coordinates {z : V} (hz : ‖z‖ = 1) :
    ∃ φ : V → ℝ, ∀ x y : V, ‖x‖ = 1 → ‖y‖ = 1 →
      ⟪x,y⟫ = prodAt ⟪z,x⟫ ⟪z,y⟫ (φ x - φ y) := by
  let g := reflection (ℝ ∙ (z-pole))ᗮ
  exact
    have hg : g z = pole := reflection_sub (hz.trans pole_unit.symm)
    have h (x : V) : g x 2 = ⟪z,x⟫ :=
      (z_coord (g x)).symm.trans ((congrArg (fun y => ⟪y,g x⟫) hg.symm).trans
        (g.inner_map_map _ _))
    ⟨fun x => (xy (g x)).arg, fun x y hx hy => by
      simpa only [h, g.inner_map_map] using
        polar_product ((g.norm_map x).trans hx) ((g.norm_map y).trans hy)⟩

/-- Equality of phases, retaining both the cosine and the sign of the sine. -/
def Same (x y : ℝ) : Prop := cos x = cos y ∧ sin x = sin y

variable {x y z w p q r α β : ℝ}

theorem Same.add (h : Same x y) (g : Same z w) : Same (x+z) (y+w) := by
  simp only [Same, cos_add, sin_add, h.1, h.2, g.1, g.2, and_self]

theorem Same.neg (h : Same x y) : Same (-x) (-y) := by
  simp only [Same, cos_neg, sin_neg, h.1, h.2, and_self]

theorem Same.chain (h : Same (x-y) α) (g : Same (y-z) β) : Same (x-z) (α+β) := by
  simpa only [sub_add_sub_cancel] using h.add g

theorem prod_at_swap (p q α : ℝ) : prodAt p q α = prodAt q p α := by
  simp only [prodAt, mul_comm p q, mul_comm (1-p^2) (1-q^2)]

theorem prod_at_cos (p q : ℝ) (h : cos α = cos β) : prodAt p q α = prodAt p q β := by
  simp only [prodAt, h]

def delta (x y : ℝ) : ℝ := arccos (cos (x-y))

theorem delta_nonneg (x y : ℝ) : 0 ≤ delta x y := arccos_nonneg _
theorem delta_pi (x y : ℝ) : delta x y ≤ π := arccos_le_pi _
theorem cos_delta (x y : ℝ) : cos (delta x y) = cos (x-y) :=
  cos_arccos (neg_one_le_cos _) (cos_le_one _)

theorem sign_delta (x y : ℝ) : Same (x-y) (delta x y) ∨ Same (x-y) (-delta x y) := by
  have he : sin (x-y)^2 = sin (delta x y)^2 := by
    rw [sin_sq, sin_sq, cos_delta]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).imp
    (fun h => ⟨(cos_delta x y).symm,h⟩)
    (fun h => ⟨(cos_delta x y).symm.trans (cos_neg _).symm,h.trans (sin_neg _).symm⟩)

theorem cos_third : cos (2*π/3) = -(1/2) := by
  rw [show 2*π/3 = π-π/3 by ring, cos_pi_sub, cos_pi_div_three]

theorem radial_floor (hp : p ∈ Set.Icc a b) : 1-b^2 ≤ 1-p^2 :=
  sub_le_sub_left (pow_le_pow_left₀ ((show 0 ≤ a by norm_num [a]).trans hp.1) hp.2 2) _

theorem contact_cos (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b)
    (h : a ≤ prodAt p q α) : -(1/2) < cos α := by
  have hr : 1-b^2 ≤ √((1-p^2)*(1-q^2)) := Real.le_sqrt_of_sq_le
    ((sq _).le.trans (mul_le_mul (radial_floor hp) (radial_floor hq)
      (rad_pos b_mem).le (rad_pos hp).le))
  exact
    have hpq : p*q ≤ b*b := mul_le_mul hp.2 hq.2
      ((show 0 ≤ a by norm_num [a]).trans hq.1) (by norm_num [b])
    have h' : a ≤ p*q + √((1-p^2)*(1-q^2))*cos α := h
    have hb : b*b - (1-b^2)/2 < a := by norm_num [a,b]
    lt_of_mul_lt_mul_left (by linarith only [hr,hpq,h',hb]) (Real.sqrt_nonneg ((1-p^2)*(1-q^2)))

theorem contact_gap (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b)
    (ha : a ≤ prodAt p q (x-y)) : delta x y < 2*π / 3 :=
  lt_of_not_ge fun h =>
    (contact_cos hp hq ha).not_ge ((cos_delta x y).ge.trans
      ((Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (delta_pi x y) h).trans_eq cos_third))

/-- A contact gap cannot contain a third neighbour that misses an endpoint. -/
theorem no_middle (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) (hr : r ∈ Set.Icc a b)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : α + β ≤ π)
    (hne : prodAt p r α ≤ a) (hc : prodAt q r β ≤ b) :
    prodAt p q (α+β) < a := by
  have hm := hne.trans a_mem.2
  exact
    have hlt : (295 : ℝ) / 1000 < a := by norm_num [a]
    (le_total p q).elim
      (fun hpq => (one_common_of_gaps hp hq hr hpq hα hβ hs hm hc (Or.inl hne) rfl).1.trans hlt)
      (fun hqp => (one_common_of_gaps hq hp hr hqp hβ hα
        ((add_comm β α).le.trans hs) hc hm (Or.inr hne)
        ((prod_at_swap p q _).trans (congrArg (prodAt q p) (add_comm _ _)))).1.trans hlt)

/-- In an induced path of length two, the consecutive turns cannot have
opposite signs. This is purely metric and does not need a planar embedding. -/
theorem no_backtrack (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) (hr : r ∈ Set.Icc a b)
    (hα : α ∈ Set.Icc (0:ℝ) π) (hβ : β ∈ Set.Icc (0:ℝ) π)
    (hpq : prodAt p q α ∈ Set.Icc a b) (hqr : prodAt q r β ∈ Set.Icc a b)
    (hpr : prodAt p r (α-β) ≤ a) : False := by
  exact (le_total β α).elim
    (fun h => (no_middle hp hq hr (sub_nonneg.mpr h) hβ.1
      ((sub_add_cancel α β).le.trans hα.2) hpr hqr.2).not_ge
      (hpq.1.trans_eq (congrArg (prodAt p q) (sub_add_cancel α β)).symm))
    (fun h => (no_middle hr hq hp (sub_nonneg.mpr h) hα.1
      ((sub_add_cancel β α).le.trans hβ.2)
      ((prod_at_swap r p _).trans_le ((prod_at_cos p r ((congrArg cos (neg_sub α β)).symm.trans (cos_neg _))).trans_le hpr))
      ((prod_at_swap q p _).trans_le hpq.2)).not_ge
        (hqr.1.trans_eq ((prod_at_swap q r _).trans
          (congrArg (prodAt r q) (sub_add_cancel β α)).symm)))

theorem carry (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) (hr : r ∈ Set.Icc a b)
    (hpq : prodAt p q (x-y) ∈ Set.Icc a b)
    (hqr : prodAt q r (y-z) ∈ Set.Icc a b)
    (hpr : prodAt p r (x-z) ≤ a)
    (h : Same (x-y) (delta x y)) : Same (y-z) (delta y z) :=
  (sign_delta y z).resolve_right fun g =>
    no_backtrack hp hq hr ⟨delta_nonneg x y, delta_pi x y⟩ ⟨delta_nonneg y z, delta_pi y z⟩
      ((prod_at_cos p q (cos_delta x y)).symm ▸ hpq)
      ((prod_at_cos q r (cos_delta y z)).symm ▸ hqr)
      ((prod_at_cos p r (h.chain g).1.symm).trans_le hpr)

theorem delta_neg (x y : ℝ) : delta (-x) (-y) = delta x y := by
  simp only [delta, neg_sub_neg, ← neg_sub x y, cos_neg]

theorem prod_at_neg (p q x y : ℝ) :
    prodAt p q (-x - -y) = prodAt p q (x-y) := by
  simp only [prodAt, neg_sub_neg, ← neg_sub x y, cos_neg]

/-- The local numerical data of an induced six-cycle. -/
structure Hex (R φ : Fin 6 → ℝ) : Prop where
  domain : ∀ i, R i ∈ Set.Icc a b
  edge : ∀ i, prodAt (R i) (R (i+1)) (φ i - φ (i+1)) ∈ Set.Icc a b
  skip : ∀ i, prodAt (R i) (R (i+1+1)) (φ i - φ (i+1+1)) ≤ a

variable {R φ : Fin 6 → ℝ}

theorem Hex.reverse (g : Hex R φ) : Hex R (-φ) :=
  ⟨g.domain, (fun i => (prod_at_neg _ _ _ _).symm ▸ g.edge i),
    fun i => (prod_at_neg _ _ _ _).trans_le (g.skip i)⟩

def Forward (φ : Fin 6 → ℝ) (i : Fin 6) : Prop :=
  Same (φ i - φ (i+1)) (delta (φ i) (φ (i+1)))

theorem Hex.advance (g : Hex R φ) (i : Fin 6) (h : Forward φ i) : Forward φ (i+1) :=
  carry (g.domain i) (g.domain _) (g.domain _) (g.edge i) (g.edge _) (g.skip i) h

theorem start (φ : Fin 6 → ℝ) : Forward φ 0 ∨ Forward (-φ) 0 := by
  refine (sign_delta (φ 0) (φ 1)).imp id (fun h => ?_)
  exact show Same (-φ 0 - -φ 1) (delta (-φ 0) (-φ 1)) by
    simpa only [delta_neg, neg_sub_neg, neg_sub, neg_neg] using h.neg

def travel (x y z w : ℝ) : ℝ := delta x y + delta y z + delta z w

theorem travel_bound (g : Hex R φ) (i : Fin 6) :
    travel (φ i) (φ (i+1)) (φ (i+1+1)) (φ (i+1+1+1)) < 2*π :=
  have h (k : Fin 6) := contact_gap (g.domain k) (g.domain (k+1)) (g.edge k).1
  show delta (φ i) (φ (i+1)) + delta (φ (i+1)) (φ (i+1+1)) +
      delta (φ (i+1+1)) (φ (i+1+1+1)) < 2*π by
    linarith only [h i, h (i+1), h (i+1+1)]

/-- With total length strictly below 4π, two complementary chains cannot
both be longer than π. The equality case can use either chain. -/
theorem one_short {u v : ℝ} (hu : u < 2*π) (hv : v < 2*π) (h : cos (u+v) = 1) :
    u ≤ π ∨ v ≤ π :=
  or_iff_not_imp_left.mpr fun h₁ => le_of_not_gt fun h₂ =>
    have hg : 0 < u+v-2*π := by linarith only [lt_of_not_ge h₁, h₂]
    have hl : -(2*π) < u+v-2*π := by linarith only [pi_pos,hg]
    have hr : u+v-2*π < 2*π := by linarith only [hu,hv]
    hg.ne' ((cos_eq_one_iff_of_lt_of_lt hl hr).mp ((cos_sub_two_pi _).trans h))

structure Chain (φ : Fin 6 → ℝ) (i : Fin 6) : Prop where
  first : Forward φ i
  second : Forward φ (i+1)
  third : Forward φ (i+1+1)

theorem Chain.travel_eq {i : Fin 6} (h : Chain φ i) :
    Same (φ i - φ (i+1+1+1)) (travel (φ i) (φ (i+1)) (φ (i+1+1)) (φ (i+1+1+1))) :=
  Same.chain (Same.chain h.first h.second) h.third

def Short (φ : Fin 6 → ℝ) (i : Fin 6) : Prop :=
  Chain φ i ∧ travel (φ i) (φ (i+1)) (φ (i+1+1)) (φ (i+1+1+1)) ≤ π

theorem Hex.short (g : Hex R φ) (h₀ : Forward φ 0) : Short φ 0 ∨ Short φ 3 :=
  have h₁ : Forward φ 1 := g.advance 0 h₀
  have h₂ : Forward φ 2 := g.advance 1 h₁
  have h₃ : Forward φ 3 := g.advance 2 h₂
  have h₄ : Forward φ 4 := g.advance 3 h₃
  have h₅ : Forward φ 5 := g.advance 4 h₄
  have u : Chain φ 0 := ⟨h₀,h₁,h₂⟩
  have v : Chain φ 3 := ⟨h₃,h₄,h₅⟩
  have h := (u.travel_eq.chain v.travel_eq).1.symm.trans
    ((congrArg cos (sub_self (φ 0))).trans cos_zero)
  (one_short (travel_bound g 0) (travel_bound g 3) h).imp (And.intro u) (And.intro v)

theorem Hex.oriented (g : Hex R φ) :
    ∃ ψ, Hex R ψ ∧ (Short ψ 0 ∨ Short ψ 3) ∧
      ∀ i j, prodAt (R i) (R j) (ψ i-ψ j) = prodAt (R i) (R j) (φ i-φ j) :=
  (start φ).elim
    (fun h => ⟨φ, g, g.short h, fun _ _ => rfl⟩)
    (fun h => ⟨-φ, g.reverse, g.reverse.short h, fun _ _ => prod_at_neg _ _ _ _⟩)

end
end T17.Angle.Azimuth

#print axioms T17.Angle.Azimuth.coordinates
#print axioms T17.Angle.Azimuth.Hex.oriented
