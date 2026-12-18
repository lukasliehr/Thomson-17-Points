import T17.Angle

/-! Link geometry underlying C07 and the one-neighbour estimate. -/

namespace T17.Angle
open Real
noncomputable section

private def gap (p q : ℝ) : ℝ := L*(1-p^2)*(1-q^2) - (b-p*q)^2

/-- Interpolation in one variable. The excess over the endpoint secant is positive. -/
private theorem gap_secant {p q : ℝ} (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b)
    (ha : 0 ≤ gap a q) (hb : 0 ≤ gap b q) : 0 ≤ gap p q := by
  have hba : 0 < b-a := by norm_num [a,b]
  have hterm := mul_nonneg (mul_nonneg
    (mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)) hba.le)
    (add_nonneg (mul_nonneg L_mem.1.le (rad_pos hq).le) (sq_nonneg q))
  apply le_of_mul_le_mul_left _ hba
  unfold gap at ha hb ⊢
  linarith only [hterm, mul_nonneg (sub_nonneg.mpr hp.2) ha,
    mul_nonneg (sub_nonneg.mpr hp.1) hb]

private theorem gap_symm (p q : ℝ) : gap p q = gap q p := by
  unfold gap
  ring

theorem a_mem : a ∈ Set.Icc a b := ⟨le_rfl, by norm_num [a,b]⟩
theorem b_mem : b ∈ Set.Icc a b := ⟨a_mem.2, le_rfl⟩

/-- The four endpoint comparisons extend uniformly to the entire closed square. -/
theorem corner_max_sq {p q : ℝ} (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) :
    (b-p*q)^2 ≤ L*(1-p^2)*(1-q^2) := by
  refine sub_nonneg.mp (gap_secant hp hq ?_ ?_)
  all_goals rw [gap_symm]
  all_goals refine gap_secant hq ?_ ?_ ?_
  all_goals norm_num [gap, L, a, b, Set.mem_Icc]

/-- Product formula for unit vectors at radial product coordinates p and q. -/
def prodAt (p q θ : ℝ) : ℝ := p*q + √((1-p^2)*(1-q^2))*cos θ

private theorem rad2_pos {p q : ℝ} (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) :
    0 < (1-p^2)*(1-q^2) := mul_pos (rad_pos hp) (rad_pos hq)

theorem cos_le_of_product {p q θ : ℝ} (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b)
    (ht : prodAt p q θ ≤ b) : cos θ ≤ √L := by
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (rad2_pos hp hq))
  refine (le_sub_iff_add_le'.mpr ht).trans ?_
  rw [mul_comm _ (√L), ← Real.sqrt_mul L_mem.1.le, ← mul_assoc]
  exact Real.le_sqrt_of_sq_le (corner_max_sq hp hq)

theorem D_anti {p q : ℝ} (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b)
    (hpq : p ≤ q) : D q ≤ D p := by
  have den {x : ℝ} (hx : x ∈ Set.Icc a b) : 0 < (1+x)*(1-a^2) :=
    mul_pos (by linarith only [show 33/100 ≤ x from hx.1]) (rad_pos a_mem)
  rw [D, D, div_le_div_iff₀ (den hq) (den hp), a]
  linarith only [hpq]

private theorem nonedge_sq {q r : ℝ} (hr : r ∈ Set.Icc a b) :
    (a/(1-a)*(1-q)*(1-r))^2 ≤ (a^2/(1-a^2))*(1-q)^2*(1-r^2) := by
  have hc : 0 ≤ (1-q)^2*((r-33/100)*(1-r)) := mul_nonneg (sq_nonneg _)
    (mul_nonneg (sub_nonneg.mpr hr.1) (by linarith only [show r ≤ 734/1000 from hr.2]))
  unfold a
  linarith only [hc]

private theorem nonedge_num {q r : ℝ} (hq : q ∈ Set.Icc a b) (hr : r ∈ Set.Icc a b) :
    a-q*r ≤ √((1-q^2)*(1-r^2)) * √(D q) := by
  have hrq : a-q*r ≤ a/(1-a)*(1-q)*(1-r) :=
    show 33/100-q*r ≤ 33/100/(1-33/100)*(1-q)*(1-r) by
      linarith only [show 0 ≤ (q-33/100)*(r-33/100) from
        mul_nonneg (sub_nonneg.mpr hq.1) (sub_nonneg.mpr hr.1)]
  refine hrq.trans ?_
  rw [← Real.sqrt_mul (rad2_pos hq hr).le, mul_right_comm (1-q^2), D_id hq]
  exact Real.le_sqrt_of_sq_le (nonedge_sq hr)

/-- Uniform nonedge cosine bound, allowing either endpoint of the shorter arc. -/
theorem nonedge_cos {p q r θ : ℝ} (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b)
    (hr : r ∈ Set.Icc a b) (hpq : p ≤ q) (ht : prodAt q r θ ≤ a) : cos θ ≤ √(D p) :=
  le_trans (le_of_mul_le_mul_left
    ((le_sub_iff_add_le'.mpr ht).trans (nonedge_num hq hr)) (Real.sqrt_pos.mpr (rad2_pos hq hr)))
    (Real.sqrt_le_sqrt (D_anti hp hq hpq))

/-- Add two certified cosine bounds on a short arc. Negative upper bounds are allowed. -/
theorem cos_add_le {α β c d : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hπ : α+β ≤ π)
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) (hd : d ∈ Set.Icc (-1 : ℝ) 1)
    (hl : cos α ≤ c) (hr : cos β ≤ d) :
    cos (α+β) ≤ c*d - √(1-c^2)*√(1-d^2) := by
  have h1 : arccos c ≤ α := (Real.arccos_le_arccos hl).trans_eq
    (Real.arccos_cos hα (by linarith only [hπ,hβ]))
  have h2 : arccos d ≤ β := (Real.arccos_le_arccos hr).trans_eq
    (Real.arccos_cos hβ (by linarith only [hπ,hα]))
  simpa only [Real.cos_add (arccos c), Real.cos_arccos hc.1 hc.2,
    Real.cos_arccos hd.1 hd.2, Real.sin_arccos] using
    Real.cos_le_cos_of_nonneg_of_le_pi (add_nonneg (arccos_nonneg c) (arccos_nonneg d))
      hπ (add_le_add h1 h2)

private theorem sqrt_mem {x : ℝ} (hx : x ≤ 1) : √x ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_trans (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_le_one.mpr hx⟩

theorem cos_D_L {p α β : ℝ} (hp : p ∈ Set.Icc a b)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hπ : α+β ≤ π)
    (h1 : cos α ≤ √(D p)) (h2 : cos β ≤ √L) :
    cos (α+β) ≤ √(D p * L) - √((1-D p)*(1-L)) := by
  have hd := D_mem hp
  simpa only [Real.sq_sqrt hd.1, Real.sq_sqrt L_mem.1.le, Real.sqrt_mul hd.1,
    Real.sqrt_mul (sub_nonneg.mpr hd.2)] using
    cos_add_le hα hβ hπ (sqrt_mem hd.2) (sqrt_mem L_mem.2.le) h1 h2

/-- The single intervening point may be nonadjacent to either endpoint.
The smaller of the two radial products is p. -/
theorem one_common_of_gaps {p q r α β t : ℝ}
    (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) (hr : r ∈ Set.Icc a b)
    (hpq : p ≤ q) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hπ : α+β ≤ π)
    (hpr : prodAt p r α ≤ b) (hqr : prodAt q r β ≤ b)
    (hn : prodAt p r α ≤ a ∨ prodAt q r β ≤ a)
    (ht : t = prodAt p q (α+β)) :
    t < 295/1000 ∧ (1/4 ≤ t → t + 1172/1000 < p+q) := by
  refine one_common hp hq hpq (ht.le.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) _))
  exact hn.elim
    (fun h => cos_D_L hp hα hβ hπ (nonedge_cos hp hp hr le_rfl h) (cos_le_of_product hq hr hqr))
    (fun h => by
      simpa only [add_comm β α] using cos_D_L hp hβ hα
        ((add_comm β α).le.trans hπ) (nonedge_cos hp hq hr hpq h) (cos_le_of_product hp hr hpr))

def beta : ℝ := arccos (a/(1+a))

theorem cos_beta : cos beta = a/(1+a) :=
  Real.cos_arccos (by norm_num [a]) (by norm_num [a])

/-- C07's first comparison, with the cosine of the half-angle written literally. -/
theorem cos_nu_lt : √L < cos (beta/2) := by
  rw [Real.cos_half (x := beta) ((neg_nonpos.mpr pi_pos.le).trans (arccos_nonneg _))
    (arccos_le_pi _), cos_beta]
  exact Real.sqrt_lt_sqrt L_mem.1.le (by norm_num [L, a, b])

theorem gap_gt_half {p q θ : ℝ} (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b)
    (hθ : 0 ≤ θ) (ht : prodAt p q θ ≤ b) : beta/2 < θ := by
  exact lt_of_not_ge (fun h => (cos_le_of_product hp hq ht).trans_lt cos_nu_lt |>.not_ge
    (Real.cos_le_cos_of_nonneg_of_le_pi hθ (by
      linarith only [show beta ≤ π from Real.arccos_le_pi _, pi_pos]) h))

theorem cos_nu_eq : √L = b*(1-a)/√((1-a^2)*(1-b^2)) := by
  rw [L, Real.sqrt_div (by positivity), ← mul_pow, Real.sqrt_sq (by norm_num [a,b])]

theorem gap_gt_beta {p q θ : ℝ} (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b)
    (hθ : 0 ≤ θ) (ht : prodAt p q θ < a) : beta < θ := by
  have h : cos θ < √(D p) := lt_of_mul_lt_mul_left
    ((lt_sub_iff_add_lt'.mpr ht).trans_le (nonedge_num hp hq)) (Real.sqrt_nonneg _)
  have hd : √(D a) = a/(1+a) := (Real.sqrt_eq_iff_eq_sq (D_mem a_mem).1
    (by norm_num [a])).mpr (by norm_num [D,a])
  exact lt_of_not_ge fun hle => (h.trans_le
    ((Real.sqrt_le_sqrt (D_anti a_mem hp hp.1)).trans_eq (hd.trans cos_beta.symm))).not_ge
    (Real.cos_le_cos_of_nonneg_of_le_pi hθ (Real.arccos_le_pi _) hle)

end
end T17.Angle

#print axioms T17.Angle.one_common_of_gaps
#print axioms T17.Angle.cos_nu_lt
#print axioms T17.Angle.gap_gt_beta
