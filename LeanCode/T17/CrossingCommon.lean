import T17.CrossingMarked
import T17.SeparationAxes
import Mathlib.Tactic.Module

/-!
The two normalized intersection tests imply the bound on common neighbours
of an edge. First rule out positive cones on either side of the edge.
-/
open scoped RealInnerProductSpace
noncomputable section
namespace T17.Crossing

theorem normalized_ray {t : ℝ} (ht : 0 ≤ t) (z : V) :
    t • z = ‖t • z‖ • ‖z‖⁻¹ • z := by
  by_cases h : z = 0
  · simp [h]
  · rw [norm_smul, Real.norm_of_nonneg ht, smul_smul,mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),mul_one]

theorem arc_positive (x y : V) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hp : 0 < r+s) :
    arc x y (‖r • x + s • y‖⁻¹ • (r • x + s • y)) := by
  refine ⟨(r-s)/(r+s),?_,?_⟩
  · exact abs_le.mpr ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr (by linarith)⟩
  · have e : blend x y ((r-s)/(r+s)) = (r+s)⁻¹ • (r • x + s • y) := by
      rw [blend,smul_add,smul_smul,smul_smul]
      congr 2 <;> field_simp <;> ring
    rw [e, ← normalized_ray (inv_nonneg.mpr hp.le)]

theorem cone_norm {x y z : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : 0.33 ≤ ⟪x,y⟫) (hxz : 0.33 ≤ ⟪x,z⟫) (hyz : 0.33 ≤ ⟪y,z⟫)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0.33*(a+b+c)^2 + 0.67*(a^2+b^2+c^2) ≤ ‖a • x + b • y + c • z‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq x,real_inner_self_eq_norm_sq y,real_inner_self_eq_norm_sq z,
    real_inner_comm x y,real_inner_comm x z,real_inner_comm y z,hx,hy,hz]
  linarith only [mul_le_mul_of_nonneg_left hxy (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_left hxz (mul_nonneg ha hc),mul_le_mul_of_nonneg_left hyz (mul_nonneg hb hc)]

theorem cone_excluded {x y z w : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hxy : 0.33 ≤ ⟪x,y⟫) (hxz : 0.33 ≤ ⟪x,z⟫) (hyz : 0.33 ≤ ⟪y,z⟫)
    (hxw : ⟪x,w⟫ ≤ 0.734) (hyw : ⟪y,w⟫ ≤ 0.734) (hzw : ⟪z,w⟫ ≤ 0.734)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hn : 0 < c ∨ 0 < d) (he : a • x + b • y + c • z = d • w) : False := by
  have h := cone_norm hx hy hz hxy hxz hyz ha hb hc
  have g := congrArg (fun t : V => ⟪t,w⟫) he
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hw,one_pow,mul_one] at g
  have hu : d ≤ 0.734*(a+b+c) := by
    linarith only [g,mul_le_mul_of_nonneg_left hxw ha,mul_le_mul_of_nonneg_left hyw hb,
      mul_le_mul_of_nonneg_left hzw hc]
  rw [he,norm_smul,hw,Real.norm_of_nonneg hd,mul_one] at h
  exact
    have hn' : 0 < a+b+c := hn.elim (fun h' => by linarith) (fun h' => by linarith)
    by linarith only [h, pow_le_pow_left₀ hd hu 2, sq_pos_of_pos hn',
      sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]

theorem split_axis {x y a b : V} (g : V ≃ₗᵢ[ℝ] V) {p q : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0)
    (h₁ : g (x+y) = !₂[p,0,0]) (h₂ : g (x-y) = !₂[0,q,0])
    {r s : ℝ} (hz : r * g a 2 = s * g b 2) :
    ∃ u v : ℝ, r • a = u • x + v • y + s • b := by
  let c := (r*g a 0 - s*g b 0)/p
  let d := (r*g a 1 - s*g b 1)/q
  have he : r • a - s • b = c • (x+y) + d • (x-y) := by
    apply g.injective
    rw [map_sub,map_add,map_smul,map_smul,map_smul,map_smul,h₁,h₂]
    ext i
    fin_cases i <;> simp [c,d,div_mul_cancel₀ _ hp,div_mul_cancel₀ _ hq,hz]
  exact ⟨c+d,c-d,by rw [← sub_eq_iff_eq_add,he]; module⟩


theorem disjoint {Y : Config} (bound : ExcludeMarked)
    (hy : admissible Y) (hs : stationary Y) (hc : Separated Y) (hu : energy Y ≤ 106.05040484)
    {i j k l : Label} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hxy : 0.33 ≤ gram Y i j) (hzw : 0.33 ≤ gram Y k l)
    {r s u v : ℝ} (hr : 0 < r) (ht : 0 ≤ s) (hU : 0 < u) (hV : 0 ≤ v)
    (he : r • Y i + s • Y j = u • Y k + v • Y l) : False :=
  no_meet bound hy hs hc hu hij hkl hik hil hjk hjl hxy hzw
    (arc_positive (Y i) (Y j) hr.le ht (by linarith))
    (by rw [he]; exact arc_positive _ _ hU.le hV (by linarith))

theorem obstruct {Y : Config} (bound : ExcludeMarked)
    (hy : admissible Y) (hs : stationary Y) (hc : Separated Y) (hu : energy Y ≤ 106.05040484)
    {i j k l : Label} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hxy : 0.33 ≤ gram Y i j)
    (hxa : 0.33 ≤ gram Y i k) (hya : 0.33 ≤ gram Y j k)
    (hxb : 0.33 ≤ gram Y i l) (hyb : 0.33 ≤ gram Y j l)
    {r s u v : ℝ} (hr : 0 < r) (ht : 0 ≤ s)
    (he : r • Y k = u • Y i + v • Y j + s • Y l) : False := by
  by_cases hx : 0 ≤ u ∧ 0 ≤ v
  · exact cone_excluded (hy.2 i) (hy.2 j) (hy.2 l) (hy.2 k)
      hxy hxb hyb (hc _ _ hik) (hc _ _ hjk) (hc _ _ hkl.symm)
      hx.1 hx.2 ht hr.le (Or.inr hr) he.symm
  · by_cases hv : u ≤ 0 ∧ v ≤ 0
    · exact cone_excluded (hy.2 i) (hy.2 j) (hy.2 k) (hy.2 l)
        hxy hxa hya (hc _ _ hil) (hc _ _ hjl) (hc _ _ hkl)
        (neg_nonneg.mpr hv.1) (neg_nonneg.mpr hv.2) hr.le ht (Or.inl hr)
        (by rw [he]; module)
    · by_cases h : 0 < u
      · exact disjoint bound hy hs hc hu hjk.symm hil hik.symm hkl hij.symm hjl
          (by rwa [Separation.gram_symm]) hxb hr
          (show 0 ≤ -v from neg_nonneg.mpr (le_of_not_ge (fun hv' => hx ⟨h.le,hv'⟩))) h ht
          (by rw [he]; module)
      · exact disjoint bound hy hs hc hu hik.symm hjl hjk.symm hkl hij hil
          (by rwa [Separation.gram_symm]) hyb hr (neg_nonneg.mpr (le_of_not_gt h))
          (show 0 < v from lt_of_not_ge (fun hv' => hv ⟨le_of_not_gt h,hv'⟩)) ht
          (by rw [he]; module)

theorem bound_from_sign (s : Finset Label) (f : Label → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j < 0) : s.card ≤ 2 := by
  let g : s → Bool := fun i => decide (0 ≤ f i)
  have hg : Function.Injective g := by
    intro i j he
    exact
      have he' : 0 ≤ f i ↔ 0 ≤ f j := by simpa [g] using he
      Classical.byContradiction fun hne => (h i i.property j j.property (fun e => hne (Subtype.ext e))).not_ge
        (if hi : 0 ≤ f i then mul_nonneg hi (he'.mp hi)
         else mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hi) (le_of_not_ge (mt he'.mpr hi)))
  simpa using Fintype.card_le_of_injective g hg

theorem opposite_of_exclusion {s t : ℝ}
    (h : ∀ r u, 0 < r → 0 ≤ u → r*s = u*t → False)
    (h' : ∀ r u, 0 < r → 0 ≤ u → r*t = u*s → False) : s*t < 0 := by
  rcases lt_trichotomy s 0 with hs|hs|hs <;> rcases lt_trichotomy t 0 with ht|ht|ht
  · exact (h (-t) (-s) (by linarith) (by linarith) (by ring)).elim
  · exact (h' 1 0 zero_lt_one le_rfl (by simp [ht])).elim
  · exact mul_neg_of_neg_of_pos hs ht
  · exact (h 1 0 zero_lt_one le_rfl (by simp [hs])).elim
  · exact (h 1 0 zero_lt_one le_rfl (by simp [hs])).elim
  · exact (h 1 0 zero_lt_one le_rfl (by simp [hs])).elim
  · exact mul_neg_of_pos_of_neg hs ht
  · exact (h' 1 0 zero_lt_one le_rfl (by simp [ht])).elim
  · exact (h t s ht hs.le (mul_comm t s)).elim


theorem common_pair {Y : Config} (bound : ExcludeMarked) (hy : admissible Y) (hs : stationary Y)
    (hc : Separated Y) (hu : energy Y ≤ 106.05040484) {i j : Label}
    (hij : i ≠ j) (hxy : 0.33 ≤ gram Y i j)
    (S : Finset Label) (H : ∀ k ∈ S, i ≠ k ∧ j ≠ k ∧ 0.33 ≤ gram Y i k ∧ 0.33 ≤ gram Y j k) :
    S.card ≤ 2 := by
  obtain ⟨g, h₁, h₂⟩ := Separation.align_two
    (Separation.left_len (hy.2 i) (hy.2 j)) (Separation.right_len (hy.2 i) (hy.2 j))
    (Separation.perpendicular (hy.2 i) (hy.2 j))
    (by simp [Separation.leftAxis,Separation.rightAxis,Packed.inner_xyz])
  exact
    have hD : 0.33 ≤ ⟪Y i,Y j⟫ := hxy
    have hU : ⟪Y i,Y j⟫ ≤ 0.734 := hc i j hij
    have hp := (Real.sqrt_pos.mpr (by linarith : (0:ℝ) < 2+2*⟪Y i,Y j⟫)).ne'
    have hq := (Real.sqrt_pos.mpr (by linarith : (0:ℝ) < 2-2*⟪Y i,Y j⟫)).ne'
    have not_same (k) (hk : k ∈ S) (l) (hl : l ∈ S) (hkl : k ≠ l)
        (r s : ℝ) (hr : 0 < r) (ht : 0 ≤ s)
        (hz : r * g (Y k) 2 = s * g (Y l) 2) : False :=
      let ⟨u,v,he⟩ := split_axis g hp hq h₁ h₂ hz
      let ⟨hik,hjk,hxa,hya⟩ := H k hk
      let ⟨hil,hjl,hxb,hyb⟩ := H l hl
      obstruct bound hy hs hc hu hij hkl hik hil hjk hjl hxy hxa hya hxb hyb hr ht he
    bound_from_sign S (fun k => g (Y k) 2)
      (fun k hk l hl hkl => opposite_of_exclusion
        (not_same k hk l hl hkl) (not_same l hl k hk hkl.symm))

end T17.Crossing
