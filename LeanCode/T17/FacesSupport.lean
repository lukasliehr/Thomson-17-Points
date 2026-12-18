import T17.FacesSector
import T17.FacesLabels

/-! Supporting planes reduced to the five possible maximizing labels. -/

noncomputable section
open scoped RealInnerProductSpace Classical
open DihedralGroup
namespace T17.Pentagon

def level (u : Group5) (h : ℝ) (w : V) (j : Fin 17) : ℝ := ⟪ρ u w, X h j⟫

theorem level_pole (u : Group5) (h : ℝ) (w : V) (f : Flip) :
    level u h w (pole (f*u.2)) = sign f * w 2 :=
  have e : X h (pole (f*u.2)) = ρ u (sign f • P) := by
    rw [X_pole, map_smul, ρ_P, smul_smul, sign_mul]
  by rw [level, e, LinearIsometryEquiv.inner_map_map, real_inner_smul_right, dot_P]

theorem level_outer (u : Group5) (h : ℝ) (w : V) (f : Flip) (i : Idx) :
    level u h w (outer (f*u.2) (perm u.1 i)) =
      rad h * ⟪w,R i⟫ + sign f * h * w 2 :=
  have e : X h (outer (f*u.2) (perm u.1 i)) =
      ρ u (rad h • R i + (sign f * h) • P) := by
    rw [X_outer, map_add, map_smul, map_smul, ρ_R, ρ_P, smul_smul, sign_mul, mul_right_comm]
  by rw [level, e, LinearIsometryEquiv.inner_map_map, inner_add_right,
       real_inner_smul_right, real_inner_smul_right, dot_P]

theorem level_mid (u : Group5) (h : ℝ) (w : V) (i : Idx) :
    level u h w (mid (perm u.1 i)) = -⟪w,R i⟫ := by
  rw [level, X_mid, ← ρ_R u, inner_neg_right, LinearIsometryEquiv.inner_map_map]

theorem level_p (u : Group5) (h : ℝ) (w : V) : level u h w (p u) = w 2 := by
  simpa [p] using level_pole u h w 1
theorem level_a (u : Group5) (h : ℝ) (w : V) : level u h w (a u) = upper h w := by
  simpa [a, dot_r, upper] using level_outer u h w 1 0
theorem level_d (u : Group5) (h : ℝ) (w : V) :
    level u h w (d u) = rad h * (C 1 * w 0 + S 1 * w 1) + h * w 2 := by
  simpa [d,dot_r] using level_outer u h w 1 1
theorem level_m (u : Group5) (h : ℝ) (w : V) : level u h w (m u) = middle w := by
  rw [m, level_mid, dot_r, C_neg, S_neg, C_two, middle]; ring
theorem level_n (u : Group5) (h : ℝ) (w : V) :
    level u h w (n u) = c * w 0 - S 2 * w 1 := by
  rw [n, level_mid, dot_r, C_two]; ring

theorem transformed_labels (u : Group5) (j : Fin 17) :
    (∃ f, j = pole (f*u.2)) ∨ (∃ f i, j = outer (f*u.2) (perm u.1 i)) ∨
      (∃ i, j = mid (perm u.1 i)) :=
  have hinv (i : Idx) : perm u.1 (perm u.1⁻¹ i) = i := by
    rw [← perm_mul, mul_inv_cancel, one_def]; simp [perm]
  by rcases label_cases j with ⟨f,rfl⟩ | ⟨f,i,rfl⟩ | ⟨i,rfl⟩
     · exact Or.inl ⟨f*u.2⁻¹, by simp⟩
     · exact Or.inr (Or.inl ⟨f*u.2⁻¹,perm u.1⁻¹ i, by simp [hinv]⟩)
     · exact Or.inr (Or.inr ⟨perm u.1⁻¹ i, by rw [hinv]⟩)

structure Bounds (h : ℝ) (w : V) (b : ℝ) : Prop where
  pole : w 2 ≤ b
  outer : upper h w ≤ b
  mid : middle w ≤ b

def Wins (u : Group5) (h : ℝ) (w : V) (b : ℝ) (j : Fin 17) : Prop :=
  (j = p u ∧ w 2 = b) ∨
  ((j = a u ∨ j = d u ∧ C 1 * w 0 + S 1 * w 1 = w 0) ∧ upper h w = b) ∨
  ((j = m u ∨ j = n u ∧ w 1 = 0) ∧ middle w = b)

theorem level_of_win {u : Group5} {h b : ℝ} {w : V} {j : Fin 17}
    (e : Wins u h w b j) : level u h w j = b := by
  rcases e with ⟨rfl,e⟩ | ⟨rfl|⟨rfl,e⟩,a'⟩ | ⟨rfl|⟨rfl,e⟩,m'⟩
  · exact (level_p _ _ _).trans e
  · exact (level_a _ _ _).trans a'
  · rw [level_d,e]; exact a'
  · exact (level_m _ _ _).trans m'
  · simpa [level_n, e, middle] using m'

theorem support {h b : ℝ} {w : V} (hh : Height h) (hw : Sector w) (hx : 0 < w 0)
    (hb : Bounds h w b) (u : Group5) (j : Fin 17) :
    level u h w j ≤ b ∧ (level u h w j = b → Wins u h w b j) :=
  have hn : 0 < b := ((mul_pos hh.rad hx).trans (hw.middle_bounds hh hx).1).trans_le hb.mid
  by rcases transformed_labels u j with ⟨f,rfl⟩ | ⟨f,i,rfl⟩ | ⟨i,rfl⟩
     · rw [level_pole]
       rcases flip_cases f with rfl|rfl
       · rw [sign_one,one_mul,one_mul]
         exact ⟨hb.pole,fun e => Or.inl ⟨rfl,e⟩⟩
       · rw [sign_flip,neg_one_mul]
         exact ⟨by linarith [hw.z],fun e => False.elim (by linarith [hw.z])⟩
     · rw [level_outer]
       have hi := hw.near hx i
       have he := mul_le_mul_of_nonneg_left hi.1 hh.rad.le
       rcases flip_cases f with rfl|rfl
       · rw [sign_one,one_mul,one_mul]
         have hu : rad h * ⟪w,R i⟫ + h * w 2 ≤ upper h w := add_le_add_left he _
         refine ⟨hu.trans hb.outer,fun e => Or.inr (Or.inl ⟨?_,le_antisymm hb.outer (e ▸ hu)⟩)⟩
         have heq : ⟪w,R i⟫ = w 0 :=
           mul_left_cancel₀ hh.rad.ne' (add_right_cancel (hu.antisymm (hb.outer.trans e.ge)))
         rcases hi.2.mp heq with rfl | ⟨rfl,hc⟩
         · exact Or.inl rfl
         · exact Or.inr ⟨rfl,hc⟩
       · rw [sign_flip,neg_one_mul,neg_mul]
         have hl := hw.south hh hx b hb.outer hb.mid
         exact ⟨by linarith, fun e => False.elim (by linarith)⟩
     · rw [level_mid]
       have hi := hw.far hx i
       refine ⟨hi.1.trans hb.mid,fun e => Or.inr (Or.inr ⟨?_,le_antisymm hb.mid (e ▸ hi.1)⟩)⟩
       rcases hi.2.mp (hi.1.antisymm (hb.mid.trans e.ge)) with rfl | ⟨rfl,hy⟩
       · exact Or.inl rfl
       · exact Or.inr ⟨rfl,hy⟩

theorem vert_unique {h b : ℝ} {w : V} (hh : Height h) (hw : Sector w) (hx : w 0 = 0)
    (hne : w ≠ 0) (hb : w 2 ≤ b) (u : Group5) (j : Fin 17) (e : level u h w j = b) :
    j = p u :=
  have hv := hw.vert hx hne
  have hd (i : Idx) : ⟪w,R i⟫ = 0 := by rw [hv.1, real_inner_smul_left, dot_PR, mul_zero]
  by rcases transformed_labels u j with ⟨f,rfl⟩ | ⟨f,i,rfl⟩ | ⟨i,rfl⟩
     · rcases flip_cases f with rfl|rfl
       · rw [one_mul]; rfl
       · rw [level_pole, sign_flip] at e
         linarith [hv.2]
     · rw [level_outer, hd] at e
       rcases flip_cases f with rfl|rfl
       · rw [sign_one] at e
         linarith [mul_lt_mul_of_pos_right hh.lt hv.2]
       · rw [sign_flip] at e
         linarith [mul_pos hh.pos hv.2, hv.2]
     · rw [level_mid, hd] at e
       linarith [hv.2]

theorem covered {h : ℝ} (hh : Height h) {s : Labels} (hs : s ∈ faces h) :
    ∃ t ∈ triangles, s ⊆ t := by
  obtain ⟨_,_,v,b,hv,leq,eqs⟩ := Finset.mem_filter.mp hs
  obtain ⟨u,w,rfl,hw⟩ := sector_normal v
  have hne : w ≠ 0 := fun e => hv (by rw [e, map_zero])
  have hb : Bounds h w b :=
    ⟨by rw [← level_p u h]; exact leq _,
     by rw [← level_a u]; exact leq _,
     by rw [← level_m u h]; exact leq _⟩
  rcases hw.x.eq_or_lt with hx | hx
  · refine ⟨TA u,mem_tri.mpr ⟨u, Or.inl rfl⟩, fun j hj => ?_⟩
    have e := vert_unique hh hw hx.symm hne hb.pole u j ((eqs j).mp hj)
    simp [TA,e]
  have hs' (j : Fin 17) (hj : j ∈ s) := (support hh hw hx hb u j).2 ((eqs j).mp hj)
  by_cases hp : w 2 = b
  · have hm := (hw.no_tie hh hx b hb.outer hp hb.mid).ne
    refine ⟨TA u,mem_tri.mpr ⟨u,Or.inl rfl⟩, fun j hj => ?_⟩
    rcases hs' j hj with ⟨rfl,_⟩ | ⟨rfl | ⟨rfl,_⟩,_⟩ | ⟨_,e⟩
    · simp [TA]
    · simp [TA]
    · simp [TA]
    · exact False.elim (hm e)
  by_cases hy : w 1 = 0
  · have hn : C 1 * w 0 + S 1 * w 1 ≠ w 0 := by
      rw [hy]; linarith [mul_lt_mul_of_pos_right C_one_bounds.2 hx]
    refine ⟨TC u,mem_tri.mpr ⟨u,Or.inr (Or.inr rfl)⟩, fun j hj => ?_⟩
    rcases hs' j hj with ⟨_,e⟩ | ⟨rfl | ⟨_,e⟩,_⟩ | ⟨rfl | ⟨rfl,_⟩,_⟩
    · exact False.elim (hp e)
    · simp [TC]
    · exact False.elim (hn e)
    · simp [TC]
    · simp [TC]
  · refine ⟨TB u,mem_tri.mpr ⟨u,Or.inr (Or.inl rfl)⟩, fun j hj => ?_⟩
    rcases hs' j hj with ⟨_,e⟩ | ⟨rfl | ⟨rfl,_⟩,_⟩ | ⟨rfl | ⟨_,e⟩,_⟩
    · exact False.elim (hp e)
    · simp [TB]
    · simp [TB]
    · simp [TB]
    · exact False.elim (hy e)

end T17.Pentagon

