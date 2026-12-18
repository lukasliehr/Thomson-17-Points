import T17.SymmetryAction

/-! A20.  The complete stabilizer of the configuration in the showcase. -/

noncomputable section
open scoped RealInnerProductSpace
open DihedralGroup Real

namespace T17.Pentagon

def rad (h : ℝ) := √(1 - h^2)

def pole (b : Flip) : Fin 17 := if b = 1 then 0 else 1
def outer (b : Flip) (i : Idx) : Fin 17 :=
  if b = 1 then ⟨i.val + 2, by have := i.val_lt; omega⟩
  else ⟨i.val + 7, by have := i.val_lt; omega⟩
def mid (i : Idx) : Fin 17 := ⟨(i+2).val + 12, by have := (i+2).val_lt; omega⟩

set_option maxHeartbeats 500000 in
theorem label_cases (j : Fin 17) :
    (∃ b, j = pole b) ∨ (∃ b i, j = outer b i) ∨ (∃ i, j = mid i) :=
  (by decide +kernel : ∀ j : Fin 17,
      (∃ b, j = pole b) ∨ (∃ b i, j = outer b i) ∨ (∃ i, j = mid i)) j

theorem X_pole (h : ℝ) (b : Flip) : X h (pole b) = sign b • P := by
  rcases flip_cases b with rfl | rfl <;> ext k <;> fin_cases k <;>
    simp [X, pole, P, flip_ne]

theorem X_outer (h : ℝ) (b : Flip) (i : Idx) :
    X h (outer b i) = rad h • R i + (sign b * h) • P :=
  have hi : i.val < 5 := i.val_lt
  by rcases flip_cases b with rfl | rfl <;>
       simp [X, outer, flip_ne, show i.val + 2 < 7 by omega, show i.val + 7 < 12 by omega] <;>
       ext k <;> fin_cases k <;> simp [ring, rad, R, C, S, θ, P]

theorem X_mid (h : ℝ) (i : Idx) : X h (mid i) = -R i :=
  have e : π / 5 + θ (i + 2) = θ i + π - ((i.val + (2:Idx).val) / 5 : ℕ) * (2 * π) := by
    rw [angle_sum, show θ 2 = 2 * π * 2 / 5 by rw [θ, show (2:Idx).val = 2 by decide, Nat.cast_ofNat]]
    ring
  have a : X h (mid i) = ring 0 (π / 5) (i+2).val := by simp [X, mid]
  by rw [a]; unfold ring; dsimp only
     rw [show 2 * π * ((i+2).val : ℝ) / 5 = θ (i+2) from rfl, e,
       cos_sub_nat_mul_two_pi, sin_sub_nat_mul_two_pi]
     ext k; fin_cases k <;> simp [R, C, S]

theorem point_mem (h : ℝ) (x : V) : x ∈ Set.range (X h) ↔
    (∃ b, x = sign b • P) ∨ (∃ b i, x = rad h • R i + (sign b * h) • P) ∨
    (∃ i, x = -R i) :=
  ⟨fun ⟨j,hj⟩ => by
    rcases label_cases j with ⟨b,rfl⟩ | ⟨b,i,rfl⟩ | ⟨i,rfl⟩
    · exact Or.inl ⟨b,hj.symm.trans (X_pole h b)⟩
    · exact Or.inr (Or.inl ⟨b,i,hj.symm.trans (X_outer h b i)⟩)
    · exact Or.inr (Or.inr ⟨i,hj.symm.trans (X_mid h i)⟩),
   fun hmem => by
    rcases hmem with ⟨b,rfl⟩ | ⟨b,i,rfl⟩ | ⟨i,rfl⟩
    · exact ⟨pole b,X_pole h b⟩
    · exact ⟨outer b i,X_outer h b i⟩
    · exact ⟨mid i,X_mid h i⟩⟩

theorem maps_X (h : ℝ) (u : Group5) (x : V) (hx : x ∈ Set.range (X h)) :
    ρ u x ∈ Set.range (X h) := by
  rw [point_mem] at hx ⊢
  rcases hx with ⟨b,rfl⟩ | ⟨b,i,rfl⟩ | ⟨i,rfl⟩
  · exact Or.inl ⟨b*u.2, by rw [map_smul, ρ_P, smul_smul, sign_mul]⟩
  · exact Or.inr (Or.inl ⟨b*u.2, perm u.1 i, by
      rw [map_add, map_smul, map_smul, ρ_R, ρ_P, smul_smul, sign_mul, mul_right_comm]⟩)
  · exact Or.inr (Or.inr ⟨perm u.1 i, by rw [map_neg, ρ_R]⟩)

theorem in_stabilizer (h : ℝ) (u : Group5) : ρ u ∈ stabilizer h :=
  Set.Subset.antisymm
    (fun _ ⟨j,e⟩ => e ▸ maps_X h u (X h j) ⟨j,rfl⟩)
    (fun x hx => by
      obtain ⟨j,hj⟩ := maps_X h (u⁻¹) x hx
      refine ⟨j, ?_⟩
      rw [Function.comp_apply, hj, map_inv]; exact (ρ u).apply_symm_apply x)

theorem sign_ne_zero (b : Flip) : sign b ≠ 0 := by unfold sign; split <;> norm_num

theorem rad_pos {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) : 0 < rad h :=
  Real.sqrt_pos.mpr (by nlinarith [hh.1, hh.2])

theorem classify {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) {x : V} (hx : x ∈ Set.range (X h)) :
    (∃ b, x = sign b • P) ∨
    (x 2 ≠ 0 ∧ ∃ i, x - x 2 • P = rad h • R i) ∨
    (x 2 = 0 ∧ ∃ i, x = -R i) := by
  rcases (point_mem h x).mp hx with ⟨b,rfl⟩ | ⟨b,i,rfl⟩ | ⟨i,rfl⟩
  · exact Or.inl ⟨b,rfl⟩
  · have e : (rad h • R i + (sign b * h) • P) 2 = sign b * h := by simp [R, P]
    exact Or.inr (Or.inl ⟨by rw [e]; exact mul_ne_zero (sign_ne_zero b) hh.1.ne',
      i, by rw [e, add_sub_cancel_right]⟩)
  · exact Or.inr (Or.inr ⟨by simp [R], i, rfl⟩)

theorem pole_of_neg {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) {x : V}
    (hx : x ∈ Set.range (X h)) (hn : -x ∈ Set.range (X h)) : ∃ b, x = sign b • P :=
  have hn' : (∃ b, -x = sign b • P) → ∃ b, x = sign b • P := fun ⟨b,hb⟩ =>
    ⟨b * flip, by rw [sign_mul, sign_flip, mul_neg_one, neg_smul, ← hb, neg_neg]⟩
  by rcases classify hh hx with he | ⟨hz,i,hi⟩ | ⟨hz,i,hi⟩
     · exact he
     · rcases classify hh hn with he | ⟨_,j,hj⟩ | ⟨hz',_⟩
       · exact hn' he
       · have e : - (x - x 2 • P) = rad h • R j := by simpa [neg_sub, sub_eq_add_neg, add_comm] using hj
         rw [hi, ← smul_neg] at e
         exact False.elim (R_not_neg j i (smul_right_injective V (rad_pos hh).ne' e.symm))
       · exact False.elim (hz (by simpa using hz'))
     · rcases classify hh hn with he | ⟨hz',_⟩ | ⟨_,j,hj⟩
       · exact hn' he
       · exact False.elim (hz' (by simpa using hz))
       · exact False.elim (R_not_neg i j (by simpa [hi] using hj))

theorem mid_of_zero {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) {x : V}
    (hx : x ∈ Set.range (X h)) (hz : x 2 = 0) : ∃ i, x = -R i := by
  rcases classify hh hx with ⟨b,rfl⟩ | ⟨hn,_⟩ | ⟨_,i,hi⟩
  · exact False.elim (sign_ne_zero b (by simpa [P] using hz))
  · exact False.elim (hn hz)
  · exact ⟨i,hi⟩

theorem range_ρ {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) : Set.range ρ = stabilizer h :=
  Set.Subset.antisymm (fun _ ⟨u,e⟩ => e ▸ in_stabilizer h u) (by
    intro g hg
    have maps (j : Fin 17) : g (X h j) ∈ Set.range (X h) :=
      (show Set.range (g ∘ X h) = Set.range (X h) from hg) ▸
        (show g (X h j) ∈ Set.range (g ∘ X h) from ⟨j,rfl⟩)
    have hp : g P ∈ Set.range (X h) := by simpa [X_pole] using maps (pole 1)
    have hn : -g P ∈ Set.range (X h) := by simpa [X_pole] using maps (pole flip)
    obtain ⟨b,hb⟩ := pole_of_neg hh hp hn
    have hm : -g (R 0) ∈ Set.range (X h) := by simpa [X_mid] using maps (mid 0)
    have hz : (-g (R 0)) 2 = 0 := by
      have t : ⟪g (R 0), g P⟫ = 0 := (g.inner_map_map _ _).trans (dot_RP _)
      rw [hb, real_inner_smul_right, dot_P] at t
      simp [(mul_eq_zero.mp t).resolve_left (sign_ne_zero b)]
    obtain ⟨i,hi⟩ := mid_of_zero hh hm hz
    exact in_range_ρ g b i hb (neg_injective hi))

theorem card_stabilizer {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    Nat.card (stabilizer h) = 20 := by
  rw [← range_ρ hh, ← Nat.card_congr (Equiv.ofInjective ρ ρ_injective),
    Nat.card_eq_fintype_card, Fintype.card_prod, DihedralGroup.card]
  decide

end T17.Pentagon

namespace T17

/-- The full symmetry group, in the exact ambient group of the main theorem.
    The argument only needs the two nondegeneracy conditions on the height. -/
theorem symmetry {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    Nat.card (stabilizer h) = 20 ∧
    ∃ ρ : (DihedralGroup 5 × Multiplicative (ZMod 2)) →* (V ≃ₗᵢ[ℝ] V),
      Function.Injective ρ ∧ Set.range ρ = stabilizer h :=
  ⟨Pentagon.card_stabilizer hh, Pentagon.ρ, Pentagon.ρ_injective, Pentagon.range_ρ hh⟩

end T17
#print axioms T17.symmetry

