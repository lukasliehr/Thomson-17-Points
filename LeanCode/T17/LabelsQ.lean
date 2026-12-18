import T17.LabelsMany

namespace T17.Labels.Many
noncomputable section
open scoped RealInnerProductSpace

theorem ab : a < b := by norm_num [a,b]

theorem in_range {x : ℝ} (h : ends x) : x ∈ Set.Icc a b :=
  h.elim (fun he => he.symm ▸ (show a ∈ Set.Icc a b from ⟨le_rfl, ab.le⟩))
    (fun he => he.symm ▸ (show b ∈ Set.Icc a b from ⟨ab.le, le_rfl⟩))

set_option maxHeartbeats 1200000

theorem vary_t {t p q r s : ℝ}
    (ht : t ∈ Set.Icc c a) (hp : ends p) (hq : ends q) (hr : ends r) (hs : ends s) :
    0 < Q t p q r s :=
  interval_step (fun t => Q t p q r s) (by norm_num [c,a]) ht (show b ∈ Set.Icc a b from ⟨ab.le,le_rfl⟩)
    (corners (.inl rfl) hp hq hr hs) (corners (.inr rfl) hp hq hr hs) (by
      simp only [Q]
      ring)

theorem vary_p {t p q r s : ℝ}
    (ht : t ∈ Set.Icc c a) (hp : p ∈ Set.Icc a b) (hq : ends q) (hr : ends r) (hs : ends s) :
    0 < Q t p q r s :=
  interval_step (fun p => Q t p q r s) ab hp (in_range hs)
    (vary_t ht (.inl rfl) hq hr hs) (vary_t ht (.inr rfl) hq hr hs) (by
      simp only [Q]
      ring)

theorem vary_q {t p q r s : ℝ}
    (ht : t ∈ Set.Icc c a) (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) (hr : ends r) (hs : ends s) :
    0 < Q t p q r s :=
  interval_step (fun q => Q t p q r s) ab hq (in_range hr)
    (vary_p ht hp (.inl rfl) hr hs) (vary_p ht hp (.inr rfl) hr hs) (by
      simp only [Q]
      ring)

theorem vary_r {t p q r s : ℝ}
    (ht : t ∈ Set.Icc c a) (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) (hr : r ∈ Set.Icc a b) (hs : ends s) :
    0 < Q t p q r s :=
  interval_step (fun r => Q t p q r s) ab hr hq
    (vary_q ht hp hq (.inl rfl) hs) (vary_q ht hp hq (.inr rfl) hs) (by
      simp only [Q]
      ring)

theorem vary_s {t p q r s : ℝ}
    (ht : t ∈ Set.Icc c a) (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) (hr : r ∈ Set.Icc a b) (hs : s ∈ Set.Icc a b) :
    0 < Q t p q r s :=
  interval_step (fun s => Q t p q r s) ab hs hp
    (vary_r ht hp hq hr (.inl rfl)) (vary_r ht hp hq hr (.inr rfl)) (by
      simp only [Q]
      ring)


theorem Dpos {t : ℝ} (ht : t ∈ Set.Icc c a) : 0 < 1-t^2 :=
  sub_pos.mpr ((pow_lt_pow_left₀ (ht.2.trans_lt (by norm_num [a] : a < 1))
    ((by norm_num [c] : 0 ≤ c).trans ht.1) (by decide : 2 ≠ 0)).trans_eq (one_pow 2))

theorem volume_unit {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (u v : V) :
    volume x y u * volume x y v = (1-⟪x,y⟫^2)*⟪u,v⟫ -
      ⟪x,u⟫*⟪x,v⟫ - ⟪y,u⟫*⟪y,v⟫ + ⟪x,y⟫*(⟪x,u⟫*⟪y,v⟫+⟪y,u⟫*⟪x,v⟫) := by
  simpa only [real_inner_self_eq_norm_sq, hx, hy, one_pow, one_mul] using volume_prod x y u v

theorem volume_square {x y u : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hu : ‖u‖ = 1) :
    volume x y u ^ 2 = Δ ⟪x,y⟫ ⟪x,u⟫ ⟪y,u⟫ := by
  rw [sq,volume_unit hx hy,real_inner_self_eq_norm_sq,hu,Δ]
  ring

end
end T17.Labels.Many

