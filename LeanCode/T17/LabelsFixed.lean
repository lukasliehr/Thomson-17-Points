import T17.LabelsEvaluation
import T17.SeparationCap

namespace T17.Anchors
open T17.Inner T17.Labels T17.Labels.Many Separation
noncomputable section

variable {Y : Config} {s : Nat}

theorem no_common_of_checks (ha : admissible Y) (hy : realizes Y s)
    (h : OrdinaryCheck Y) (hz : ZeroMarkedCheck Y ha) : NoCommonTest Y s :=
  fun i j hij hnone b hb hl hu =>
    have ht : 0 < 1 - gram Y (order.symm i) (order.symm j) ^ 2 := band_pos hb hl hu
    have he : (1:ℝ)^2 = 1 := one_pow _
    ⟨inputs ha h (endpoints_mem b hb).1 ht he,inputs ha h (endpoints_mem b hb).2 ht he,
      fun k hk => hz _ _ (order.symm.injective.ne hij) b hb hl hu k hk
        (Gap.not_both hy hnone hk)⟩

theorem other_point (hy : realizes Y s) {i j c k : I}
    (hc : Links.common s i j = [c]) (hk : k ∈ others (order.symm i) (order.symm j)) :
    k = order.symm c ∨ gram Y (order.symm i) k ≤ 33 / 100 ∨
    gram Y (order.symm j) k ≤ 33 / 100 :=
  have h1 : i ≠ order k := fun he =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 ((order.symm_apply_eq.mpr he).symm)
  have h2 : j ≠ order k := fun he =>
    (Finset.mem_erase.mp hk).1 ((order.symm_apply_eq.mpr he).symm)
  if he : k = order.symm c then .inl he
  else
    have h3 : ¬ (augmented s i (order k) = true ∧ augmented s j (order k) = true) :=
      fun h =>
        have hm : order k ∈ Links.common s i j :=
          List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange _,h.1⟩,h.2⟩
        have heq : order k = c := List.mem_singleton.mp (hc ▸ hm)
        he (order.eq_symm_apply.mpr heq)
    have h4 : ip Y i (order k) ≤ 33/100 ∨ ip Y j (order k) ≤ 33/100 :=
      (not_and_or.mp h3).imp
        (fun hn => (noncontact_ceiling hy h1 (Bool.eq_false_iff.mpr hn)).le)
        (fun hn => (noncontact_ceiling hy h2 (Bool.eq_false_iff.mpr hn)).le)
    .inr (by simpa only [ip,Equiv.symm_apply_apply] using! h4)

theorem one_common_of_checks (ha : admissible Y) (hy : realizes Y s)
    (h : OrdinaryCheck Y) (ho : OneMarkedCheck Y ha) : OneCommonTest Y s :=
  fun i j c hij _ hc hl hu _ =>
    have ht : 0 < 1 - gram Y (order.symm i) (order.symm j) ^ 2 :=
      radius_pos ((by norm_num : (-1:ℝ) < 25/100).trans_le hl)
        (hu.trans_lt (by norm_num : (295:ℝ)/1000 < 1))
    have h0 : c ∈ Links.common s i j := hc.symm ▸ List.mem_cons_self ..
    have h1 := List.mem_filter.mp h0
    have h2 := List.mem_filter.mp h1.1
    have h3 : order.symm c ∈ others (order.symm i) (order.symm j) :=
      Finset.mem_erase.mpr ⟨order.symm.injective.ne (endpoints_ne h1.2).symm,
        Finset.mem_erase.mpr ⟨order.symm.injective.ne (endpoints_ne h2.2).symm,
          Finset.mem_univ _⟩⟩
    let e := sign_sq (Y (order.symm i)) (Y (order.symm j)) (Y (order.symm c))
    ⟨inputs ha h oneAt ht e,oriented_left _ _ _,oriented_right _ _ _,
      fun k hk => ho _ _ _ (order.symm.injective.ne hij) h3 hl hu
        (common_floor hy h0).1 (common_floor hy h0).2 k hk (other_point hy hc hk)⟩

theorem cap_from_energy (ha : admissible Y) (hs : stationary Y) (hu : energy Y ≤ U) :
    capped Y :=
  fun _ _ hij => (C03_cap ha hs (Gap.ceiling hu) _ _
    (order.symm.injective.ne hij)).trans (by norm_num)

/-- All pair-domain upper bounds from C03 and C08 pointwise checks
and the contact drawing. The cap is derived from the verified C03 bands. -/
theorem upper_of_tests {A : Drawing.Atlas} (ha : admissible Y) (hs : stationary Y)
    (hy : realizes Y s) (hu : energy Y ≤ U) (hp : Gap.Prices) (h : OrdinaryCheck Y)
    (hz : ZeroMarkedCheck Y ha) (ho : OneMarkedCheck Y ha)
    (hA : A.Regular) (hr : reads A s) (horder : angularOrder A Y) :
    Pilot.Upper Y s :=
  upper ha hs hy (cap_from_energy ha hs hu) hu hp
    (no_common_of_checks ha hy h hz) (one_common_of_checks ha hy h ho) hA hr horder

end
end T17.Anchors

