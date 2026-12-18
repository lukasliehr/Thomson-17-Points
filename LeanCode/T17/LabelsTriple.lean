import T17.LabelsQ

namespace T17.Labels.Many
open scoped RealInnerProductSpace
noncomputable section

/-- Common neighbours must give opposite strict volume signs. -/
theorem volume_negative {x y u v : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ht : ⟪x,y⟫ ∈ Set.Icc c a) (hp : ⟪x,u⟫ ∈ Set.Icc a b)
    (hq : ⟪y,u⟫ ∈ Set.Icc a b) (hr : ⟪x,v⟫ ∈ Set.Icc a b)
    (hs : ⟪y,v⟫ ∈ Set.Icc a b) (hg : ⟪u,v⟫ ≤ b) :
    volume x y u * volume x y v < 0 :=
  let d := T ⟪x,y⟫ ⟪x,u⟫ ⟪y,u⟫ ⟪x,v⟫ ⟪y,v⟫
  have h1 : d^2 < Δ ⟪x,y⟫ ⟪x,u⟫ ⟪y,u⟫ * Δ ⟪x,y⟫ ⟪x,v⟫ ⟪y,v⟫ :=
    sub_pos.mp ((mul_pos (Dpos ht) (vary_s ht hp hq hr hs)).trans_eq
      (schur _ _ _ _ _).symm)
  have h2 : d^2 < (volume x y u * volume x y v)^2 := by
    simpa only [mul_pow,volume_square hx hy hu,volume_square hx hy hv] using h1
  have h3 : volume x y u * volume x y v ≤ d :=
    (volume_unit hx hy u v).le.trans
      (add_le_add
        (sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left hg (Dpos ht).le) le_rfl) le_rfl) le_rfl)
  lt_of_not_ge fun h => h2.not_ge (pow_le_pow_left₀ h h3 2)

theorem no_triple {x y z : ℝ} (hxy : x*y < 0) (hxz : x*z < 0) (hyz : y*z < 0) : False :=
  have h : 0 ≤ (x*y)*(x*z)*(y*z) := by nlinarith only [sq_nonneg (x*y*z)]
  (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hxy hxz) hyz).not_ge h

theorem three_of_length {l : List Vertex} (hn : l.Nodup) (hc : 3 ≤ l.length) :
    ∃ u ∈ l, ∃ v ∈ l, ∃ w ∈ l, u ≠ v ∧ u ≠ w ∧ v ≠ w :=
  match l with
  | [] => by simp at hc
  | [_] => by simp at hc
  | [_,_] => by simp at hc
  | u::v::w::xs =>
    have h1 := List.nodup_cons.mp hn
    have h2 := List.nodup_cons.mp h1.2
    ⟨u,by simp,v,by simp,w,by simp,fun h => h1.1 (by simp [h]),
      fun h => h1.1 (by simp [h]),fun h => h2.1 (by simp [h])⟩

variable {Y : Config} {s : Nat} {i j : Vertex}

/-- The bound holds for every actual contact graph satisfying the cap.
No planar drawing or graph completeness assumption is used. -/
theorem three_common (ha : admissible Y) (hy : realizes Y s) (hc : capped Y)
    (hne : i ≠ j) (hn : augmented s i j = false) (hk : 3 ≤ (Links.common s i j).length) :
    ip Y i j < c :=
  have hnd : (Links.common s i j).Nodup :=
    (List.nodup_finRange 17).filter _ |>.filter _
  lt_of_not_ge fun hge =>
    have ht : ip Y i j ∈ Set.Icc c a := ⟨hge,(noncontact_ceiling hy hne hn).le⟩
    let W := fun k => Y (order.symm k)
    let vol := fun k => volume (W i) (W j) (W k)
    have hvol : ∀ u ∈ Links.common s i j, ∀ v ∈ Links.common s i j,
        u ≠ v → vol u * vol v < 0 :=
      fun _ hu _ hv huv =>
        have pu := common_floor hy hu
        have pv := common_floor hy hv
        have gu := List.mem_filter.mp hu
        have gv := List.mem_filter.mp hv
        volume_negative (ha.2 _) (ha.2 _) (ha.2 _) (ha.2 _) ht
          ⟨pu.1,hc _ _ (endpoints_ne (List.mem_filter.mp gu.1).2)⟩
          ⟨pu.2,hc _ _ (endpoints_ne gu.2)⟩
          ⟨pv.1,hc _ _ (endpoints_ne (List.mem_filter.mp gv.1).2)⟩
          ⟨pv.2,hc _ _ (endpoints_ne gv.2)⟩ (hc _ _ huv)
    (three_of_length hnd hk).elim fun u ⟨hu,v,hv,w,hw,huv,huw,hvw⟩ =>
      no_triple (hvol u hu v hv huv) (hvol u hu w hw huw) (hvol v hv w hw hvw)

end
end T17.Labels.Many

