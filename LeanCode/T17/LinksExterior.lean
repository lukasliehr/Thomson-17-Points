import T17.LinksExteriorCheck
import T17.LabelsCommon
import T17.AngleLaws

/-! Transfer from A11 and opposite-spoke bounds to the C14 coordinate box. -/
namespace T17.Labels
open scoped RealInnerProductSpace
noncomputable section

def noCommon (Y : Config) (s : Nat) : Prop :=
  ∀ i j, i ≠ j → augmented s i j = false → Links.common s i j = [] →
    ip Y i j ≤ -23 / 100

def starLaws (Y : Config) (r : Row) : Prop :=
  ∀ f ∈ Links.fans, f.graph = r.graph → ∀ k,
    Angle.admissibleStar (ip Y f.center (f.left k)) (ip Y f.center (f.right k))
      (ip Y (f.left k) (f.right k))

variable {Y : Config} {r : Row} {s : Nat} {i j : Vertex} {n : ℤ}

private theorem mono_units {u v : ℤ} (h : u ≤ v) :
    (u : ℝ)/1445000 ≤ (v : ℝ)/1445000 :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

private theorem not_empty {l : List Vertex} (h : (!l.isEmpty) = true) : ∃ x, x ∈ l :=
  match l with
  | [] => by contradiction
  | x :: xs => ⟨x,List.mem_cons_self ..⟩

theorem outer_low (ha : admissible Y) (hy : realizes Y s) (hc : capped Y)
    (h : lowOK s i j n = true) : (n : ℝ)/1445000 ≤ ip Y i j :=
  (Bool.or_eq_true_iff.mp h).elim
    (fun h1 => (mono_units (of_decide_eq_true h1)).trans
      (le_trans (by norm_num) (neg_one_le_real_inner_of_norm_eq_one (ha.2 _) (ha.2 _))))
    fun h1 => (Bool.or_eq_true_iff.mp h1).elim
      (fun h2 =>
        let u := Bool.and_eq_true_iff.mp h2
        (mono_units (of_decide_eq_true u.1)).trans
          (le_trans (by norm_num) (contact_floor hy u.2)))
      fun h2 => (Bool.or_eq_true_iff.mp h2).elim
        (fun h3 =>
          let u := Bool.and_eq_true_iff.mp h3
          (not_empty u.2).elim fun _ hm =>
            (mono_units (of_decide_eq_true u.1)).trans
              (le_trans (by norm_num) (one_common ha hy hm)))
        (fun h3 =>
          let u := Bool.and_eq_true_iff.mp h3
          (List.any_eq_true.mp u.2).elim fun _ ⟨hx,hu⟩ =>
            (List.any_eq_true.mp hu).elim fun _ ⟨hy',hne⟩ =>
              (mono_units (of_decide_eq_true u.1)).trans
                (le_trans (by norm_num) (two_common ha hy hc hx hy' (bne_iff_ne.mp hne))))

theorem added_spoke_bound {p q t : ℝ} (h : Angle.admissibleStar p q t)
    (hx : min p q ≤ 40/100) (hy : max p q ≤ 734/1000) : t ≤ 35 / 1000 :=
  have hx' : min p q ≤ ((650000:Nat):ℝ)/1000000 := hx.trans (by norm_num)
  have hy' : max p q ≤ ((734000:Nat):ℝ)/1000000 := hy.trans (by norm_num)
  have hz : t ≤ ((1000:Nat):ℝ)/1000 * min p q + ((0:Nat):ℝ)/1000 * max p q +
      ((-492415:ℤ):ℝ)/1000000 := h 2 hx' hy'
  by linarith only [hx,hz]

theorem outer_star (hr : r ∈ targets) (hc : capped Y) (hm : below Y (40/100))
    (hs : starLaws Y r) (h : starOK r i j = true) : ip Y i j ≤ 35 / 1000 :=
  (List.any_eq_true.mp h).elim fun f ⟨hf,h1⟩ =>
    let u := Bool.and_eq_true_iff.mp h1
    have hg := eq_of_beq u.1
    (List.any_eq_true.mp u.2).elim fun k ⟨_,h2⟩ =>
      let w := Bool.and_eq_true_iff.mp h2
      have hq := Links.incidence_spec
        (Links.checked_incidence (Links.valid_fan hr hf hg) k)
      have hspokes := hq.2.2.2.2.2.2.2.2
      have hlow : min (ip Y f.center (f.left k)) (ip Y f.center (f.right k)) ≤ 40/100 :=
        (Bool.or_eq_true_iff.mp w.2).elim
          (fun hl => (min_le_left _ _).trans (hm _ _ (added_diagonal hr hl)))
          (fun hl => (min_le_right _ _).trans (hm _ _ (added_diagonal hr hl)))
      have hhigh : max (ip Y f.center (f.left k)) (ip Y f.center (f.right k)) ≤ 734/1000 :=
        max_le (hc _ _ (endpoints_ne hspokes.1.1)) (hc _ _ (endpoints_ne hspokes.2.1))
      (value_of_joins Y w.1).ge.trans (added_spoke_bound (hs f hf hg k) hlow hhigh)

theorem outer_high (hr : r ∈ targets) (hy : realizes Y r.additions)
    (hc : capped Y) (hm : below Y (40/100)) (hz : noCommon Y r.additions)
    (hs : starLaws Y r) (hne : i ≠ j)
    (h : highOK r i j n = true) : ip Y i j ≤ (n : ℝ)/1445000 :=
  (Bool.or_eq_true_iff.mp h).elim
    (fun h1 => le_trans ((hc i j hne).trans (by norm_num)) (mono_units (of_decide_eq_true h1)))
    fun h1 => (Bool.or_eq_true_iff.mp h1).elim
      (fun h2 =>
        let u := Bool.and_eq_true_iff.mp h2
        le_trans ((hm _ _ u.2).trans (by norm_num)) (mono_units (of_decide_eq_true u.1)))
      fun h2 => (Bool.or_eq_true_iff.mp h2).elim
        (fun h3 =>
          let u := Bool.and_eq_true_iff.mp h3
          have hn : augmented r.additions i j = false := by simpa only [Bool.not_eq_true'] using u.2
          le_trans ((noncontact_ceiling hy hne hn).le.trans (by norm_num))
            (mono_units (of_decide_eq_true u.1)))
        fun h3 => (Bool.or_eq_true_iff.mp h3).elim
          (fun h4 =>
            let u := Bool.and_eq_true_iff.mp h4
            let w := Bool.and_eq_true_iff.mp u.2
            have hn : augmented r.additions i j = false := by simpa only [Bool.not_eq_true'] using w.1
            le_trans ((hz i j hne hn (eq_of_beq w.2)).trans (by norm_num))
              (mono_units (of_decide_eq_true u.1)))
          (fun h4 =>
            let u := Bool.and_eq_true_iff.mp h4
            le_trans ((outer_star hr hc hm hs u.2).trans (by norm_num))
              (mono_units (of_decide_eq_true u.1)))

theorem exterior_entry (hr : r ∈ targets) (ha : admissible Y) (hy : realizes Y r.additions)
    (hc : capped Y) (hm : below Y (40/100)) (hz : noCommon Y r.additions)
    (hs : starLaws Y r) (hne : i ≠ j) :
    ip Y i j ∈ Set.Icc (targetBox i j).lower (targetBox i j).upper :=
  let h := allPairs_sound ((CAP.Enum.allList_iff _ _).mp exterior_checked r hr) i j
  let w := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp h).resolve_left
    (fun h0 => hne (eq_of_beq h0)))
  ⟨outer_low ha hy hc w.1, outer_high hr hy hc hm hz hs hne w.2⟩

/-- All 136 C14 box inclusions for each of the 33 original labelings. -/
theorem exterior_boxes (hr : r ∈ targets) (ha : admissible Y) (hy : realizes Y r.additions)
    (hc : capped Y) (hm : below Y (40/100)) (hz : noCommon Y r.additions)
    (hs : starLaws Y r) : Exterior.boxes Y :=
  fun i j hij => by
    simpa only [ip,targetBox,Equiv.symm_apply_apply] using!
      exterior_entry hr ha hy hc hm hz hs (order.injective.ne hij)

end
end T17.Labels

