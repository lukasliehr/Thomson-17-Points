import T17.LabelsTurns
import T17.SeparationBridge

/-! C03. The no-common gap from completed harmonic squares and interpolation.
All indices in the matrix calculation are in the order of the configuration. -/
namespace T17.Labels.Gap
open T17.Separation Finset
noncomputable section

abbrev start : ℝ := -7/50
abbrev stop : ℝ := 55/100
abbrev top : ℝ := 734/1000
abbrev contact : ℝ := 33/100

/-- Both orientations of the third point are allowed. -/
def Cell (w z : AnchorWitness) (l h : ℝ) : Prop :=
  ∀ t ∈ Set.Icc l h, ∀ r ∈ Set.Icc (-1) top, ∀ s ∈ Set.Icc (-1) top,
    (r ≤ contact ∨ s ≤ contact) →
    (r+s)^2 ≤ 2+2*t → (r-s)^2 ≤ 2-2*t →
    0 < (h-t) * w.point t r s + (t-l) * z.point t r s

variable {Y : Config} {s : Nat} {i j : Vertex}

theorem ceiling (hu : energy Y ≤ U) : energy Y ≤ 106.05040484 :=
  hu.trans (by norm_num [U])

theorem witness_nonpos (ha : admissible Y) (hs : stationary Y) (hu : energy Y ≤ U)
    (hij : i ≠ j) (ht : gram Y i j ∈ Set.Icc start stop) {w : AnchorWitness}
    (hw : w.completion start stop) :
    ∑ k ∈ others i j, w.point (gram Y i j) (gram Y i k) (gram Y j k) ≤ 0 := by
  linarith only [accum ha hs w hij, hw Y ha i j hij ht, ceiling hu]

theorem reject (ha : admissible Y) (hs : stationary Y) (hu : energy Y ≤ U)
    (hij : i ≠ j) (ht : gram Y i j ∈ Set.Icc start stop)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ top)
    (hg : ∀ k ∈ others i j, gram Y i k ≤ contact ∨ gram Y j k ≤ contact)
    {w z : AnchorWitness} (hw : w.completion start stop) (hz : z.completion start stop)
    {l h : ℝ} (ht' : gram Y i j ∈ Set.Icc l h) (hcell : Cell w z l h) : False :=
  let t := gram Y i j
  let f := fun (p : AnchorWitness) k => p.point t (gram Y i k) (gram Y j k)
  have hp : 0 < ∑ k ∈ others i j, ((h-t) * f w k + (t-l) * f z k) :=
    sum_pos (fun k hk => hcell _ ht' _
      ⟨gram_neg_one ha i k,hc _ _ (Ne.symm (mem_erase.mp (mem_erase.mp hk).2).1)⟩ _
      ⟨gram_neg_one ha j k,hc _ _ (Ne.symm (mem_erase.mp hk).1)⟩ (hg k hk)
      (anchor_projection ha i j k).1 (anchor_projection ha i j k).2)
      (card_pos.mp (by simp [others_card hij]))
  have hn : (h-t) * (∑ k ∈ others i j, f w k) + (t-l) * (∑ k ∈ others i j, f z k) ≤ 0 :=
    add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht'.2) (witness_nonpos ha hs hu hij ht hw))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht'.1) (witness_nonpos ha hs hu hij ht hz))
  hp.not_ge (by simpa only [sum_add_distrib,mul_sum] using hn)

def Covered (l h : ℝ) : Prop :=
  ∀ t ∈ Set.Icc l h, ∃ w z : AnchorWitness, ∃ u v : ℝ,
    w.completion start stop ∧ z.completion start stop ∧
    t ∈ Set.Icc u v ∧ Cell w z u v

theorem interval {w z : AnchorWitness} {l h : ℝ}
    (hw : w.completion start stop) (hz : z.completion start stop)
    (hcell : Cell w z l h) : Covered l h :=
  fun _ ht => ⟨w,z,l,h,hw,hz,ht,hcell⟩

theorem join {l m h : ℝ} (a : Covered l m) (b : Covered m h) : Covered l h :=
  fun t ht => (le_total t m).elim (fun h1 => a t ⟨ht.1,h1⟩) (fun h1 => b t ⟨h1,ht.2⟩)

theorem real_cap (hc : capped Y) : ∀ i j, i ≠ j → gram Y i j ≤ top :=
  fun i j hij => by
    simpa only [ip,Equiv.symm_apply_apply] using! hc _ _ (order.injective.ne hij)

theorem not_both (hy : realizes Y s) (hz : Links.common s i j = [])
    {k : Vertex} (hk : k ∈ others (order.symm i) (order.symm j)) :
    gram Y (order.symm i) k ≤ contact ∨ gram Y (order.symm j) k ≤ contact :=
  have h1 : i ≠ order k := fun he =>
    (mem_erase.mp (mem_erase.mp hk).2).1 ((order.symm_apply_eq.mpr he).symm)
  have h2 : j ≠ order k := fun he =>
    (mem_erase.mp hk).1 ((order.symm_apply_eq.mpr he).symm)
  have h3 : ¬ (augmented s i (order k) = true ∧ augmented s j (order k) = true) :=
    fun h =>
      have hm : order k ∈ Links.common s i j :=
        List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange _,h.1⟩,h.2⟩
      List.not_mem_nil (hz ▸ hm)
  have h4 : ip Y i (order k) ≤ contact ∨ ip Y j (order k) ≤ contact :=
    (not_and_or.mp h3).imp
      (fun hn => (noncontact_ceiling hy h1 (Bool.eq_false_iff.mpr hn)).le)
      (fun hn => (noncontact_ceiling hy h2 (Bool.eq_false_iff.mpr hn)).le)
  by simpa only [ip, Equiv.symm_apply_apply] using! h4

theorem gap_of_covered (ha : admissible Y) (hs : stationary Y) (hy : realizes Y s)
    (hc : capped Y) (hu : energy Y ≤ U) (hcover : Covered start stop) :
    Anchors.separationGap Y s :=
  fun i j hij hz =>
    or_iff_not_imp_left.mpr fun h1 => lt_of_not_ge fun h2 =>
      have ht : gram Y (order.symm i) (order.symm j) ∈ Set.Icc start stop :=
        ⟨(by norm_num [start, Anchors.atHundred] :
          start ≤ Anchors.atHundred (-14)).trans (le_of_not_gt h1),
         h2.trans (by norm_num [stop, Anchors.atHundred])⟩
      (hcover _ ht).elim fun _ ⟨_,_,_,hw,hz',ht',hcell⟩ =>
        reject ha hs hu (order.symm.injective.ne hij) ht (real_cap hc)
          (fun _ => not_both hy hz) hw hz' ht' hcell

end
end T17.Labels.Gap

