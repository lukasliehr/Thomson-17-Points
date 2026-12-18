import T17.LabelsClosed

/-! C03 in arbitrary labels. No graph coverage or labelling assumption
occurs in either the cap or the zero-common gap. -/
namespace T17
open T17.Labels T17.Separation
noncomputable section

namespace Labels.Gap
open Finset

variable {Y : Config} {i j : Vertex}

theorem witness_nonpos' (ha : admissible Y) (hs : stationary Y) (hu : energy Y ≤ 106.05040484)
    (hij : i ≠ j) (ht : gram Y i j ∈ Set.Icc start stop) {w : AnchorWitness}
    (hw : w.completion start stop) :
    ∑ k ∈ others i j, w.point (gram Y i j) (gram Y i k) (gram Y j k) ≤ 0 := by
  linarith only [accum ha hs w hij, hw Y ha i j hij ht, hu]

theorem reject' (ha : admissible Y) (hs : stationary Y) (hu : energy Y ≤ 106.05040484)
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
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht'.2) (witness_nonpos' ha hs hu hij ht hw))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht'.1) (witness_nonpos' ha hs hu hij ht hz))
  hp.not_ge (by simpa only [sum_add_distrib,mul_sum] using hn)


end Labels.Gap

theorem C03_no_common {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (hu : energy Y ≤ 106.05040484) {i j : Fin 17} (hij : i ≠ j)
    (hn : ∀ k, k ≠ i → k ≠ j → gram Y i k ≤ 0.33 ∨ gram Y j k ≤ 0.33) :
    gram Y i j < -0.14 ∨ 0.55 < gram Y i j :=
  have hc : ∀ i j, i ≠ j → gram Y i j ≤ Gap.top :=
    fun _ _ h => (C03_cap ha hs hu _ _ h).trans_eq (by norm_num [Gap.top])
  have hg : ∀ k ∈ others i j, gram Y i k ≤ Gap.contact ∨ gram Y j k ≤ Gap.contact :=
    fun k hk =>
      have h := hn k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        (Finset.mem_erase.mp hk).1
      h.imp (fun e => e.trans_eq (by norm_num [Gap.contact]))
        (fun e => e.trans_eq (by norm_num [Gap.contact]))
  or_iff_not_imp_left.mpr fun hl => lt_of_not_ge fun hh =>
    have ht : gram Y i j ∈ Set.Icc Gap.start Gap.stop :=
      ⟨(by norm_num [Gap.start] : Gap.start ≤ -0.14).trans (le_of_not_gt hl),
       hh.trans (by norm_num [Gap.stop])⟩
    (gap_covered _ ht).elim fun _ ⟨_,_,_,hw,hz,ht',hcell⟩ =>
      Gap.reject' ha hs hu hij ht hc hg hw hz ht' hcell

theorem C03 {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (hu : energy Y ≤ 106.05040484) :
    ∀ i j, i ≠ j → gram Y i j < 0.734 ∧
      ((∀ k, k ≠ i → k ≠ j → gram Y i k ≤ 0.33 ∨ gram Y j k ≤ 0.33) →
        gram Y i j < -0.14 ∨ 0.55 < gram Y i j) :=
  fun i j hij => ⟨C03_strict ha hs hu i j hij,C03_no_common ha hs hu hij⟩

end
end T17

