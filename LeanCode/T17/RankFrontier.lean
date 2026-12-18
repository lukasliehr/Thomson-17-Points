import T17.MapFrontier
import T17.RankProfile3
import T17.RankProfile5
import T17.RankProfile6
import T17.RankExample

/-!
# Applying the three shared comparisons to arbitrary graph6 labels

The proofs are transported along the labeling in Maps.Realizes. No
symmetry is assumed for an unknown competitor.
-/
noncomputable section
namespace T17.Rank
open Finset Counts
open scoped RealInnerProductSpace

structure Checked : Prop where
  third : H3.D.scheme.Checked
  fifth : H5.D.scheme.Checked
  sixth : H6.D.scheme.Checked

variable {Y : Config} (p : Equiv.Perm Label)

theorem neighbor_rename (i j : Label) :
    j ∈ neighbors (Y ∘ p) i ↔ p j ∈ neighbors Y (p i) := by
  simp [mem_neighbors,gram]

theorem degrees_rename (i : Label) :
    Counts.degree (Y ∘ p) i = Counts.degree Y (p i) :=
  card_bij (fun j _ => p j) (fun j h => (neighbor_rename p i j).mp h)
    (fun _ _ _ _ h => p.injective h) (fun j h =>
      ⟨p.symm j, by simpa only [neighbor_rename, p.apply_symm_apply] using! h,
        p.apply_symm_apply j⟩)

theorem common_rename (i j : Label) :
    (neighbors (Y ∘ p) i ∩ neighbors (Y ∘ p) j).card =
      (neighbors Y (p i) ∩ neighbors Y (p j)).card :=
  card_bij (fun k _ => p k)
    (fun k h => by simpa only [mem_inter, neighbor_rename] using h)
    (fun _ _ _ _ h => p.injective h)
    (fun k h => ⟨p.symm k,by simpa only [mem_inter, neighbor_rename,p.apply_symm_apply] using! h,
      p.apply_symm_apply k⟩)

theorem force_rename (hs : stationary Y) : stationary (Y ∘ p) :=
  fun i => (Equiv.sum_comp p (fun j => forceTerm (Y (p i)) (Y j))).trans (hs (p i))

variable {p}

theorem histogram_all (hw : Checked) (ha : admissible Y) (hs : stationary Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hd : Counts.Degrees Y) (hl : commonLimit Y) (hg : shortGap Y)
    {g : ℕ} (hr : Maps.Realizes Y g p) : Maps.Hist (Y ∘ p) g :=
  have h1 : admissible (Y ∘ p) := ⟨ha.1.comp p.injective, fun _ => ha.2 _⟩
  have h2 : ∀ i j, i ≠ j → gram (Y ∘ p) i j ≤ 0.734 :=
    fun _ _ e => hc _ _ (p.injective.ne e)
  have h3' : shortGap (Y ∘ p) :=
    fun i j e h => hg _ _ (p.injective.ne e) ((common_rename p i j).symm.trans h)
  have h4 : commonLimit (Y ∘ p) :=
    fun i j h => (common_rename p i j).trans_le (hl _ _ ((neighbor_rename p i j).mp h))
  have h5' : Counts.Degrees (Y ∘ p) :=
    ⟨fun i => (hd.lower (p i)).trans_eq (degrees_rename p i).symm,
      fun i => (degrees_rename p i).trans_le (hd.upper (p i))⟩
  have h6' : contactGraph (Y ∘ p) g := hr
  let hv := h6'.counts h5' h4
  let h7 := force_rename p hs
  ⟨legal_of_gap h1 h6' h2 h3' hv, H3.valid.histogram hw.third h1 h7 h2 h6' hv,
    H5.valid.histogram hw.fifth h1 h7 h2 h6' hv,
    H6.valid.histogram hw.sixth h1 h7 h2 h6' hv⟩

theorem exclude_first_rank (hw : H3.D.scheme.Checked)
    (ha : admissible Y) (hs : stationary Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hd : Counts.Degrees Y) (hl : commonLimit Y) (hg : shortGap Y)
    (hr : contactGraph Y graph0_10) : U < energy Y :=
  let hv := hr.counts hd hl
  rank0_10 ha (fun _ _ he => legal_pair ha hr hc hg hv he)
    (H3.valid.histogram hw ha hs hc hr hv)

end T17.Rank

