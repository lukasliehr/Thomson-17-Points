import T17.LabelsBoxes
import T17.RankDomains

/-! C08 applied to arbitrary labels. The contacts here are those
of the input configuration in its original order. -/
noncomputable section
namespace T17.Screen5
open T17.Inner T17.Counts T17.Anchors T17.Separation Finset
open scoped RealInnerProductSpace

def joint (Y : Config) (i j : I) := neighbors Y i ∩ neighbors Y j

/-- The two C07 inequalities, before applying the marked-point comparison. -/
def OneGeometry (Y : Config) : Prop :=
  ∀ i j c, i ≠ j → j ∉ neighbors Y i → joint Y i j = {c} →
    gram Y i j < 295/1000 ∧
    (25/100 ≤ gram Y i j → gram Y i j + 1.172 < gram Y i c + gram Y j c)

variable {Y : Config} {i j k c : I}

theorem common_bound (h : k ∈ joint Y i j) :
    33/100 ≤ gram Y i k ∧ 33/100 ≤ gram Y j k :=
  ⟨(show (33:ℝ)/100 ≤ 0.33 by norm_num).trans (mem_neighbors.mp (mem_inter.mp h).1).2,
   (show (33:ℝ)/100 ≤ 0.33 by norm_num).trans (mem_neighbors.mp (mem_inter.mp h).2).2⟩

theorem common_other (h : k ∈ joint Y i j) : k ∈ others i j :=
  mem_erase.mpr ⟨(mem_neighbors.mp (mem_inter.mp h).2).1,
    mem_erase.mpr ⟨(mem_neighbors.mp (mem_inter.mp h).1).1,mem_univ _⟩⟩

theorem not_both (hk : k ∈ others i j) (hn : k ∉ joint Y i j) :
    gram Y i k ≤ 33/100 ∨ gram Y j k ≤ 33/100 :=
  have he : ¬(k ∈ neighbors Y i ∧ k ∈ neighbors Y j) := fun h => hn (mem_inter.mpr h)
  have hup {a : I} (h : k ≠ a) (hm : k ∉ neighbors Y a) : gram Y a k ≤ 33/100 :=
    (le_of_not_ge fun hl => hm (mem_neighbors.mpr ⟨h,hl⟩)).trans (by norm_num)
  (not_and_or.mp he).imp (hup (mem_erase.mp (mem_erase.mp hk).2).1) (hup (mem_erase.mp hk).1)

theorem exclude0 (ha : admissible Y) (hs : stationary Y) (hu : energy Y ≤ U)
    (hb : Local.BoxTests) (hij : i ≠ j) (hz : (joint Y i j).card = 0)
    {l r : ℤ} (h : covers l r)
    (hl : atHundred l ≤ gram Y i j) (hr : gram Y i j ≤ atHundred r) : False :=
  let ⟨b,hm,x,y⟩ := h _ hl hr
  let h₀ := Local.ordinary_check hb.plain_sound ha hs hu
  let h₁ := Local.zero hb.zero_sound ha hs hu
  have ht := band_pos hm x y
  let a := inputs ha h₀ (endpoints_mem b hm).1 ht (show (1:ℝ)^2 = 1 from one_pow _)
  let d := inputs ha h₀ (endpoints_mem b hm).2 ht (show (1:ℝ)^2 = 1 from one_pow _)
  have np (k) (hk : k ∈ others i j) := not_both (Y := Y) hk
    (by simp only [card_eq_zero.mp hz,notMem_empty,not_false_eq_true])
  (band_exclusion a.member d.member (a.noCommonAccount ha hs hij) (d.noCommonAccount ha hs hij)
    x y (width hm) (fun k hk => h₁ i j hij b hm x y k hk (np k hk))).not_ge hu

theorem zero_limits (ha : admissible Y) (hs : stationary Y) (hu : energy Y ≤ U)
    (hg : Rank.shortGap Y) (hb : Local.BoxTests) (hij : i ≠ j) (hz : (joint Y i j).card = 0) :
    gram Y i j < -23/100 ∨ 56/100 < gram Y i j :=
  (hg i j hij hz).imp
    (fun h => lt_of_not_ge fun h' => exclude0 ha hs hu hb hij hz covered_negative
      (by simpa [atHundred] using h') (by simpa [atHundred,gram,neg_div] using h))
    (fun h => lt_of_not_ge fun h' => exclude0 ha hs hu hb hij hz covered_positive
      (by simpa [atHundred,gram,neg_div] using h) (by simpa [atHundred] using h'))


theorem one_limit (ha : admissible Y) (hs : stationary Y) (hu : energy Y ≤ U)
    (hb : Local.BoxTests) (ho : OneGeometry Y) (hij : i ≠ j)
    (hn : j ∉ neighbors Y i) (hj : joint Y i j = {c}) :
    gram Y i j < 25/100 :=
  have he := ho i j c hij hn hj
  lt_of_not_ge fun h₁ =>
    have h₂ := he.1.le
    have ht := radius_pos ((by norm_num : (-1:ℝ) < 25/100).trans_le h₁)
      (h₂.trans_lt (by norm_num : (295:ℝ)/1000 < 1))
    let h₀ := Local.ordinary_check hb.plain_sound ha hs hu
    let hm := Local.one hb.one_sound ha hs hu
    let a := inputs ha h₀ oneAt ht (sign_sq (Y i) (Y j) (Y c))
    have hc : c ∈ joint Y i j := hj.symm ▸ mem_singleton_self c
    have hk := common_other hc
    have hh := common_bound hc
    have np (k) (hk : k ∈ others i j) :
        k = c ∨ gram Y i k ≤ 33/100 ∨ gram Y j k ≤ 33/100 :=
      or_iff_not_imp_left.mpr fun h => not_both hk (by simp only [hj,mem_singleton,h,not_false_eq_true])
    (one_anchor_exclusion a.member
      (a.oneCommonAccount ha hs hij hk (oriented_left _ _ _) (oriented_right _ _ _) (he.2 h₁))
      (fun k hk' => hm i j c hij hk h₁ h₂ hh.1 hh.2 k hk' (np k hk'))).not_ge hu

end T17.Screen5
