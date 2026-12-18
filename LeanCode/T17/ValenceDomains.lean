import T17.ValenceCurve
import T17.ValenceTotals

/-! The scalar comparisons and the two labelled coordinate domains. -/
noncomputable section
namespace T17.Valence
open Curves T17.Inner Rank

def tie (D : Data) : Prop :=
  ∀ a b : Cl, ¬(a=2 ∧ b=2) →
    split_ok (D.directed a b) (D.directed b a) (D.rad (edge a b)).force

instance (D : Data) : Decidable (tie D) := by
  unfold tie
  infer_instance

theorem low_tie : tie low := by decide +kernel
theorem high_tie : tie high := by decide +kernel

def proper (D : Data) : Prop := fits D.inv ∧ ∀ e, fits (D.rad e)

instance (q : Curve) : Decidable (fits q) := by
  unfold fits
  infer_instance

instance (D : Data) : Decidable (proper D) := by
  unfold proper
  infer_instance

theorem low_proper : proper low := by decide +kernel
theorem high_proper : proper high := by decide +kernel

def radial_rows (D : Data) : Prop := ∀ e, ∃ r, (D.rad e).verifiedRadial r = true

theorem low_radial : radial_rows low := by
  intro e
  fin_cases e
  · exact ⟨_, lowRadial0_ok⟩
  · exact ⟨_, lowRadial1_ok⟩
  · exact ⟨_, lowRadial2_ok⟩

theorem high_radial : radial_rows high := by
  intro e
  fin_cases e
  · exact ⟨_, highRadial0_ok⟩
  · exact ⟨_, highRadial1_ok⟩
  · exact ⟨_, highRadial2_ok⟩

theorem combine (D : Data) (hp : proper D) (ht : tie D) {l r : Row}
    (hi : D.inv.verifiedInv l r = true) (hr : radial_rows D)
    (h0 : D.Checked 2 0 0) (h1 : D.Checked 2 0 1)
    (h2 : D.Checked 2 1 1) (h3 : D.Checked 1 1 1) :
    D.Valid := by
  refine ⟨fun _ hu => Curve.inverse_sound hi (within hp.1 hu), ?_, h0, h1, h2, h3⟩
  intro a b h t hu
  obtain ⟨w, hw⟩ := hr (edge a b)
  have hs := Curve.radial_sound hw (within (hp.2 _) hu)
  rw [linear_eq (hp.2 _) (ht _ _ h)] at hs
  exact hs.trans_eq (by unfold Data.weight; ring)

def sortY (Y : Config) (o : I) (A : Finset I) := Y ∘ order o A
def cap (Y : Config) := ∀ i j, i ≠ j → gram Y i j ≤ 0.734

theorem cap_sorted {Y : Config} (hc : cap Y) (o : I) (A : Finset I) :
    cap (sortY Y o A) :=
  fun _ _ h => hc _ _ ((order o A).injective.ne h)

theorem low_eq : (low.income:ℝ)/2^48 = Counts.lowScore := by
  have h : low.income = 3*22310117917525 + 39*25934321107310 +
      78*28907671231150 + 560*47352774700181 := by decide +kernel
  norm_num [h, Counts.lowScore, Counts.poleScore, Nat.choose]

theorem high_eq : (high.income:ℝ)/2^48 = Counts.highScore := by
  have h : high.income = 21*37908430978601 + 63*28625574101455 +
      36*25512855391625 + 560*47024668484236 := by decide +kernel
  norm_num [h, Counts.highScore, Counts.poleScore, Nat.choose]

theorem box (Y : Config) (ha : admissible Y) (hc : cap Y) {i j : I} (h : i ≠ j) :
    (Bern.Span.mk (-1000) 734).contains (gram Y i j) := by
  have hmin : -1 ≤ gram Y i j := gram_lower ha i j
  norm_num [Bern.Span.contains]
  constructor <;> linarith only [hmin, hc i j h]

theorem outside (D : Data) {i j : I} (hi : i ≠ 0) (hj : j ≠ 0) :
    edge (D.classes i) (D.classes j) = 2 := by
  rw [edge, if_neg (show D.classes i ≠ 2 from kind_ne _ hi),
    if_neg (show D.classes j ≠ 2 from kind_ne _ hj)]

theorem low_domain {Y : Config} (ha : admissible Y) (hc : cap Y)
    (ht : ∀ j : I, 3 < j.val → gram Y 0 j ≤ 0.35) : low.domain Y := by
  intro i j h
  have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt h)
  by_cases hi : i = 0
  · by_cases he : j.val ≤ 3 <;>
      simp only [hi, Data.classes, edge, if_true, if_false,
        show low.d = 3 by rfl, kind, if_neg hj, he]
    · exact box Y ha hc hj.symm
    · change (Bern.Span.mk (-1000) 350).contains (gram Y 0 j)
      exact ⟨(box Y ha hc hj.symm).1, by
        norm_num
        linarith only [ht j (lt_of_not_ge he)]⟩
  · rw [outside low hi hj]
    exact box Y ha hc h.ne

theorem high_domain {Y : Config} (ha : admissible Y) (hc : cap Y)
    (ht : ∀ j : I, j ≠ 0 → j.val ≤ 7 → 0.33 ≤ gram Y 0 j) : high.domain Y := by
  intro i j h
  have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt h)
  by_cases hi : i = 0
  · by_cases he : j.val ≤ 7 <;>
      simp only [hi, Data.classes, edge, if_true, if_false,
        show high.d = 7 by rfl, kind, if_neg hj, he]
    · change (Bern.Span.mk 330 734).contains (gram Y 0 j)
      exact ⟨by
        norm_num
        linarith only [ht j hj he], (box Y ha hc hj.symm).2⟩
    · exact box Y ha hc hj.symm
  · rw [outside high hi hj]
    exact box Y ha hc h.ne

theorem low_sort {Y : Config} {o : I} {A : Finset I} (ho : o ∉ A) (hd : A.card = 3)
    (ht : ∀ j, j ≠ o → j ∉ A → gram Y o j ≤ 0.35) :
    ∀ j : I, 3 < j.val → gram (sortY Y o A) 0 j ≤ 0.35 := by
  intro j hj
  have e : order o A 0 = o := (pole_order _ _ _).mpr rfl
  have ex : ¬(order o A j = o ∨ order o A j ∈ A) :=
    fun h => hj.not_ge (hd ▸ (first_order ho j).mp h)
  simpa only [sortY, gram, Function.comp_apply, e] using
    ht (order o A j) (fun h => ex (.inl h)) (fun h => ex (.inr h))

theorem high_sort {Y : Config} {o : I} {A : Finset I} (ho : o ∉ A) (hd : A.card = 7)
    (ht : ∀ j ∈ A, 0.33 ≤ gram Y o j) :
    ∀ j : I, j ≠ 0 → j.val ≤ 7 → 0.33 ≤ gram (sortY Y o A) 0 j := by
  intro j hj hj'
  have e : order o A 0 = o := (pole_order _ _ _).mpr rfl
  have hm := ((first_order ho j).mpr (hd.symm ▸ hj')).resolve_left
    (fun f => hj ((pole_order o A j).mp f))
  simpa only [sortY, gram, Function.comp_apply, e] using ht (order o A j) hm

end T17.Valence

