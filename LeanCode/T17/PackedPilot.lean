import T17.PackedV34Result
import T17.LabelsLarge
import T17.LabelsCommon
import T17.Minimizer

/-!
C16. A direct pilot's product box follows from its marked graph.
Labels are in the paper's order, while the input configuration is in Showcase order.
-/
namespace T17.Pilot

open Labels V34Batch Finset
open scoped RealInnerProductSpace
noncomputable section

variable {Y : Config} {s : ℕ} {m : ℝ} {i j : Vertex} {v : Bool}

/-- The A11 upper bounds needed for nonedges, apart from the contact threshold. -/
structure Upper (Y : Config) (s : ℕ) : Prop where
  zero : ∀ i j, i ≠ j → augmented s i j = false → (Links.common s i j).length = 0 →
    ip Y i j ≤ -23 / 100
  one : ∀ i j, i ≠ j → augmented s i j = false → (Links.common s i j).length = 1 →
    ip Y i j ≤ 25 / 100
  many : ∀ i j, i ≠ j → augmented s i j = false → 3 ≤ (Links.common s i j).length →
    ip Y i j ≤ 267 / 1000

def den (s : ℕ) (W : Finset Vertex) : ℤ :=
  ∑ u ∈ W, ∑ w ∈ W, if u = w then 1000 else if augmented s u w then 734 else 330

theorem den_eq (s : ℕ) (W : Finset Vertex) :
    (den s W : ℝ) = 1000 * denominator s W := by
  simp only [den, denominator, Int.cast_sum, mul_sum]
  exact sum_congr rfl fun u _ => sum_congr rfl fun w _ => by
    unfold pairCap
    split_ifs <;> norm_num

def low (v : Bool) (s : ℕ) (i j : Vertex) : ℤ :=
  if joins (representative v) i j then (if v then 395 else 380)
  else if augmented s i j then 330 else -1000

def high (s : ℕ) (i j : Vertex) : ℤ :=
  if augmented s i j then (if edge diagonals i j then 650 else 734)
  else if (Links.common s i j).length = 0 then -230
  else if (Links.common s i j).length = 1 then 250
  else if (Links.common s i j).length = 2 then 330 else 267

def fits (v : Bool) (s : ℕ) (i j : Vertex) (I : Interval) : Prop :=
  let W := (Links.common s i j).toFinset
  i ≠ j ∧ 0 < I.m ∧ 0 < I.n ∧ high s i j * I.n ≤ I.h * 1000 ∧
    (I.l * 1000 ≤ low v s i j * I.m ∨
      (0 < W.card ∧ (I.l + I.m) * den s W * 20 ≤ (W.card : ℤ)^2 * 4356 * I.m))

instance (v : Bool) (s : ℕ) (i j : Vertex) (I : Interval) : Decidable (fits v s i j I) :=
  by unfold fits; infer_instance

def Fits (v : Bool) (s : ℕ) (cells : Trees.Pair → Fin 10) : Prop :=
  ∀ p : Trees.Pair, fits v s (Packed.unpair p).1 (Packed.unpair p).2 (bounds (cells p))

set_option maxHeartbeats 4000000 in
theorem v34_fits : Fits true ((patterns true)[34]?.getD 0) cell := by
  unfold Fits
  decide +kernel

theorem low_bound (ha : admissible Y) (h : hasMark Y v s m) (hl : pilotFloor v ≤ m) :
    (low v s i j : ℝ) / 1000 ≤ ip Y i j :=
  if h₁ : joins (representative v) i j = true then
    let hu := hl.trans_eq (h.2.1.symm.trans (value_of_joins Y h₁))
    by cases v <;> norm_num [low, h₁, pilotFloor] at hu ⊢ <;> exact hu
  else if h₂ : augmented s i j = true then
    by simpa [low, h₁, h₂] using (show (330:ℝ)/1000 ≤ ip Y i j by
      linarith only [contact_floor h.1 h₂])
  else by
    simpa [low, h₁, h₂, ip] using neg_one_le_real_inner_of_norm_eq_one
      (ha.2 (order.symm i)) (ha.2 (order.symm j))

theorem high_bound (hc : capped Y) (he : Upper Y s) (hne : i ≠ j)
    (h : hasMark Y v s m) (hu : m ≤ 65 / 100) :
    ip Y i j ≤ (high s i j : ℝ) / 1000 := by
  unfold high
  split_ifs with h₁ h₂ h₃ h₄ h₅
  · exact (h.2.2 i j h₂).trans (hu.trans (by norm_num))
  · exact (hc i j hne).trans (by norm_num)
  · exact (he.zero i j hne (Bool.eq_false_iff.mpr h₁) h₃).trans (by norm_num)
  · exact (he.one i j hne (Bool.eq_false_iff.mpr h₁) h₄).trans (by norm_num)
  · exact (noncontact_ceiling h.1 hne (Bool.eq_false_iff.mpr h₁)).le.trans (by norm_num)
  · exact (he.many i j hne (Bool.eq_false_iff.mpr h₁) (by omega)).trans (by norm_num)


theorem cs_ok (ha : admissible Y) (hy : realizes Y s) (hc : capped Y)
    {l q : ℤ} (hm : 0 < q) (W : Finset Vertex)
    (hw : ∀ k ∈ W, k ∈ Links.common s i j) (hpos : 0 < W.card)
    (hk : (l + q) * den s W * 20 ≤ (W.card : ℤ)^2 * 4356 * q) :
    (l:ℝ)/q ≤ ip Y i j :=
  let he := card_pos.mp hpos
  let hn := (Labels.denominator_pos s he)
  let hq : (0:ℝ) < q := Int.cast_pos.mpr hm
  let hk' : ((l:ℝ)+q) * (den s W:ℝ) * 20 ≤ (W.card:ℝ)^2 * 4356 * q :=
    by exact_mod_cast hk
  let hden : ((l:ℝ)+q) * (1000 * denominator s W) * 20 ≤ (W.card:ℝ)^2 * 4356 * q :=
    by simpa only [den_eq] using hk'
  let hp : ((l:ℝ)+q)/q ≤ (W.card * (66 / 100 : ℝ)) ^ 2 / (2 * denominator s W) :=
    (div_le_div_iff₀ hq (mul_pos (by norm_num) hn)).mpr (by linarith only [hden])
  le_trans (le_sub_iff_add_le.mpr (by simpa only [add_div, div_self hq.ne'] using hp))
    (Labels.common_cauchy ha hy hc W he hw)

theorem fits_mem (ha : admissible Y) (hc : capped Y) (he : Upper Y s)
    (h : hasMark Y v s m) (hl : pilotFloor v ≤ m) (hu : m ≤ 65/100)
    {I : Interval} (hf : fits v s i j I) : I.Mem (ip Y i j) :=
  let ⟨hne, hm, hn, hh, hlo⟩ := hf
  let hm' : (0:ℝ) < I.m := Int.cast_pos.mpr hm
  let hn' : (0:ℝ) < I.n := Int.cast_pos.mpr hn
  ⟨hlo.elim
    (fun hl' => le_trans
      ((div_le_div_iff₀ hm' (by norm_num : (0:ℝ)<1000)).mpr (by exact_mod_cast hl'))
      (low_bound ha h hl))
    (fun hx => cs_ok ha h.1 hc hm (Links.common s i j).toFinset
      (fun _ hk => List.mem_toFinset.mp hk) hx.1 hx.2),
   (high_bound hc he hne h hu).trans
     ((div_le_div_iff₀ (by norm_num : (0:ℝ)<1000) hn').mpr (by exact_mod_cast hh))⟩

theorem reorder (Y : Config) : congruent (Y ∘ order.symm) Y :=
  ⟨LinearIsometryEquiv.refl ℝ V, order.symm, fun _ => rfl⟩

theorem v34_direct (ha : admissible Y) (hu : energy Y ≤ U) (hc : capped Y) (he : Upper Y s)
    (hi : (patterns true)[34]? = some s) (h : hasMark Y true s m)
    (hlo : pilotFloor true ≤ m) (hhi : m ≤ 65/100) : False :=
  let hfit : Fits true s cell := by simpa only [hi, Option.getD_some] using v34_fits
  let hd : domain (Y ∘ order.symm) :=
    fun p => fits_mem ha hc he h hlo hhi (hfit p)
  V34Batch.no_minimizer (admissible_congruent (reorder Y) ha)
    ((energy_congruent (reorder Y)).le.trans hu) hd

end
end T17.Pilot

#print axioms T17.Pilot.v34_direct

