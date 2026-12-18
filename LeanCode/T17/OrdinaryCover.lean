import T17.OrdinaryBound
import Mathlib.Data.List.GetD
import T17.LabelsShift

/-! The ordered chord box reaches one of 56 triples of ordered
Gram intervals. Equalities at interval cuts are included. -/
namespace T17.Anchors.PlainProof
noncomputable section
open T17.Anchors.Local T17.Separation Finset

abbrev Range (t : ℝ) : Prop := -1 ≤ t ∧ t ≤ 7340000001/10^10

theorem adjacent (k : Band) (hk : k < 5) :
    right k = left ⟨k.val+1, Nat.succ_lt_succ hk⟩ :=
  congrArg (fun a : Fin 7 => (endpoint a : ℝ) / 10^10) (Fin.ext rfl)

theorem first : left 0 = -1 := by norm_num [left,show endpoint 0 = -10000000000 by decide]
theorem last : right 5 = 7340000001/10^10 := by norm_num [right,endpoint,Fin.succ]

def below (t : ℝ) : Finset Band :=
  Finset.univ.filter fun i => left i ≤ t

theorem inhabited {t : ℝ} (h : Range t) : (below t).Nonempty :=
  ⟨0,mem_filter.mpr ⟨mem_univ _,first.trans_le h.1⟩⟩

def locate {t : ℝ} (h : Range t) := (below t).max' (inhabited h)

theorem locate_mono {u v : ℝ} (hu : Range u) (hv : Range v) (he : u ≤ v) :
    locate hu ≤ locate hv :=
  have hmem := (below u).max'_mem (inhabited hu)
  le_max' (below v) (locate hu) (mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hmem).2).trans he⟩)

theorem locate_mem {u : ℝ} (hu : Range u) :
    u ∈ Set.Icc (left (locate hu)) (right (locate hu)) :=
  let i := locate hu
  have hmem := (below u).max'_mem (inhabited hu)
  ⟨(mem_filter.mp hmem).2,
    if h : i < 5 then
      have e := adjacent i h
      le_of_not_gt fun hgt =>
        let j : Band := ⟨i.val+1, Nat.succ_lt_succ h⟩
        have hm : j ∈ below u := mem_filter.mpr ⟨mem_univ _, e.symm.trans_le hgt.le⟩
        have hl : j ≤ i := le_max' _ _ hm
        (show i < j from Nat.lt_succ_self _).not_ge hl
    else
      have h5 : i = 5 := (by decide : ∀ x : Band, ¬ x < 5 → x = 5) i h
      hu.2.trans_eq (last.symm.trans (congrArg right h5.symm))⟩

theorem on_segment {x : ℝ} (hx : x ∈ Set.Icc Labels.Gap.xMin (2:ℝ)) : Range (pairT x) :=
  have h₁ := pow_le_pow_left₀ (by norm_num [Labels.Gap.xMin] :
    0 ≤ Labels.Gap.xMin) hx.1 2
  have h₂ := pow_le_pow_left₀ ((by norm_num [Labels.Gap.xMin] :
    0 ≤ Labels.Gap.xMin).trans hx.1) hx.2 2
  by
    simp only [Range,pairT,Labels.Gap.xMin] at *
    constructor <;> linarith only [h₁,h₂]

theorem reverse_lt {x y : ℝ} (hx : x ∈ Set.Icc Labels.Gap.xMin (2:ℝ)) (h : x ≤ y) :
    pairT y ≤ pairT x :=
  sub_le_sub_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ ((by norm_num [Labels.Gap.xMin] : 0 ≤ Labels.Gap.xMin).trans hx.1)
      h 2) (by norm_num)) _

def AllFor (n : Fin 11) : Prop :=
  ∀ i j k : Band, j ≤ i → k ≤ j →
    ActiveSign (approx n) (endpointWitness n) i j k

theorem on_gram {n : Fin 11} (h : AllFor n) {r s t : ℝ}
    (hr : Range r) (hs : Range s) (ht : Range t) (h₁ : s ≤ r) (h₂ : t ≤ s)
    (hg : 0 ≤ Labels.Many.Δ r s t) : 0 ≤ L (endpointWitness n) r s t :=
  let ⟨x,hx,ex⟩ := Labels.Floor.coordinate (endpoints _).1 (locate_mem hr)
  let ⟨y,hy,ey⟩ := Labels.Floor.coordinate (endpoints _).1 (locate_mem hs)
  let ⟨z,hz,ez⟩ := Labels.Floor.coordinate (endpoints _).1 (locate_mem ht)
  have hn := h _ _ _ (locate_mono hs hr h₁) (locate_mono ht hs h₂) x y z hx hy hz
    (by simpa only [axis, ex,ey,ez] using hg)
  le_trans (by simpa only [axis,ex,ey,ez] using hn)
    (active_le n (locate_mem hr) (locate_mem hs) (locate_mem ht))

theorem chord_inverse {x : ℝ} (hx : x ∈ Set.Icc Labels.Gap.xMin (2:ℝ)) :
    chord (pairT x) = x :=
  have he : 2 - 2*pairT x = x^2 := by unfold pairT; ring
  by rw [chord,he,Real.sqrt_sq ((by norm_num [Labels.Gap.xMin] :
    0 ≤ Labels.Gap.xMin).trans hx.1)]

theorem on_chord {n : Fin 11} (h : AllFor n) (x y z : ℝ) (hb : Local.Box x y z)
    (hxy : x ≤ y) (hyz : y ≤ z) : 0 ≤ plain (endpointWitness n) x y z :=
  have hx := on_segment hb.1
  have hy := on_segment hb.2.1
  have hz := on_segment hb.2.2.1
  have hl := on_gram h hx hy hz (reverse_lt hb.1 hxy) (reverse_lt hb.2.1 hyz) hb.2.2.2
  have g := plain_eq (endpointWitness n) (upper (locate_mem hx)) (upper (locate_mem hy))
    (upper (locate_mem hz))
  have p := scale_pos (upper (locate_mem hx)) (upper (locate_mem hy)) (upper (locate_mem hz))
  by
    rw [chord_inverse hb.1, chord_inverse hb.2.1, chord_inverse hb.2.2.1] at g
    rw [chord_inverse hb.1, chord_inverse hb.2.1, chord_inverse hb.2.2.1] at p
    exact (mul_nonneg p.le hl).trans_eq g.symm

theorem in_list {w : Witness} (hw : w ∈ witnesses) : ∃ n, w = endpointWitness n :=
  let ⟨k,hk,hv⟩ := List.mem_iff_getElem.mp hw
  have hn : k < 11 := hk
  ⟨⟨k,hn⟩, hv.symm.trans (List.getD_eq_getElem _ _ hk).symm⟩

theorem from_rows (h : ∀ n, AllFor n) :
    ∀ w ∈ witnesses, ∀ x y z, Local.Box x y z → x ≤ y → y ≤ z → 0 ≤ plain w x y z :=
  fun _ hw => (in_list hw).elim fun n e => e.symm ▸ on_chord (h n)

end
end T17.Anchors.PlainProof

