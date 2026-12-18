import T17.ExteriorMinor
import CAP.Enum.ListSound
import Mathlib.Data.List.GetD

namespace T17.Exterior.Minor
noncomputable section
open T17.Inner.K CAP.UniPos CAP.Enum

theorem chord_props {i j : I} (hij : i < j) :
    Raw.pi i j < rows.length ∧ 0 < (read i j).scale ∧ 0 < (read i j).start ∧
    ((read i j).start : ℤ)^2 * 1445000 ≤ (2890000 - 2*(cell i j).hi) * 2^120 ∧
    (2890000 - 2*(cell i j).lo) * 2^120 ≤
      (lastCut (read i j).start (read i j).cuts : ℤ)^2 * 1445000 :=
  have h := Labels.allPairs_sound chord_ok i j
  by
    simp only [chordCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Nat.blt_eq] at h
    simpa only [and_assoc] using h.resolve_left (not_le.mpr hij)

theorem read_ok {i j : I} (hij : i < j) : test (read i j) = true :=
  have h := (chord_props hij).1
  have he : read i j ∈ rows := by
    rw [read, List.getD_eq_getElem _ _ h]
    exact List.getElem_mem _
  (allList_iff _ _).mp sign_ok _ he

theorem positive_chord {i j : I} (hij : i < j) {t : ℝ}
    (ht : t ∈ Set.Icc (cell i j).lower (cell i j).upper) :
    0 < Real.sqrt (2 - 2*t) ∧ 1 - Real.sqrt (2 - 2*t)^2 / 2 = t ∧
    0 ≤ pEvalG par (read i j).coeff (Real.sqrt (2-2*t)) :=
  let w := read i j
  let x := cell i j
  let h := chord_props hij
  have hl : (x.lo : ℝ) / 1445000 ≤ t := ht.1
  have hu : t ≤ (x.hi : ℝ) / 1445000 := ht.2
  have hs : 0 < (w.start : ℝ) := by exact_mod_cast h.2.2.1
  have h₁ : (w.start : ℝ)^2 * 1445000 ≤ (2890000 - 2*x.hi) * 2^120 := by
    exact_mod_cast h.2.2.2.1
  have h₂ : (2890000 - 2*(x.lo : ℝ)) * 2^120 ≤
      (lastCut w.start w.cuts : ℝ)^2 * 1445000 := by
    exact_mod_cast h.2.2.2.2
  have hd : 0 < 2-2*t := by linarith only [hu, h₁, sq_pos_of_pos hs]
  let z := Real.sqrt (2-2*t)
  have hz := Real.sqrt_pos_of_pos hd
  have hd' : z^2 = 2-2*t := Real.sq_sqrt hd.le
  have hlo : w.start / (2:ℝ)^60 ≤ z :=
    le_of_sq_le_sq (by linarith only [hu, hd', h₁]) hz.le
  have hhi : z ≤ lastCut w.start w.cuts / (2:ℝ)^60 :=
    le_of_sq_le_sq (by linarith only [hl, hd', h₂]) (by positivity)
  ⟨hz, by linarith only [hd'], (checkPoly_sound par w.coeff w.start w.cuts (read_ok hij) z
    (by simpa only [par, Nat.cast_zero, sub_zero] using hlo)
    (by simpa only [par, Nat.cast_zero, sub_zero] using hhi)).1⟩

private theorem of_minor {x p s a e b : ℝ} (hx : 0 < x) (hs : 0 < s)
    (hp : 0 ≤ p) (he : p - s * (1 - x * (a - e - b)) = 0) :
    a ≤ x⁻¹ + e + b :=
  have h₁ := nonneg_of_mul_nonneg_right (hp.trans_eq (sub_eq_zero.mp he)) hs
  have h₂ : a - e - b ≤ 1 / x :=
    (le_div_iff₀ hx).mpr ((mul_comm _ _).trans_le (sub_nonneg.mp h₁))
  by simpa only [one_div] using (show a ≤ 1 / x + e + b by linarith only [h₂])

theorem checked_pair {i j : I} (hij : i < j) (h : matchesRow i j = true) :
    Raw.aim.PairValid i j :=
  fun t ht =>
    let x := Real.sqrt (2 - 2*t)
    let hx := positive_chord hij ht
    have hnum := zero_sound (a := identity i j) pack_good h x 0 0
    have hscale : 0 < ((read i j).scale : ℝ) := Nat.cast_pos.mpr (chord_props hij).2.1
    by
      simp only [identity, val_sub, coeff_val, val_mul, val_nat, liability_val, val_X0,
        val_divide _ _ (by decide : 0 < 2), Nat.cast_one, Nat.cast_ofNat] at hnum
      rw [← pow_two, show 1 - x^2 / 2 = t from hx.2.1] at hnum
      exact of_minor hx.1 hscale hx.2.2 hnum

theorem checked_pairs (h : ∀ i j : I, i < j → matchesRow i j = true) : Raw.PairsOK :=
  fun i j hij => checked_pair hij (h i j hij)

def ok (i j : I) := if i < j then matchesRow i j else true

end
end T17.Exterior.Minor
