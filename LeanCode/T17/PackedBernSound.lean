import T17.PackedBernCheck
import T17.PackedBernValue
import T17.PackedExtend

namespace T17.Packed.Bern
open Finset

noncomputable section

theorem D_pos : (0 : ℝ) < D := by norm_num [D]

theorem ratio_bound (z n d : ℤ) (hd : 0 < d)
    (h : z*d ≤ 2^26*n ∧ 2^26*n ≤ (z+1)*d) : Rounded z ((n:ℝ) / d) :=
  let hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let h1 : (z:ℝ)*d ≤ 2^26*n := by exact_mod_cast h.1
  let h2 : (2:ℝ)^26*n ≤ ((z:ℝ)+1)*d := by exact_mod_cast h.2
  by simpa only [Rounded, mul_div_assoc] using
    And.intro ((le_div_iff₀ hd').mpr h1) ((div_le_iff₀ hd').mpr h2)

theorem weight_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (i : Fin 12) :
    0 ≤ weight u v i :=
  mul_nonneg (pow_nonneg hu _) (pow_nonneg hv _)

variable {f : Data} {start : ℕ} {a b : ℤ} {r : ℝ}

theorem segment_sound (h : checkSegment f start a b = true)
    (hl : (a:ℝ) / D ≤ r) (hu : r ≤ (b:ℝ) / D) :
    Nonempty (Interpolation f start 12 (ratios 5 r)) := by
  simp only [checkSegment, Bool.and_eq_true, decide_eq_true_eq] at h
  exact
    let u := r * D - (a:ℝ)
    let v := (b:ℝ) - r * D
    let hu' : 0 ≤ u := sub_nonneg.mpr ((div_le_iff₀ D_pos).mp hl)
    let hv' : 0 ≤ v := sub_nonneg.mpr ((le_div_iff₀ D_pos).mp hu)
    let hab : (a:ℝ) < b := Int.cast_lt.mpr h.1.2
    let hvu : 0 < u + v := by linarith only [hab]
    let hr := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr h.1.1) D_pos) hl
    let e : (a:ℝ)*v + (b:ℝ)*u = (D:ℝ)*(u+v)*r := by ring
    let hpos : 0 < 1024 * (D:ℝ)^11 * (u+v)^11 * r :=
      mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos D_pos _)) (pow_pos hvu _)) hr
    ⟨{
      weight := weight u v
      den := fun i => (denom a b i : ℝ)
      num := fun i k => (num a b k i : ℝ)
      nonneg := weight_nonneg hu' hv'
      pos := fun i => Int.cast_pos.mpr (h.2 i).1
      sum_pos := hpos.trans_eq (denom_eval a b u v r e).symm
      rounded := fun i k => ratio_bound _ _ _ (h.2 i).1 ((h.2 i).2 k)
      repr := fun k => num_eval a b u v r e hr k
    }⟩

theorem locate (q : ℕ → ℝ) (l : ℕ) (hl : q l ≤ r) :
    ∀ h : ℕ, l < h → r ≤ q h →
      ∃ s : ℕ, l ≤ s ∧ s < h ∧ q s ≤ r ∧ r ≤ q (s+1)
  | 0, h, _ => (Nat.not_lt_zero _ h).elim
  | h+1, hlt, hh =>
    if hs : l < h then
      if hr : r ≤ q h then
        let ⟨s, hlo, hhi, hs₁, hs₂⟩ := locate q l hl h hs hr
        ⟨s, hlo, by omega, hs₁, hs₂⟩
      else ⟨h, hs.le, Nat.lt_succ_self h, le_of_not_ge hr, hh⟩
    else ⟨h, by omega, Nat.lt_succ_self h, (show l = h by omega) ▸ hl, hh⟩

def gridAt (x y : ℤ) (s : ℕ) : ℝ := (endpoint x y s : ℝ) / D

theorem rows_sound {x y : ℤ} (h : checkRows f x y = true)
    (l u : Trees.Cut) (hlu : l < u)
    (hl : gridAt x y l ≤ r) (hu : r ≤ gridAt x y u) :
    Nonempty (Interpolation f (l.val*12) ((u.val-l.val)*12) (ratios 5 r)) := by
  obtain ⟨s, h₁, h₂, hlo, hhi⟩ := locate (gridAt x y) l hl u hlu hu
  exact
    let hs : Fin 32 := ⟨s, by omega⟩
    let he := (of_decide_eq_true h) hs
    let e : Fin 12 → Fin ((u.val-l.val)*12) := fun i =>
      ⟨i.val + (s-l.val)*12, by omega⟩
    let hf : Function.Injective e := fun i j hij =>
      Fin.ext (Nat.add_right_cancel (congrArg Fin.val hij))
    (segment_sound he hlo hhi).elim fun p => widen p hf
      (fun i => show i.val + (s-l.val)*12 + l.val*12 = i.val + s*12 from by omega)

end
end T17.Packed.Bern
