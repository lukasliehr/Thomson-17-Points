import T17.LinksGrid
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Directed rounding and interpolation for the chord grids. -/
namespace T17.Links
open CAP.Enum
noncomputable section

def chord (s k : Nat) : ℝ := (cut s k : ℝ) / D

def product (s k : Nat) : ℝ := 1 - chord s k ^ 2 / 2

def num (s k : Nat) : Int := 2 * (D : Int)^2 - (cut s k : Int)^2

theorem Dpos : 0 < (D : ℝ) := by norm_num [D]

theorem product_fraction (s k : Nat) :
    product s k = (num s k : ℝ) / (2 * (D : ℝ)^2) := by
  simp only [product, chord, num, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_natCast]
  field_simp [Dpos.ne']

theorem cut_mono {s i j : Nat} (hs : s < 3) (h : i ≤ j) (hj : j ≤ 32) :
    cut s i ≤ cut s j :=
  have h1 : chordLo s < chordHi s := by exact_mod_cast (grid_bounds hs).2.2.2.2.2
  have h2 := Nat.mul_le_mul_left (chordLo s) hj
  have h6 := Nat.mul_le_mul_left (chordHi s) h
  have h3 := Nat.mul_le_mul_right (j-i) h1.le
  have h7 : chordLo s * j - chordLo s * i ≤ chordHi s * j - chordHi s * i := by
    simpa only [Nat.mul_sub] using h3
  have h4 : cut s i = chordLo s * 32 - chordLo s * i + chordHi s * i := by
    simp only [cut, Nat.mul_sub]
  have h5 : cut s j = chordLo s * 32 - chordLo s * j + chordHi s * j := by
    simp only [cut, Nat.mul_sub]
  by omega

def grid (s i : Nat) : ℝ := 1 - (cut s i : ℝ)^2 / (2 * (D : ℝ)^2)

theorem product_eq_grid (s i : Nat) : product s i = grid s i := by
  simp only [product, grid, chord, div_pow]
  field_simp [Dpos.ne']

theorem grid_antitone {s i j : Nat} (hs : s < 3) (h : i ≤ j) (hj : j ≤ 32) :
    grid s j ≤ grid s i :=
  have h1 : (cut s i : ℝ) ≤ cut s j := by exact_mod_cast cut_mono hs h hj
  sub_le_sub_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2)
      (mul_nonneg (by norm_num) (sq_nonneg _))) _

def extremeOK (s : Nat) : Bool :=
  decide (hi s * (2 * (D : Int)^2) ≤ num s 0 * 1000000 ∧
    num s 32 * 1000000 ≤ lo s * (2 * (D : Int)^2))

theorem extremes_checked : allBelow extremeOK 3 = true := by decide +kernel

theorem extremes {s : Nat} (hs : s < 3) :
    (hi s : ℝ) / 1000000 ≤ product s 0 ∧ product s 32 ≤ (lo s : ℝ) / 1000000 :=
  have hp : 0 < 2 * (D : ℝ)^2 := mul_pos (by norm_num) (pow_pos Dpos 2)
  have hx : hi s * (2 * (D : Int)^2) ≤ num s 0 * 1000000 ∧
      num s 32 * 1000000 ≤ lo s * (2 * (D : Int)^2) :=
    of_decide_eq_true ((allBelow_iff _ _).mp extremes_checked s hs)
  ⟨((div_le_div_iff₀ (by norm_num : (0:ℝ) < 1000000) hp).mpr
      (by exact_mod_cast hx.1)).trans_eq (product_fraction s 0).symm,
   (product_fraction s 32).le.trans
      ((div_le_div_iff₀ hp (by norm_num : (0:ℝ) < 1000000)).mpr
        (by exact_mod_cast hx.2))⟩

end
end T17.Links

