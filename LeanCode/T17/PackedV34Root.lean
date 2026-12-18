import T17.PackedV34Cells
import T17.PackedBernSound

/-!
The v34 grid and the rational scalar product box in the source manifest.
All pairs use the original certificate labels, before any permutation.
-/
namespace T17.V34Batch
open T17.Packed T17.Packed.Bern T17.Trees
open scoped RealInnerProductSpace

noncomputable section

def grid : Grid := fun p s => gridAt (a (cell p)) (b (cell p)) s

theorem table_sound : table.Sound grid :=
  ⟨table_budget, table_columns,
    fun p l u h _ hl hu => rows_sound (table_rows p) l u h hl hu⟩

structure Interval where
  l : ℤ
  m : ℤ
  h : ℤ
  n : ℤ

def bounds : Fin 10 → Interval :=
  ![⟨-1,1,-23,100⟩, ⟨-3911,5000,1,4⟩, ⟨-1082,1445,33,100⟩, ⟨-23179,32980,267,1000⟩,
    ⟨-2236,3325,33,100⟩, ⟨33,100,13,20⟩, ⟨33,100,367,500⟩,
    ⟨19,50,13,20⟩, ⟨79,200,13,20⟩, ⟨11,25,13,20⟩]

def Interval.Mem (I : Interval) (t : ℝ) : Prop :=
  (I.l : ℝ) / I.m ≤ t ∧ t ≤ (I.h : ℝ) / I.n

def domain (Y : Config) : Prop :=
  ∀ p : Pair, (bounds (cell p)).Mem ⟪Y (unpair p).1, Y (unpair p).2⟫

theorem round_endpoints : ∀ i : Fin 10,
    0 < (bounds i).m ∧ 0 < (bounds i).n ∧ 0 < b i ∧
    a i ^ 2 * (bounds i).n ≤ 2*((bounds i).n - (bounds i).h)*10^18 ∧
    2*((bounds i).m - (bounds i).l)*10^18 ≤ b i ^ 2 * (bounds i).m := by
  decide +kernel

theorem grid_lo (p : Pair) : grid p 0 = (a (cell p) : ℝ) / 10^9 := by
  norm_num [grid, gridAt, endpoint, D]
  ring

theorem grid_hi (p : Pair) : grid p 32 = (b (cell p) : ℝ) / 10^9 := by
  norm_num [grid, gridAt, endpoint, D]
  ring

theorem rounded (i : Fin 10) (r t : ℝ) (hr : 0 ≤ r) (hs : r^2 = 2 - 2*t)
    (h : (bounds i).Mem t) :
    (a i : ℝ) / 10^9 ≤ r ∧ r ≤ (b i : ℝ) / 10^9 :=
  let ⟨hm, hn, hb, h₁, h₂⟩ := round_endpoints i
  let I := bounds i
  let hm' : (0:ℝ) < I.m := Int.cast_pos.mpr hm
  let hn' : (0:ℝ) < I.n := Int.cast_pos.mpr hn
  let ha' : (a i:ℝ)^2 * I.n ≤ 2*((I.n:ℝ)-I.h)*10^18 := by exact_mod_cast h₁
  let hb' : 2*((I.m:ℝ)-I.l)*10^18 ≤ (b i:ℝ)^2 * I.m := by exact_mod_cast h₂
  let lo := (div_le_iff₀ hm').mp h.1
  let hi := (le_div_iff₀ hn').mp h.2
  by
    constructor
    · exact le_of_sq_le_sq
        (le_of_mul_le_mul_right
          (by linarith only [ha', hi, congrArg (fun z => z * (I.n : ℝ)) hs]) hn') hr
    · exact le_of_sq_le_sq
        (le_of_mul_le_mul_right
          (by linarith only [hb', lo, congrArg (fun z => z * (I.m : ℝ)) hs]) hm')
        (div_nonneg (Int.cast_pos.mpr hb).le (by norm_num))

theorem domain_root {Y : Config} (hy : admissible Y) (h : domain Y) :
    Contains grid (chords Y) full :=
  fun p => by
    simp only [full, grid_lo, grid_hi, chords]
    exact rounded (cell p) _ _ (norm_nonneg _)
      (by linarith only [chord_inner hy (unpair p).1 (unpair p).2]) (h p)

end
end T17.V34Batch
