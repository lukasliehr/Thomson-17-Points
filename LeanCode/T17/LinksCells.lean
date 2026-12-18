import T17.LinksGridReal
import T17.Trees

/-! The segment identified by [i,j) describes the closed range of products
between endpoints j and i. This interpretation retains both sides of a tie. -/
namespace T17.Links
noncomputable section

def cell (s : Nat) (u : ℝ) (k : Nat) : Prop :=
  grid s (k+1) ≤ u ∧ u ≤ grid s k

structure Held (s : Nat) (u : ℝ) (i j : Nat) : Prop where
  nonempty : i < j
  valid : j ≤ 32
  lower : grid s j ≤ u
  upper : u ≤ grid s i

variable {s i j k : Nat} {u : ℝ}

theorem Held.segment (h : Held s u i j) :
    ∃ k, i ≤ k ∧ k < j ∧ cell s u k :=
  let P := fun n => i < n ∧ grid s n ≤ u
  have ex : ∃ n, P n := ⟨j,h.nonempty,h.lower⟩
  let m := Nat.find ex
  have he : i < m ∧ grid s m ≤ u := Nat.find_spec ex
  have hm : m ≤ j := Nat.find_min' ex ⟨h.nonempty,h.lower⟩
  have hm' : m - 1 + 1 = m := by omega
  have hupper : u ≤ grid s (m - 1) :=
    if hi : m - 1 = i then hi.symm ▸ h.upper
    else le_of_not_gt fun hg =>
      Nat.find_min ex (show m - 1 < m by omega) ⟨by omega, hg.le⟩
  ⟨m - 1, by omega, by omega, by simpa only [hm'] using he.2, hupper⟩

theorem held_of_cell (hs : s < 3) (hj : j ≤ 32) (h1 : i ≤ k) (h2 : k < j)
    (hc : cell s u k) : Held s u i j :=
  ⟨h1.trans_lt h2, hj, (grid_antitone hs h2 hj).trans hc.1,
    hc.2.trans (grid_antitone hs h1 (h2.le.trans hj))⟩

theorem Held.raise (h : Held s u i j) (hs : s < 3) {l : Nat}
    (hkeep : ∀ k, i ≤ k → k < j → cell s u k → l ≤ k) :
    Held s u (max i l) j :=
  h.segment.elim fun k ⟨hk,hn,hc⟩ =>
    held_of_cell hs h.valid (max_le hk (hkeep k hk hn hc)) hn hc

theorem Held.lowerEnd (h : Held s u i j) (hs : s < 3) {v : Nat}
    (hkeep : ∀ k, i ≤ k → k < j → cell s u k → k < v) :
    Held s u i (min j v) :=
  h.segment.elim fun k ⟨hk,hn,hc⟩ =>
    held_of_cell hs ((min_le_left _ _).trans h.valid) hk (lt_min hn (hkeep k hk hn hc)) hc

theorem chord_nonneg (s k : Nat) : 0 ≤ chord s k :=
  div_nonneg (Nat.cast_nonneg _) Dpos.le

theorem chord_mono {s i j : Nat} (hs : s < 3) (h : i ≤ j) (hj : j ≤ 32) :
    chord s i ≤ chord s j :=
  div_le_div_of_nonneg_right (by exact_mod_cast cut_mono hs h hj) Dpos.le

theorem grid_le_iff {x : ℝ} (hx : 0 ≤ x) :
    grid s k ≤ 1 - x^2 / 2 ↔ x ≤ chord s k := by
  rw [← product_eq_grid, product, sub_le_sub_iff_left,
    div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),
    sq_le_sq₀ hx (chord_nonneg _ _)]

theorem le_grid_iff {x : ℝ} (hx : 0 ≤ x) :
    1 - x^2 / 2 ≤ grid s k ↔ chord s k ≤ x := by
  rw [← product_eq_grid, product, sub_le_sub_iff_left,
    div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),
    sq_le_sq₀ (chord_nonneg _ _) hx]

def uses (g : Trees.Grid) (a : Trees.Pair) (s : Nat) : Prop :=
  ∀ k, g a k = chord s k.val

theorem held_of_contains {g : Trees.Grid} {x : Trees.Chords} {b : Trees.Box} {a : Trees.Pair}
    (hg : uses g a s) (hx : Trees.Contains g x b) (ha : (b a).1 < (b a).2) :
    Held s (1 - (x a)^2 / 2) (b a).1.val (b a).2.val :=
  have h1 : chord s (b a).1.val ≤ x a := (hg _).ge.trans (hx a).1
  have h2 : x a ≤ chord s (b a).2.val := (hx a).2.trans_eq (hg _)
  have hn := (chord_nonneg _ _).trans h1
  ⟨ha, Nat.le_of_lt_succ (b a).2.isLt, (grid_le_iff hn).mpr h2, (le_grid_iff hn).mpr h1⟩

end
end T17.Links

