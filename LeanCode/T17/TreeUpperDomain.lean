import T17.TreeUpperRows
import T17.TreeUpperTickets

/-! Section 15.1. Transfer the checked C15 upper-band price inequalities to rational product boxes. -/
namespace T17.Upper
open T17.Packed T17.Packed.Bern T17.Trees CAP T17.Labels
open scoped RealInnerProductSpace
noncomputable section

def Ticket.cell (t : Ticket) (p : Trees.Pair) : Fin 11 :=
  Fin.ofNat 11 (slot 4 t.slots p.val)

theorem cell_bounds : tickets.all (fun t => decide (∀ p : Trees.Pair, slot 4 t.slots p.val < 11)) = true := by
  decide +kernel

theorem cell_val {t : Ticket} (ht : t ∈ tickets) (p : Trees.Pair) :
    (t.cell p).val = slot 4 t.slots p.val :=
  Nat.mod_eq_of_lt ((of_decide_eq_true (List.all_eq_true.mp cell_bounds t ht)) p)

def Ticket.catalog (t : Ticket) : Fast.Catalog := ⟨cols, t.slots⟩

def Ticket.grid (t : Ticket) : Grid := fun p j =>
  gridAt (left (t.cell p)) (right (t.cell p)) j.val

theorem at_pair {t : Ticket} (ht : t ∈ tickets) (p : Trees.Pair) :
    t.catalog.atPair p = cols (t.cell p).val := by
  rw [cell_val ht p]
  rfl

theorem table_sound {t : Ticket} (ht : t ∈ tickets) : t.catalog.table.Sound t.grid where
  bound p j hj k := by
    simpa only [Fast.Catalog.table, at_pair ht] using
      column_bound (column_check (t.cell p) k) hj
  columns p := by
    simp only [Fast.Catalog.table, at_pair ht]
    exact funext fun k => column_sum (column_check (t.cell p) k)
  approx p l h lh _ hlo hhi := by
    simp only [Fast.Catalog.table, at_pair ht]
    exact rows_sound (rows_checked (t.cell p)) l h lh hlo hhi

def domain (t : Ticket) (Y : Config) : Prop :=
  ∀ p : Trees.Pair, (interval (t.cell p)).Mem ⟪Y (unpair p).1, Y (unpair p).2⟫

theorem grid_lo (t : Ticket) (p : Trees.Pair) :
    t.grid p 0 = (left (t.cell p) : ℝ) / 10^9 := by
  norm_num [Ticket.grid, gridAt, endpoint, D]
  ring

theorem grid_hi (t : Ticket) (p : Trees.Pair) :
    t.grid p 32 = (right (t.cell p) : ℝ) / 10^9 := by
  norm_num [Ticket.grid, gridAt, endpoint, D]
  ring

theorem rounded (i : Fin 11) (r z : ℝ) (hr : 0 ≤ r) (hs : r^2 = 2 - 2*z)
    (h : (interval i).Mem z) :
    (left i : ℝ) / 10^9 ≤ r ∧ r ≤ (right i : ℝ) / 10^9 :=
  let ⟨hm, hn, hb, h₁, h₂⟩ := endpoint_check i
  let I := interval i
  let hm' : (0:ℝ) < I.m := Int.cast_pos.mpr hm
  let hn' : (0:ℝ) < I.n := Int.cast_pos.mpr hn
  let ha' : (left i:ℝ)^2 * I.n ≤ 2*((I.n:ℝ)-I.h)*10^18 := by exact_mod_cast h₁
  let hb' : 2*((I.m:ℝ)-I.l)*10^18 ≤ (right i:ℝ)^2 * I.m := by exact_mod_cast h₂
  let lo := (div_le_iff₀ hm').mp h.1
  let hi := (le_div_iff₀ hn').mp h.2
  ⟨le_of_sq_le_sq
    (le_of_mul_le_mul_right
      (by linarith only [ha', hi, congrArg (fun v => v * (I.n : ℝ)) hs]) hn') hr,
    le_of_sq_le_sq
    (le_of_mul_le_mul_right
      (by linarith only [hb', lo, congrArg (fun v => v * (I.m : ℝ)) hs]) hm')
      (div_nonneg (Int.cast_pos.mpr hb).le (by norm_num))⟩

theorem domain_root {Y : Config} {t : Ticket} (hy : admissible Y) (h : domain t Y) :
    Contains t.grid (chords Y) (V34Batch.box V34Batch.initial) :=
  fun p => by
    simp only [V34Batch.box_initial, full, grid_lo, grid_hi, chords]
    exact rounded (t.cell p) _ _ (norm_nonneg _)
      (by linarith only [chord_inner hy (unpair p).1 (unpair p).2]) (h p)

theorem exclude {Y : Config} {t : Ticket} (ht : t ∈ tickets)
    (hy : admissible Y) (h : domain t Y) : U < energy Y :=
  Fast.Catalog.checked (table_sound ht) hy (domain_root hy h)
    (hints := t.hints) (n := t.factors) (List.all_eq_true.mp prices t ht)

end
end T17.Upper

#print axioms T17.Upper.exclude
