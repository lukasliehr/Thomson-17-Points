import T17.TreeUpperFits
import T17.PackedCompact

/-!
Multi-leaf C15 certificates use the same rational grid as the immediate
price cases. A compact payload encodes the proposed box in its low 1632 bits,
then the 357 signed factor entries and the 136 untrusted minimum hints.
-/
namespace T17.Upper
open T17.Trees T17.Labels CAP T17.Packed T17.Packed.Bern
noncomputable section

structure TreeCase where
  key : Labels.Job
  band : Fin 3
  slots : ℕ
  ops : List (Op ℕ)

/-- Project just the metadata needed for the domain definitions.
No root price is tested. Every price is carried by a separate instruction. -/
def TreeCase.root (c : TreeCase) : Ticket :=
  ⟨c.key.1, c.key.2, c.band, c.slots, 0, 0⟩

def window (n : ℕ) := Nat.land n (mask 1632)
def factors (n : ℕ) := Fast.expand (Nat.land (Nat.shiftRight n 1632) (mask 5712))
def hints (n : ℕ) := Nat.shiftRight n 7344

def fee (s n : ℕ) :=
  frcN (factors n) (Fast.rawCheck cols s (window n) (hints n))

def good (s : ℕ) : Op ℕ → Bool
  | .price n => fee s n
  | _ => true

def test (c : TreeCase) :=
  decide (∀ p : Trees.Pair, slot 4 c.slots p.val < 11) &&
  c.root.correct && V34Batch.fast c.ops [V34Batch.initial] && c.ops.all (good c.slots)

def priced (s : ℕ) (b : Box) (n : ℕ) :=
  V34Batch.same b n && fee s n

theorem step_good (s : ℕ) (b : Box) (op : Op ℕ) (h : good s op = true) :
    step (ordinary (priced s)) false b op = step (ordinary V34Batch.same) false b op := by
  cases op <;> simp_all [good, step, ordinary, angular, stepCore, priced]
  rfl

theorem run_good (slots : ℕ) :
    ∀ (ops : List (Op ℕ)) (s : Stack), ops.all (good slots) = true →
      run (ordinary (priced slots)) false ops s = run (ordinary V34Batch.same) false ops s
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | op :: ops, b :: s, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [run, step_good slots b op h.1, run_good slots ops _ h.2]

variable {c : TreeCase} {Y : Config} {s : ℕ} {m : ℝ}

def ValidSlots (t : Ticket) : Prop :=
  ∀ p : Trees.Pair, slot 4 t.slots p.val < 11

theorem raw_cell {t : Ticket} (ht : ValidSlots t) (p : Trees.Pair) :
    (t.cell p).val = slot 4 t.slots p.val :=
  Nat.mod_eq_of_lt (ht p)

theorem raw_pair {t : Ticket} (ht : ValidSlots t) (p : Trees.Pair) :
    t.catalog.atPair p = cols (t.cell p).val := by
  rw [raw_cell ht p]
  rfl

theorem raw_sound {t : Ticket} (ht : ValidSlots t) : t.catalog.table.Sound t.grid where
  bound p j hj k := by
    simpa only [Fast.Catalog.table, raw_pair ht] using
      column_bound (column_check (t.cell p) k) hj
  columns p := by
    simp only [Fast.Catalog.table, raw_pair ht]
    exact funext fun k => column_sum (column_check (t.cell p) k)
  approx p l h lh _ hlo hhi := by
    simp only [Fast.Catalog.table, raw_pair ht]
    exact rows_sound (rows_checked (t.cell p)) l h lh hlo hhi

theorem fee_sound {t : Ticket} (ht : ValidSlots t) (hy : admissible Y)
    {n : ℕ} (hf : fee t.slots n = true) (hb : Contains t.grid (chords Y) (V34Batch.box n)) :
    U < energy Y :=
  let hr : V34Batch.box (window n) = V34Batch.box n := Fast.current_eq n
  Fast.Catalog.checked (raw_sound ht) hy (hr.symm ▸ hb)
    (hints := hints n) (n := factors n)
    ((Fast.force (factors n) (Fast.rawCheck cols t.slots (window n) (hints n))).symm.trans hf)

theorem tree_excludes (ht : test c = true) (hy : admissible Y) (h : domain c.root Y) :
    U < energy Y := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ht
  exact
    let hv : ValidSlots c.root := ht.1.1.1
    let hm := V34Batch.fast_root ht.1.2
    let hx : (run (ordinary (priced c.slots)) false c.ops [full]).any List.isEmpty = true :=
      (run_good c.slots c.ops [full] ht.2).symm ▸ hm
    lt_of_not_ge fun hu =>
      let hs : Sound (ordinary (priced c.slots)) c.root.grid (chords Y) :=
        ordinary_sound fun b n feeOK hb =>
          let eq : b = V34Batch.box n := funext (of_decide_eq_true ((Bool.and_eq_true ..).mp feeOK).1)
          (fee_sound hv hy ((Bool.and_eq_true ..).mp feeOK).2 (eq ▸ hb)).not_ge hu
      let ⟨t, he, hf⟩ := passing hx
      let ex : Excluded c.root.grid (chords Y) t := by simp [Excluded, List.isEmpty_iff.mp hf]
      (excluded_cons.mp (run_sound hs c.ops [full] he ex)).1
        (V34Batch.box_initial ▸ domain_root hy h)

theorem tree_marked (ht : test c = true)
    (ha : admissible Y) (hu : energy Y ≤ U) (hc : capped Y) (he : Pilot.Upper Y s)
    (hi : (patterns c.key.1)[c.key.2]? = some s) (h : hasMark Y c.key.1 s m)
    (hlo : (loZ c.band:ℝ)/1000 ≤ m) (hhi : m ≤ (hiZ c.band:ℝ)/1000) : False :=
  let hs : c.root.pattern = s := by simp [Ticket.pattern, TreeCase.root, hi]
  let ok : ∀ p : Trees.Pair, fits c.key.1 c.root.pattern c.band
      (unpair p).1 (unpair p).2 (interval (c.root.cell p)) :=
    of_decide_eq_true ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp
      ((Bool.and_eq_true ..).mp ht).1).1).2
  let hd : domain c.root (Y ∘ order.symm) := fun p =>
    fits_mem ha hc he h hlo hhi (hs ▸ ok p)
  (tree_excludes ht (admissible_congruent (Pilot.reorder Y) ha) hd).not_ge
    ((energy_congruent (Pilot.reorder Y)).le.trans hu)

end
end T17.Upper
