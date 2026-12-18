import T17.PackedPilot
import T17.PackedFastBlock

/-! The ten rational chord tables are shared by all C16 pilots. -/
namespace T17.Fast
open T17.Packed T17.Packed.Bern T17.Trees CAP
noncomputable section

structure Job where
  word : ℕ
  ok : ∀ p : Pair, slot 4 word p.val < 10

def Job.cell (u : Job) (p : Pair) : Fin 10 := ⟨slot 4 u.word p.val, u.ok p⟩

def Job.cols (u : Job) (p : Pair) : ℕ → ℕ := V34Batch.colData (u.cell p).val

def Job.table (u : Job) : Table 5 where
  rows := 12
  coeff p j k := unpack (u.cols p (lookup k)) j
  column p k := signed (u.cols p) k

def Job.grid (u : Job) : Grid := fun p s =>
  gridAt (V34Batch.a (u.cell p)) (V34Batch.b (u.cell p)) s.val

set_option maxHeartbeats 4000000 in
theorem columns_checked : ∀ i : Fin 10, ∀ k : Fast.Key,
    columnOK 384 (V34Batch.colData i.val (lookup k)) = true := by
  decide +kernel

theorem Job.table_sound (u : Job) : u.table.Sound u.grid where
  bound p _ hj k := column_bound (columns_checked (u.cell p) k) hj
  columns p := funext fun k => column_sum (columns_checked (u.cell p) k)
  approx p l h lh _ lo hi := rows_sound (V34Batch.cells (u.cell p)) l h lh lo hi

theorem Job.nonneg (u : Job) (p : Pair) (w : Fast.Key → ℤ) (hw : ∑ k, |w k| < 2^34) :
    0 ≤ fieldSum (u.cols p) w :=
  let he : fieldSum (u.cols p) w = combined 384 (u.table.coeff p) w :=
    eval_eq u.table_sound p w
  le_trans (Nat.cast_nonneg _) (he.trans (combined_eq ⟨u.table_sound.bound p, hw⟩)).ge

variable {Y : Config} {b : Box}

theorem contribution_real (u : Job) (hb : Contains u.grid (chords Y) b) (p : Pair)
    {x₁ x₂ x₃ x₄ x₅ hint : ℕ}
    (h : contribution (u.cols p) x₁ x₂ x₃ x₄ x₅ (b p).1.val (b p).2.val hint < bad) :
    ((contribution (u.cols p) x₁ x₂ x₃ x₄ x₅ (b p).1.val (b p).2.val hint : ℤ)
      - priceOffset : ℤ) ≤ (2^26 * ∑ k, (weight x₁ x₂ x₃ x₄ x₅ k : ℝ) * ratios 5 (chords Y p) k : ℝ) :=
  let w := weight x₁ x₂ x₃ x₄ x₅
  let hh := contribution_sound h (u.nonneg p w)
  let ho : partOK u.table b p w hint = true :=
    (Bool.and_eq_true ..).mpr ⟨(Bool.and_eq_true ..).mpr
      ⟨decide_eq_true hh.1, decide_eq_true hh.2.2.1⟩, hh.2.2.2.1⟩
  let he : (contribution (u.cols p) x₁ x₂ x₃ x₄ x₅ (b p).1.val (b p).2.val hint : ℤ) -
      priceOffset = partValue u.table b p w hint := hh.2.2.2.2
  (congrArg (fun z : ℤ => (z : ℝ)) he).le.trans (partOK_sound u.table_sound hb p w hint ho)

end
end T17.Fast
