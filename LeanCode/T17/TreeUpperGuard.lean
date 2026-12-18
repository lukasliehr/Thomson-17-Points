import T17.TreeUpperResult
import T17.PackedGuardBatch

/-! C15. More labelled upper bands checked by a sum of nonnegative
terms with a large sentinel on any failing branch. -/
namespace T17.Upper
open T17.Trees
noncomputable section

def guarded (c : TreeCase) : Bool :=
  decide (∀ p : Trees.Pair, CAP.slot 4 c.slots p.val < 11) &&
  c.root.correct && V34Batch.fast c.ops [V34Batch.initial] &&
  c.ops.all (Fast.Guard.ok cols c.slots)

theorem guard_correct (c : TreeCase) (h : guarded c = true) : test c = true :=
  let h₁ := (Bool.and_eq_true ..).mp h
  let h₂ : c.ops.all c.root.catalog.good = true := Fast.Guard.all_good h₁.2
  (Bool.and_eq_true ..).mpr ⟨h₁.1,h₂⟩

theorem guards_ok (items : List TreeCase) (h : items.all guarded = true) :
    items.all test = true :=
  List.all_eq_true.mpr fun c hc => guard_correct c (List.all_eq_true.mp h c hc)

end
end T17.Upper

