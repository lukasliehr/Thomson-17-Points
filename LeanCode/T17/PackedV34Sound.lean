import T17.PackedV34Data

/-!
Reassemble independent v34 checks. Equality of each visited box with the
box stored on its price instruction is itself a kernel computation.
-/

namespace T17.V34Batch
open T17.Trees T17.Packed
noncomputable section

def priced (b : Box) (n : ℕ) : Bool := same b n && leaf table (box n) (witness n)

theorem step_eq (b : Box) (op : Op ℕ) (h : good op = true) :
    step (ordinary priced) false b op = step (ordinary same) false b op := by
  cases op <;> simp_all [good, step, ordinary, angular, stepCore, priced]
  rfl

theorem run_eq :
    ∀ (ops : List (Op ℕ)) (s : Stack), ops.all good = true →
      run (ordinary priced) false ops s = run (ordinary same) false ops s
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | op :: ops, b :: s, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [run, step_eq b op h.1, run_eq ops _ h.2]

theorem verified_bound {Y : Config} {g : Grid} {ops : List (Op ℕ)} (hy : admissible Y)
    (hA : Table.Sound table g) (hb : Contains g (chords Y) full)
    (hp : ops.all good = true)
    (hm : (run (ordinary same) false ops [full]).any List.isEmpty = true) :
    U < energy Y := by
  rw [← run_eq ops [full] hp] at hm
  by_contra hn
  exact
    let hs : Sound (ordinary priced) g (chords Y) :=
      ordinary_sound fun b n h hb' =>
        let eq : b = box n := funext (of_decide_eq_true ((Bool.and_eq_true ..).mp h).1)
        hn (leaf_sound (by decide : 5 ≤ 8) hA hy (eq ▸ hb') ((Bool.and_eq_true ..).mp h).2)
    let ⟨t, ht, he⟩ := passing hm
    let ex : Excluded g (chords Y) t := by simp [Excluded, List.isEmpty_iff.mp he]
    (excluded_cons.mp (run_sound hs ops [full] ht ex)).1 hb

end
end T17.V34Batch
