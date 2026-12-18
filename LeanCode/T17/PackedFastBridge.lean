import T17.PackedFast
import T17.PackedV34Fast

/-! Reassemble kernel-checked shards without inspecting their arithmetic again. -/
namespace T17.Fast
open T17.Trees T17.V34Batch
noncomputable section

def test (slots : ℕ) : Op ℕ → Bool
  | .price n => T17.Fast.check slots n
  | _ => true

theorem join (slots : ℕ) (s t : List (Op ℕ)) (hs : s.all (test slots) = true)
    (ht : t.all (test slots) = true) : (s ++ t).all (test slots) = true :=
  (List.all_append ..).trans ((Bool.and_eq_true ..).mpr ⟨hs, ht⟩)

def pricedFast (slots : ℕ) (b : Box) (n : ℕ) :=
  same b n && T17.Fast.check slots n

theorem step_fast (slots : ℕ) (b : Box) (op : Op ℕ) (h : test slots op = true) :
    step (ordinary (pricedFast slots)) false b op = step (ordinary same) false b op := by
  cases op <;> simp_all [test, step, ordinary, angular, stepCore, pricedFast]
  rfl

theorem run_fast (slots : ℕ) :
    ∀ (ops : List (Op ℕ)) (s : Stack), ops.all (test slots) = true →
      run (ordinary (pricedFast slots)) false ops s = run (ordinary same) false ops s
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | op :: ops, b :: s, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [run, step_fast slots b op h.1, run_fast slots ops _ h.2]

/-- It suffices to rule out a feasible point in an arbitrary priced box.
Both the box supplied to the price test and its location are checked. -/
theorem verified {g : Grid} {x : Chords} {ops : List (Op ℕ)} {slots : ℕ}
    (hp : ops.all (test slots) = true) (hm : fast ops [initial] = true)
    (hex : ∀ n, T17.Fast.check slots n = true → ¬ Contains g x (box n)) :
    ¬ Contains g x full :=
  let hs : Sound (ordinary (pricedFast slots)) g x :=
    ordinary_sound fun b n h hb =>
      let eq : b = box n := funext (of_decide_eq_true ((Bool.and_eq_true ..).mp h).1)
      hex n ((Bool.and_eq_true ..).mp h).2 (eq ▸ hb)
  let ht : (run (ordinary (pricedFast slots)) false ops [full]).any List.isEmpty = true :=
    (run_fast slots ops [full] hp).symm ▸ fast_root hm
  let ⟨t, he, hf⟩ := passing ht
  let ex : Excluded g x t := by simp [Excluded, List.isEmpty_iff.mp hf]
  (excluded_cons.mp (run_sound hs ops [full] he ex)).1

end
end T17.Fast
