import T17.SpeedColumns

/-! Abstract the application while checking a specialization. This keeps
the kernel from descending into column arithmetic when comparing the
shape of the 136-row sum. -/
noncomputable section
namespace T17.Speed
open T17.Fast CAP T17.Trees

abbrev Plus := ℕ → ℕ → ℕ

def fold (op : Plus) (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j v => op v (f j)) n

def Generic (f : Plus → UnitCost → Unrolled) (s m w : ℕ) :=
  ∀ op t x h a b c d e, f op t x h a b c d e = fold op 136 (generic t s m w x h a b c d e)

theorem of_generic {q : Plus → UnitCost → Unrolled} {s m w : ℕ} (h : Generic q s m w) :
    Spec (q Nat.add (runP payment V34.adapted)) V34.adapted s m w :=
  h Nat.add (runP payment V34.adapted)

end T17.Speed

