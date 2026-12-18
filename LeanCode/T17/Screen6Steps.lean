import T17.Screen5Proof

/-! C10. Replay a bounded prefix of an exact packed stack traversal.
The final list of pending boxes is checked in full before the next batch. -/
namespace T17.Screen6
open Trees V34Batch
noncomputable section

def path : List (Op ℕ) → List ℕ → List ℕ → Bool
  | [], s, t => s == t
  | _ :: _, [], _ => false
  | .price n :: ops, x :: s, t => (n % 2^1632 == x) && path ops s t
  | .split p k high :: ops, x :: s, t =>
    decide ((box x p).1 < k ∧ k < (box x p).2) && path ops (push x p k high s) t
  | _ :: _, _ :: _, _ => false

theorem path_sound :
    ∀ (a b : List (Op ℕ)) (s t : List ℕ), path a s t = true →
      fast b t = true → fast (a ++ b) s = true
  | [], _, s, t, h, g => (beq_iff_eq.mp (show (s == t) = true from h)).symm ▸ g
  | _ :: _, _, [], _, h, _ => False.elim (Bool.false_ne_true h)
  | .price n :: a, b, x :: s, t, h, g =>
    let hh := Bool.and_eq_true_iff.mp
      (show ((n % 2^1632 == x) && path a s t) = true from h)
    Bool.and_eq_true_iff.mpr ⟨hh.1, path_sound a b s t hh.2 g⟩
  | .split p k hi :: a, b, x :: s, t, h, g =>
    let hh := Bool.and_eq_true_iff.mp
      (show (decide ((box x p).1 < k ∧ k < (box x p).2) &&
        path a (push x p k hi s) t) = true from h)
    Bool.and_eq_true_iff.mpr ⟨hh.1, path_sound a b (push x p k hi s) t hh.2 g⟩
  | .noAngle :: _, _, _ :: _, _, h, _ => False.elim (Bool.false_ne_true h)
  | .noMaximum :: _, _, _ :: _, _, h, _ => False.elim (Bool.false_ne_true h)


def Verified (f : Op ℕ → Bool) (a : List (Op ℕ)) (s : List ℕ) : Prop :=
  fast a s = true ∧ a.all f = true

theorem nil_verified (f : Op ℕ → Bool) : Verified f [] [] := ⟨rfl,rfl⟩

theorem prepend {f : Op ℕ → Bool} (a b : List (Op ℕ)) (s t : List ℕ)
    (p : path a s t = true) (g : a.all f = true) (h : Verified f b t) :
    Verified f (a ++ b) s :=
  ⟨path_sound a b s t p h.1, (List.all_append).trans (Bool.and_eq_true_iff.mpr ⟨g,h.2⟩)⟩

end
end T17.Screen6
#print axioms T17.Screen6.prepend
