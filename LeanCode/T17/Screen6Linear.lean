import T17.Screen6Steps

/-! Evaluate the incoming box once before a split, even on very deep
branches. The equality below proves the same complete stack transition. -/
noncomputable section
namespace T17.Screen6
open Trees V34Batch CAP

def linear : List (Op ℕ) → List ℕ → List ℕ → Bool
  | [], s, t => s == t
  | _ :: _, [], _ => false
  | .price n :: ops, x :: s, t => (n % 2^1632 == x) && linear ops s t
  | .split p k h :: ops, x :: s, t =>
    frcN x fun v =>
      decide ((box v p).1 < k ∧ k < (box v p).2) && linear ops (push v p k h s) t
  | _ :: _, _ :: _, _ => false

theorem linear_eq :
    ∀ (ops : List (Op ℕ)) (s t : List ℕ), linear ops s t = path ops s t
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | .price n :: ops, x :: s, t =>
      congrArg (Bool.and (n % 2^1632 == x)) (linear_eq ops s t)
  | .split p k h :: ops, x :: s, t =>
      (Fast.force x (fun v => decide ((box v p).1 < k ∧ k < (box v p).2) &&
          linear ops (push v p k h s) t)).trans
        (congrArg (Bool.and (decide ((box x p).1 < k ∧ k < (box x p).2)))
          (linear_eq ops (push x p k h s) t))
  | .noAngle :: _, _ :: _, _ => rfl
  | .noMaximum :: _, _ :: _, _ => rfl

theorem linear_sound {ops : List (Op ℕ)} {s t : List ℕ}
    (h : linear ops s t = true) : path ops s t = true :=
  (linear_eq ops s t).symm.trans h

end T17.Screen6
#print axioms T17.Screen6.linear_sound
