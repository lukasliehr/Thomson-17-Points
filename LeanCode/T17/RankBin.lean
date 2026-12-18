import T17.RankQuery

/-!
# Integer support trees on 32-bit slots
At a leaf we use affine data a and b such that a*s + b - 32768*s
equals the support plus a common bias. A checked lower bound on b
makes the natural subtraction exact for the whole 32-bit range.
-/
noncomputable section
namespace T17.Rank.Fast.Bin
open Curve

inductive Tree
  | tip (a b : ℕ)
  | fork (k : ℕ) (l r : Tree)

def biasZ : ℕ := 2^31
def offset : ℕ := 2^58

def valid : Tree → Hull → Bool
  | .tip a b, .tip p =>
    decide ((a : ℤ) = 32*(p.k + 1024) ∧
      (b : ℤ) = p.q + offset - 32*biasZ*p.k ∧ 2^47 ≤ b)
  | .fork u p q, .fork k l r =>
    Nat.beq u (k + (biasZ : ℤ)).toNat && (valid p l && valid q r)
  | _, _ => false

def eval (s : ℕ) : Tree → ℕ :=
  Tree.rec (motive := fun _ => ℕ)
    (fun a b => Nat.sub (Nat.add (Nat.mul a s) b) (Nat.shiftLeft s 15))
    (fun u _ _ l r => Bool.rec (motive := fun _ => ℕ) r l (Nat.ble u s))

private theorem base {a b s : ℕ} {p : Node} (h : valid (.tip a b) (.tip p) = true)
    (hs : s < 2^32) :
    (eval s (.tip a b) : ℤ) - offset = score p ((s : ℤ)-biasZ) := by
  simp only [valid, decide_eq_true_eq] at h
  have ht : s*2^15 ≤ a*s+b := by omega
  change (((a*s+b - (s <<< 15) : ℕ) : ℤ) - offset) = _
  rw [Nat.shiftLeft_eq, Nat.cast_sub ht]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h.1, h.2.1, score]
  ring

theorem eval_eq {s : ℕ} (hs : s < 2^32) : ∀ {t : Tree} {u : Hull}, valid t u = true →
    (eval s t : ℤ) - offset = u.query ((s:ℤ)-biasZ)
  | .tip _ _, .tip p, h => base h hs
  | .tip _ _, .fork _ _ _, h => False.elim (Bool.false_ne_true h)
  | .fork _ _ _, .tip _, h => False.elim (Bool.false_ne_true h)
  | .fork k a b, .fork w l r, h => by
    simp only [valid, Bool.and_eq_true,Nat.beq_eq] at h
    rw [show eval s (.fork k a b) = Bool.rec (motive := fun _ => ℕ)
      (eval s b) (eval s a) (Nat.ble k s) from rfl, Hull.query]
    split
    · rw [Nat.ble_eq.mpr (show k ≤ s by omega)]
      exact eval_eq hs h.2.1
    · rw [show Nat.ble k s = false by rw [Bool.eq_false_iff,Ne,Nat.ble_eq]; omega]
      exact eval_eq hs h.2.2

end T17.Rank.Fast.Bin

