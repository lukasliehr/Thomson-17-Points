import T17.GroupRunPacked

/-! C17. Encode the exceptional terminal positions once per phase.
The replay tests the original opcode signature and checks that the bit
at each position has the same value as list membership. -/
namespace T17.GroupRun.FlagWord
open Trees Grouped

def exceptions : List ℕ → ℕ
  | [] => 0
  | j :: js => Nat.lor (Nat.shiftLeft 1 j) (exceptions js)

theorem exceptions_spec (i : ℕ) : ∀ l : List ℕ,
    (exceptions l).testBit i = decide (i ∈ l)
  | [] => by simp [exceptions]
  | j :: js => by
    change ((1 <<< j) ||| exceptions js).testBit i = _
    rw [Nat.one_shiftLeft,Nat.testBit_or,
      Nat.testBit_two_pow,exceptions_spec i js]
    by_cases e : i = j
    · subst i
      simp
    · simp [e,Ne.symm e]

def test (f : Fragment) (m i : ℕ) : Op ℕ → Bool
  | .split .. => Nat.beq (splitAt f i) 1 && !m.testBit i
  | .price .. => Nat.beq (splitAt f i) 0 && !m.testBit i
  | .noMaximum => Nat.beq (splitAt f i) 0 && m.testBit i
  | .noAngle => false

def scan (f : Fragment) (m : ℕ) : ℕ → List (Op ℕ) → Bool
  | _, [] => true
  | i, op :: ops => test f m i op && scan f m (i+1) ops

theorem test_spec {f : Fragment} {m : ℕ} (h : exceptions f.exceptions = m)
    (i : ℕ) (op : Op ℕ) : test f m i op = kind f i op := by
  subst m
  cases op <;> simp [test,kind,exceptions_spec]

theorem scan_spec {f : Fragment} {m : ℕ} (h : exceptions f.exceptions = m) :
    ∀ (i : ℕ) (ops : List (Op ℕ)), scan f m i ops = flags f i ops
  | _, [] => rfl
  | _, _ :: _ => by rw [scan,flags,test_spec h,scan_spec h]

def check (f : Fragment) (m a b : ℕ) (ops : List (Op ℕ)) :=
  Nat.beq (Nat.add a ops.length) b && scan f m a ops

theorem checked {f : Fragment} {m a b : ℕ} {ops : List (Op ℕ)}
    (h : exceptions f.exceptions = m) (ok : check f m a b ops = true) :
    layout f a b ops = true := by
  rwa [check,scan_spec h] at ok

end T17.GroupRun.FlagWord
#print axioms T17.GroupRun.FlagWord.checked
