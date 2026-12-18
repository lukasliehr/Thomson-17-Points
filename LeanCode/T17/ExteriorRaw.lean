import T17.ExteriorScalarData
import CAP.Core.Packed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! Kernel reductions for the integer sums in C14. -/
noncomputable section
namespace T17.Exterior.Raw

def addUp (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i s => Nat.add s (f i)) n

theorem addUp_sum (n : ℕ) (f : ℕ → ℕ) : addUp n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [addUp]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (· + f n) ih

def pi (i j : ℕ) : ℕ := j*(j-1)/2 + i
def ti (i j k : ℕ) : ℕ := k*(k-1)*(k-2)/6 + pi i j
def c (i j k : ℕ) := CAP.slot 92 packedC (ti i j k)
def eps (i j : ℕ) := CAP.slot 84 packedE (pi i j)
def g (i r : ℕ) := CAP.slot 45 packedG (81*i + r)
def z (k i r : ℕ) := CAP.slot 45 packedZ (17*(17*k+i) + r)
def sq (n : ℕ) := ((n - 2^44) + (2^44 - n))^2

def netC := addUp 17 fun i => addUp 17 fun j => addUp 17 fun k =>
  if i < j ∧ j < k then c i j k else 0

def biasC := addUp 17 fun i => addUp 17 fun j => addUp 17 fun k =>
  if i < j ∧ j < k then 2^91 else 0

def netE := addUp 17 fun i => addUp 17 fun j => if i < j then eps i j else 0
def netG := addUp 17 fun i => addUp 81 fun r => sq (g i r)
def netZ := addUp 17 fun i => addUp 10 fun k => addUp 17 fun r => sq (z k i r)

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem c_ok : netC = sumC + biasC := by decide +kernel
theorem e_ok : netE = sumE := by decide +kernel
theorem g_ok : netG = sumG := by decide +kernel
theorem z_ok : netZ = sumZ := by decide +kernel

theorem sum_ok :
    106050396966337890877 * 2^84 + (sumE + sumG + sumZ) * 10^18 ≤ sumC * 10^18 := by
  decide +kernel

end T17.Exterior.Raw


