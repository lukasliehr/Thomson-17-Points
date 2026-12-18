import CAP.UniPos.PolySound
import Mathlib.Tactic.NormNum

/-! # C14 polynomial force fits

The fit is stored as a polynomial in the squared chord. For each sign,
multiply by the positive chord denominator, check equality of every
coefficient after clearing denominators, then apply the Lean4CAP
Bernstein theorem on the closed chord interval.
-/

namespace T17.Exterior
open CAP.UniPos Finset
noncomputable section

inductive Mode where
  | d | f | p
  deriving DecidableEq, Repr

def Mode.ex (m : Mode) : ℕ := if m = .p then 3 else 1

def Mode.target (m : Mode) (t r : ℝ) : ℝ :=
  match m with
  | .d => (1 + t) * r⁻¹ / 2
  | .f => r⁻¹
  | .p => (r⁻¹)^3

structure Fit where
  mode : Mode
  c : ℤ
  err : ℕ
  den : ℕ
  p : List ℤ
  lo : ℕ
  hi : ℕ

structure Piece where
  width : ℕ
  packed : ℕ
  cuts : List ℕ

def Piece.params (p : Piece) : PParams :=
  ⟨23, p.width, p.width, p.width + 1520, 60, 0, 0⟩

def tiny : ℝ := 1 / 10^13
def K : ℤ := 10^18 * 2^52
def atom (n : ℕ) (a : ℤ) (k : ℕ) : ℤ := if n = k then a else 0

namespace Fit

def center (a : Fit) : ℝ := a.c / 10^9
def beta (a : Fit) : ℝ := a.err / 2^52
def coeff (a : Fit) (k : ℕ) : ℤ := a.p[k]?.getD 0
def value (a : Fit) (r : ℝ) : ℝ :=
  (∑ i ∈ range 11, (a.coeff i : ℝ) * (r^2)^i) / a.den

def env (a : Fit) (k : ℕ) : ℤ :=
  let m := a.mode.ex
  let b := 10^9 - a.c
  atom m (2^52 * 10^5 + a.err * b^2) k +
    atom (m+2) (-(a.err : ℤ) * 10^9 * b) k +
    atom (m+4) (a.err * 25 * 10^16) k

def num (a : Fit) (k : ℕ) : ℤ :=
  atom 0 K k - atom 2 (if a.mode = .d then 25 * 10^16 * 2^52 else 0) k

def term (a : Fit) (k : ℕ) : ℤ :=
  ∑ i ∈ range 11, atom (a.mode.ex + 2*i) (a.coeff i) k

def residual (a : Fit) (s : ℤ) (k : ℕ) : ℤ :=
  a.den * a.env k + s * (K * a.term k - a.den * a.num k)

def signOK (a : Fit) (s : ℤ) (u : Piece) : Bool :=
  checkPoly u.params u.packed a.lo u.cuts &&
  decide (lastCut a.lo u.cuts = a.hi) &&
  (List.range 24).all fun k => decide (coefZG u.params u.packed k = a.residual s k)

def good (a : Fit) (n p : Piece) : Bool :=
  decide (0 < a.den) && a.signOK (-1) n && a.signOK 1 p

private theorem atom_eval {n : ℕ} (hn : n < 24) (a : ℤ) (r : ℝ) :
    ∑ k ∈ range 24, (atom n a k : ℝ) * r^k = a * r^n := by
  simp [atom, ite_mul, hn]

private theorem env_eval (a : Fit) (r : ℝ) :
    ∑ k ∈ range 24, (a.env k : ℝ) * r^k =
      K * r^a.mode.ex * (tiny + a.beta * (1 - r^2 / 2 - a.center)^2) :=
  have hm : a.mode.ex ≤ 3 := by cases a.mode <;> decide
  by
    simp only [env, Int.cast_add, add_mul, sum_add_distrib,
      atom_eval (show a.mode.ex < 24 by omega),
      atom_eval (show a.mode.ex + 2 < 24 by omega),
      atom_eval (show a.mode.ex + 4 < 24 by omega)]
    norm_num [tiny, beta, center, K, pow_add]
    ring

private theorem term_eval (a : Fit) (r : ℝ) (hd : 0 < a.den) :
    ∑ k ∈ range 24, (a.term k : ℝ) * r^k = r^a.mode.ex * a.den * a.value r :=
  have hm : a.mode.ex ≤ 3 := by cases a.mode <;> decide
  have hs : ∀ i ∈ range 11, ∑ k ∈ range 24,
      (atom (a.mode.ex + 2*i) (a.coeff i) k : ℝ) * r^k =
        (a.coeff i : ℝ) * r^(a.mode.ex + 2*i) :=
    fun i hi => atom_eval (by have := mem_range.mp hi; omega) _ _
  by
    simp only [term, Int.cast_sum, sum_mul]
    rw [sum_comm, sum_congr rfl hs, value, mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hd.ne')]
    simp only [mul_sum, pow_add, pow_mul, mul_left_comm]

private theorem num_eval (a : Fit) (r : ℝ) (hr : 0 < r) :
    ∑ k ∈ range 24, (a.num k : ℝ) * r^k =
      K * r^a.mode.ex * a.mode.target (1 - r^2 / 2) r := by
  simp only [num, Int.cast_sub, sub_mul, sum_sub_distrib, atom_eval (by decide : 0 < 24),
    atom_eval (by decide : 2 < 24)]
  cases a.mode <;> simp +decide [K, Mode.ex, Mode.target]
  all_goals field_simp
  ring

private theorem residual_eval (a : Fit) (s : ℤ) (r : ℝ) (hr : 0 < r) (hd : 0 < a.den) :
    ∑ k ∈ range 24, (a.residual s k : ℝ) * r^k =
      (a.den * (K : ℝ) * r^a.mode.ex) * (tiny + a.beta * (1 - r^2 / 2 - a.center)^2 +
        s * (a.value r - a.mode.target (1 - r^2 / 2) r)) := by
  simp only [residual, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, add_mul,
    sub_mul, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, env_eval, num_eval a r hr,
    term_eval a r hd]
  ring

private theorem sign_sound (a : Fit) (s : ℤ) (u : Piece) (h : a.signOK s u = true)
    {r : ℝ} (hr : 0 < r) (hd : 0 < a.den) (hl : a.lo / (2:ℝ)^60 ≤ r)
    (hu : r ≤ a.hi / (2:ℝ)^60) :
    0 ≤ tiny + a.beta * (1 - r^2 / 2 - a.center)^2 +
      s * (a.value r - a.mode.target (1 - r^2 / 2) r) :=
  let ⟨h₀, hcoef⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hcheck, hlast⟩ := Bool.and_eq_true_iff.mp h₀
  have hlo : ((a.lo : ℝ) - u.params.off) / 2 ^ u.params.s ≤ r := by simpa [Piece.params] using hl
  have hhi : r ≤ ((lastCut a.lo u.cuts : ℝ) - u.params.off) / 2 ^ u.params.s := by
    simpa only [of_decide_eq_true hlast, Piece.params, Nat.cast_zero, sub_zero] using hu
  have hres : pEvalG u.params u.packed r = ∑ k ∈ range 24, (a.residual s k : ℝ) * r^k :=
    sum_congr rfl fun k hk => congrArg (fun z : ℤ => (z : ℝ) * r^k)
      (of_decide_eq_true ((List.all_eq_true.mp hcoef) k (List.mem_range.mpr (mem_range.mp hk))))
  have hpos : 0 < a.den * (K : ℝ) * r^a.mode.ex :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hd) (by norm_num [K])) (pow_pos hr _)
  nonneg_of_mul_nonneg_right
    ((checkPoly_sound _ _ _ _ hcheck r hlo hhi).1.trans_eq
      (hres.trans (residual_eval a s r hr hd))) hpos

/-- The polynomial in the squared chord satisfies the claimed
nonuniform error bound throughout the entire closed interval. -/
theorem sound (a : Fit) {n p : Piece} (h : a.good n p = true)
    {t r : ℝ} (hr : 0 < r) (ht : t = 1 - r^2 / 2)
    (hl : a.lo / (2:ℝ)^60 ≤ r) (hu : r ≤ a.hi / (2:ℝ)^60) :
    |a.value r - a.mode.target t r| ≤ tiny + a.beta * (t - a.center)^2 :=
  let ⟨h₀, hp⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hd, hn⟩ := Bool.and_eq_true_iff.mp h₀
  have hpos := sign_sound a 1 p hp hr (of_decide_eq_true hd) hl hu
  have hneg := sign_sound a (-1) n hn hr (of_decide_eq_true hd) hl hu
  by
    rw [ht, abs_le]
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hpos hneg
    exact ⟨by linarith only [hpos], by linarith only [hneg]⟩


end Fit
end
end T17.Exterior
