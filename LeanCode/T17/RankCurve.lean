import T17.RankSupport
import T17.RankShared
import Mathlib.Tactic.FieldSimp

/-!
# Shared polygonal supports for the rank screen

A point has abscissa k/1024 and ordinate q/2^38. We test one polynomial
per segment in the variable w = 1000*t - offset v. Its endpoints are
dyadic even when the corresponding Chebyshev arguments are not.
-/
noncomputable section
namespace T17.Rank.Curve

open Poly Finset

structure Node where
  k : ℤ
  q : ℤ
  deriving BEq, ReflBEq, LawfulBEq

def coord (v : ℕ) (t : ℝ) : ℝ := 1000*t - offset v

def rescale (v i : ℕ) := power (h3.coeff v) i * slope v ^ (9-i)

theorem eval_rescale (v : ℕ) (t : ℝ) :
    eval (rescale v) (coord v t) = (slope v : ℝ)^9 * value (h3.coeff v) (arg v t) := by
  rw [← Poly.change, eval, eval, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hn : i ≤ 9 := Nat.le_of_lt_succ (mem_range.mp hi)
  have hb := slope_pos v
  have hx : (slope v : ℝ)^9 = (slope v : ℝ)^(9-i)*(slope v : ℝ)^i :=
    by rw [← pow_add, Nat.sub_add_cancel hn]
  rw [rescale, Int.cast_mul, Int.cast_pow, hx, arg, div_pow, coord]
  field_simp

def correction (v : ℕ) (a b : Node) : ℕ → ℤ
  | 0 => -(2^49 * (b.k-a.k) * slope v ^ 9 * offset v ^ 2) -
          2^11 * slope v ^ 9 * (10^6 * (b.k-a.k) * a.q +
            1000 * (b.q-a.q) * (1024 * offset v - 1000*a.k))
  | 1 => -(2^50 * (b.k-a.k) * slope v ^ 9 * offset v) -
          2^11 * slope v ^ 9 * 1000 * (b.q-a.q) * 1024
  | 2 => -(2^49 * (b.k-a.k) * slope v ^ 9)
  | _ => 0

def coeff (v : ℕ) (a b : Node) (i : ℕ) :=
  10^8 * (b.k - a.k) * rescale v i + correction v a b i

theorem eval_corr (v : ℕ) (a b : Node) (t : ℝ) :
    eval (correction v a b) (coord v t) = 2^11 * (slope v:ℝ)^9 * 10^6 *
      (-2^38 * (b.k - (a.k:ℝ)) * t^2 - (b.k-(a.k:ℝ)) * a.q -
        (b.q-(a.q:ℝ)) * (1024*t - a.k)) := by
  simp [eval, Finset.sum_range_succ, correction, coord]
  ring

theorem eval_coeff (v : ℕ) (a b : Node) (t : ℝ) :
    eval (coeff v a b) (coord v t) = 2^11 * (slope v:ℝ)^9 * 10^6 *
      (((b.k:ℝ) - a.k) * (2^38 * (100 * h3.price v t - t^2) - a.q) -
        ((b.q:ℝ) - a.q) * (1024*t - a.k)) :=
  have hs : eval (coeff v a b) (coord v t) =
      10^8 * ((b.k:ℝ)-a.k) * eval (rescale v) (coord v t) +
        eval (correction v a b) (coord v t) := by
    simp only [coeff, eval, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_sub, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  by
    rw [hs, eval_corr, eval_rescale, Shares.price]
    ring

def localBound (v : ℕ) (a b : Node) (t : ℝ) : Prop :=
  ((b.q:ℝ) - a.q) * (1024*t - a.k) ≤
    ((b.k:ℝ) - a.k) * (2^38 * (100 * h3.price v t - t^2) - a.q)

theorem of_sign {v : ℕ} {a b : Node} {t : ℝ} (h : 0 ≤ eval (coeff v a b) (coord v t)) :
    localBound v a b t :=
  have hp : 0 < 2^11 * (slope v:ℝ)^9 * 10^6 := by have := slope_pos v; positivity
  sub_nonneg.mp (nonneg_of_mul_nonneg_right (h.trans_eq (eval_coeff _ _ _ _)) hp)

end T17.Rank.Curve

