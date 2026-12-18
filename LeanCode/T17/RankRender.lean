import T17.RankExpression

/-! Symbolic rendering of the rank-three histogram comparison. -/
noncomputable section
namespace T17.Rank
open Fraction Finset

structure Symbol where
  e : Bool
  arg : Fraction

namespace Symbol
variable (x y z : ℝ)

def point (u : Symbol) : Side := chart u.e (val x y z u.arg)
def t (u : Symbol) := sideT u.e u.arg

theorem t_val (u : Symbol) : val x y z u.t = (u.point x y z).t := sideT_val _ _ _ _ _

def bonus (s : Shares) (u v w : Symbol) :=
  (series10 (2*u.arg - 1) (s.share u.e.toNat (v.e.toNat+w.e.toNat))).divBy (2^49)

theorem bonus_val (s : Shares) (u v w : Symbol) :
    val x y z (bonus s u v w) =
      (u.point x y z).bonus s (v.point x y z) (w.point x y z) := by
  rw [bonus, divBy_val _ _ _ _ (by decide : 0 < 2^49), series10_val, sub_val,
      mul_val, two_val, one_val, Nat.cast_pow, Nat.cast_ofNat, Side.bonus, point, arg_chart]
  rfl

def amp (p : Profile) (u : Symbol) (m r : ℕ) : Fraction :=
  native (p.root u.e m r) u.arg

def kernel (p : Profile) (u v : Symbol) (w : Fraction) :=
  Fraction.total (fun m =>
    Fraction.total (fun r => amp p u m r * amp p v m r) 16 * (recQ u.t v.t w m).1) 12

theorem amp_val (p : Profile) (u : Symbol) (m : Fin 12) (r : Fin 16) :
    val x y z (amp p u m r) = p.scheme.amp m r (u.point x y z) := by
  have h (a : Bool) (b : ℝ) : (chart a b).e = a := rfl
  simp only [amp, native_val, Profile.scheme, point, h, coord_chart]

theorem kernel_val (p : Profile) (u v : Symbol) (w : Fraction) (e : Bool) :
    val x y z (kernel p u v w) = p.scheme.kernel (u.point x y z) (v.point x y z)
      ⟨e,val x y z w⟩ := by
  simp only [kernel,total_val,mul_val,amp_val,(recQ_val _ _ _ _ _ _ _).1, t_val, Scheme.kernel,
    sum_mul]

def pair (p : Profile) (u : Symbol) :=
  native (p.basis u.e).h u.arg - 2 * kernel p u u 1 - 2 * zonal p u.t

theorem pair_val {p : Profile} (hp : p.Valid) (u : Symbol) :
    val x y z (pair p u) = p.scheme.pair (u.point x y z) := by
  rw [pair, sub_val, sub_val, mul_val, mul_val, two_val, native_val, kernel_val _ _ _ _ _ _ _ false,
    one_val, zonal_val, t_val, ← hp.h, Scheme.pair]
  rfl

def scaled (k : ℤ) (d : ℕ) :=
  let b := k*2^49 / (d : ℤ)
  if b*d = k*2^49 then (lit b).divBy (2^49) else (lit k).divBy d

theorem scaled_val (k : ℤ) {d : ℕ} (hd : 0 < d) :
    val x y z (scaled k d) = (k : ℝ) / d := by
  let b := k*2^49 / (d : ℤ)
  by_cases hb : b*d = k*2^49
  · have h : (b : ℝ) * d = k * (2:ℝ)^49 := by exact_mod_cast hb
    rw [scaled, if_pos hb, divBy_val _ _ _ _ (by decide : 0 < 2^49), lit_val,
      Nat.cast_pow, Nat.cast_ofNat, div_eq_div_iff (by norm_num) (by positivity)]
    exact h
  · rw [scaled, if_neg hb, divBy_val _ _ _ _ hd, lit_val]

def adjust (p : Profile) (u v w : Symbol) :=
  (w.t - u.t*v.t) * native (p.basis u.e).st u.arg * native (p.basis v.e).q v.arg -
    scaled (p.row u.e).cap (p.row u.e).d * scaled (p.row v.e).err (p.row v.e).d

theorem adjust_val {p : Profile} (hp : p.Valid) (u v w : Symbol) :
    val x y z (adjust p u v w) =
      p.scheme.correction (u.point x y z) (v.point x y z) (w.point x y z) := by
  simp only [adjust, sub_val, mul_val, native_val, t_val, ← hp.st, ← hp.q,
    scaled_val _ _ _ _ (hp.positive _)]
  rfl

def term (p : Profile) (u v w : Symbol) := kernel p u v w.t - adjust p u v w

theorem term_val {p : Profile} (hp : p.Valid) (u v w : Symbol) :
    val x y z (term p u v w) = p.scheme.term
      (u.point x y z) (v.point x y z) (w.point x y z) := by
  rw [term,sub_val,kernel_val _ _ _ _ _ _ _ w.e,adjust_val _ _ _ hp,t_val, Scheme.term]
  rfl

end Symbol
end T17.Rank

