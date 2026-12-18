import T17.RankRender

/-!
# Bind a successful Bernstein proof to an actual histogram comparison
The packed identity and the sign proof share the same monomial tensor.
The final theorem concerns three products of the original unit vectors.
-/
noncomputable section
namespace T17.Rank.Symbol
open Fraction CAP.Bernstein

def cost (p : Profile) : Fraction :=
  (lit p.c).divBy (2^49) - (lit p.eps).divBy (10^18)

def expression (p : Profile) (u v w : Symbol) :=
  -cost p + (pair p u + pair p v + pair p w).divBy 15 +
    (bonus p.s u v w + bonus p.s v u w + bonus p.s w u v) -
    (term p u v w + term p v u w + term p u w v +
     term p w u v + term p v w u + term p w v u)

def comparison (p : Profile) (a b c : Bool) :=
  expression p ⟨a,var 0⟩ ⟨b,var 1⟩ ⟨c,var 2⟩

theorem cost_val (x y z : ℝ) (p : Profile) :
    val x y z (cost p) = p.scheme.c := by
  rw [cost, sub_val, divBy_val _ _ _ _ (by decide : 0 < 2^49),
    divBy_val _ _ _ _ (by decide : 0 < 10^18), lit_val, lit_val]
  simp only [Profile.scheme, Nat.cast_pow, Nat.cast_ofNat, Int.cast_natCast]

theorem expression_val {p : Profile} (hp : p.Valid) (x y z : ℝ) (u v w : Symbol) :
    val x y z (expression p u v w) =
    p.scheme.slack (u.point x y z) (v.point x y z) (w.point x y z) := by
  simp only [expression, add_val, sub_val, neg_val, cost_val, pair_val _ _ _ hp,
    divBy_val _ _ _ _ (by decide : 0 < 15), Nat.cast_ofNat, bonus_val, term_val _ _ _ hp]
  rfl

theorem comparison_val {p : Profile} (hp : p.Valid) (a b c : Bool) (x y z : ℝ) :
    val x y z (comparison p a b c) =
    p.scheme.slack (chart a x) (chart b y) (chart c z) := by
  rw [comparison, expression_val hp]
  simp [point, var_val]

private theorem chart_point {e : Bool} {t : ℝ} (h : (span e).contains t) :
    chart e ((span e).coord t) = ⟨e,t⟩ :=
  have hw : 0 < Bern.width (span e) := by cases e <;> decide
  congrArg (Side.mk e) (Bern.Span.param hw h).2

def identityCheck (p : Profile) (a b c : Bool) (P : Params) (data scale : ℕ) : Bool :=
  let e := comparison p a b c
  let g := Nat.gcd e.den scale
  e.liftOk P data (e.den/g) (scale/g)

theorem comparison_sound {p : Profile} {a b c : Bool} {P : Params} {data scale : ℕ}
    (hp : p.Valid) (h : identityCheck p a b c P data scale = true)
    (hc : Bern.GramValid P data (span a) (span b) (span c)) : p.scheme.proven a b c :=
  fun Y hy i j k hx hy' hz =>
    have hs := lift_sound _ _ _ h (hc Y hy i j k hx hy' hz)
    by
      rw [comparison_val hp, chart_point hx, chart_point hy', chart_point hz] at hs
      exact hs

end T17.Rank.Symbol

