import T17.RankCoordinates
import T17.RankCorners
import T17.RankRadialData
import T17.RankLegendre

/-!
# A histogram witness in real and integer form
The two lists in each radial slot represent the same functions in
different coordinates. The identities below connect the actual
one-dimensional checks to the triple tensors.
-/
noncomputable section
namespace T17.Rank

structure RadialChart where
  st : List ℤ
  h : List ℤ
  q : List ℤ

structure Profile where
  s : Shares
  c : ℤ
  eps : ℕ
  row : Bool → Radial.Row
  basis : Bool → RadialChart
  zonal : ℕ → ℤ
  root : Bool → ℕ → ℕ → List ℤ

namespace Profile

def scheme (p : Profile) : Scheme where
  s := p.s
  c := (p.c:ℝ) / 2^49 - p.eps / 10^18
  z := fun k => (p.zonal k:ℝ)/2^49
  a := p.row
  amp := fun m k x => Zonal.eval ((span x.e).coord x.t) (p.root x.e m k) / 2^49

open Fraction

def fit (p : Profile) (e : Bool) : Bool :=
  let a := p.row e
  let b := p.basis e
  equivTest (stretchOf e a.s a.d) (native b.st (var 0)) &&
    (equivTest (stretchOf e a.h a.d) (native b.h (var 0)) &&
     equivTest (stretchOf e a.q a.d) (native b.q (var 0)))

def gross (p : Profile) : Prop :=
  U + ((p.s.base : ℝ) + 136 * Shares.loss) / 2^49 <
    680 * p.scheme.c - 17 * Zonal.mass p.scheme.z

structure Valid (p : Profile) : Prop where
  rows : ∀ e, Radial.certified e (p.row e)
  chart : ∀ e, p.fit e = true
  margin : p.gross

variable {p : Profile}

theorem Valid.positive (h : p.Valid) (e : Bool) : 0 < (p.row e).d :=
  let ⟨_,ht⟩ := h.rows e
  of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1

theorem Valid.st (h : p.Valid) (e : Bool) (r : ℝ) :
    (p.row e).weight (Rank.chart e r).t = Zonal.eval r (p.basis e).st / 2^49 :=
  Fraction.stretch_eq (h.positive e) (Bool.and_eq_true_iff.mp (h.chart e)).1 r

theorem Valid.h (h : p.Valid) (e : Bool) (r : ℝ) :
    (p.row e).potential (Rank.chart e r).t = Zonal.eval r (p.basis e).h / 2^49 :=
  Fraction.stretch_eq (h.positive e)
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (h.chart e)).2).1 r

theorem Valid.q (h : p.Valid) (e : Bool) (r : ℝ) :
    (p.row e).derivative (Rank.chart e r).t = Zonal.eval r (p.basis e).q / 2^49 :=
  Fraction.stretch_eq (h.positive e)
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (h.chart e)).2).2 r

theorem Valid.histogram (h : p.Valid) (ht : p.scheme.Checked)
    {Y : Config} {q : ℕ} (ha : admissible Y) (hy : stationary Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hr : contactGraph Y q) (hv : ValidCounts q) : p.s.histogram Y (pairType q) :=
  have hi : p.scheme.Inputs q Y := ⟨h.rows,hr,ha,hc⟩
  (p.scheme.model q Y).histogram Y hv ha hy (p.scheme.weights_swap q Y)
    (p.scheme.zero q Y) hi.pair
    (hi.complete hv (fun _ _ _ a b => ht.on_points ha hr hc a.ne (a.trans b).ne b.ne))
    h.margin

end Profile
end T17.Rank

