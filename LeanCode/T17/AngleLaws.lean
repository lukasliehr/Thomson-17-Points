import T17.AngleData
import T17.AngleGap

/-! Real and integer formulations of the hypotheses of the angle contraction. -/
namespace T17.Angle
open T17.Links

/-- Product at the kth boundary of the chord discretization. -/
noncomputable def grid (s i : Nat) : ℝ :=
  1 - ((cut s i : ℝ)^2)/(2*(Links.D : ℝ)^2)

noncomputable def upper (s i : Nat) : ℝ :=
  min (grid s i) ((hi s : ℝ)/1000000)

/-- All simultaneous Section 13 bounds, before conversion to grid indices. -/
def admissibleStar (p q t : ℝ) : Prop :=
  ∀ w : Nat, let e := law w
    min p q ≤ (e.capX : ℝ)/1000000 →
    max p q ≤ (e.capY : ℝ)/1000000 →
    t ≤ (e.k : ℝ)/1000 * min p q + (e.l : ℝ)/1000 * max p q + (e.bias : ℝ)/1000000

def micro : Int := 2048000000000000
def gnum (s i : Nat) : Int := 1000000 * micro - (cut s i : Int)^2
def unum (s i : Nat) : Int := min (gnum s i) (hi s * micro)

def clears (x y z : Int) (e : Bound) : Prop :=
  x ≤ (e.capX : Int)*micro ∧ y ≤ (e.capY : Int)*micro ∧
  (e.k : Int)*x + (e.l : Int)*y + 1000 * e.bias * micro < 1000*z

instance (x y z : Int) (e : Bound) : Decidable (clears x y z e) :=
  inferInstanceAs (Decidable (_ ≤ _ ∧ _ ≤ _ ∧ _ < _))

end T17.Angle
