import CAP.Wsos.Layout
import CAP.Schema.ThreePoint.Kernels
import Mathlib.Tactic.FieldSimp

/-! Rational polynomial expressions with a Kronecker evaluation witness.
No theorem trusts the conversion of real coefficients to integers. -/
noncomputable section
namespace T17.Inner.K
open CAP.Wsos
open CAP.ThreePoint (evR evR_C evR_X0)
open MvPolynomial

structure E (P : Params) where
  pos : ℕ
  neg : ℕ
  den : ℕ
  mass : ℕ
  degree : ℕ
  F : Poly
  dpos : 0 < den
  exact_eval : (pos:ℤ) - (neg:ℤ) = ev P F
  bound : Bd F mass degree

variable {P : Params}

def E.val (a : E P) (x y z : ℝ) := evR x y z a.F / (a.den:ℝ)

def nat (n : ℕ) : E P where
  pos := n
  neg := 0
  den := 1
  mass := n
  degree := 0
  F := C (n:ℤ)
  dpos := Nat.one_pos
  exact_eval := by simp [ev]
  bound := Bd.natCast n

def X0 : E P where
  pos := 1 <<< P.W
  neg := 0
  den := 1
  mass := 1
  degree := 1
  F := X 0
  dpos := Nat.one_pos
  exact_eval := by simp [ev_X0, Nat.one_shiftLeft]
  bound := Bd.X 0

def times (a b : E P) : E P where
  pos := Nat.add (Nat.mul a.pos b.pos) (Nat.mul a.neg b.neg)
  neg := Nat.add (Nat.mul a.pos b.neg) (Nat.mul a.neg b.pos)
  den := Nat.mul a.den b.den
  mass := Nat.mul a.mass b.mass
  degree := Nat.add a.degree b.degree
  F := a.F * b.F
  dpos := Nat.mul_pos a.dpos b.dpos
  exact_eval := by
    rw [map_mul, ← a.exact_eval, ← b.exact_eval]
    change ((a.pos * b.pos + a.neg * b.neg : ℕ) : ℤ) -
      ((a.pos * b.neg + a.neg * b.pos : ℕ) : ℤ) = _
    simp only [Nat.cast_add, Nat.cast_mul]
    ring
  bound := a.bound.mul b.bound

def stretch (a b : ℕ) := Nat.div b (Nat.gcd a b)

theorem stretch_pos (a b : ℕ) (hb : 0 < b) : 0 < stretch a b :=
  Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) (Nat.gcd_pos_of_pos_right a hb)

theorem stretch_eq (a b : ℕ) : a * stretch a b = b * stretch b a := by
  change a * (b / Nat.gcd a b) = b * (a / Nat.gcd b a)
  rw [← Nat.mul_div_assoc a (Nat.gcd_dvd_right a b), ← Nat.mul_div_assoc b (Nat.gcd_dvd_right b a),
    mul_comm a b, Nat.gcd_comm a b]

def plus (a b : E P) : E P where
  pos := Nat.add (Nat.mul (stretch a.den b.den) a.pos) (Nat.mul (stretch b.den a.den) b.pos)
  neg := Nat.add (Nat.mul (stretch a.den b.den) a.neg) (Nat.mul (stretch b.den a.den) b.neg)
  den := Nat.mul a.den (stretch a.den b.den)
  mass := Nat.add (Nat.mul (stretch a.den b.den) a.mass) (Nat.mul (stretch b.den a.den) b.mass)
  degree := max a.degree b.degree
  F := C (stretch a.den b.den : ℤ)*a.F + C (stretch b.den a.den : ℤ)*b.F
  dpos := Nat.mul_pos a.dpos (stretch_pos _ _ b.dpos)
  exact_eval := by
    rw [map_add, map_mul, map_mul, ← a.exact_eval, ← b.exact_eval]
    change ((stretch a.den b.den * a.pos + stretch b.den a.den * b.pos : ℕ) : ℤ) -
      ((stretch a.den b.den * a.neg + stretch b.den a.den * b.neg : ℕ) : ℤ) = _
    simp only [Nat.cast_add, Nat.cast_mul, ev, eval_C]
    ring
  bound := ((a.bound.mono le_rfl (le_max_left a.degree b.degree)).smul (stretch a.den b.den)).add
    ((b.bound.mono le_rfl (le_max_right a.degree b.degree)).smul (stretch b.den a.den))

def minus (a : E P) : E P where
  pos := a.neg
  neg := a.pos
  den := a.den
  mass := a.mass
  degree := a.degree
  F := -a.F
  dpos := a.dpos
  exact_eval := by rw [map_neg, ← a.exact_eval, neg_sub]
  bound := a.bound.neg

instance : Add (E P) := ⟨plus⟩
instance : Sub (E P) := ⟨fun a b => plus a (minus b)⟩
instance : Mul (E P) := ⟨times⟩

def divide (a : E P) (n : ℕ) : E P :=
  { a with den := Nat.mul a.den (max 1 n), dpos := Nat.mul_pos a.dpos (Nat.le_max_left 1 n) }

def zeroTest (a : E P) : Bool :=
  Nat.beq a.pos a.neg && Nat.ble a.degree P.D && Nat.blt a.mass ((1 <<< (P.W - 1)))

structure Good (P : Params) : Prop where
  layout : LayoutInj P.D P.k1 P.k2
  first : 1 ≤ P.k1
  order : P.k1 ≤ P.k2
  slots : P.k2 * P.D < P.slots
  width : 1 ≤ P.W

theorem zero_sound {a : E P} (gp : Good P) (ha : zeroTest a = true) (x y z : ℝ) :
    a.val x y z = 0 := by
  simp only [zeroTest, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.one_shiftLeft] at ha
  have h0 : ev P a.F = 0 := by rw [← a.exact_eval, Nat.eq_of_beq_eq_true ha.1.1, sub_self]
  have he := kron_zero P gp.layout gp.first gp.order gp.slots gp.width
    (a.bound.mono le_rfl ha.1.2) ha.2 (by rw [h0])
  simp [E.val, he]

@[simp] theorem val_nat (n : ℕ) (x y z : ℝ) : (nat n : E P).val x y z = n := by
  simp [E.val, nat]

@[simp] theorem val_X0 (x y z : ℝ) : (X0 : E P).val x y z = x := by
  simp [E.val, X0]

@[simp] theorem val_mul (a b : E P) (x y z : ℝ) :
    (a*b).val x y z = a.val x y z * b.val x y z := by
  change evR x y z (a.F * b.F) / ((a.den * b.den : ℕ) : ℝ) = _
  rw [map_mul, Nat.cast_mul, E.val, E.val, div_mul_div_comm]

theorem val_divide (a : E P) (n : ℕ) (hn : 0 < n) (x y z : ℝ) :
    (divide a n).val x y z = a.val x y z / n := by
  change evR x y z a.F / ((a.den * max 1 n : ℕ) : ℝ) = _
  rw [max_eq_right hn, Nat.cast_mul, E.val, div_div]

theorem val_plus (a b : E P) (x y z : ℝ) :
    (plus a b).val x y z = a.val x y z + b.val x y z := by
  change evR x y z _ / ((a.den * stretch a.den b.den : ℕ) : ℝ) = _
  simp only [plus, map_add, map_mul, evR_C, E.val]
  have norm (i j : ℕ) (hj : 0 < j) (u : ℝ) :
      ((stretch i j : ℤ) : ℝ) * u / ((i * stretch i j : ℕ) : ℝ) = u / i := by
    rw [Int.cast_natCast, Nat.cast_mul, mul_comm (i:ℝ), mul_div_mul_left _
      _ (Nat.cast_ne_zero.mpr (stretch_pos i j hj).ne')]
  rw [add_div, norm _ _ b.dpos, stretch_eq a.den b.den, norm _ _ a.dpos]

@[simp] theorem val_add (a b : E P) (x y z : ℝ) :
    (a + b).val x y z = a.val x y z + b.val x y z := val_plus a b x y z

theorem val_minus (a : E P) (x y z : ℝ) :
    (minus a).val x y z = -a.val x y z := by simp [E.val, minus, neg_div]

@[simp] theorem val_sub (a b : E P) (x y z : ℝ) :
    (a - b).val x y z = a.val x y z - b.val x y z :=
  (val_plus a (minus b) x y z).trans (by rw [val_minus, sub_eq_add_neg])

def sum (n : ℕ) (f : ℕ → E P) : E P :=
  Nat.rec (motive := fun _ => E P) (nat 0) (fun i a => a + f i) n

@[simp] theorem val_sum (n : ℕ) (f : ℕ → E P) (x y z : ℝ) :
    (sum n f).val x y z = ∑ i : Fin n, (f i).val x y z := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact (val_add (sum n f) (f n) x y z).trans (congrArg (· + _) ih)

def power (u : E P) (n : ℕ) : E P :=
  Nat.rec (motive := fun _ => E P) (nat 1) (fun _ a => a * u) n

@[simp] theorem val_power (a : E P) (n : ℕ) (x y z : ℝ) :
    (power a n).val x y z = (a.val x y z)^n := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [pow_succ]
    exact (val_mul (power a n) a x y z).trans (congrArg (· * _) ih)

end T17.Inner.K


