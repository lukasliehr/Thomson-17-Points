import T17.MarkedWLayout

/-! Kronecker evaluation of arithmetic expressions whose large inputs
are tables of verified coefficients. The expression is a witness for
the proofs only. The kernel evaluates the packed input words directly.
-/
namespace T17.Anchors.MarkCode.Expand
noncomputable section
open T17.Separation.Poly CAP CAP.Bernstein
open T17.Rank (Fraction)
abbrev Term := T17.Separation.Poly.Expr
variable {w q : ℕ}

structure Atom (w q : ℕ) where
  x : ℕ
  y : ℕ
  degree : ℕ
  bound : ℕ
  e : Term
  eval : Expr.unsigned (kpt w q) e = (x,y)
  deg : ∀ i, e.deg i ≤ degree
  mag : magnitude e ≤ bound

namespace Atom

def value (a : Atom w q) := a.e.value

def table {P : Params} (d : ℕ) (hd : dataOk P d = true) (hn : P.n+1 ≤ 15)
    (hq : P.n+1 ≤ q) (hw : P.V ≤ w) (hb : P.aH < P.V) : Atom w q where
  x := (packed P d w q).1
  y := (packed P d w q).2
  degree := P.n
  bound := cube P.n * 2^P.aH + cube P.n * 2^P.aH
  e := raw P d
  eval := raw_eval hd hn hq hw hb
  deg := raw_degree P d
  mag := raw_mass hd (Nat.zero_le _ |>.trans_lt hb)

def direct (e : Term) : Atom w q where
  x := (e.unsigned (kpt w q)).1
  y := (e.unsigned (kpt w q)).2
  degree := max (e.deg 0) (max (e.deg 1) (e.deg 2))
  bound := magnitude e
  e := e
  eval := rfl
  deg := fun i => by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  mag := le_rfl

private theorem mass_add (a b : Term) :
    magnitude (a+b) = magnitude a + magnitude b := by
  simp only [magnitude, Expr.unsigned, Prod.fst_add, Prod.snd_add, Nat.add_eq]
  ring

private theorem mass_mul (a b : Term) :
    magnitude (a*b) = magnitude a * magnitude b := by
  simp only [magnitude, Expr.unsigned, Nat.add_eq]
  ring

def add (a b : Atom w q) : Atom w q where
  x := Nat.add a.x b.x
  y := Nat.add a.y b.y
  degree := max a.degree b.degree
  bound := Nat.add a.bound b.bound
  e := a.e + b.e
  eval := by simp only [Expr.unsigned, a.eval, b.eval]; rfl
  deg := fun i => max_le_max (a.deg i) (b.deg i)
  mag := (mass_add _ _).trans_le (Nat.add_le_add a.mag b.mag)

def neg (a : Atom w q) : Atom w q where
  x := a.y
  y := a.x
  degree := a.degree
  bound := a.bound
  e := -a.e
  eval := by simp only [Expr.unsigned, a.eval];rfl
  deg := a.deg
  mag := by simpa only [magnitude, Expr.unsigned, Prod.fst_swap, Prod.snd_swap, Nat.add_eq, add_comm] using a.mag

def mul (a b : Atom w q) : Atom w q where
  x := Nat.add (Nat.mul a.x b.x) (Nat.mul a.y b.y)
  y := Nat.add (Nat.mul a.x b.y) (Nat.mul a.y b.x)
  degree := Nat.add a.degree b.degree
  bound := Nat.mul a.bound b.bound
  e := a.e * b.e
  eval := by simp only [Expr.unsigned, a.eval,b.eval]; rfl
  deg := fun i => Nat.add_le_add (a.deg i) (b.deg i)
  mag := (mass_mul _ _).trans_le (Nat.mul_le_mul a.mag b.mag)

end Atom

structure Code (w q : ℕ) where
  numerator : Atom w q
  den : ℕ
  pos : 0 < den

namespace Code

def repr (a : Code w q) : Fraction := ⟨a.numerator.e, a.den,a.pos⟩

def value (a : Code w q) (x y z : ℝ) := Rank.Fraction.val x y z a.repr

def fromExpr (a : Fraction) : Code w q :=
  ⟨Atom.direct a.num,a.den,a.pos⟩

def add (a b : Code w q) : Code w q :=
  let m := Nat.lcm a.den b.den
  ⟨Atom.add (Atom.mul (Atom.direct (.lit (m/a.den))) a.numerator)
      (Atom.mul (Atom.direct (.lit (m/b.den))) b.numerator),
    m,Nat.lcm_pos a.pos b.pos⟩

def neg (a : Code w q) : Code w q := ⟨a.numerator.neg, a.den,a.pos⟩

def mul (a b : Code w q) : Code w q :=
  ⟨Atom.mul a.numerator b.numerator,Nat.mul a.den b.den,Nat.mul_pos a.pos b.pos⟩

instance : Add (Code w q) := ⟨add⟩
instance : Neg (Code w q) := ⟨neg⟩
instance : Sub (Code w q) := ⟨fun a b => add a (neg b)⟩
instance : Mul (Code w q) := ⟨mul⟩

@[simp] theorem value_fromExpr (a : Fraction) (x y z : ℝ) :
    (fromExpr a : Code w q).value x y z = Rank.Fraction.val x y z a := rfl

@[simp] theorem value_add (a b : Code w q) (x y z : ℝ) :
    (a+b).value x y z = a.value x y z + b.value x y z :=
  Rank.Fraction.add_val x y z a.repr b.repr

@[simp] theorem value_sub (a b : Code w q) (x y z : ℝ) :
    (a-b).value x y z = a.value x y z - b.value x y z :=
  Rank.Fraction.sub_val x y z a.repr b.repr

@[simp] theorem value_mul (a b : Code w q) (x y z : ℝ) :
    (a*b).value x y z = a.value x y z * b.value x y z :=
  Rank.Fraction.mul_val x y z a.repr b.repr

def data (P : Params) (a : Code P.V (P.n+1)) :=
  Nat.sub (Nat.add a.numerator.x (bias P)) a.numerator.y

def exact (P : Params) (a : Code P.V (P.n+1)) : Bool :=
  let b := a.numerator
  Nat.ble 1 P.V && dataOk P (data P a) && Nat.ble b.degree P.n &&
  Nat.blt (Nat.add b.bound (Nat.shiftLeft 1 P.aH)) (Nat.shiftLeft 1 P.V) &&
  Nat.beq (Nat.add b.x (bias P)) (Nat.add b.y (data P a))

theorem sound {P : Params} {a : Code P.V (P.n+1)} (h : exact P a = true)
    (x y z : ℝ) : pEval P (data P a) x y z = a.den * a.value x y z := by
  simp only [exact, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  have hd : degOK (P.n+1) a.numerator.e = true := by
    simp only [degOK, Bool.and_eq_true, Nat.blt_eq]
    exact ⟨⟨Nat.lt_succ_of_le ((a.numerator.deg 0).trans h.1.1.2),
      Nat.lt_succ_of_le ((a.numerator.deg 1).trans h.1.1.2)⟩,
      Nat.lt_succ_of_le ((a.numerator.deg 2).trans h.1.1.2)⟩
  have hb : bitsOK P 1 a.numerator.e = true := by
    simp only [bitsOK, Nat.blt_eq, Nat.mul_eq, Nat.add_eq, one_mul]
    exact (Nat.add_le_add_right a.numerator.mag _).trans_lt h.1.2
  have hw : wordOK P (data P a) 1 a.numerator.e = true := by
    simp only [wordOK, Nat.succ_eq_add_one, a.numerator.eval, Nat.mul_eq, one_mul]
    exact h.2
  have he : check P (data P a) 1 a.numerator.e = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr h.1.1.1.1,h.1.1.1.2⟩,hd⟩,hb⟩,hw⟩
  have hm := check_sound he x y z
  simpa only [value, repr, Rank.Fraction.val, mul_div_cancel₀ _ (show (a.den:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr a.pos.ne'),
    Nat.cast_one, one_mul] using hm.symm

end Code
end

end T17.Anchors.MarkCode.Expand
