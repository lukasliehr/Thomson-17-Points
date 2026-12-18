import CAP.Interval.BoxesSound
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Enclosing radicals and their derivatives
A one-variable expression language for C01. A short Newton iteration proposes
square-root witnesses, checked independently by Lean4CAP's `fsqrt`. A failed
witness cannot produce a successful enclosure, even for a derivative.
-/

noncomputable section
namespace T17.Radical

open CAP.Interval

abbrev Ball := ℕ × ℕ × Bool
def p : ℕ := 448
def B : ℕ := Nat.shiftLeft 1 464
abbrev Contains := FEnc p B

/-- Iteration count and seed are tuned for the order-one radicands of C01.
Only the final inequalities in `fsqrt` are relied upon. -/
def estimate (a : Ball) : ℕ :=
  let n := Nat.shiftLeft (Nat.sub a.1 B) p
  Nat.rec (motive := fun _ => ℕ) (Nat.shiftLeft 2 p)
    (fun _ t => Nat.shiftRight (Nat.add t (Nat.div n t)) 1) 14

def root (a : Ball) : Ball := fsqrt p B a (estimate a)
def minus (a : Ball) : Ball := fsub B (natB p B 0) a
def quot (a b : Ball) : Ball := fmul p B a (finv p B b)

variable {a b : Ball} {s t : ℝ}

theorem root_sound (ha : Contains a s) : Contains (root a) (Real.sqrt s) :=
  fsqrt_sound ha

theorem num_zero : Contains (natB p B 0) 0 := by
  simpa using natB_sound p B 0

theorem num_two : Contains (natB p B 2) 2 := by
  simpa using natB_sound p B 2

theorem minus_sound (ha : Contains a s) : Contains (minus a) (-s) := by
  simpa only [zero_sub] using! fsub_sound num_zero ha

theorem quot_sound (ha : Contains a s) (hb : Contains b t) : Contains (quot a b) (s / t) := by
  simpa only [div_eq_mul_inv] using! fmul_sound ha (finv_sound hb)

theorem quot_flag (h : (quot a b).2.2 = true) :
    a.2.2 = true ∧ b.2.2 = true :=
  ⟨(fmul_flag h).1, (withFlag_ok (fmul_flag h).2).2⟩

structure Jet where
  value : Ball
  slope : Ball

def Jet.sound (J : Jet) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Contains J.value (f x) ∧
    ∃ d : ℝ, Contains J.slope d ∧ (J.slope.2.2 = true → HasDerivAt f d x)

def jetInv (a : Jet) : Jet :=
  ⟨finv p B a.value, quot (minus a.slope) (fmul p B a.value a.value)⟩

def jetRoot (a : Jet) : Jet :=
  ⟨root a.value, quot a.slope (fmul p B (natB p B 2) (root a.value))⟩

variable {j k : Jet} {f g : ℝ → ℝ} {x : ℝ}

theorem Jet.sound.inv (h : j.sound f x) : (jetInv j).sound (fun y => (f y)⁻¹) x :=
  let ⟨hv,d,hd,hdx⟩ := h
  ⟨finv_sound hv, -d / (f x * f x), quot_sound (minus_sound hd) (fmul_sound hv hv),
   fun hf =>
     let hq := fmul_flag hf
     let hn := finv_ne_zero (fmul_sound hv hv) hq.2
     have hne : f x ≠ 0 := left_ne_zero_of_mul hn
     by simpa only [sq] using! (hdx (fsub_flag hq.1).2).inv hne⟩

theorem Jet.sound.sqrt (h : j.sound f x) : (jetRoot j).sound (fun y => Real.sqrt (f y)) x :=
  let ⟨hv,d,hd,hdx⟩ := h
  ⟨root_sound hv, d / (2 * Real.sqrt (f x)),
   quot_sound hd (fmul_sound num_two (root_sound hv)),
   fun hf =>
     let hq := quot_flag hf
     (hdx hq.1).sqrt (fsqrt_pos hv (fmul_flag hq.2).2).ne'⟩


def jetAdd (a b : Jet) : Jet :=
  ⟨fadd B a.value b.value, fadd B a.slope b.slope⟩

def jetSub (a b : Jet) : Jet :=
  ⟨fsub B a.value b.value, fsub B a.slope b.slope⟩

def jetMul (a b : Jet) : Jet :=
  ⟨fmul p B a.value b.value,
   fadd B (fmul p B a.slope b.value) (fmul p B a.value b.slope)⟩

theorem Jet.sound.add (h : j.sound f x) (k' : k.sound g x) :
    (jetAdd j k).sound (fun y => f y + g y) x :=
  let ⟨hv,d,hd,hdx⟩ := h
  let ⟨hw,e,he,hex⟩ := k'
  ⟨fadd_sound hv hw, d + e, fadd_sound hd he,
   fun hf => (hdx (fadd_flag hf).1).add (hex (fadd_flag hf).2)⟩

theorem Jet.sound.sub (h : j.sound f x) (k' : k.sound g x) :
    (jetSub j k).sound (fun y => f y - g y) x :=
  let ⟨hv,d,hd,hdx⟩ := h
  let ⟨hw,e,he,hex⟩ := k'
  ⟨fsub_sound hv hw, d - e, fsub_sound hd he,
   fun hf => (hdx (fsub_flag hf).1).sub (hex (fsub_flag hf).2)⟩

theorem Jet.sound.mul (h : j.sound f x) (k' : k.sound g x) :
    (jetMul j k).sound (fun y => f y * g y) x :=
  let ⟨hv,d,hd,hdx⟩ := h
  let ⟨hw,e,he,hex⟩ := k'
  ⟨fmul_sound hv hw, d * g x + f x * e, fadd_sound (fmul_sound hd hw) (fmul_sound hv he),
   fun hf =>
     let hg := fadd_flag hf
     (hdx (fmul_flag hg.1).1).mul (hex (fmul_flag hg.2).2)⟩

inductive Expr
  | var
  | num (n : ℕ)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | inv (a : Expr)
  | sqrt (a : Expr)

instance (n : ℕ) : OfNat Expr n where ofNat := Expr.num n
instance : Add Expr := ⟨Expr.add⟩
instance : Sub Expr := ⟨Expr.sub⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Inv Expr := ⟨Expr.inv⟩
instance : Neg Expr := ⟨fun e => Expr.sub (Expr.num 0) e⟩
instance : Div Expr := ⟨fun a b => Expr.mul a (Expr.inv b)⟩

def Expr.eval : Expr → ℝ → ℝ
  | .var, y => y
  | .num n, _ => n
  | .add a b, y => a.eval y + b.eval y
  | .sub a b, y => a.eval y - b.eval y
  | .mul a b, y => a.eval y * b.eval y
  | .inv a, y => (a.eval y)⁻¹
  | .sqrt a, y => Real.sqrt (a.eval y)

def Expr.jet (a : Ball) : Expr → Jet :=
  Expr.rec (motive := fun _ => Jet)
    ⟨a, natB p B 1⟩ (fun n => ⟨natB p B n, natB p B 0⟩)
    (fun _ _ => jetAdd) (fun _ _ => jetSub) (fun _ _ => jetMul)
    (fun _ => jetInv) (fun _ => jetRoot)

theorem Expr.sound (ha : Contains a x) (u : Expr) : (u.jet a).sound u.eval x :=
  Expr.rec (motive := fun t => (t.jet a).sound t.eval x)
    ⟨ha, 1, fenc_one p B, fun _ => hasDerivAt_id' x⟩
    (fun n => ⟨natB_sound p B n, 0, num_zero, fun _ => hasDerivAt_const x (n : ℝ)⟩)
    (fun _ _ => Jet.sound.add) (fun _ _ => Jet.sound.sub) (fun _ _ => Jet.sound.mul)
    (fun _ => Jet.sound.inv) (fun _ => Jet.sound.sqrt) u

theorem Expr.derivative (ha : Contains a x) (u : Expr)
    (hf : (u.jet a).slope.2.2 = true) :
    DifferentiableAt ℝ u.eval x ∧ Contains (u.jet a).slope (deriv u.eval x) :=
  let ⟨_, hd, hdx⟩ := (u.sound ha).2
  ⟨(hdx hf).differentiableAt, (hdx hf).deriv.symm ▸ hd⟩


@[simp] theorem eval_nat (n : ℕ) : (OfNat.ofNat n : Expr).eval x = (n : ℝ) := rfl
@[simp] theorem eval_add (a b : Expr) : (a+b).eval x = a.eval x + b.eval x := rfl
@[simp] theorem eval_mul (a b : Expr) : (a*b).eval x = a.eval x * b.eval x := rfl
@[simp] theorem eval_sub (a b : Expr) : (a-b).eval x = a.eval x - b.eval x := rfl
@[simp] theorem eval_neg (a : Expr) : (-a).eval x = -a.eval x :=
  (congrArg (fun u : ℝ => u - a.eval x) Nat.cast_zero).trans (zero_sub _)
@[simp] theorem eval_inv (a : Expr) : (a⁻¹).eval x = (a.eval x)⁻¹ := rfl
@[simp] theorem eval_div (a b : Expr) : (a/b).eval x = a.eval x / b.eval x :=
  (div_eq_mul_inv _ _).symm
@[simp] theorem eval_sqrt (a : Expr) : a.sqrt.eval x = Real.sqrt (a.eval x) := rfl
@[simp] theorem eval_var : Expr.var.eval x = x := rfl

end T17.Radical

