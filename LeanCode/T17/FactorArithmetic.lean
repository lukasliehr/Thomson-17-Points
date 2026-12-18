import CAP.Interval.Ball
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! Dyadic interval expressions for the local quadratic certificate. -/

noncomputable section
namespace T17.Factor
open CAP.Interval

def Within (h : ℝ) : Prop :=
  609557599055 / 10^12 ≤ h ∧ h ≤ 609557599056 / 10^12

abbrev Ball := ℕ × ℕ × Bool
def p : ℕ := 64
def B : ℕ := 2^120

/-- An interval for the entire height window. A failed flag prevents
a result from being used, including when a square root guess is wrong. -/
structure Expr where
  val : ℝ → ℝ
  ball : Ball
  sound : ∀ h, Within h → FEnc p B ball (val h)

def const (n : ℕ) : Expr where
  val := fun _ => n
  ball := (B + n * 2^p, 0, true)
  sound := fun _ _ => FEnc.of_enc (nat_sound p B n)

def height : Expr where
  val := id
  ball := (B + 11244353027961667602, 9223374, true)
  sound := fun h hh => FEnc.of_enc (by
    simp only [Enc, id_eq, abs_le, p, Nat.cast_add, Nat.cast_ofNat] 
    constructor <;> linarith [hh.1, hh.2])

instance : Add Expr where
  add x y := ⟨fun h => x.val h + y.val h, fadd B x.ball y.ball,
    fun h hh => fadd_sound (x.sound h hh) (y.sound h hh)⟩

instance : Sub Expr where
  sub x y := ⟨fun h => x.val h - y.val h, fsub B x.ball y.ball,
    fun h hh => fsub_sound (x.sound h hh) (y.sound h hh)⟩

instance : Mul Expr where
  mul x y := ⟨fun h => x.val h * y.val h, fmul p B x.ball y.ball,
    fun h hh => fmul_sound (x.sound h hh) (y.sound h hh)⟩

instance : Inv Expr where
  inv x := ⟨fun h => (x.val h)⁻¹, finv p B x.ball, fun h hh => finv_sound (x.sound h hh)⟩

/-- A proposal for the truncated square root. CAP checks both endpoint inequalities. -/
def guess (b : Ball) : ℕ :=
  let a := Nat.shiftLeft (Nat.sub b.1 B) p
  Nat.rec (motive := fun _ => ℕ) (Nat.shiftLeft 3 p)
    (fun _ t => Nat.shiftRight (Nat.add t (Nat.div a t)) 1) 10

def root (x : Expr) : Expr where
  val := fun h => Real.sqrt (x.val h)
  ball := fsqrt p B x.ball (guess x.ball)
  sound := fun h hh => fsqrt_sound (x.sound h hh)

def absBall (B : ℕ) (b : Ball) : Ball :=
  (B + ((b.1 - B) + (B - b.1)), b.2.1, b.2.2)

theorem absBall_sound {p B : ℕ} {b : Ball} {x : ℝ} (hx : FEnc p B b x) :
    FEnc p B (absBall B b) |x| := fun (hg : b.2.2 = true) => by
  have h := (abs_abs_sub_abs_le_abs_sub (x * 2^p) ((b.1 : ℝ) - B)).trans (hx hg)
  simpa only [Enc, absBall, Nat.cast_add, add_sub_cancel_left, abs_mul, abs_of_pos (two_pow_pos' p),
    abs_cast_sub B b.1] using h

def mag (x : Expr) : Expr where
  val := fun h => |x.val h|
  ball := absBall B x.ball
  sound := fun h hh => absBall_sound (x.sound h hh)

def total (n : ℕ) (x : ℕ → Expr) : Expr :=
  Nat.rec (motive := fun _ => Expr) (const 0) (fun k old => old + x k) n

theorem total_val (n : ℕ) (x : ℕ → Expr) (h : ℝ) :
    (total n x).val h = ∑ i : Fin n, (x i).val h := by
  induction n with
  | zero => simp [total, const]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (· + (x n).val h) ih

def positive (x : Expr) : Bool :=
  x.ball.2.2 && Nat.blt (Nat.add B x.ball.2.1) x.ball.1

theorem positive_sound {x : Expr} (hx : positive x = true) {h : ℝ} (hh : Within h) :
    0 < x.val h := by
  rw [positive, Bool.and_eq_true, Nat.blt_eq] at hx
  have hl : (B : ℝ) + x.ball.2.1 < x.ball.1 := by exact_mod_cast (show B + _ < _ from hx.2)
  exact pos_of_mul_pos_left (by linarith [(abs_le.mp (x.sound h hh hx.1)).1]) (two_pow_pos' p).le

@[simp] theorem val_add (x y : Expr) (h : ℝ) : (x+y).val h = x.val h + y.val h := rfl
@[simp] theorem val_sub (x y : Expr) (h : ℝ) : (x-y).val h = x.val h - y.val h := rfl
@[simp] theorem val_mul (x y : Expr) (h : ℝ) : (x*y).val h = x.val h * y.val h := rfl
@[simp] theorem val_inv (x : Expr) (h : ℝ) : (x⁻¹).val h = (x.val h)⁻¹ := rfl
@[simp] theorem val_root (x : Expr) (h : ℝ) : (root x).val h = Real.sqrt (x.val h) := rfl
@[simp] theorem val_mag (x : Expr) (h : ℝ) : (mag x).val h = |x.val h| := rfl
@[simp] theorem val_const (n : ℕ) (h : ℝ) : (const n).val h = n := rfl
@[simp] theorem val_height (h : ℝ) : height.val h = h := rfl

end T17.Factor

