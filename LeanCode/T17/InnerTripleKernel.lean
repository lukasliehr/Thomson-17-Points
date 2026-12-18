import T17.InnerDot
import T17.InnerSquares

/-! The three rooted terms and the weighted sum of squares in normalized variables. -/

noncomputable section
namespace T17.Inner.TripleBox
open K Finset

def aff (i j : I) (x : F) : F :=
  let l := atPair lower i j
  let u := atPair upper i j
  divide (nat l + nat u + dif u l * x) (2*10^9) - nat 1

theorem lo_lt_hi {i j : I} (h : i ≠ j) : lo i j < hi i j := by
  have hd := (bounds i j).1 h
  exact sub_lt_sub_right (div_lt_div_of_pos_right (Nat.cast_lt.mpr hd) (by norm_num : (0:ℝ)<10^9)) 1

theorem normalized_abs {i j : I} (h : i ≠ j) {u : ℝ} (hu : u ∈ Set.Icc (lo i j) (hi i j)) :
    |Raw.normalized i j u| ≤ 1 := by
  rw [Raw.normalized, abs_div, abs_of_pos (sub_pos.mpr (lo_lt_hi h)),
    div_le_one (sub_pos.mpr (lo_lt_hi h)), abs_le]
  constructor <;> linarith only [hu.1, hu.2]

theorem normalized_comm (i j : I) (u : ℝ) :
    Raw.normalized j i u = Raw.normalized i j u := by
  rw [Raw.normalized, Raw.normalized, (bounds j i).2.1, (bounds j i).2.2]

theorem aff_val {i j : I} (h : i ≠ j) (v : F) (x y z u : ℝ)
    (hv : v.val x y z = Raw.normalized i j u) :
    (aff i j v).val x y z = u := by
  have he : Raw.normalized i j u * (hi i j - lo i j) = 2*u - lo i j - hi i j :=
    div_mul_cancel₀ _ (sub_pos.mpr (lo_lt_hi h)).ne'
  simp only [aff, val_sub, val_divide _ _ (by decide : 0 < 2 * 10^9), val_add,
    val_nat, val_mul, val_dif, hv, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  unfold hi lo at he
  linarith only [he]

def sPoly (i j k : I) (v : F) : F :=
  K.sum 9 fun d => scaled (CAP.slot 45 (Raw.shareRow i j k) d) * cheb v d

theorem sPoly_val (i j k : I) (v : F) (x y z u : ℝ) (hv : v.val x y z = Raw.normalized i j u) :
    (sPoly i j k v).val x y z = Raw.i180.share i j k u := by
  simp only [sPoly, val_sum, val_mul, val_scaled, val_cheb, hv]
  rfl

def betaTerm (i j k : I) (m : Fin 5) (d e : ℕ) (u v : F) : F :=
  let f := Dot.vec (Raw.ampRow i j m) d
  let g := Dot.vec (Raw.ampRow i k m) e
  let p := Dot.pos f g
  let q := Dot.neg f g
  if Nat.beq p q then nat 0 else
    divide (dif p q) (2^80) * cheb u d * cheb v e

def beta (i j k : I) (m : Fin 5) (u v : F) : F :=
  K.sum 5 fun d => K.sum 5 fun e => betaTerm i j k m d e u v

def term (i j k : I) (m : Fin 5) (d e : Fin 5) (x y : ℝ) :=
  (∑ r : Fin 64,
    (Raw.signed (Dot.vec (Raw.ampRow i j m) d r) : ℝ) *
    (Raw.signed (Dot.vec (Raw.ampRow i k m) e r) : ℝ)) /
    2^80 * CAP.Wsos.tV x d.val * CAP.Wsos.tV y e.val

theorem betaTerm_val (i j k : I) (m : Fin 5) (d e : Fin 5) (u v : F) (x y z : ℝ) :
    (betaTerm i j k m d e u v).val x y z = term i j k m d e (u.val x y z) (v.val x y z) := by
  have he := Dot.cast_dot _ _ (Dot.valid_vec (Raw.ampRow i j m) d)
    (Dot.valid_vec (Raw.ampRow i k m) e)
  rw [term, ← he, betaTerm]
  split_ifs with eq
  · simp only [Nat.eq_of_beq_eq_true eq, sub_self, zero_div, zero_mul, val_nat, Nat.cast_zero]
  · simp only [val_mul, val_divide _ _ (by decide : 0 < 2^80), val_dif, val_cheb,
      Nat.cast_pow, Nat.cast_ofNat]

theorem beta_val (i j k : I) (m : Fin 5) (u v : F) (x y z s t : ℝ)
    (hu : u.val x y z = Raw.normalized i j s) (hv : v.val x y z = Raw.normalized i k t) :
    (beta i j k m u v).val x y z =
    ∑ r, Raw.amplitude i m r j s * Raw.amplitude i m r k t := by
  simp only [beta, val_sum, betaTerm_val, hu, hv, term, Raw.amplitude, sum_mul_sum]
  simp only [sum_div, sum_mul]
  refine ((sum_congr rfl fun _ _ => sum_comm).trans sum_comm).trans ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    simp only [Dot.vec]
    ring

def root (i j k : I) (u v t a b : F) : F :=
  sigma 5 fun m => beta i j k m a b * circ u v t m

theorem root_val (i j k : I) (hij : i ≠ j) (hik : i ≠ k)
    (u v t a b : F) (x y z : ℝ)
    (ha : a.val x y z = Raw.normalized i j (u.val x y z))
    (hb : b.val x y z = Raw.normalized i k (v.val x y z)) :
    (root i j k u v t a b).val x y z =
      Raw.i180.S i j k (u.val x y z) (v.val x y z) (t.val x y z) := by
  simp only [root, val_sigma, val_mul, beta_val i j k _ _ _ _ _ _ _ _ ha hb, val_circ,
    Raw.i180, Certificate.S, Raw.cert, if_neg hij, if_neg hik, sum_mul]
  rfl

theorem Q_comm (u v t : ℝ) : ∀ m, Q m u v t = Q m v u t
  | 0 => by simp [Q,CAP.ThreePoint.QZ]
  | 1 => by simp [Q,CAP.ThreePoint.QZ,mul_comm]
  | m+2 => by
    have h := Q_comm u v t (m+1)
    have h' := Q_comm u v t m
    simp only [Q, CAP.ThreePoint.QZ, map_sub, map_mul, map_one, map_ofNat, pow_two,
      CAP.ThreePoint.evR_X0, CAP.ThreePoint.evR_X1, CAP.ThreePoint.evR_X2] at h h' ⊢
    rw [h, h', mul_comm u v, mul_comm (1 - u*u) (1 - v*v)]

theorem S_comm (i j k : I) (u v t : ℝ) :
    Raw.i180.S i j k u v t = Raw.i180.S i k j v u t := by
  simp only [Certificate.S, Q_comm u v t, mul_comm]

structure Witness where
  s : Block
  xlo : Block
  xhi : Block
  ylo : Block
  yhi : Block
  zlo : Block
  zhi : Block
  det : Block
  p : ℕ
  n : ℕ

def discriminant (u v t : F) :=
  nat 1 + nat 2*u*v*t - u*u - v*v - t*t

def bonus (w : Witness) (u v t : F) : F :=
  squares 4 (by decide) w.s +
  (nat 1+X0)*squares 3 (by decide) w.xlo + (nat 1-X0)*squares 3 (by decide) w.xhi +
  (nat 1+X1)*squares 3 (by decide) w.ylo + (nat 1-X1)*squares 3 (by decide) w.yhi +
  (nat 1+X2)*squares 3 (by decide) w.zlo + (nat 1-X2)*squares 3 (by decide) w.zhi +
  discriminant u v t * squares 2 (by decide) w.det

def slack (w : Witness) (i j k : I) : F :=
  let u := aff i j X0
  let v := aff i k X1
  let t := aff j k X2
  let c := divide (dif (Raw.c i j k) (2^85)) (2^80)
  sPoly i j k X0 + sPoly i k j X1 + sPoly j k i X2 -
    nat 2 * (root i j k u v t X0 X1 + root j i k u t v X0 X2 + root k i j v t u X1 X2) -
    c - bonus w u v t

def test (w : Witness) (i j k : I) := check (slack w i j k) w.p w.n

end T17.Inner.TripleBox

