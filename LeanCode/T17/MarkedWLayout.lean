import T17.LabelsMarkedDefs
import T17.MarkedCode
import T17.MarkedGrid

/-! Extend the 3D layout of an exact marked term before squaring or
interpolating it. Each pass widens one stride of the Kronecker grid.
A constant size subtraction is applied separately to the bias table. -/
noncomputable section
namespace T17.Anchors.MarkCode.Expand
open CAP CAP.Bernstein T17.Bern Finset

def row (v m : ℕ) (f : ℕ → ℕ) (j : ℕ) :=
  packSum v m fun i => f (i + m*j)

def plane (v m q : ℕ) (f : ℕ → ℕ) (k : ℕ) :=
  packSum (v*q) m fun j => row v m f (j+m*k)

def grid (v m q : ℕ) (f : ℕ → ℕ) :=
  packSum (v*q*q) m (plane v m q f)

def widen (v m W q : ℕ) (x : ℕ) :=
  let a := repack v W 12 (m*m*m) x
  let b := repack (W*m) (W*q) 8 (m*m) a
  repack (W*q*m) (W*q*q) 4 m b

theorem flatten (v m w : ℕ) (f : ℕ → ℕ) :
    packSum (v*m) w (row v m f) = packSum v (m*w) f :=
  packSum_flat v m w f

theorem flatten₂ (v m q : ℕ) (f : ℕ → ℕ) :
    packSum (v*q*m) m (plane v m q f) =
      packSum (v*q) (m*m) (row v m f) :=
  packSum_flat (v*q) m m (row v m f)

theorem widen_spec {v W m q : ℕ} {x : ℕ} {f : ℕ → ℕ}
    (hm : m ≤ 15) (hq : m ≤ q) (hvw : v ≤ W)
    (hx : x = packSum v (m*m*m) f) (hf : ∀ i < m*m*m, f i < 2^v) :
    widen v m W q x = grid W m q f :=
  have hm₂ : m*m ≤ 2^8 := (Nat.mul_le_mul hm hm).trans (by decide)
  have hm₃ : m*m*m ≤ 2^12 := (Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm).trans (by decide)
  have hm₁ : m ≤ 2^4 := hm.trans (by decide)
  have hr : ∀ i < m*m, row W m f i < 2^(W*m) :=
    fun i hi => packSum_lt W m _
      (fun j hj => (hf _ (by rw [Nat.mul_assoc]; exact digit_lt hj hi)).trans_le
        (Nat.pow_le_pow_right (by norm_num) hvw))
  have hp : ∀ k < m, plane W m q f k < 2^(W*q*m) :=
    fun k hk => packSum_lt (W*q) m _
      (fun j hj => (hr _ (digit_lt hj hk)).trans_le
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hq)))
  by
    rw [widen, hx, repack_spec _ _ _ _ _ hm₃ hf, Nat.mul_assoc m m m,
      ← flatten W m (m*m) f, repack_spec _ _ _ _ _ hm₂ hr,
      ← flatten₂ W m q f, repack_spec _ _ _ _ _ hm₁ hp]
    rfl

open T17.Separation.Poly

def accum (f : ℕ → T17.Separation.Poly.Expr) : ℕ → T17.Separation.Poly.Expr
  | 0 => 0
  | n+1 => accum f n + f n

theorem accum_val (x y z : ℝ) (f : ℕ → T17.Separation.Poly.Expr) :
    ∀ n, (accum f n).value x y z = ∑ i ∈ range n, (f i).value x y z
  | 0 => by simp [accum, show (0:T17.Separation.Poly.Expr) = T17.Separation.Poly.Expr.lit 0 from rfl, T17.Separation.Poly.Expr.v_lit]
  | n+1 => by rw [accum, T17.Separation.Poly.Expr.v_add, accum_val x y z f n, sum_range_succ]

theorem accum_degree (i : Fin 3) (d : ℕ) (f : ℕ → T17.Separation.Poly.Expr) :
    ∀ n, (∀ j < n, (f j).deg i ≤ d) → (accum f n).deg i ≤ d
  | 0, _ => Nat.zero_le _
  | n+1, h => max_le (accum_degree i d f n fun j hj => h j (Nat.lt_succ_of_lt hj))
      (h n (Nat.lt_succ_self n))

theorem accum_eval (x : Fin 3 → ℕ) (f : ℕ → T17.Separation.Poly.Expr) :
    ∀ n, T17.Separation.Poly.Expr.unsigned x (accum f n) = ∑ i ∈ range n, T17.Separation.Poly.Expr.unsigned x (f i)
  | 0 => by rw [sum_range_zero];rfl
  | n+1 => by rw [sum_range_succ, ← accum_eval x f n];rfl

def mono (v i j k : ℕ) : T17.Separation.Poly.Expr :=
  T17.Separation.Poly.Expr.lit v * (T17.Separation.Poly.Expr.var 0)^i * (T17.Separation.Poly.Expr.var 1)^j * (T17.Separation.Poly.Expr.var 2)^k

def poly (m : ℕ) (f : ℕ → ℕ) :=
  accum (fun k => accum (fun j => accum
    (fun i => mono (f (i + m*(j+m*k))) i j k) m) m) m

theorem mono_value (v i j k : ℕ) (x y z : ℝ) :
    (mono v i j k).value x y z = v*x^i*y^j*z^k := by
  simp [mono, T17.Separation.Poly.Expr.v_mul, T17.Separation.Poly.Expr.value_pow, T17.Separation.Poly.Expr.v_var, T17.Separation.Poly.Expr.v_lit]

theorem mono_deg (l : Fin 3) (j : Fin 3) : ∀ k : ℕ,
    T17.Separation.Poly.Expr.deg l ((T17.Separation.Poly.Expr.var j)^k) = if l = j then k else 0
  | 0 => by simp; rfl
  | k+1 => by
    change T17.Separation.Poly.Expr.deg l (T17.Separation.Poly.Expr.var j * (T17.Separation.Poly.Expr.var j)^k) = _
    change (if l = j then 1 else 0) + ((T17.Separation.Poly.Expr.var j)^k).deg l = _
    simp only [mono_deg l j k, ite_add_ite, Nat.add_comm 1 k, Nat.add_zero]

theorem poly_deg (m : ℕ) (f : ℕ → ℕ) (l : Fin 3) : (poly m f).deg l ≤ m-1 := by
  refine accum_degree _ _ _ _ fun k hk => accum_degree _ _ _ _ fun j hj =>
    accum_degree _ _ _ _ fun i hi => ?_
  simp only [mono, show ∀ a b : T17.Separation.Poly.Expr, a*b = .times a b from fun _ _ => rfl, T17.Separation.Poly.Expr.deg, mono_deg]
  fin_cases l <;> simp +decide <;> omega

theorem power_eval (x : Fin 3 → ℕ) (a : Fin 3) : ∀ i : ℕ,
    T17.Separation.Poly.Expr.unsigned x ((T17.Separation.Poly.Expr.var a)^i) = ((x a)^i,0)
  | 0 => by rw [pow_zero];rfl
  | i+1 => by
    change T17.Separation.Poly.Expr.unsigned x (.times (.var a) ((T17.Separation.Poly.Expr.var a)^i)) = _
    simp only [T17.Separation.Poly.Expr.unsigned, power_eval x a i, pow_succ', zero_mul, mul_zero, add_zero]

theorem mono_eval (x : Fin 3 → ℕ) (v i j k : ℕ) :
    Expr.unsigned x (mono v i j k) = (v*(x 0)^i*(x 1)^j*(x 2)^k,0) := by
  simp only [mono, show ∀ a b : T17.Separation.Poly.Expr, a*b = .times a b from fun _ _ => rfl,
    Expr.unsigned, power_eval, zero_mul, mul_zero, add_zero, Nat.cast_id]

theorem poly_eval (x : Fin 3 → ℕ) (m : ℕ) (f : ℕ → ℕ) :
    Expr.unsigned x (poly m f) =
      (∑ k ∈ range m, ∑ j ∈ range m, ∑ i ∈ range m,
        f (i + m*(j+m*k)) * (x 0)^i * (x 1)^j * (x 2)^k, 0) := by
  simp only [poly, accum_eval, mono_eval]
  exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])

theorem grid_eval (v m q : ℕ) (f : ℕ → ℕ) :
    Expr.unsigned (kpt v q) (poly m f) = (grid v m q f,0) := by
  rw [poly_eval,grid]
  simp [plane,row,packSum,kpt,sum_mul,pow_mul,mul_assoc]

theorem poly_mass {m B : ℕ} {f : ℕ → ℕ} (h : ∀ i < m*m*m, f i ≤ B) :
    magnitude (poly m f) ≤ m*m*m*B := by
  rw [magnitude, poly_eval]
  simp only [one_pow,mul_one]
  exact le_trans (sum_le_sum fun k hk => sum_le_sum fun j hj => sum_le_sum fun i hi =>
    h _ (by rw [Nat.mul_assoc];exact digit_lt (mem_range.mp hi) (digit_lt (mem_range.mp hj) (mem_range.mp hk)))) (by simp [Nat.mul_assoc])

def raw (P : Params) (x : ℕ) :=
  poly (P.n+1) (slot P.V x) - poly (P.n+1) (fun _ => 2^(P.aH-1))

theorem raw_value (P : Params) (x : ℕ) (a b c : ℝ) :
    (raw P x).value a b c = pEval P x a b c := by
  simp only [raw, Rank.Zonal.sub_value, poly, accum_val, mono_value,
    pEval, coef, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
    Nat.cast_pow, Nat.cast_ofNat, sub_mul, sum_sub_distrib]

theorem raw_degree (P : Params) (x : ℕ) (i : Fin 3) :
    (raw P x).deg i ≤ P.n :=
  max_le (poly_deg (P.n+1) (slot P.V x) i) (poly_deg (P.n+1) (fun _ => 2^(P.aH-1)) i)

def packed (P : Params) (x w q : ℕ) : ℕ × ℕ :=
  (widen P.V (P.n+1) w q x, widen P.V (P.n+1) w q
    (Nat.mul (Nat.shiftLeft 1 (Nat.sub P.aH 1)) (ones P.V (cube P.n))))

theorem raw_eval {P : Params} {x w q : ℕ} (h : dataOk P x = true)
    (hn : P.n+1 ≤ 15) (hq : P.n+1 ≤ q) (hw : P.V ≤ w)
    (hb : P.aH < P.V) :
    Expr.unsigned (kpt w q) (raw P x) = packed P x w q :=
  have h₀ := data_rep P x (Nat.zero_le _ |>.trans_lt hb) h
  have h₁ := widen_spec hn hq hw h₀.1.1 (fun i hi =>
    (h₀.1.2 i hi).trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hb))
  have h₂ := widen_spec hn hq hw h₀.2.1 (fun i hi =>
    (h₀.2.2 i hi).trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hb))
  by
    change Expr.unsigned _ (.plus _ (.neg _)) = _
    simp only [Expr.unsigned,grid_eval,packed,h₁,h₂]
    exact Prod.ext (add_zero _) (zero_add _)

theorem mass_sub (a b : T17.Separation.Poly.Expr) :
    magnitude (a-b) = magnitude a + magnitude b := by
  simp only [magnitude, show a-b = .plus a (.neg b) from rfl, Expr.unsigned, Prod.fst_swap,
    Prod.snd_swap, Prod.fst_add, Prod.snd_add, Nat.add_eq]
  ring

theorem raw_mass {P : Params} {x : ℕ} (h : dataOk P x = true) (hv : 1 ≤ P.V) :
    magnitude (raw P x) ≤ cube P.n * 2^P.aH + cube P.n * 2^P.aH :=
  let hc := data_rep P x hv h
  (mass_sub _ _).trans_le (Nat.add_le_add
    (poly_mass (m := P.n+1) hc.1.2) (poly_mass (m := P.n+1) hc.2.2))


end T17.Anchors.MarkCode.Expand
