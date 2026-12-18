import T17.MarkedDomain
import T17.MarkedChecker
import T17.LabelsFraction

/-! Unit-cube charts and exact lower-coefficient transfer. -/
noncomputable section
namespace T17.Anchors.MarkCode
open T17.Anchors.PlainProof
open Rank (Fraction)
open Rank.Fraction T17.Labels T17.Separation.Poly CAP.Bernstein

def axisF (l h : ℤ) (m : ℕ) (v : Fin 3) :=
  (lit l + lit (h-l)*var v).divBy m

theorem axis_val {m : ℕ} (hm : 0 < m) (l h : ℤ) (v : Fin 3) (x y z : ℝ) :
    val x y z (axisF l h m v) =
      (l:ℝ)/m + ((h:ℝ)/m-l/m)*![x,y,z] v := by
  simp only [axisF,divBy_val _ _ _ _ hm,add_val,mul_val,lit_val,Int.cast_sub,var_val]
  ring

def axR (i : Case) (j : PlainProof.Band) := axisF (xlow i j) (xhigh i j) (10^10) 0
def axS (i : Case) (k : PlainProof.Band) := axisF (ylow i k) (yhigh k) (10^10) 1
def axT (i : Case) := axisF (lowT i) (highT i) 1000 2

theorem realize {i : Case} {j k : PlainProof.Band} {t r s : ℝ} (g : Geom i j k t r s) :
    ∃ x y z : ℝ, x ∈ Set.Icc (0:ℝ) 1 ∧ y ∈ Set.Icc (0:ℝ) 1 ∧ z ∈ Set.Icc (0:ℝ) 1 ∧
      val x y z (axT i) = t ∧ val x y z (axR i j) = r ∧ val x y z (axS i k) = s :=
  let ⟨x,hx,ht⟩ := Floor.coordinate
    (div_lt_div_of_pos_right (Int.cast_lt.mpr g.hx) (by norm_num : (0:ℝ) < 10^10)) g.hr
  let ⟨y,hy,hr⟩ := Floor.coordinate
    (div_lt_div_of_pos_right (Int.cast_lt.mpr g.hy) (by norm_num : (0:ℝ) < 10^10)) g.hs
  let ⟨z,hz,hs⟩ := Floor.coordinate
    (div_lt_div_of_pos_right (Int.cast_lt.mpr (charts i).2.2.2.2.2.2.2)
      (by norm_num : (0:ℝ) < 1000)) g.ht
  ⟨x,y,z,hx,hy,hz,
    by simpa [axT,axis_val (by decide : 0 < 1000)] using hs,
    by simpa only [axR,axis_val (by decide : 0 < 10^10),Nat.cast_pow,Nat.cast_ofNat ] using! ht,
    by simpa only [axS,axis_val (by decide : 0 < 10^10),Nat.cast_pow,Nat.cast_ofNat] using! hr⟩

def passes (p : Params) (bits data : ℕ) (f : Fraction) :=
  Floor.passes p data f.den bits 15 (Expr.lit (2^74) * f.num)

theorem lower_bound {p : Params} {bits data : ℕ} {f : Fraction} {x y z : ℝ}
    (h : passes p bits data f = true) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    pEval p data x y z ≤ (2:ℝ)^74 * val x y z f :=
  have hf : (f.den:ℝ) * pEval p data x y z ≤ (2:ℝ)^74 * f.num.value x y z := by
    simpa only [Expr.v_mul,Expr.v_lit,Nat.cast_pow,Nat.cast_ofNat]
      using Floor.sound (e := Expr.lit (2^74) * f.num) (W := bits) (k := 15) h hx hy hz
  have hd : 0 < (f.den:ℝ) := Nat.cast_pos.mpr f.pos
  by
    rw [val, ← mul_div_assoc, le_div_iff₀ hd, mul_comm]
    exact hf

end T17.Anchors.MarkCode
