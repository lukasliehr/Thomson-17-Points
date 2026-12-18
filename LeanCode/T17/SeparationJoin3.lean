import T17.SeparationReduced3
import T17.SeparationExpr3
import T17.SeparationExactAxes

open T17.Separation.Poly T17.Separation.Exact
noncomputable section
namespace T17.Separation.Sign3
open Band3
set_option maxHeartbeats 16000000
set_option maxRecDepth 6000

theorem constant_eq (u v z : ℝ) (hl : -1 < z) (hu : z < 1) :
    constant.value u v z = (scale:ℝ) *
      ((1+witness.c*(1+z))*taylor (367/500) (13710212427677/10000000000000) z + witness.base z - 106.05040484) := by
  rw [base_eq z hl hu]
  simp only [constant, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow, t_eq,
    scale, Nat.cast_ofNat, taylor, cubic, charge, show witness.c = (436179329277/2500000000000) by rfl]
  ring

theorem varying_eq (u v z : ℝ) (hl : -1 < z) (hu : z < 1) :
    varying.value u v z = (scale:ℝ) * 15 * witness.lin z (pairT u) (pairT v) := by
  rw [linear_eq z (pairT u) (pairT v) hl hu]
  simp only [varying, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, scale, Nat.cast_ofNat,
    modeSum, mode1m0, mode2m0, mode2m2, mode3m0, mode3m2, mode4m0, mode4m2, mode4m4, mode5m0, mode5m2, mode5m4, mode6m0, mode6m2, mode6m4, mode6m6, mode9m0, mode9m2, mode9m4, mode9m6, mode9m8, mode10m0, mode10m2, mode10m4, mode10m6, mode10m8, mode10m10, mode11m0, mode11m2, mode11m4, mode11m6, mode11m8, mode11m10,
    eRad1m0_eq, eRad2m0_eq, eRad2m2_eq, eRad3m0_eq, eRad3m2_eq, eRad4m0_eq, eRad4m2_eq, eRad4m4_eq, eRad5m0_eq, eRad5m2_eq, eRad5m4_eq, eRad6m0_eq, eRad6m2_eq, eRad6m4_eq, eRad6m6_eq, eRad9m0_eq, eRad9m2_eq, eRad9m4_eq, eRad9m6_eq, eRad9m8_eq, eRad10m0_eq, eRad10m2_eq, eRad10m4_eq, eRad10m6_eq, eRad10m8_eq, eRad10m10_eq, eRad11m0_eq, eRad11m2_eq, eRad11m4_eq, eRad11m6_eq, eRad11m8_eq, eRad11m10_eq,
    eWave0_eq, eWave2_eq, eWave4_eq, eWave6_eq, eWave8_eq, eWave10_eq, A_eq, P_eq, X_eq, W_eq]
  ring

theorem raw_exact (u v z : ℝ) (hl : -1 < z) (hu : z < 1) :
    raw.value u v z = (scale:ℝ) * price witness (367/500) (13710212427677/10000000000000) u v z := by
  simp only [raw, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow,
    constant_eq u v z hl hu, varying_eq u v z hl hu, price]
  simp only [x_eq, y_eq, t_eq, scale, Nat.cast_ofNat, pairT,
    show witness.c = (436179329277/2500000000000) by rfl]
  ring

theorem aux_exact (u v z : ℝ) :
    aux.value u v z = (scale:ℝ) * checkSide u v z := by
  simp only [aux,Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow]
  simp only [A_eq, B_eq, P_eq, Q_eq, axisA, axisB, scale, Nat.cast_ofNat, checkSide]
  ring

theorem reduced : witness.rectangles (367/500) (377/500) (377/500) := by
  refine rectangle witness _ _ (13710212427677/10000000000000) (7/10) (by norm_num) (by norm_num)
    (by norm_num [witness,induced]) (by norm_num) (by norm_num) ?_
  exact fun u hx v hy z hz hd =>
    have hp : 0 < (scale:ℝ) := by norm_num [scale]
    have hg : CAP.Bernstein.pEval box negDet u v z ≤ 0 :=
      by simpa only [factor, Nat.cast_one, one_mul] using
        (Poly.check_sound aux_ok u v z).symm.trans_le
          ((aux_exact u v z).trans_le (mul_nonpos_of_nonneg_of_nonpos hp.le hd))
    have hl := sign u v z hx hy hz hg
    have ht : -1 < z := by linarith [hz.1]
    have hu : z < 1 := by linarith [hz.2]
    nonneg_of_mul_nonneg_right
      ((mul_nonneg (Nat.cast_nonneg (α := ℝ) factor) hl).trans_eq
        ((Poly.check_sound raw_ok u v z).symm.trans (raw_exact u v z ht hu))) hp
end T17.Separation.Sign3
