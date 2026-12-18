import T17.SeparationKronecker
import T17.BernNarrow

/-! Lower enclosure in the monomial basis before the Bernstein transform.
Every coordinate on the transformed unit cube is nonnegative, so rounding
each signed coefficient down is sound. Only one comparison uses wide slots.
The root transform and all subdivisions use the narrow table. -/
namespace T17.Labels.Floor
open CAP CAP.Bernstein Finset MvPolynomial T17.Separation.Poly T17.Bern
noncomputable section

def passes (P : Params) (data c W k : ℕ) (e : Expr) : Bool :=
  let a := e.unsigned (kpt W (Nat.succ P.n))
  let m := cube P.n
  let B := Nat.mul (Nat.shiftLeft 1 (Nat.sub P.aH 1)) (ones W m)
  Nat.ble 1 P.V && Nat.ble 1 W && Nat.ble m (Nat.shiftLeft 1 k) &&
    dataOk P data && degOK (Nat.succ P.n) e &&
    Nat.blt (Nat.add (magnitude e) (Nat.mul c (Nat.shiftLeft 1 P.aH)))
      (Nat.shiftLeft 1 (Nat.sub W 1)) &&
    UniPos.geTest W m (Nat.add a.1 (Nat.mul c B))
      (Nat.add a.2 (Nat.mul c (repack P.V W k m data)))

theorem pack_le {W N c D U : ℕ} {f g a b : ℕ → ℕ}
    (hw : 1 ≤ W) (hfg : ∀ i, f i + g i ≤ D)
    (ha : ∀ i, i < N → a i ≤ U) (hb : ∀ i, i < N → b i ≤ U)
    (hB : D + c*U < 2^(W-1))
    (he : UniPos.geTest W N (packSum W N f + c * packSum W N a)
      (packSum W N g + c * packSum W N b) = true)
    (j : ℕ) (hj : j < N) : g j + c*b j ≤ f j + c*a j :=
  UniPos.geTest_sound W N (fun i => f i+c*a i) (fun i => g i+c*b i) hw
    (fun u hu => (Nat.add_le_add ((Nat.le_add_right _ _).trans (hfg u))
      (Nat.mul_le_mul_left c (ha u hu))).trans_lt hB)
    (fun u hu => (Nat.add_le_add ((Nat.le_add_left _ _).trans (hfg u))
      (Nat.mul_le_mul_left c (hb u hu))).trans_lt hB)
    (by simpa only [packSum_add,packSum_mul] using he) j hj

variable {P : Params} {data c W k : ℕ} {e : Expr}

theorem unpack (h : passes P data c W k e = true) :
    1 ≤ P.V ∧ 1 ≤ W ∧ cube P.n ≤ 2^k ∧ dataOk P data = true ∧
    degOK (P.n+1) e = true ∧ magnitude e + c*2^P.aH < 2^(W-1) ∧
    UniPos.geTest W (cube P.n)
      ((e.unsigned (kpt W (P.n+1))).1 + c*(2^(P.aH-1)*ones W (cube P.n)))
      ((e.unsigned (kpt W (P.n+1))).2 + c*repack P.V W k (cube P.n) data) = true := by
  have hs (n : ℕ) : Nat.shiftLeft 1 n = 2^n := Nat.one_shiftLeft _
  simpa only [passes,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,hs,and_assoc] using! h

theorem cube_shape (n : ℕ) : cube n = (n+1)*((n+1)*(n+1)) :=
  Nat.mul_assoc _ _ _

theorem coefficients (h : passes P data c W k e = true)
    (p : ℕ) (hp : p < (P.n+1)*((P.n+1)*(P.n+1))) :
    coeff (unpos (P.n+1) p) e.polys.2 + c*slot P.V data p ≤
    coeff (unpos (P.n+1) p) e.polys.1 + c*2^(P.aH-1) :=
  let ⟨hv,hw,hm,hd,hg,hl,hword⟩ := unpack h
  have hr := data_rep P data hv hd
  have he : repack P.V W k (cube P.n) data =
      packSum W ((P.n+1)*((P.n+1)*(P.n+1))) (slot P.V data) :=
    (congrArg (repack P.V W k (cube P.n)) hr.1.1).trans
      ((repack_spec _ _ _ _ _ hm (fun i _ => slot_lt _ _ i)).trans
        (by rw [cube_shape]))
  have hb : 2^(P.aH-1)*ones W (cube P.n) =
      packSum W ((P.n+1)*((P.n+1)*(P.n+1))) (fun _ => 2^(P.aH-1)) := by
    rw [ones_eq _ _ hw, ← packSum_mul]
    simp only [cube_shape,mul_one]
  pack_le (f := fun u => coeff (unpos (P.n+1) u) e.polys.1)
    (g := fun u => coeff (unpos (P.n+1) u) e.polys.2)
    (a := fun _ => 2^(P.aH-1)) (b := slot P.V data) hw
    (fun j => e.coeff_cap _) (fun j hj => hr.2.2 j (by rwa [Nat.mul_assoc]))
    (fun j hj => hr.1.2 j (by rwa [Nat.mul_assoc])) hl
    (by
      rw [hb,he,cube_shape] at hword
      simpa only [Expr.eval_nat,eval_kpt _ _ _ (e.degree1 (deg_sound hg)),
        eval_kpt _ _ _ (e.degree2 (deg_sound hg))] using hword) p hp

theorem slot_bound (h : passes P data c W k e = true)
    {i j l : ℕ} (hi : i < P.n+1) (hj : j < P.n+1) (hl : l < P.n+1) :
    (c:ℝ) * (coef P data (i + (P.n+1)*(j+(P.n+1)*l)) : ℝ) ≤
    (↑(coeff (expo i j l) e.polys.1 : ℕ) : ℝ) - ↑(coeff (expo i j l) e.polys.2 : ℕ) := by
  have he := coefficients h _ (digit_lt hi (digit_lt hj hl))
  rw [unpos_digits hi hj hl] at he
  have hreal := (Nat.cast_le (α := ℝ)).mpr he
  simp only [coef,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hreal ⊢
  linarith only [hreal]

theorem sound (h : passes P data c W k e = true)
    {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    c * pEval P data x y t ≤ e.value x y t :=
  have hd := deg_sound (unpack h).2.2.2.2.1
  by
    simp only [Expr.value,Expr.eval_polys,Expr.real_eval _ _ (e.degree1 hd),
      Expr.real_eval _ _ (e.degree2 hd),pEval,← sum_sub_distrib,mul_sum]
    exact sum_le_sum fun l hl => sum_le_sum fun j hj => sum_le_sum fun i hi => by
      simpa only [sub_mul,mul_assoc] using
        mul_le_mul_of_nonneg_right (slot_bound h (mem_range.mp hi) (mem_range.mp hj)
          (mem_range.mp hl)) (show 0 ≤ x^i*y^j*t^l from
            mul_nonneg (mul_nonneg (pow_nonneg hx i) (pow_nonneg hy j)) (pow_nonneg ht l))

end
end T17.Labels.Floor

