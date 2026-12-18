import T17.LabelsGridCheck

namespace T17.Anchors.PlainProof
open CAP CAP.Bernstein T17.Bern T17.Labels T17.Rank.Fraction
noncomputable section

private theorem monotone : ∀ i : Band, endpoint i.castSucc ≤ endpoint i.succ := by
  decide +kernel

def axisFormula (i : Band) (x : ℝ) :=
  let a := endpoint i.castSucc
  let b := endpoint i.succ
  ((a.toNat:ℝ) + (b-a).toNat*x - (-a).toNat)/10^10

theorem axis_fits (i : Band) (x : ℝ) : axisFormula i x = axis i x :=
  let a := endpoint i.castSucc
  have ha : (a.toNat:ℝ) - (-a).toNat = (a:ℝ) := by
    simpa only [Int.cast_sub,Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ)
      (Int.toNat_sub_toNat_neg a)
  have hb : (((endpoint i.succ-a).toNat:ℕ):ℝ) = (endpoint i.succ:ℝ)-a := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (monotone i))
  by
    simp only [axisFormula, axis, left, right, show endpoint i.castSucc = a from rfl,hb]
    linear_combination ha/(10:ℝ)^10

theorem monomial_le {i j k : Band} {Q : Params} {d x : ℕ}
    (h : numCheck (wide i j k) Q d x = true)
    {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t) :
    (ratio:ℝ) * pEval Q x u v t ≤ (10^10 : ℝ)^39 *
      pEval (wide i j k) d (axis i u) (axis j v) (axis k t) :=
  let ⟨hp,_,_,_,hd,_,hl,_⟩ := unpack_check h
  have hbound := (Nat.le_add_right _ _).trans_lt hl
  let ⟨_,_,hf,hg,he⟩ := desc_stage3 _ _ hp rfl rfl rfl hd hbound
  have hw := (compare_real h hf hg hu hv ht).trans_eq (he u v t)
  by rw [← axis_fits, ← axis_fits, ← axis_fits]
     exact hw

variable {f : Approximant} {w : Witness} {i j k : Band} {a b c d : ℕ}

theorem representation
    (ha : exactTable a (F.raw w) = true) (hb : exactTable b (F.a f w i) = true)
    (hc : exactTable c (F.b f w j) = true) (hd : exactTable d (F.c f w k) = true)
    (x y z : ℝ) :
    pEval (wide i j k) (joined a b c d) x y z = unit * active f w i j k x y z := by
  rw [join_eval (table_data ha) (table_data hb) (table_data hc) (table_data hd),
      table_eq ha,table_eq hb,table_eq hc,table_eq hd,F.split_val,mul_add,mul_add,mul_add]

theorem transfer_sound
    (ha : exactTable a (F.raw w) = true) (hb : exactTable b (F.a f w i) = true)
    (hc : exactTable c (F.b f w j) = true) (hd : exactTable d (F.c f w k) = true)
    {Q : Params} {X Y : ℕ} (h : numCheck (wide i j k) Q (joined a b c d) X = true)
    (hg : guardPass i j k Q Y = true) (hs : Floor.Safe Q X Y) :
    ActiveSign f w i j k :=
  fun x y z hx hy hz hd' =>
    have hY := F.lower x y z (f := F.determinant i j k) hg hx.1 hy.1 hz.1
    have h0 : pEval Q Y x y z ≤ 0 :=
      hY.trans ((congrArg ((2:ℝ)^68 * ·) (F.determinant_val x y z i j k)).le.trans
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr hd')))
    have h1 := mul_nonneg (Nat.cast_nonneg ratio) (hs x y z hx hy hz h0)
    have h2 := h1.trans (monomial_le h hx.1 hy.1 hz.1)
    have h3 : 0 < (unit : ℝ) := Nat.cast_pos.mpr (by decide +kernel)
    nonneg_of_mul_nonneg_right
      ((nonneg_of_mul_nonneg_right h2 (by norm_num)).trans_eq
        (representation ha hb hc hd _ _ _)) h3

end
end T17.Anchors.PlainProof

