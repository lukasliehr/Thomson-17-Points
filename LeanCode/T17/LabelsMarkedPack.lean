import T17.LabelsMarkedCoeff

namespace T17.Anchors.MarkCode
open CAP CAP.Bernstein T17.Bern T17.Labels
noncomputable section
set_option exponentiation.threshold 3000
set_option maxRecDepth 9000

def layout (n : ℕ) := { markProto with n := n }

def pack (n a b c d : ℕ) : ℕ :=
  repack 1280 2048 12 (cube n) (a+b+c+d)

def col (a b c d : ℕ) (e : ℕ) :=
  slot 1280 a e + slot 1280 b e + slot 1280 c e + slot 1280 d e

variable {n a b c d : ℕ}

theorem shaped (h : dataOk (partialBox n) a = true) :
    a = packSum 1280 (cube n) (slot 1280 a) ∧
      ∀ e < cube n, slot 1280 a e < 2^1022 :=
  have he : (Nat.ble 1022 1280 && Nat.blt a (1 <<< (1280 * cube n)) &&
      Nat.beq (a &&& ((1 <<< 1280 - 1 <<< 1022)*ones 1280 (cube n))) 0) = true := h
  have hm := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp he).2
  have hx := (data_rep (partialBox n) a (by decide : 1 ≤ 1280) h).1.1
  ⟨hx,slots_lt_of_and_hi 1280 1022 (cube n) _ (by decide) (fun i _ => slot_lt _ _ i)
      (by simpa only [Nat.one_shiftLeft,ones_eq _ _ (by decide : 0 < 1280)] using!
        (show packSum 1280 (cube n) (slot 1280 a) &&&
          ((1 <<< 1280 - 1 <<< 1022)*ones 1280 (cube n)) = 0 from
          (congrArg (· &&& ((1 <<< 1280 - 1 <<< 1022)*ones 1280 (cube n))) hx.symm).trans hm))⟩

theorem bounded (ha : dataOk (partialBox n) a = true)
    (hb : dataOk (partialBox n) b = true) (hc : dataOk (partialBox n) c = true)
    (hd : dataOk (partialBox n) d = true) (e : ℕ) (he : e < cube n) :
    col a b c d e < 2^1024 :=
  (Nat.add_lt_add (Nat.add_lt_add (Nat.add_lt_add ((shaped ha).2 e he)
    ((shaped hb).2 e he)) ((shaped hc).2 e he)) ((shaped hd).2 e he)).trans_le (by decide)

theorem pack_eq (hn : n ≤ 14) (ha : dataOk (partialBox n) a = true)
    (hb : dataOk (partialBox n) b = true) (hc : dataOk (partialBox n) c = true)
    (hd : dataOk (partialBox n) d = true) :
    pack n a b c d = packSum 2048 (cube n) (col a b c d) :=
  have hm : cube n ≤ 2^12 :=
    (show cube n ≤ (14+1)*(14+1)*(14+1) from Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.succ_le_succ hn) (Nat.succ_le_succ hn)) (Nat.succ_le_succ hn)).trans (by decide)
  have h : packSum 1280 (cube n) (col a b c d) = a+b+c+d := by
    unfold col
    simp only [packSum_add,← (shaped ha).1,← (shaped hb).1,
      ← (shaped hc).1,← (shaped hd).1]
  (congrArg (repack 1280 2048 12 (cube n)) h.symm).trans
    (repack_spec _ _ _ _ _ hm
      (fun e he => (bounded ha hb hc hd e he).trans_le (by decide)))

theorem packed_ok (hn : n ≤ 14) (ha : dataOk (partialBox n) a = true)
    (hb : dataOk (partialBox n) b = true) (hc : dataOk (partialBox n) c = true)
    (hd : dataOk (partialBox n) d = true) :
    dataOk (layout n) (pack n a b c d) = true :=
  let u := col a b c d
  have hx : ∀ e < cube n, u e < 2^2048 :=
    fun e he => (bounded ha hb hc hd e he).trans_le (by decide)
  have ht : ∀ e < cube n, u e &&& (2^2048-2^1024) = 0 :=
    fun e he => by
      rw [and_hi _ _ _ (by decide) (hx e he),Nat.div_eq_of_lt (bounded ha hb hc hd e he),mul_zero]
  have hm : packSum 2048 (cube n) u &&& ((2^2048 - 2^1024) * ones 2048 (cube n)) = 0 := by
    rw [ones_eq _ _ (by decide), ← packSum_const,packSum_and _ _ _ _ hx
      (fun _ _ => by decide)]
    exact (packSum_congr 2048 (cube n) (g := fun _ => 0) ht).trans
      ((packSum_const _ _ 0).trans (zero_mul _))
  have hk : (Nat.ble 1024 2048 && Nat.blt (packSum 2048 (cube n) u) (1 <<< (2048*cube n)) &&
      Nat.beq (packSum 2048 (cube n) u &&& ((1 <<< 2048 - 1 <<< 1024)*ones 2048 (cube n))) 0) = true := by
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.one_shiftLeft]
    exact ⟨⟨by decide, packSum_lt _ _ _ hx⟩,by rw [hm]; rfl⟩
  by rw [pack_eq hn ha hb hc hd]
     exact hk

theorem coef_eq (hn : n ≤ 14) (ha : dataOk (partialBox n) a = true)
    (hb : dataOk (partialBox n) b = true) (hc : dataOk (partialBox n) c = true)
    (hd : dataOk (partialBox n) d = true) (e : ℕ) (he : e < cube n) :
    coef (layout n) (pack n a b c d) e = coef (partialBox n) a e +
      coef (partialBox n) b e + coef (partialBox n) c e + coef (partialBox n) d e :=
  have h : slot 2048 (pack n a b c d) e = col a b c d e := by
    rw [pack_eq hn ha hb hc hd]
    exact slot_packSum _ _ _ (fun i hi => (bounded ha hb hc hd i hi).trans_le (by decide)) _ he
  by
    simp only [coef,layout,markProto,partialBox,h,col,Nat.cast_add]
    ring

theorem pack_eval (hn : n ≤ 14) (ha : dataOk (partialBox n) a = true)
    (hb : dataOk (partialBox n) b = true) (hc : dataOk (partialBox n) c = true)
    (hd : dataOk (partialBox n) d = true) (x y z : ℝ) :
    pEval (layout n) (pack n a b c d) x y z =
      pEval (partialBox n) a x y z + pEval (partialBox n) b x y z +
      pEval (partialBox n) c x y z + pEval (partialBox n) d x y z := by
  simp only [pEval, ← Finset.sum_add_distrib,show (layout n).n = n from rfl,
    show (partialBox n).n = n from rfl]
  exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv =>
    Finset.sum_congr rfl fun w hw =>
      have ht : w+(n+1)*(v+(n+1)*u) < cube n := by
        rw [Floor.cube_shape]
        exact digit_lt (Finset.mem_range.mp hw) (digit_lt (Finset.mem_range.mp hv) (Finset.mem_range.mp hu))
      by rw [coef_eq hn ha hb hc hd _ ht]
         simp only [Int.cast_add,add_mul]

end
end T17.Anchors.MarkCode

