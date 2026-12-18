import T17.LabelsCommonTable

/-! Coefficientwise addition under the common denominator. -/
namespace T17.Anchors.PlainProof
open CAP CAP.Bernstein T17.Bern T17.Labels
noncomputable section
set_option exponentiation.threshold 3000
set_option maxRecDepth 5000

def wide (i j k : Band) : Params :=
  let lower := fun a : Band => endpoint a.castSucc
  let upper := fun a : Band => endpoint a.succ
  let width := fun a => (upper a - lower a).toNat
  ⟨13,1920,450,0,1,
    (lower i).toNat,width i,(-(lower i)).toNat,10^10,
    (lower j).toNat,width j,(-(lower j)).toNat,10^10,
    (lower k).toNat,width k,(-(lower k)).toNat,10^10⟩

def joined (a b c d : ℕ) : ℕ :=
  repack 896 1920 12 (cube 13) (a+b+c+d)

def entry (a b c d : ℕ) (e : ℕ) :=
  slot 896 a e + slot 896 b e + slot 896 c e + slot 896 d e

variable {a b c d : ℕ}

theorem data_shape (h : dataOk proto a = true) :
    a = packSum 896 (cube 13) (slot 896 a) ∧ ∀ e < cube 13, slot 896 a e ≤ 2^448 :=
  (data_rep proto a (by decide) h).1

theorem sum_bound (ha : dataOk proto a = true) (hb : dataOk proto b = true)
    (hc : dataOk proto c = true) (hd : dataOk proto d = true)
    (e : ℕ) (he : e < cube 13) : entry a b c d e < 2^896 :=
  have hk := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ((data_shape ha).2 e he)
    ((data_shape hb).2 e he)) ((data_shape hc).2 e he)) ((data_shape hd).2 e he)
  hk.trans_lt (by decide)

theorem join_rep (ha : dataOk proto a = true) (hb : dataOk proto b = true)
    (hc : dataOk proto c = true) (hd : dataOk proto d = true) :
    joined a b c d = packSum 1920 (cube 13) (entry a b c d) :=
  have h : packSum 896 (cube 13) (entry a b c d) = a+b+c+d := by
    unfold entry
    simp only [packSum_add,← (data_shape ha).1,← (data_shape hb).1,
      ← (data_shape hc).1,← (data_shape hd).1]
  (congrArg (repack 896 1920 12 (cube 13)) h.symm).trans
    (repack_spec _ _ _ _ _ (by decide) (sum_bound ha hb hc hd))

theorem join_slot (ha : dataOk proto a = true) (hb : dataOk proto b = true)
    (hc : dataOk proto c = true) (hd : dataOk proto d = true)
    (e : ℕ) (he : e < cube 13) : slot 1920 (joined a b c d) e = entry a b c d e := by
  rw [join_rep ha hb hc hd]
  exact slot_packSum _ _ _
    (fun i hi => (sum_bound ha hb hc hd i hi).trans_le (by decide)) e he

theorem join_coef (ha : dataOk proto a = true) (hb : dataOk proto b = true)
    (hc : dataOk proto c = true) (hd : dataOk proto d = true) (i j k : Band)
    (e : ℕ) (he : e < cube 13) :
    coef (wide i j k) (joined a b c d) e =
      coef proto a e + coef proto b e + coef proto c e + coef proto d e := by
  simp only [coef,wide,proto,join_slot ha hb hc hd e he,entry,Nat.cast_add]
  ring

theorem join_eval (ha : dataOk proto a = true) (hb : dataOk proto b = true)
    (hc : dataOk proto c = true) (hd : dataOk proto d = true) (i j k : Band) (x y z : ℝ) :
    pEval (wide i j k) (joined a b c d) x y z =
      pEval proto a x y z + pEval proto b x y z + pEval proto c x y z + pEval proto d x y z := by
  simp only [pEval, ← Finset.sum_add_distrib,show (wide i j k).n = proto.n from rfl]
  exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv =>
    Finset.sum_congr rfl fun w hw =>
      have ht : w+(proto.n+1)*(v+(proto.n+1)*u) < cube 13 := by
        rw [Floor.cube_shape]
        exact digit_lt (Finset.mem_range.mp hw) (digit_lt (Finset.mem_range.mp hv) (Finset.mem_range.mp hu))
      by rw [join_coef ha hb hc hd i j k _ ht]
         simp only [Int.cast_add,add_mul]

end
end T17.Anchors.PlainProof

