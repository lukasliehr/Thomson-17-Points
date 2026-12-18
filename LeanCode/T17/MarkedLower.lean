import T17.MarkedCube
import T17.OrdinaryDesc

/-! Compare the exact shifted coefficient table to its 2^74-scaled
lower monomial witness. Generalized from LabelsGridCheck, including
the 15 levels needed by the degree-28 certificates. -/
noncomputable section
namespace T17.Anchors.MarkCode.Shift
open CAP CAP.Bernstein T17.Bern T17.Labels Finset PlainProof
def numCheck (ratio : ℕ) (P Q : Params) (d x : ℕ) : Bool :=
  let m := cube P.n
  let pair := root P d
  let bias := Nat.mul (Nat.shiftLeft 1 (Nat.sub Q.aH 1)) (ones P.V m)
  Nat.ble 1 P.V && Nat.ble 1 Q.V && Nat.beq Q.n P.n &&
  Nat.ble m (Nat.shiftLeft 1 15) &&
  dataOk P d && dataOk Q x &&
  Nat.blt (Nat.add (rootBound P) (Nat.mul ratio (Nat.shiftLeft 1 Q.aH)))
    (Nat.shiftLeft 1 (Nat.sub P.V 1)) &&
  UniPos.geTest P.V m (Nat.add pair.1 (Nat.mul ratio bias))
    (Nat.add pair.2 (Nat.mul ratio (repack Q.V P.V 15 m x)))

variable {ratio : ℕ} {P Q : Params} {d x : ℕ}

theorem unpack_check (h : numCheck ratio P Q d x = true) :
    1 ≤ P.V ∧ 1 ≤ Q.V ∧ Q.n = P.n ∧ cube P.n ≤ 2^15 ∧
    dataOk P d = true ∧ dataOk Q x = true ∧
    rootBound P + ratio * 2^Q.aH < 2^(P.V-1) ∧
    UniPos.geTest P.V (cube P.n)
      ((root P d).1 + ratio*(2^(Q.aH-1)*ones P.V (cube P.n)))
      ((root P d).2 + ratio*repack Q.V P.V 15 (cube P.n) x) = true := by
  have hs (n : ℕ) : Nat.shiftLeft 1 n = 2^n := Nat.one_shiftLeft _
  simp only [numCheck,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,hs,and_assoc] at h
  exact ⟨h.1,h.2.1,Nat.eq_of_beq_eq_true h.2.2.1,h.2.2.2⟩

theorem compare_slots (h : numCheck ratio P Q d x = true)
    {f g : ℕ → ℕ} (hf : Rep P.V P.n (root P d).1 f (rootBound P))
    (hg : Rep P.V P.n (root P d).2 g (rootBound P)) :
    ∀ e < (P.n+1)*(P.n+1)*(P.n+1),
    g e + ratio*slot Q.V x e ≤ f e + ratio*2^(Q.aH-1) :=
  let ⟨hp,hq,hn,hm,_,hx,hB,hw⟩ := unpack_check h
  have hr := data_rep Q x hq hx
  have rep : repack Q.V P.V 15 (cube P.n) x =
      packSum P.V ((P.n+1)*(P.n+1)*(P.n+1)) (slot Q.V x) :=
    have eq : x = packSum Q.V ((P.n+1)*(P.n+1)*(P.n+1)) (slot Q.V x) := hn ▸ hr.1.1
    (congrArg (repack Q.V P.V 15 (cube P.n)) eq).trans
      (repack_spec _ _ _ _ _ hm (fun i _ => slot_lt _ _ i))
  have one : 2^(Q.aH-1) * ones P.V (cube P.n) =
      packSum P.V ((P.n+1)*(P.n+1)*(P.n+1)) (fun _ => 2^(Q.aH-1)) := by
    rw [ones_eq _ _ hp, ← packSum_mul]
    simp only [mul_one]
    rfl
  UniPos.geTest_sound P.V _ (fun e => f e + ratio * 2^(Q.aH-1))
    (fun e => g e + ratio * slot Q.V x e) hp
    (fun e he => (Nat.add_le_add (hf.2 e he)
      (Nat.mul_le_mul_left ratio (hr.2.2 e (by rwa [hn])))).trans_lt hB)
    (fun e he => (Nat.add_le_add (hg.2 e he)
      (Nat.mul_le_mul_left ratio (hr.1.2 e (by rwa [hn])))).trans_lt hB)
    (by
      rw [one,rep,hf.1,hg.1] at hw
      simpa only [packSum_add,packSum_mul] using! hw)

theorem compare_real (h : numCheck ratio P Q d x = true)
    {f g : ℕ → ℕ} (hf : Rep P.V P.n (root P d).1 f (rootBound P))
    (hg : Rep P.V P.n (root P d).2 g (rootBound P)) {u v t : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t) :
    (ratio:ℝ) * pEval Q x u v t ≤
      Phi (P.n+1) (hwω P.n (fun _ => 1) (xyz u v t)) f -
      Phi (P.n+1) (hwω P.n (fun _ => 1) (xyz u v t)) g :=
  have hn := (unpack_check h).2.2.1
  let w := hwω P.n (fun _ => 1) (xyz u v t)
  have hz (i) : 0 ≤ xyz u v t i := by unfold xyz; split_ifs <;> assumption
  have hΦ := Phi_mono (P.n+1) w (W3_hw_nonneg P.n _ _ (fun _ => zero_le_one) hz)
    (f := fun e => g e + ratio*slot Q.V x e)
    (g := fun e => f e + ratio*2^(Q.aH-1)) (compare_slots h hf hg)
  have hval : Phi (P.n+1) w (slot Q.V x) -
      Phi (P.n+1) w (fun _ => 2^(Q.aH-1)) = pEval Q x u v t := by
    simp only [w,←hn,Phi_data,pEval,hw,one_pow,one_mul,xyz]
    norm_num [mul_assoc]
  by
    simp only [Phi_add,Phi_smul] at hΦ
    exact show (ratio:ℝ) * pEval Q x u v t ≤ Phi (P.n+1) w f - Phi (P.n+1) w g from
      by linarith only [hΦ,congrArg (fun r => (ratio:ℝ)*r) hval]


end T17.Anchors.MarkCode.Shift
