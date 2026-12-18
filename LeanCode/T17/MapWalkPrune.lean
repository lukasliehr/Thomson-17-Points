import T17.MapWalkGate

/-! Replay a high-degree obstruction. Acceptance eliminates a complete
root even if all of its depths, from zero through six, are possible. -/
noncomputable section
open T17.Drawing T17.Labels CAP Finset
open scoped Classical
namespace T17.Maps.Walk

def reject : ℕ → State → Option Pair → Bool
  | 0, S, _ => Nat.blt 6 (top S)
  | n+1,S,prev => Nat.blt 6 (top S) &&
      scan (fun i j => !(costsOK S n prev i j) ||
        reject n (S.drop i j) (some (i,j))) 45 (Nat.land maskUpper S.M)

variable {A : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k : ℕ} {prev : Option Pair}

theorem rejected_high (h : reject k S prev = true) : 6 < top S := by
  cases k with
  | zero => exact Nat.blt_eq.mp h
  | succ k => exact Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h).1

theorem rejected_child (h : reject (k+1) S prev = true)
    (hij : i < j) (hedge : S.M.testBit (addr i j) = true) (hcost : costsOK S k prev i j = true) :
    reject k (S.drop i j) (some (i,j)) = true := by
  rw [reject] at h
  exact
    have bit : (maskUpper &&& S.M).testBit (addr i j) = true := by
      rw [Nat.testBit_and,upper_bit _ _ hij,hedge]; rfl
    have hc := scan_sound (Bool.and_eq_true_iff.mp h).2 bit
    by simpa only [hcost,Bool.not_true,Bool.false_or] using hc

theorem rejected_sound (o : Origin A n) (hn : n ≤ 6) (hk : n ≤ k)
    (ha : TrueAt S A p) (hp : known A p prev) (h : reject k S prev = true) : False := by
  induction o generalizing k S prev with
  | base he => exact (rejected_high h).not_ge (top_le ha 6 he.1)
  | @add A x u y v n s hl o ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hx := p.apply_symm_apply x
      exact
        let i := p.symm x
        let j := p.symm y
        have hy := p.apply_symm_apply y
        have ne : i ≠ j := p.symm.injective.ne (s.old.dist s.reg).2.1
        have ready' := ready s hl o (by omega) ha hp (rejected_high h) hx hy (k := k) (by omega)
        have step := TrueAt.drop s ha hx hy
        (lt_or_gt_of_ne ne).elim
          (fun hij => ih (by omega) (by omega) step
            (show known A p (some (i,j)) from ⟨u,v, by simp only [i,j,p.apply_symm_apply]; exact s.allow⟩)
            (rejected_child h hij
              ((ha.read i j).mpr (by rw [hx,hy]; exact s.can_delete.1)) ready'))
          (fun hji => ih (by omega) (by omega)
            (show TrueAt (S.drop j i) A p by rw [drop_sym]; exact step)
            (show known A p (some (j,i)) from ⟨v,u,by
              simp only [i,j,p.apply_symm_apply]
              exact ⟨s.old.rot.rot,fun z yz xz => (s.allow.exact_two z xz yz).symm⟩⟩)
            (rejected_child h hji ((ha.read _ _).mpr (by
              rw [hx,hy]; exact s.rev s.can_delete.1)) (by rw [costs_sym]; exact ready')))

def marker (g : Graph) (i j : Vertex) : ℕ :=
  Nat.mul (edge g i j).toNat (edgeBit i j)

def plane (g : Graph) : ℕ := sumV fun i => sumV (marker g i)
def degreeWord (g : Graph) : ℕ :=
  sumV fun i => Nat.mul (Rank.degree g i) (lane i.val)

def init (g : Graph) : State :=
  ⟨plane g,degreeWord g,sumV (fun i => lane (Rank.degree g i)),
   sumV (fun i => (Nat.beq (Rank.degree g i) 4).toNat),
   sumV (fun i => Nat.sub (Rank.degree g i) 6)⟩

theorem packed_rows (g : Graph) : plane g = packSum 17 17
    (fun i => packSum 1 17 (fun j => (edge g (vertex i) (vertex j)).toNat)) := by
  simp only [packSum,← Fin.sum_univ_eq_sum_range, plane, sumV_eq,sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    have hi : vertex i.val = i := by simp [vertex,Nat.mod_eq_of_lt i.isLt]
    have hj : vertex j.val = j := by simp [vertex,Nat.mod_eq_of_lt j.isLt]
    rw [hi,hj,one_mul,mul_assoc,← pow_add,add_comm j.val,marker,edgeBit]
    exact congrArg _ (Nat.one_shiftLeft _)

theorem plane_bit (g : Graph) (i j : Vertex) :
    (plane g).testBit (addr i j) = edge g i j := by
  have hr (a : ℕ) : packSum 1 17 (fun j => (edge g (vertex a) (vertex j)).toNat) < 2^17 :=
    by simpa using packSum_lt 1 17 _ (fun j _ => by
      cases edge g (vertex a) (vertex j) <;> decide)
  change (plane g).testBit (17*i.val+j.val) = _
  rw [← Layers.slot_bit,packed_rows,slot_packSum _ _ _ (fun k _ => hr k) _ i.isLt]
  exact
    have eq (x : ℕ) : x.testBit j.val = true ↔ slot 1 x j.val = 1 :=
      by simp [slot_eq,Nat.testBit_eq_decide_div_mod_eq]
    have ht (k : ℕ) (_ : k < 17) : (edge g (vertex i.val) (vertex k)).toNat < 2^1 :=
      by cases edge g (vertex i.val) (vertex k) <;> decide
    Bool.eq_iff_iff.mpr (by
      rw [eq,slot_packSum _ _ _ ht _ j.isLt]
      simp [vertex,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt])

theorem init_ok {g : Graph} (hr : Reads A g p) : TrueAt (init g) A p := by
  constructor
  · exact ⟨fun i j => by rw [init,plane_bit]; exact hr _ _⟩
  · simp only [init,degreeWord,sumV_eq,packDeg,packSum,← Fin.sum_univ_eq_sum_range,hr.degree,lane_eq]
    exact sum_congr rfl fun i _ => by simp [vertex,Nat.mod_eq_of_lt i.isLt]
  · simp only [init,sumV_eq,hr.degree,bucket]
    exact Equiv.sum_comp p (fun i => lane (A.degree i))
  · simp only [init,sumV_eq,hr.degree,fours]
    rw [Equiv.sum_comp p (fun i => (Nat.beq (A.degree i) 4).toNat)]
    have e (i : Label) : (Nat.beq (A.degree i) 4).toNat =
        if A.degree i = 4 then 1 else 0 :=
      if h : A.degree i = 4 then by simp [h]
      else by rw [show Nat.beq (A.degree i) 4 = false from
        Bool.eq_false_iff.mpr (fun e => h (Nat.eq_of_beq_eq_true e)), if_neg h]; rfl
    simp only [e,sum_boole,Nat.cast_id]
  · simp only [init,sumV_eq,hr.degree,Atlas.surplus]
    exact Equiv.sum_comp p (fun i => A.degree i-6)

def dead (g : Graph) := reject 6 (init g) none

theorem live {g : Graph} (read : Reads A g p) {T : Atlas}
    (ht : T.Envelope 0) (hp : A.Reverse T k) (hk : k ≤ 6) :
    dead g = false := by
  apply Bool.eq_false_iff.mpr
  exact rejected_sound (k := 6) (Origin.lift hp (.base ht))
    (by omega) (by omega) (init_ok read) (prev := none) trivial

end T17.Maps.Walk
