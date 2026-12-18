import T17.MapSwitch

/-! Prefix masks for the link of an arbitrary vertex. -/
noncomputable section
open T17.Labels CAP CAP.Enum
namespace T17.Maps.Layers

def pref (r : Ring) (i : Nat) :=
  slot 17 (Nat.shiftRight r.order.fwd 85) i

def prefixOK (r : Ring) :=
  Nat.beq (pref r 0) 0 && allBelow (fun i =>
    Nat.beq (pref r (Nat.succ i))
      (Nat.lor (pref r i) (Nat.shiftLeft 1 (digit r.order.fwd (vertex i))))) r.d

theorem prefix_bit {R : Ring} (ok : prefixOK R = true) (hp : R.order.valid = true)
    (rd : R.d < 17) (j : Vertex) (k : ℕ) (hk : k ≤ R.d) :
    (pref R k).testBit j.val = Nat.blt (pos R j) k := by
  obtain ⟨zero,h⟩ := Bool.and_eq_true_iff.mp ok
  induction k with
  | zero => rw [Nat.eq_of_beq_eq_true zero]; simp [Bool.eq_false_iff,Nat.blt_eq]
  | succ n ih =>
    have e := Nat.eq_of_beq_eq_true ((allBelow_iff _ _).mp h n hk)
    have hn : n < 17 := Nat.lt_trans hk rd
    have ht : digit R.order.fwd (vertex n) < 17 :=
      Nat.blt_eq.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (allV_sound hp (vertex n))).1).1
    let p := R.order.perm hp
    have he : digit R.order.fwd (vertex n) = (p (vertex n)).val :=
      (Nat.mod_eq_of_lt ht).symm
    have cmp : digit R.order.fwd (vertex n) = j.val ↔ n = pos R j := by
      rw [he, Fin.val_inj, ← Equiv.eq_symm_apply]
      change vertex n = p.symm j ↔ n = (p.symm j).val
      rw [← Fin.val_inj,show (vertex n).val = n from Nat.mod_eq_of_lt hn]
    rw [e]
    change ((pref R n) ||| (1 <<< _)).testBit j.val = _
    rw [Nat.testBit_or, ih (by omega),Nat.one_shiftLeft,Nat.testBit_two_pow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Nat.blt_eq,decide_eq_true_eq,cmp]
    omega

def activeRow (_i : Vertex) (n : Nat) (R : Ring) (s r : Nat) :=
  Nat.lor (Nat.shiftLeft 1 n) (Nat.xor (pref R R.d) (Nat.xor (pref R r) (pref R (s+1))))

def freshRow (i : Vertex) (R : Ring) (s r : Nat) :=
  Nat.lor (Nat.shiftLeft 1 i.val) (Nat.xor (pref R (r+1)) (pref R s))

end T17.Maps.Layers

