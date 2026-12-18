import T17.MapSwitch
noncomputable section
open CAP T17.Labels
namespace T17.Maps.Layers

variable {d m : ℕ}

def peer (d m j : ℕ) :=
  if m.testBit j then j + d
  else if d ≤ j ∧ m.testBit (j-d) then j - d else j

structure StageOK (d m : ℕ) : Prop where
  small : m < 2^16
  legal : validMask d m = true

namespace StageOK

variable (h : StageOK d m)
include h

theorem good {j} (hit : m.testBit j = true) : j + d < 17 := by
  have e : (m <<< d).testBit (j+d) = true := by
    rw [Nat.testBit_shiftLeft];simp [hit]
  have b : m <<< d < 2^17 := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h.legal).1
  by_contra hn
  have le : 2^17 ≤ 2^(j+d) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (b.trans_le le)).symm.trans e)

theorem previous {j} (hit : m.testBit j = true) (l : d ≤ j) :
    m.testBit (j-d) = false := by
  have hz : ((m <<< d) &&& m) = 0 := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h.legal).2
  have e := congrArg (fun x : ℕ => x.testBit j) hz
  simp [Nat.testBit_and,Nat.testBit_shiftLeft,hit,l] at e
  exact e

theorem returns {j} (hit : m.testBit j = true) : peer d m (j+d) = j := by
  have no : m.testBit (j+d) = false := Bool.eq_false_iff.mpr fun hj => by
    have e := h.previous hj (Nat.le_add_left _ _)
    simp [hit] at e
  simp [peer,no,hit]

theorem bounded (j : Vertex) : peer d m j.val < 17 := by
  unfold peer
  split_ifs with e l
  · exact h.good e
  · exact lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
  · exact j.isLt

theorem inv (j) : peer d m (peer d m j) = j := by
  by_cases hi : m.testBit j = true
  · rw [show peer d m j = j+d by simp [peer,hi]]
    exact h.returns hi
  by_cases e : d ≤ j ∧ m.testBit (j-d)
  · rw [show peer d m j = j-d by simp [peer,hi,e]]
    simp [peer,e.2,Nat.sub_add_cancel e.1]
  simp [peer,hi,e]

def perm : Equiv.Perm Vertex where
  toFun j := ⟨peer d m j.val,h.bounded j⟩
  invFun j := ⟨peer d m j.val,h.bounded j⟩
  left_inv _ := Fin.ext (h.inv _)
  right_inv _ := Fin.ext (h.inv _)

theorem horizontal (X : ℕ) (i j : Vertex) :
    (swapWord X d (m * ones 17 17)).testBit (17*i.val+j.val) =
      X.testBit (17*i.val+(h.perm j).val) := by
  have hm : m < 2^17 := lt_trans h.small (by decide)
  have bit (a : Vertex) : (m * ones 17 17).testBit (17*i.val+a.val) = m.testBit a.val :=
    copies (by decide) i.isLt hm a.isLt
  have lower (t : d ≤ 17*i.val+j.val) :
      (m * ones 17 17).testBit (17*i.val+j.val-d) = true ↔
        d ≤ j.val ∧ m.testBit (j.val-d) = true := by
    by_cases dj : d ≤ j.val
    · rw [Nat.add_sub_assoc dj,copies (by decide) i.isLt hm
        (lt_of_le_of_lt (Nat.sub_le _ _) j.isLt),and_iff_right dj]
    · have ny : ¬(m * ones 17 17).testBit (17*i.val+j.val-d) = true := by
        intro z
        let a := 17*i.val+j.val-d
        have ha : a / 17 < 17 := by unfold a;omega
        have eq : a = 17*(a/17)+a%17 := by omega
        change (m * ones 17 17).testBit a = true at z
        rw [eq,copies (by decide) ha hm (Nat.mod_lt a (by decide))] at z
        have t' := h.good z
        unfold a at t'
        omega
      simp [ny,dj]
  change _ = X.testBit (17*i.val+peer d m j.val)
  rw [peer]
  split_ifs with hi e
  · rw [← add_assoc]
    exact swap_forward ((bit _).trans hi) fun t =>
      Bool.eq_false_iff.mpr fun hit => by
        have a := (lower t).mp hit
        rw [h.previous hi a.1] at a
        exact Bool.false_ne_true a.2
  · rw [← Nat.add_sub_assoc e.1]
    exact swap_back ((bit _).trans (Bool.eq_false_iff.mpr hi)) (by omega)
      ((lower (by omega)).mpr e)
  · exact swap_idle ((bit _).trans (Bool.eq_false_iff.mpr hi))
      fun t => Bool.eq_false_iff.mpr (mt (lower t).mp e)

theorem vertical (X : ℕ) (i j : Vertex) :
    (swapWord X (17*d) ((2^17-1)*stretch m)).testBit (17*i.val+j.val) =
      X.testBit (17*(h.perm i).val+j.val) := by
  have bit := rows h.small i j
  have lower (t : 17*d ≤ 17*i.val+j.val) :
      ((2^17-1)*stretch m).testBit (17*i.val+j.val-17*d) = m.testBit (i.val-d) := by
    let k : Vertex := ⟨i.val-d,by omega⟩
    rw [show 17*i.val+j.val-17*d = 17*k.val+j.val by dsimp [k];omega,rows h.small k j]
  change _ = X.testBit (17*peer d m i.val+j.val)
  rw [peer]
  split_ifs with hi e
  · rw [show 17*(i.val+d)+j.val = 17*i.val+j.val+17*d by omega]
    exact swap_forward (bit.trans hi) fun t => (lower t).trans (h.previous hi (by omega))
  · rw [show 17*(i.val-d)+j.val = 17*i.val+j.val-17*d by omega]
    exact swap_back (bit.trans (Bool.eq_false_iff.mpr hi)) (by omega)
      ((lower (by omega)).trans e.2)
  · exact swap_idle (bit.trans (Bool.eq_false_iff.mpr hi))
      fun t => (lower t).trans (Bool.eq_false_iff.mpr fun a => e ⟨by omega,a⟩)

theorem transform (X : ℕ) (i j : Vertex) :
    (stage X d m).testBit (17*i.val+j.val) =
      X.testBit (17*(h.perm i).val+(h.perm j).val) :=
  (h.vertical (swapWord X d (m * ones 17 17)) i j).trans (h.horizontal _ _ _)

end StageOK
end T17.Maps.Layers

