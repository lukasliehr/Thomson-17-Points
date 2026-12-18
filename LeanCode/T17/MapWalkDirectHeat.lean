import T17.MapWalkDirectPrice

/-! Copy the degree word with stride 109 and read two bit-planes at
stride 114. They determine all 17 weights if every degree is 4 through 7. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
namespace T17.Maps.Walk.Direct
set_option exponentiation.threshold 2600
set_option maxHeartbeats 1100000

def flat (d : ℕ) :=
  Nat.blt d (Nat.shiftLeft 1 85) &&
  Nat.beq (Nat.land d (Nat.mul 28 (ones 5 17))) (Nat.mul 4 (ones 5 17))

def temp (d : ℕ) :=
  let z := Nat.mul d (ones 109 17)
  let x := Nat.land z (ones 114 17)
  let y := Nat.land (Nat.shiftRight z 1) (ones 114 17)
  Nat.add (Nat.add (ones 114 17) (Nat.mul 15 x))
    (Nat.add (Nat.mul 255 y) (Nat.mul 3825 (Nat.land x y)))


def lowbit (d j b : ℕ) := ((slot 5 d j).testBit b).toNat

theorem degree_range {d : ℕ} (h : flat d = true) (j : ℕ) (hj : j < 17) :
    4 ≤ slot 5 d j ∧ slot 5 d j ≤ 7 := by
  have p : d &&& (28 * ones 5 17) = 4*ones 5 17 :=
    Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h).2
  have e := congrArg (fun r => slot 5 r j) p
  rw [Price.Many.slot_and,ones_eq _ _ (by decide),←packSum_const,←packSum_const,
    slot_packSum _ _ _ (fun _ _ => by decide) _ hj,
    slot_packSum _ _ _ (fun _ _ => by decide) _ hj] at e
  exact (by decide +kernel :
    ∀ x : Fin 32, x.val &&& 28 = 4 → 4 ≤ x.val ∧ x.val ≤ 7)
    ⟨slot 5 d j,slot_lt _ _ _⟩ e

theorem scatter {d b : ℕ} (h : d < 2^85) (hb : b < 2) :
    ((d * ones 109 17) >>> b) &&& ones 114 17 =
      packSum 114 17 (fun j => lowbit d j b) := by
  let x := d * ones 109 17
  have hd : d < 2^109 := by omega
  have hx : x < 2^(109*17) := by
    unfold x
    rw [ones_eq _ _ (by decide),←packSum_const]
    exact packSum_lt _ _ _ (fun _ _ => hd)
  have ht : x >>> b < 2^(114*17) := (Nat.shiftRight_le _ _).trans_lt (by omega)
  change (x >>> b) &&& ones 114 17 = _
  rw [ones_eq _ _ (by decide),←packSum_slot _ _ _ ht,
    packSum_and _ _ _ _ (fun _ _ => slot_lt _ _ _) (fun _ _ => by decide)]
  refine packSum_congr _ _ fun j hj => ?_
  have e : (slot 114 (x >>> b) j).testBit 0 = (slot 5 d j).testBit b := by
    rw [Layers.general_slot_bit (by decide),Layers.general_slot_bit (by omega),
      Nat.testBit_shiftRight,show b+(114*j+0) = 109*j+(5*j+b) by omega]
    exact Layers.copies (by decide) hj hd (by omega)
  rw [lowbit,←e,Nat.and_one_is_mod,Nat.testBit_zero]
  have le := Nat.mod_lt (slot 114 (x >>> b) j) (by decide : 0 < 2)
  rcases (show slot 114 (x >>> b) j % 2 = 0 ∨ slot 114 (x >>> b) j % 2 = 1 by omega)
      with e|e <;> simp [e]

theorem temp_eq {S : State} (h : flat S.deg = true) : temp S.deg = heatWord S.deg := by
  have hd : S.deg < 2^85 := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h).1
  have ex := scatter hd (show 0 < 2 by decide)
  rw [Nat.shiftRight_zero] at ex
  have ey := scatter hd (show 1 < 2 by decide)
  have bd (j b : ℕ) : lowbit S.deg j b < 2^114 := by
    unfold lowbit
    cases (slot 5 S.deg j).testBit b <;> decide
  rw [heatWord_eq,heat_pack]
  simp only [temp,Nat.add_eq,Nat.mul_eq,Nat.land_eq,Nat.shiftRight_eq,ex,ey]
  rw [ones_eq 114 17 (by decide),
    packSum_and _ _ _ _ (fun j _ => bd j 0) (fun j _ => bd j 1),
    ←packSum_mul,←packSum_mul,←packSum_mul,←packSum_add,←packSum_add,←packSum_add]
  refine packSum_congr _ _ fun j hj => ?_
  have ⟨a,b⟩ := degree_range h j hj
  simp only [lowbit,weight,State.degAt,vertex,Nat.mod_eq_of_lt hj]
  interval_cases slot 5 S.deg j <;> decide

theorem flat_low14 {d : ℕ} (h : flat d = true) : low14 d = true := by
  have p : d &&& (28 * ones 5 17) = 4*ones 5 17 :=
    Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h).2
  have mask : ∀ i : Fin 85, (ones 5 17).testBit i.val = true →
      (28*ones 5 17).testBit (3+i.val) = true ∧
      (28*ones 5 17).testBit (4+i.val) = true ∧
      (4*ones 5 17).testBit (3+i.val) = false ∧
      (4*ones 5 17).testBit (4+i.val) = false := by decide +kernel
  apply Nat.beq_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.land_eq,Nat.lor_eq,Nat.shiftRight_eq,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftRight,Nat.zero_testBit]
  cases him : (ones 5 17).testBit i with
  | false => simp
  | true =>
    have hi : i < 85 := lt_of_not_ge fun g => Bool.false_ne_true
      ((Nat.testBit_lt_two_pow ((by decide +kernel : ones 5 17 < 2^85).trans_le
        (Nat.pow_le_pow_right (by decide) g))).symm.trans him)
    have ⟨h₃,h₄,l₃,l₄⟩ := mask ⟨i,hi⟩ him
    have h3 : d.testBit (3+i) = false := by
      rw [←l₃,←p,Nat.testBit_and,h₃,Bool.and_true]
    have h4 : d.testBit (4+i) = false := by
      rw [←l₄,←p,Nat.testBit_and,h₄,Bool.and_true]
    simp [h3,h4]

end T17.Maps.Walk.Direct
#print axioms T17.Maps.Walk.Direct.temp_eq
