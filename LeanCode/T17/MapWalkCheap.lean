import T17.MapWalkSubmit
noncomputable section
namespace T17.Maps.Walk
open CAP CAP.Enum T17.Labels Finset

/-- Economical test sufficient for the degree priority to dominate the
lexicographic penalty. -/
def low14 (d : ℕ) :=
  let b := Nat.land (Nat.shiftRight d 1) (Nat.land (Nat.shiftRight d 2)
    (Nat.land (Nat.shiftRight d 3) d))
  Nat.beq (Nat.land (Nat.lor (Nat.shiftRight d 4) b) (ones 5 17)) 0

def cheapCompare (S : State) (best : ℕ) (e z : Pair) : Bool :=
  let other := priority S z.1 z.2
  if Nat.blt best other then true
  else if Nat.beq (countWord (commonMask S.M z.1 z.2)) 2 then
    Nat.beq best other &&
      (let H := heatWord S.deg
       Nat.ble (weighted S H e) (weighted S H z))
  else true

def tests (S : State) (e z : Pair) (L : Marks) : Bool :=
  let q := priority S e.1 e.2
  if low14 S.deg then allList (cheapCompare S q e) (z::L)
  else allList (hot S (heatWord S.deg) (weighted S (heatWord S.deg) e)) (z::L)

def cheapAdmit (S : State) (e : Pair) (L : Marks) (n : ℕ) : Bool :=
  let d := S.degAt e.1
  let r := S.degAt e.2
  let z := shortcutAlt S.M e
  Nat.ble 4 d && Nat.ble 4 r &&
    roomOK S n (Nat.add d r) &&
    (z.1 != z.2) && (Nat.beq (commonMask S.M e.1 e.2) (twoBits z.1 z.2)) &&
    (!adjacent S.M z.1 z.2) && tests S e z L
/-- Bounds on the 17 vertex weights in the strict-priority branch. -/
theorem low14_deg {S : State} (h : low14 S.deg = true) (i : Vertex) :
    S.degAt i ≤ 14 := by
  have e : (((S.deg >>> 4) ||| ((S.deg >>> 1) &&& ((S.deg >>> 2) &&&
      ((S.deg >>> 3) &&& S.deg)))) &&& ones 5 17) = 0 := Nat.eq_of_beq_eq_true h
  have hb := congrArg (fun n : ℕ => n.testBit (5*i.val)) e
  have one : (ones 5 17).testBit (5*i.val) = true :=
    (by decide +kernel : ∀ j : Vertex, (ones 5 17).testBit (5*j.val) = true) i
  have test : ∀ d : Fin 32, ((d.val.testBit 4) ||
      (d.val.testBit 1 && (d.val.testBit 2 && (d.val.testBit 3 && d.val.testBit 0)))) = false →
      d.val ≤ 14 := by decide +kernel
  apply test ⟨S.degAt i, slot_lt _ _ _⟩
  have slot_b (j : ℕ) (hj : j < 5) :
      (S.degAt i).testBit j = S.deg.testBit (j+5*i.val) :=
    (Layers.general_slot_bit hj _).trans (congrArg S.deg.testBit (add_comm _ _))
  simpa only [slot_b 0 (by decide),slot_b 1 (by decide),slot_b 2 (by decide),slot_b 3 (by decide),
    slot_b 4 (by decide),Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,one,Bool.and_true,
    Nat.zero_add,Nat.zero_testBit] using! hb

theorem cheap_penalty {S : State} (h : low14 S.deg = true) (i : Vertex) :
    charge S i ≤ 17*2^40 := by
  rw [charge,sumV_eq]
  exact
    have bd (j : Vertex) : Nat.shiftLeft 1 (Nat.mul 4 ((S.degAt j).sub 4)) ≤ 2^40 :=
      (Nat.one_shiftLeft _).trans_le
        (Nat.pow_le_pow_right (by decide)
          (show 4*(S.degAt j - 4) ≤ 40 by have := low14_deg h j; omega))
    (sum_le_sum (s := univ) (g := fun _ : Vertex => 2^40) fun j _ =>
      show (if adjacent S.M i j then Nat.shiftLeft 1 (Nat.mul 4 ((S.degAt j).sub 4)) else 0)
        ≤ 2^40 by split <;> first | exact bd j | exact Nat.zero_le _).trans (by simp [Vertex])

theorem dominates {S : State} {e z : Pair} (hs : low14 S.deg = true)
    (h : priority S e.1 e.2 < priority S z.1 z.2) :
    score S e < score S z := by
  change (priority S e.1 e.2 <<< 48) + (charge S e.1 + charge S e.2) <
      (priority S z.1 z.2 <<< 48) + (charge S z.1 + charge S z.2)
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  have h₁ := cheap_penalty hs e.1
  have h₂ := cheap_penalty hs e.2
  omega

theorem cheapCompare_eq {S : State} (e z : Pair) (h : low14 S.deg = true) :
    cheapCompare S (priority S e.1 e.2) e z = admitted S (score S e) z := by
  simp only [cheapCompare,admitted,heatWord_eq,weighted_eq,Nat.blt_eq,Nat.beq_eq]
  apply Bool.eq_iff_iff.mpr
  split_ifs <;> simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,ne_eq]
  · exact iff_of_true trivial (Or.inr (dominates h ‹_›).le)
  · exact ⟨fun h₀ => Or.inr h₀.2,fun h₀ =>
      have hle := h₀.resolve_left (not_not.mpr ‹_›)
      ⟨le_antisymm (le_of_not_gt (fun p => hle.not_gt (dominates h p))) (le_of_not_gt ‹_›),hle⟩⟩
  · exact iff_of_true trivial (Or.inl ‹_›)

theorem tests_eq (S : State) (e z : Pair) (L : Marks) :
    tests S e z L = allList (admitted S (score S e)) (z::L) := by
  unfold tests
  split
  · exact congrArg (fun f => allList f (z::L)) (funext fun x => cheapCompare_eq e x ‹_›)
  · simp only [heatWord_eq,weighted_eq,hot_eq]

theorem cheapAdmit_eq (S : State) (e : Pair) (L : Marks) (n : ℕ) :
    cheapAdmit S e L n = leanAdmit S e L n := by
  simp only [cheapAdmit,leanAdmit,force_once,heatWord_eq,weighted_eq,hot_eq,tests_eq]

end T17.Maps.Walk

#print axioms T17.Maps.Walk.cheapAdmit_eq
