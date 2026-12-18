import T17.MapWalkBetween

noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
namespace T17.Maps.Walk

def stackRows (M : Nat) (c : Code) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun n acc =>
    Nat.add acc (Nat.shiftLeft (slot 17 M (c.fn (vertex n)).val) (Nat.mul 17 n))) 17

def stripes (M : ℕ) (j : Vertex) :=
  Nat.land (Nat.shiftRight M j.val) (ones 17 17)

def fastBetween (C D : Cell) (code : Code) : Bool :=
  code.valid &&
    (allV (fun j => Nat.beq (stripes (stackRows C.state.M code) (code.fn j))
        (stripes D.state.M j)) &&
    (Nat.beq (Nat.land D.mask (spread D.state.M)) (spread D.state.M) &&
    (allList (fun e : Pair => C.marks.any fun z => joins (code.fn e.1,code.fn e.2) z.1 z.2) D.marks &&
    (fitsState D && acceptsHead D))))

private theorem sum17 (f : ℕ → ℕ) (k : ℕ) :
    Nat.rec (motive := fun _ => Nat) 0 (fun n acc =>
      Nat.add acc (Nat.shiftLeft (f n) (Nat.mul 17 n))) k =
    packSum 17 k f := by
  induction k with
  | zero => simp [packSum]
  | succ k ih =>
    unfold packSum at *
    rw [sum_range_succ]
    change Nat.rec (motive := fun _ => Nat) 0 _ k + (f k <<< (17*k)) = _
    rw [ih,Nat.shiftLeft_eq]

theorem stripe_hit (M : ℕ) (i j : Vertex) :
    (stripes M j).testBit (17*i.val) = M.testBit (addr i j) := by
  have e := Layers.slot_bit (ones 17 17) i 0
  rw [ones_eq _ _ (by decide),slot_packSum _ _ _ (by intros;decide) _ i.isLt] at e
  have t : (ones 17 17).testBit (17*i.val) = true := by
    rw [ones_eq _ _ (by decide)];simpa using e.symm
  change ((M >>> j.val) &&& ones 17 17).testBit _ = M.testBit (17*i.val+j.val)
  rw [Nat.testBit_and,t,Bool.and_true,Nat.testBit_shiftRight,add_comm]

set_option maxRecDepth 4000 in
theorem rearrange (M : ℕ) (code : Code) (i j : Vertex) :
    (stackRows M code).testBit (addr i (code.fn j)) = M.testBit (addr (code.fn i) (code.fn j)) := by
  change (stackRows M code).testBit (17*i.val + (code.fn j).val) = _
  have e : stackRows M code = packSum 17 17 (fun n => slot 17 M (code.fn (vertex n)).val) :=
    sum17 (fun n => slot 17 M (code.fn (vertex n)).val) 17
  rw [← Layers.slot_bit,e,slot_packSum _ _ _ (fun _ _ => slot_lt _ _ _) _ i.isLt]
  rw [show vertex i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt),Layers.slot_bit]
  rfl

theorem quick_transfer {C D : Cell} {code : Code} (h : fastBetween C D code = true) :
    between C D code = true := by
  obtain ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨he,hr⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨hm,rest⟩ := Bool.and_eq_true_iff.mp hr
  refine Bool.and_eq_true_iff.mpr ⟨hp,Bool.and_eq_true_iff.mpr ⟨?_,rest⟩⟩
  unfold allPairs allV
  refine (allBelow_iff _ _).mpr fun i _ => (allBelow_iff _ _).mpr fun j _ => ?_
  refine Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr ?_,?_⟩
  · have e := congrArg (fun z : ℕ => z.testBit (17*(vertex i).val))
      (Nat.eq_of_beq_eq_true (allV_sound he (vertex j)))
    rw [stripe_hit,stripe_hit,rearrange] at e
    rw [adjacent_eq,adjacent_eq];exact e.symm
  · apply Bool.or_eq_true_iff.mpr
    by_cases t : Nat.blt (vertex i).val (vertex j).val && adjacent D.state.M (vertex i) (vertex j)
    · obtain ⟨e,f⟩ := Bool.and_eq_true_iff.mp t
      rw [adjacent_eq] at f
      have z : D.mask &&& spread D.state.M = spread D.state.M := Nat.eq_of_beq_eq_true hm
      have y := congrArg (fun z : ℕ => z.testBit (place (vertex i) (vertex j))) z
      rw [Nat.testBit_and,spread_ok _ _ _ (Nat.blt_eq.mp e),f,Bool.and_true] at y
      exact Or.inr y
    · exact Or.inl (by simp [Bool.eq_false_iff.mpr t])
end T17.Maps.Walk
#print axioms T17.Maps.Walk.quick_transfer

