import T17.MapWalkSubmit

/-! A later deletion cannot remove a side of an earlier quadrilateral.
Keep an exclusion mask, initially empty, and update it per accepted move.
A vertex of degree four also cannot lose any further edge. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk
namespace Prune

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j a b : Vertex} {n k m w : ℕ} {L : Marks} {C : Cell}

def endpoint (i : Vertex) := Nat.shiftLeft (cross i) 5
def both (i j : Vertex) :=
  Nat.lor (Nat.shiftLeft 1 (place i j)) (Nat.shiftLeft 1 (place j i))
def adjacentTo (S : State) (i : Vertex) (z : Pair) :=
  if Nat.beq (S.degAt i) 4 then endpoint i
    else Nat.lor (both i z.1) (both i z.2)
def blocked (S : State) (i j : Vertex) :=
  let z := shortcutAlt S.M (i,j)
  Nat.lor (adjacentTo S i z) (adjacentTo S j z)
def omitBits (active blocked : ℕ) :=
  Nat.xor active (Nat.land active blocked)

theorem omitBits_hit {b x y : ℕ} (hx : x.testBit b = true) (hy : y.testBit b = false) :
    (omitBits x y).testBit b = true := by
  simp only [omitBits,Nat.xor_eq,Nat.land_eq,Nat.testBit_xor,Nat.testBit_and,hx,hy]
  rfl

theorem endpoint_ok (i a b : Vertex) (ha : a ≠ i) (hb : b ≠ i) :
    (endpoint i).testBit (place a b) = false := by
  have he : slot 6 (cross i) (addr a b) = 0 := by
    rw [←cross_eq,grid,slot_packSum _ _ _ (fun _ _ => by split_ifs <;> decide) _ (fit a b),
      (decode a b).1,(decode a b).2,if_neg ha,if_neg hb]
  change (cross i <<< 5).testBit (5+6*addr a b) = false
  rw [Nat.testBit_shiftLeft,decide_eq_true (by omega : 5+6*addr a b ≥ 5),Bool.true_and,
    Nat.add_sub_cancel_left]
  have hh : (slot 6 (cross i) (addr a b)).testBit 0 = (cross i).testBit (6*addr a b) :=
    (Layers.general_slot_bit (by decide : 0 < 6) (cross i)).trans (by rw [Nat.add_zero])
  rw [←hh,he];rfl

theorem distinct {a b c d : Vertex} (h : ¬(a = c ∧ b = d)) : place a b ≠ place c d :=
  fun e => h (index_inj _ _ _ _ (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
    (Nat.add_left_cancel (show 5+6*addr a b = 5+6*addr c d from e))))

theorem both_ok (a b i j : Vertex) (h : ¬(a=i ∧ b=j)) (h' : ¬(a=j ∧ b=i)) :
    (both i j).testBit (place a b) = false := by
  change ((1 <<< place i j) ||| (1 <<< place j i)).testBit _ = _
  simp only [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_false (distinct h).symm,
    decide_eq_false (distinct h').symm]
  rfl

structure Live (A : Atlas) (a b : Label) : Prop where
  left : 5 ≤ A.degree a
  right : 5 ≤ A.degree b
  forward : ∃ z, A.Tri a b z
  reverse : ∃ z, A.Tri b a z

def Safe (m : ℕ) (A : Atlas) (p : Equiv.Perm Vertex) :=
  ∀ a b, Live A (p a) (p b) → m.testBit (place a b) = false

theorem Live.rev {a b : Label} (h : Live A a b) : Live A b a :=
  ⟨h.right,h.left,h.reverse,h.forward⟩

theorem Live.up {a b : Label} (h : Live A a b) (s : A.Cut x u y v) :
    Live (A.split x u y v) a b :=
  ⟨by rw [s.deg]; have := h.left; omega,by rw [s.deg]; have := h.right; omega,
    h.forward.imp fun _ => s.keep_tri,h.reverse.imp fun _ => s.keep_tri⟩

theorem Live.diagonal (s : A.Cut x u y v) : Live (A.split x u y v) x y :=
  ⟨by rw [s.deg]; have h : 4 ≤ A.degree x := s.reg.degree x; simp; omega,
    by rw [s.deg]; have h : 4 ≤ A.degree y := s.reg.degree y; simp; omega,
    ⟨v,s.new.2.rot.rot⟩,⟨u,s.new.1.rot.rot⟩⟩

theorem Live.avoid {a b : Label} (h : Live A a b) (s : A.Cut x u y v)
    (hx : a = x ∨ a = y) (hu : b = u ∨ b = v) : False :=
  have h₁ := s.tri_away h.forward.choose_spec
  have h₂ := s.tri_away h.reverse.choose_spec
  by unfold Atlas.Side at *; tauto

end Prune
end T17.Maps.Walk
#print axioms T17.Maps.Walk.Prune.Live.avoid
