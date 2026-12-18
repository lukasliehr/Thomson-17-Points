import T17.MapWalkDirectLow
import T17.MapWalkOrbit

/-! Check a split certificate by masking out the explicitly listed pairs.
For any actual step the prior block mask is sound, and each entry in
the list has a separate proof. Only the remaining pairs need a gate. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels T17.Screen5 Finset
namespace T17.Maps.Walk
open Prune

variable {C : Cell} {k : ℕ} {xs : List Pair} {i j : Vertex} {ts : List Graph}

def listedMask : List Pair → ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun e _ r => Nat.lor r (Nat.shiftLeft 1 (place e.1 e.2)))

theorem unlisted (h : (i,j) ∉ xs) : (listedMask xs).testBit (place i j) = false := by
  induction xs with
  | nil => simp [listedMask]
  | cons e t ih =>
    have a : ¬(i = e.1 ∧ j = e.2) := fun ⟨l,r⟩ =>
      h (List.mem_cons.mpr (.inl (Prod.ext l r)))
    have b := ih (fun m => h (List.mem_cons.mpr (.inr m)))
    change (listedMask t ||| (1 <<< place e.1 e.2)).testBit _ = false
    rw [Nat.testBit_or,b,Nat.one_shiftLeft,Nat.testBit_two_pow,
      decide_eq_false (distinct a).symm]
    rfl

def pending (C : Cell) (k : ℕ) (xs : List Pair) :=
  omitBits (dashKeys C (k+1)) (Nat.lor (listedMask xs) (prior C))

def rejectPair (C : Cell) (k : ℕ) (i j : Vertex) (t : ℕ) :=
  pickN (Direct.easy C.state (C.state.drop i j) (i,j) C.marks k) 0 t

def coveredPairs (C : Cell) (k : ℕ) (xs : List Pair) :=
  !(Nat.beq (Direct.fold (rejectPair C k) 45 (pending C k xs) 1) 0)

theorem covered_mem (h : coveredPairs C k xs = true)
    (hit : (C.keys (k+1)).testBit (place i j) = true)
    (safe : (prior C).testBit (place i j) = false)
    (good : C.good k i j = true) : (i,j) ∈ xs := by
  by_contra no
  have he : dashKeys C (k+1) = C.keys (k+1) := by
    simp only [dashKeys,minSum,high_eq]
    rfl
  have b : (pending C k xs).testBit (place i j) = true := by
    rw [pending,he]
    refine omitBits_hit hit ?_
    rw [Nat.lor_eq,Nat.testBit_or,unlisted no,safe];rfl
  have ok : foldBits (rejectPair C k) 45 (pending C k xs) 1 ≠ 0 := by
    rw [coveredPairs,Direct.fold_eq,fastFold_eq] at h
    intro z
    rw [z] at h
    contradiction
  obtain ⟨u,hu⟩ := foldBits_hit ok b
  rw [Cell.good] at good
  rw [rejectPair,Direct.easy_eq,Direct.nextGate_eq,Direct.fastGate_eq,
    cheapAdmit_eq,leanAdmit_eq,good] at hu
  exact hu rfl

theorem byRoutes (here : CurrentBy ts C)
    (hi : coveredPairs C k xs = true) (routes : Routes ts k C xs) :
    LocalBy ts (k+1) C := by
  intro T p h A n hk hn path he hex
  cases n with
  | zero =>
    cases path with
    | start =>
      obtain ⟨q,r⟩ := hex
      exact ⟨q,r,here _ _ _ h r he⟩
  | succ n =>
    obtain ⟨B,x,u,y,v,rfl,s,hl,b⟩ := peel path
    have o : Origin B n := by simpa using Origin.lift b (.base he)
    have hk' := Nat.le_of_succ_le_succ hk
    obtain ⟨i,j,hij,heq⟩ := sorted_pair s p
    have hit : (C.keys (k+1)).testBit (place i j) = true := by
      rw [Cell.keys,h.sums]
      exact band_hit s hl o hn hk' h.grid h.head hij heq
    have hchild := On.stepEnds s hl o hn h heq
    have good : C.good k i j = true :=
      (counted_ok s hl o hn hk' (S := C.state.drop i j) hchild.grid.toTrueAt heq h.record).1
    have live : Live (B.split x u y v) (p i) (p j) := by
      change (p i = x ∧ p j = y) ∨ (p i = y ∧ p j = x) at heq
      rcases heq with ⟨a,c⟩|⟨a,c⟩ <;> rw [a,c]
      · exact Live.diagonal s
      · exact (Live.diagonal s).rev
    have safe := prior_ok s.sphere_split h i j live
    obtain ⟨σ,⟨c,d⟩,⟨adj,marks,atEdge⟩,localProof⟩ :=
      routes _ (covered_mem hi hit safe good)
    have renamed := h.renameBy σ adj marks
    have link := endpoint_change (σ := σ) (a := c) (b := d) atEdge heq
    have hsmall := On.stepEnds s hl o hn renamed link
    obtain ⟨q',r',res⟩ := localProof B (σ.trans p) hsmall A n hk' (by omega) b he
      (read_exists (as_graph s.reg (σ.trans p)) b)
    obtain ⟨q,r⟩ := hex
    exact ⟨q,r,verdict_rename res (relabel_pair σ r r')⟩

def fastJoin (P : Catalog) (k : ℕ) (C : Cell) (J : Journal) (xs : List Pair) :=
  !(Nat.beq (leafCheck (rate P J) C.state 1) 0) && coveredPairs C k xs

theorem fastOrbit_ok {P : Catalog} {J : Journal}
    (h : fastJoin P k C J xs = true) (hxs : Routes (keysOf P.packets) k C xs) :
    LocalBy (keysOf P.packets) (k+1) C := by
  obtain ⟨e,hi⟩ := Bool.and_eq_true_iff.mp h
  rw [rate_eq] at e
  exact byRoutes (CurrentBy.ofHandles (Hybrid.read_ok P J)
    (fun he => by rw [he] at e;contradiction)) hi hxs

theorem fastJoin_ok {P : Catalog} {J : Journal}
    (h : fastJoin P k C J xs = true) (hxs : ListBy (keysOf P.packets) k C xs) :
    LocalBy (keysOf P.packets) (k+1) C := by
  apply fastOrbit_ok h
  intro e he
  exact ⟨Equiv.refl _,e,⟨fun _ _ => rfl,fun _ _ => Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩,hxs e he⟩

end T17.Maps.Walk
#print axioms T17.Maps.Walk.fastOrbit_ok
#print axioms T17.Maps.Walk.fastJoin_ok
