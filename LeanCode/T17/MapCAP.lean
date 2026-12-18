import T17.RankHistogram
import T17.RankSupport
import T17.MapThree

/-! C09. Graph certificates use the same graph6 bits as the later
    rank and labeling checks. Neither a graph hash nor a search decision
    can serve as a successful terminal comparison. -/

noncomputable section
open CAP.Enum T17.Labels T17.Rank
namespace T17.Maps

abbrev Graph := ℕ

def Iso (g t : Graph) : Prop :=
  ∃ σ : Equiv.Perm Vertex, ∀ i j, edge g i j = edge t (σ i) (σ j)

def matchGraph (g t : Graph) (p : Code) : Bool :=
  p.valid && allPairs (fun i j => edge g i j == edge t (p.fn i) (p.fn j))

theorem iso_sound {g t : Graph} {p : Code} (h : matchGraph g t p = true) : Iso g t :=
  let ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp h
  ⟨p.perm hp, fun i j => eq_of_beq (allPairs_sound ht i j)⟩

theorem Iso.refl (g : Graph) : Iso g g := ⟨Equiv.refl _,fun _ _ => rfl⟩

theorem Iso.trans {g t u : Graph} (h : Iso g t) (k : Iso t u) : Iso g u :=
  let ⟨p,hp⟩ := h
  let ⟨s,hs⟩ := k
  ⟨p.trans s,fun i j => (hp i j).trans (hs _ _)⟩

def priced (g : Graph) (s : Shares) : Bool :=
  decide (0 ≤ s.base + total fun i => total fun j =>
    if i < j then s.entry (pairType g i j) else 0)

theorem priced_sound {g : Graph} {s : Shares} (h : priced g s = true) :
    0 ≤ s.tableSum (pairType g) := by
  simpa only [priced, decide_eq_true_eq, total_eq, Shares.tableSum, Packed.pairs] using h

def priceTest (g : Graph) (k : ℕ) : Bool :=
  priced g (if Nat.beq k 0 then h3 else if Nat.beq k 1 then h5 else h6)

def Excluded (g : Graph) : Prop :=
  0 ≤ h3.tableSum (pairType g) ∨ 0 ≤ h5.tableSum (pairType g) ∨ 0 ≤ h6.tableSum (pairType g)

theorem priceTest_sound {g : Graph} {k : ℕ} (h : priceTest g k = true) : Excluded g := by
  unfold priceTest at h
  split at h
  · exact Or.inl (priced_sound h)
  · split at h
    · exact Or.inr (Or.inl (priced_sound h))
    · exact Or.inr (Or.inr (priced_sound h))

def Hist (Y : Config) (g : Graph) : Prop :=
  Shares.legal Y (pairType g) ∧ h3.histogram Y (pairType g) ∧
    h5.histogram Y (pairType g) ∧ h6.histogram Y (pairType g)

theorem Excluded.energy {g : Graph} {Y : Config} (he : Excluded g) (hs : Hist Y g) :
    U < energy Y := by
  rcases hs with ⟨hd,a,b,c⟩
  rcases he with h|h|h
  · exact Shares.h3_exclusion a hd h
  · exact Shares.h5_exclusion b hd h
  · exact Shares.h6_exclusion c hd h

structure Cut where
  u : Vertex
  v : Vertex
  i : Vertex
  j : Vertex
  set : ℕ

def side (m : ℕ) (i : Vertex) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight m i.val)) 1

def apart (u v i : Vertex) : Bool := (i != u) && (i != v)

def cutOK (g : Graph) (c : Cut) : Bool :=
  (c.u != c.v) && apart c.u c.v c.i && apart c.u c.v c.j &&
  (side c.set c.i != side c.set c.j) &&
  allPairs fun i j => !(apart c.u c.v i && apart c.u c.v j && edge g i j) ||
    (side c.set i == side c.set j)

def EdgePair (g : Graph) (u v i j : Vertex) : Prop :=
  (i ≠ u ∧ i ≠ v) ∧ (j ≠ u ∧ j ≠ v) ∧ edge g i j = true

def Three (g : Graph) : Prop :=
  ∀ u v, u ≠ v → ∀ i j, (i ≠ u ∧ i ≠ v) → (j ≠ u ∧ j ≠ v) →
    Relation.ReflTransGen (EdgePair g u v) i j

theorem apart_iff (u v i : Vertex) : apart u v i = true ↔ i ≠ u ∧ i ≠ v := by
  simp [apart]

theorem cut_sound {g : Graph} {c : Cut} (h : cutOK g c = true) : ¬ Three g := by
  intro ht
  simp only [cutOK,Bool.and_eq_true,bne_iff_ne,apart_iff] at h
  obtain ⟨⟨⟨⟨ne,ai⟩,aj⟩,ns⟩,h⟩ := h
  have e (i j) (t : EdgePair g c.u c.v i j) : side c.set i = side c.set j := by
    simpa [show apart _ _ i = true from (apart_iff _ _ _).mpr t.1,
      show apart _ _ j = true from (apart_iff _ _ _).mpr t.2.1,t.2.2] using allPairs_sound h i j
  have eq (i j) (p : Relation.ReflTransGen (EdgePair g c.u c.v) i j) :
      side c.set i = side c.set j := by
    induction p with
    | refl => rfl
    | tail _ a ih => exact ih.trans (e _ _ a)
  exact ns (eq _ _ (ht _ _ ne _ _ ai aj))

end T17.Maps

