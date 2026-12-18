import T17.MapPending

/-! A12. Complete by a minimum-score admissible diagonal, retaining ties. -/

noncomputable section
open Finset
open scoped Classical
namespace T17.Drawing.Atlas
variable {A B T : Atlas} {x u y v a b c d : Label}

def degree (A : Atlas) (i : Label) := (A.nbr i).card
def penalty (A : Atlas) (i : Label) : ℕ :=
  ∑ j ∈ A.nbr i, 2 ^ (4 * (A.degree j - 4))
def score (A : Atlas) (x y : Label) :=
  2^56 * (A.degree x + A.degree y) + 2^48 * A.degree x * A.degree y +
    A.penalty x + A.penalty y

def Least (A : Atlas) (x y : Label) : Prop :=
  ∀ a b c d, A.Allowed a b c d → A.score x y ≤ A.score a c

theorem Sphere.select (hs : A.Sphere) (hn : A.pending.Nonempty) :
    ∃ x u y v, A.Cut x u y v ∧ A.Least x y := by
  let ok := fun n => ∃ a b c d, A.Allowed a b c d ∧ n = A.score a c
  have h : ∃ n, ok n := by
    obtain ⟨⟨x,u⟩,hx⟩ := hn
    obtain ⟨y,v,q⟩ := mem_pending.mp hx
    rcases q.choose hs with e|e
    · exact ⟨_,_,_,_,_,e,rfl⟩
    · exact ⟨_,_,_,_,_,e,rfl⟩
  obtain ⟨x,u,y,v,hc,hx⟩ := Nat.find_spec h
  exact ⟨x,u,y,v,⟨hs,hc⟩,fun a b c d e => hx ▸ Nat.find_min' h
    (show ok (A.score a c) from ⟨_,_,_,_,e,rfl⟩)⟩

/-- A witness to all reverse deletions.  The stored Cut certifies that the
    remembered square exists, and the deleted pair has exactly two common
    neighbours.  The least-score test is at the post-deletion node. -/
inductive Reverse (T : Atlas) : Atlas → ℕ → Prop where
  | start : Reverse T T 0
  | erase {A : Atlas} {x u y v : Label} {n : ℕ} (c : A.Cut x u y v)
      (min : A.Least x y) (can : (A.split x u y v).Removable x y u v)
      (path : Reverse T (A.split x u y v) n) : Reverse T A (n+1)

def Pure (A : Atlas) : Prop := ∀ x u, A.edge x u → ∃ y, A.Tri x u y

theorem Sphere.complete {A : Atlas} (hs : A.Sphere) :
    ∃ T n, T.Sphere ∧ T.Pure ∧ A.pending.card = 4*n ∧ Reverse T A n := by
  by_cases he : A.pending = ∅
  · refine ⟨A,0,hs,?_,by simp [he],.start⟩
    intro x u e
    exact (hs.short x u e).resolve_right (fun q => by
      have := mem_pending.mpr q
      simp [he] at this)
  obtain ⟨x,u,y,v,s,hmin⟩ := hs.select (nonempty_iff_ne_empty.mpr he)
  have hd : (A.split x u y v).pending.card < A.pending.card := by
    have := s.pending_card
    omega
  obtain ⟨T,n,hT,pT,e,r⟩ := s.sphere_split.complete
  exact ⟨T,n+1,hT,pT,by have := s.pending_card; omega,.erase s hmin s.can_delete r⟩
termination_by A.pending.card

theorem Cut.still {i : Label} (_s : A.Cut x u y v) (h₁ : i ≠ x) (h₂ : i ≠ y) :
    (A.split x u y v).nbr i = A.nbr i := by
  ext j
  simp [split,h₁,h₂]

def surplus (A : Atlas) := ∑ i, (A.degree i - 6)

def Envelope (A : Atlas) (j : ℕ) : Prop :=
  (∀ i, A.degree i ≤ 6+j) ∧
    (univ.filter (fun i => A.degree i = 4)).card ≤ 8 ∧ A.surplus ≤ 2*j

theorem Cut.deg (s : A.Cut x u y v) (i : Label) :
    (A.split x u y v).degree i =
    A.degree i + (if i=x then 1 else 0) + (if i=y then 1 else 0) := by
  have xy := (s.old.dist s.reg).2.1
  by_cases h : i=x
  · simp [degree,h,xy,s.more_x]
  by_cases k : i=y
  · simp [degree,k,xy.symm,s.more_y]
  simp [degree,s.still h k,h,k]

theorem Cut.bounds (s : A.Cut x u y v) {j : ℕ} (ha : A.Envelope j) :
    (A.split x u y v).Envelope (j+1) := by
  have inc (i : Label) : (A.split x u y v).degree i - 6 ≤
      (A.degree i - 6) + (if i=x then 1 else 0) + (if i=y then 1 else 0) := by
    rw [s.deg i]
    omega
  refine ⟨fun i => ?_,?_,?_⟩
  · rw [s.deg i]
    have := ha.1 i
    have ne := (s.old.dist s.reg).2.1
    split_ifs <;> first | omega | exact False.elim (ne (by grind))
  · refine le_trans (card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,?_⟩)) ha.2.1
    have ht := (mem_filter.mp hi).2
    rw [s.deg] at ht
    have h4 : 4 ≤ A.degree i := s.reg.degree i
    omega
  · have hsum : (A.split x u y v).surplus ≤ A.surplus + 1 + 1 := by
      simpa [sum_add_distrib,surplus] using sum_le_sum (s := univ) (fun i _ => inc i)
    have := ha.2.2
    omega

theorem Reverse.bounds {n : ℕ} (p : Reverse T A n) (j : ℕ) (ha : A.Envelope j) :
    T.Envelope (j+n) := by
  induction p generalizing j with
  | start => exact ha
  | @erase A x u y v n c _ _ _ ih =>
    rw [show j + (n+1) = j+1+n by omega]
    exact ih _ (c.bounds ha)

end T17.Drawing.Atlas
#print axioms T17.Drawing.Atlas.Sphere.complete

