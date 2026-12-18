import T17.MapArcs

/-! Convert an unoriented split of a vertex link into one of the split
    positions actually enumerated by the CAP checker. -/
noncomputable section
open CAP.Enum T17.Labels
namespace T17.Maps.Layers

def Same (G H : AdjTable) := ∃ σ : Equiv.Perm Vertex, ∀ i j, G i j = H (σ i) (σ j)

def innerArc (G : AdjTable) (i u v : Vertex) (C : Vertex → Bool) (c : Bool) (a : Vertex) :=
  G i a && (a != u) && (a != v) && (C a == c)

def detached (G : AdjTable) (n : ℕ) (i u v : Vertex) (C : Vertex → Bool) (c : Bool)
    (a b : Vertex) : Bool :=
  let near := fun j => (j == i) || (j == u) || (j == v) || innerArc G i u v C c j
  let move := innerArc G i u v C c
  if a.val == n then near b
  else if b.val == n then near a
  else G a b && !(((a == i) && move b) || ((b == i) && move a))

def SplitOf (q : Graph) (n : ℕ) (H : AdjTable) : Prop :=
  ∃ (i u v : Vertex) (C : Vertex → Bool), i.val < n ∧ ActiveCut (edge q) i u v C ∧
    ∀ c, Same (detached (edge q) n i u v C c) H

variable {q : Graph} {n d : ℕ} {i u v : Vertex} {p : Equiv.Perm Vertex}
variable {C : Vertex → Bool} {R : Ring} {H : AdjTable}

theorem detached_swap (G : AdjTable) (n : ℕ) (i u v : Vertex) (C : Vertex → Bool) (c : Bool) :
    detached G n i u v C c = detached G n i v u C c := by
  funext a b
  have h (j) : innerArc G i u v C c j = innerArc G i v u C c j := by
    simp only [innerArc,Bool.and_comm,Bool.and_left_comm]
  simp only [detached,h,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]

theorem convert_in_order (link : Link (edge q) i d p)
    (inv : ∀ j, pos R j = (p.symm j).val)
    (cut : ActiveCut (edge q) i u v C) (lt : (p.symm u).val < (p.symm v).val)
    (graphs : ∀ c, Same (detached (edge q) n i u v C c) H) :
    ∃ s r, s+2 ≤ r ∧ r < d ∧ ¬(s=0 ∧ r+1=d) ∧ Same (newEdge q n i R s r) H := by
  obtain ⟨le,ltd,non,bit,hb⟩ := choice_in_order (edge_sym q) link cut lt
  let s := (p.symm u).val
  let r := (p.symm v).val
  have sr : s < r := lt
  have ord (j : Vertex) : edge q i j = true ↔ pos R j < d := by
    rw [inv]; simpa using link.nbr (p.symm j)
  have js (j) : pos R j = s ↔ j = u := by
    rw [inv]; exact ⟨fun e => p.symm.injective (Fin.ext e),fun e => by rw [e]⟩
  have jr (j) : pos R j = r ↔ j = v := by
    rw [inv]; exact ⟨fun e => p.symm.injective (Fin.ext e),fun e => by rw [e]⟩
  have inside (j : Vertex) : (Nat.blt s (pos R j) && Nat.blt (pos R j) r) =
      innerArc (edge q) i u v C bit j := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Nat.blt_eq,innerArc,bne_iff_ne]
    have e (a : edge q i j = true) (ju : j ≠ u) (jv : j ≠ v) :
        s < pos R j ∧ pos R j < r ↔ (C j == bit) = true := by
      rw [← hb j ⟨a,ju,jv⟩,inv]
      simp [s,r,between,Nat.blt_eq]
    constructor
    · intro m
      have a := (ord j).mpr (m.2.trans ltd)
      have ju := mt (js j).mpr m.1.ne'
      have jv := mt (jr j).mpr m.2.ne
      exact ⟨⟨⟨a,ju⟩,jv⟩,(e a ju jv).mp m⟩
    · rintro ⟨⟨⟨a,ju⟩,jv⟩,he⟩
      exact (e a ju jv).mpr he

  have near (j : Vertex) : ((j == i) || (Nat.ble s (pos R j) && Nat.ble (pos R j) r)) =
      ((j == i) || (j == u) || (j == v) || innerArc (edge q) i u v C bit j) := by
    rw [← inside]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Nat.blt_eq,Nat.ble_eq,
      ← js j,← jr j]
    by_cases e : j = i <;> simp [e]; omega
  refine ⟨s,r,le,ltd,non,?_⟩
  have eq : newEdge q n i R s r = detached (edge q) n i u v C bit := by
    funext a b
    simp only [newEdge,detached,near,inside]
  rw [eq]
  exact graphs bit

theorem convert_cut (link : Link (edge q) i d p)
    (inv : ∀ j, pos R j = (p.symm j).val) (cut : ActiveCut (edge q) i u v C)
    (graphs : ∀ c, Same (detached (edge q) n i u v C c) H) :
    ∃ s r, s+2 ≤ r ∧ r < d ∧ ¬(s=0 ∧ r+1=d) ∧ Same (newEdge q n i R s r) H := by
  have ne : (p.symm u).val ≠ (p.symm v).val := fun e => cut.2.2.1 (p.symm.injective (Fin.ext e))
  rcases lt_or_gt_of_ne ne with f|f
  · exact convert_in_order link inv cut f graphs
  · exact convert_in_order link inv (cut.swap (edge_sym q)) f
      (fun c => by rw [detached_swap]; exact graphs c)

end T17.Maps.Layers

