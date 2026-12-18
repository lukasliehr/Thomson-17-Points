import T17.MapFrontier
import T17.RankDomains

/-! The degree and common-neighbor premises of C09 follow from
    the same drawing used for the reverse deletion proof. -/

noncomputable section
open T17.Labels T17.Drawing T17.Counts Finset
open scoped RealInnerProductSpace Classical
namespace T17.Maps

variable {E F : Type} {Y : Config} {M : Map E F}
variable {g : Graph} {p : Equiv.Perm Vertex}

theorem common_le (h : Contacts Y M) (reg : h.atlas.Regular) :
    Rank.commonLimit Y := by
  intro x y hx
  let A := h.atlas
  have sub : neighbors Y x ∩ neighbors Y y ⊆ {A.turn x y,A.turn y x} := by
    intro i hi
    obtain ⟨a,b⟩ := mem_inter.mp hi
    rcases reg.clique x y i hx b (reg.rev a) with t|t
    · exact mem_insert.mpr (Or.inl t.a.next.symm)
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr t.b.next.symm))
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

theorem Realizes.reads (hy : Realizes Y g p) (h : Contacts Y M) : Reads h.atlas g p := by
  intro i j
  change edge g i j = true ↔ p j ∈ neighbors Y (p i)
  by_cases e : i = j
  · simp [e,Rank.edge_diag,mem_neighbors]
  · rw [← hy i j e,mem_neighbors]
    simp [p.injective.ne (Ne.symm e),gram,show (0.33:ℝ) = 33/100 by norm_num]

theorem atlas_nbr (h : Contacts Y M) (i : Label) : h.atlas.nbr i = neighbors Y i := by
  ext j
  rw [Atlas.mem_nbr]
  rfl

theorem Realizes.counts (hy : Realizes Y g p) (h : Contacts Y M)
    (reg : h.atlas.Regular) (hd : Degrees Y) : Rank.ValidCounts g := by
  have rd := hy.reads h
  refine ⟨fun i => ?_,fun i j _ e => ?_⟩
  · rw [rd.degree,h.atlas_degree]; exact ⟨hd.lower _,hd.upper _⟩
  · rw [rd.common,atlas_nbr,atlas_nbr]
    exact common_le h reg _ _ ((rd i j).mp e)

theorem Realizes.legal (hy : Realizes Y g p) (h : Contacts Y M)
    (reg : h.atlas.Regular) (hd : Degrees Y) (ha : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (hg : Rank.shortGap Y) :
    Rank.Shares.legal (Y ∘ p) (Rank.pairType g) := by
  have c : Rank.contactGraph (Y ∘ p) g := hy
  have rd := hy.reads h
  have a := admissible_congruent (show congruent (Y ∘ p) Y from ⟨1,p,fun _ => rfl⟩) ha
  refine Rank.legal_of_gap a c (fun i j ne => hc _ _ (p.injective.ne ne)) ?_ (hy.counts h reg hd)
  intro i j ne hz
  rw [← c.common,rd.common,atlas_nbr,atlas_nbr] at hz
  exact hg _ _ (p.injective.ne ne) hz

def Shared (Y : Config) : Prop :=
  ∀ g p, Realizes Y g p → Rank.ValidCounts g →
    Rank.Shares.legal (Y ∘ p) (Rank.pairType g) →
    ∀ s ∈ [Rank.h3,Rank.h5,Rank.h6], s.histogram (Y ∘ p) (Rank.pairType g)

theorem hist_of_drawing (h : Contacts Y M) (reg : h.atlas.Regular)
    (hd : Degrees Y) (ha : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (hg : Rank.shortGap Y) (hs : Shared Y)
    (g : Graph) (p : Equiv.Perm Vertex) (hy : Realizes Y g p) : Hist (Y ∘ p) g :=
  have legal := hy.legal h reg hd ha hc hg
  have hh := hs _ _ hy (hy.counts h reg hd) legal
  ⟨legal,hh _ (by simp),hh _ (by simp),hh _ (by simp)⟩

end T17.Maps
#print axioms T17.Maps.hist_of_drawing

