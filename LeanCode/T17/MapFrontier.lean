import T17.MapPropagation
import T17.MapSize
import T17.Labels

/-! A12 + C09 → the exact input used by C10.  The root supply and
    histogram statements are explicit hypotheses. -/

noncomputable section
open T17.Labels T17.Drawing T17.Counts Finset
open scoped RealInnerProductSpace Classical
namespace T17.Maps

def Realizes (Y : Config) (g : Graph) (p : Equiv.Perm Vertex) : Prop :=
  ∀ i j, i ≠ j → ((33:ℝ)/100 ≤ ⟪Y (p i),Y (p j)⟫ ↔ edge g i j = true)

def Arrives (Y : Config) (ts : List Graph) : Prop :=
  ∃ g ∈ ts, ∃ p, Realizes Y g p

def RootSupply (ts : List Graph) : Prop :=
  ∀ T : Atlas, T.Sphere → T.Pure → T.Envelope 6 → (∑ i, T.degree i) = 90 → ∃ p, Checked ts 6 T p

variable {E F : Type} {Y : Config} {M : Map E F}
variable {g : Graph} {p : Equiv.Perm Vertex} {ts : List Graph}

theorem Reads.realizes (h : Contacts Y M) (r : Reads h.atlas g p) : Realizes Y g p := by
  intro i j ij
  rw [r]
  change _ ↔ p j ∈ neighbors Y (p i)
  rw [mem_neighbors]
  simp [p.injective.ne ij.symm,gram, show (0.33:ℝ) = 33/100 by norm_num]

theorem Realizes.rename {t : Graph} (h : Realizes Y g p) (e : Iso g t) :
    ∃ q, Realizes Y t q := by
  obtain ⟨σ,hσ⟩ := e
  refine ⟨σ.symm.trans p,fun i j ne => ?_⟩
  simpa [Equiv.trans_apply,hσ] using (h _ _ (σ.symm.injective.ne ne))

theorem Arrives.forward (a : Arrives Y ts)
    (next : ∀ g ∈ ts, ∀ p, Realizes Y g p → Match (targets.map Row.graph) g) :
    forwarded Y := by
  obtain ⟨g,hg,p,hp⟩ := a
  obtain ⟨t,ht,iso⟩ := next g hg p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  exact ⟨r,hr,hp.rename iso⟩

theorem Reads.limits (h : Contacts Y M) (r : Reads h.atlas g p) (hd : Degrees Y) (i j : Vertex) :
    8 ≤ Rank.degree g i + Rank.degree g j ∧ Rank.degree g i + Rank.degree g j ≤ 12 ∧
    Rank.common g i j ≤ 6 := by
  rw [r.degree,r.degree,r.common]
  have h₁ : 4 ≤ (h.atlas.nbr (p i)).card := by
    change 4 ≤ h.atlas.degree (p i); rw [h.atlas_degree]; exact hd.lower _
  have h₂ : (h.atlas.nbr (p i)).card ≤ 6 := by
    change h.atlas.degree (p i) ≤ 6; rw [h.atlas_degree]; exact hd.upper _
  exact ⟨Nat.add_le_add h₁ (show 4 ≤ h.atlas.degree (p j) by rw [h.atlas_degree]; exact hd.lower _),
    Nat.add_le_add h₂ (show h.atlas.degree (p j) ≤ 6 by rw [h.atlas_degree]; exact hd.upper _),
    (card_le_card inter_subset_left).trans h₂⟩

theorem Reads.three (h : Contacts Y M) (r : Reads h.atlas g p)
    (hc : ∀ u v, u ≠ v → ∀ i j, (i ≠ u ∧ i ≠ v) → (j ≠ u ∧ j ≠ v) → AvoidPair Y u v i j) :
    Three g := by
  intro u v ne i j hi hj
  have lift {a b} (e : PairEdge Y (p u) (p v) a b) :
      EdgePair g u v (p.symm a) (p.symm b) := by
    have ha (a x) (f : a ≠ p x) : p.symm a ≠ x := fun q => f (by rw [← q,p.apply_symm_apply])
    exact ⟨⟨ha _ _ e.1.1,ha _ _ e.1.2⟩,⟨ha _ _ e.2.1.1,ha _ _ e.2.1.2⟩,
      (r _ _).mpr (by rw [p.apply_symm_apply,p.apply_symm_apply]; exact e.2.2)⟩
  have path {a b} (z : AvoidPair Y (p u) (p v) a b) :
      Relation.ReflTransGen (EdgePair g u v) (p.symm a) (p.symm b) := by
    induction z with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (lift e)
  simpa using path (hc _ _ (p.injective.ne ne) (p i) (p j)
    ⟨p.injective.ne hi.1,p.injective.ne hi.2⟩ ⟨p.injective.ne hj.1,p.injective.ne hj.2⟩)

variable [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

theorem frontier (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (hc : FourConnected Y)
    (roots : RootSupply ts) (hu : energy Y < U)
    (hist : ∀ g p, Realizes Y g p → Hist (Y ∘ p) g) : Arrives Y ts := by
  obtain ⟨T,k,hT,pure,env,hk,path⟩ := h.completed hd K hr fac
  obtain ⟨σ,hs⟩ := roots T hT pure env (h.root_degree_sum hd K hr fac path pure hT)
  have hs' : Checked ts (6-k+k) T σ := by rw [Nat.sub_add_cancel hk]; exact hs
  obtain ⟨q,read,res⟩ := (Checked.descend path (h.envelope hd K hr _) hs').terminal
  have ht := read.three h (fun u v e i j => three_connected h hd K hr fac hc u v e)
  have hg := read.realizes h
  have hsmall (i : Vertex) : Rank.degree q i ≤ 6 := by
    rw [read.degree,h.atlas_degree]; exact hd.upper _
  have he : energy (Y ∘ σ) < U :=
    (energy_congruent (show congruent (Y ∘ σ) Y from ⟨1,σ,fun _ => rfl⟩)).trans_lt hu
  obtain ⟨t,mem,iso⟩ := res.lookup hsmall ht he (hist _ _ hg)
  exact ⟨t,mem,hg.rename iso⟩

end T17.Maps
#print axioms T17.Maps.frontier

