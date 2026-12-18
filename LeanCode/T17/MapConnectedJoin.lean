import T17.MapConnected

/-! Strong form which restricts generation to connected sphere maps. -/
noncomputable section
open T17.Drawing T17.Counts T17.Labels
namespace T17.Maps

variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
variable {Y : Config} {M : Map E F}

/-- Uniform C09 route to the explicit 2,399,639-entry list. -/
theorem connected_all (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (hc : FourConnected Y)
    (ha : admissible Y) (hu : energy Y < U) (hs : stationary Y)
    (hcap : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (hg : Rank.shortGap Y)
    (gen : GeneratedConnected) (walk : LocalWalks allFront) : Arrives Y allFront := by
  obtain ⟨T,k,hT,pure,env,hk,path⟩ := h.completed hd K hr fac
  have weight := h.root_degree_sum hd K hr fac path pure hT
  obtain ⟨g,p,hg',r⟩ := gen T hT pure env weight
    (connected_completion h hd K hr hT.toRegular path)
  obtain ⟨subset,sub,t,ok⟩ := walk g hg'
  have ct : Checked subset (6-k+k) T p := by
    rw [Nat.sub_add_cancel hk]
    exact ⟨g,[],t,r,by simp [Records],ok⟩
  obtain ⟨q,read,res⟩ := (ct.descend path (h.envelope hd K hr _)).terminal
  have ht := read.three h (fun u v e i j => three_connected h hd K hr fac hc u v e)
  have hy := read.realizes h
  have small (i) : Rank.degree q i ≤ 6 := by rw [read.degree,h.atlas_degree]; exact hd.upper _
  have he : energy (Y ∘ p) < U :=
    (energy_congruent (show congruent (Y ∘ p) Y from ⟨1,p,fun _ => rfl⟩)).trans_lt hu
  have hist := Rank.histograms ha hs hcap hd (common_le h (h.regular hd K hr fac)) hg hy
  obtain ⟨key,m,iso⟩ := (res.enlarge sub).lookup small ht he hist
  exact ⟨key,m,hy.rename iso⟩

/-- Exact remaining hypotheses, now naming the explicit frontier. -/
theorem connected_ordered (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (hc : FourConnected Y)
    (ha : admissible Y) (hu : energy Y < U) (hs : stationary Y)
    (hcap : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (hg : Rank.shortGap Y)
    (gen : GeneratedConnected) (walk : LocalWalks allFront) (h10 : Survives Y allFront) :
    forwarded Y := (connected_all h hd K hr fac hc ha hu hs hcap hg gen walk).forward h10


theorem connected_full_top (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (hc : FourConnected Y)
    (ha : admissible Y) (hu : energy Y < U) (hs : stationary Y)
    (hfull : Fintype.card E = 45)
    (hcap : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (hg : Rank.shortGap Y)
    (gen : GeneratedConnected)
    (pass : ∀ g p, Realizes Y g p → Screen5.Pass (Y ∘ p) g) : Arrives Y Screen5.D0.top := by
  have q := quad_count h hd K hr
  have count := h.pending_count hd K hr fac
  have emp : h.atlas.pending = ∅ := Finset.card_eq_zero.mp (by omega)
  have sphere := h.sphere hd K hr fac
  have pure : h.atlas.Pure := by
    intro a b e
    exact (sphere.short a b e).resolve_right (fun t => by
      have x := Atlas.mem_pending.mpr t
      simp [emp] at x)
  have hm : ∑ i, h.atlas.degree i = 90 := by
    simp_rw [h.atlas_degree]
    change sumDeg Y = 90
    rw [h.twice,hfull]
  obtain ⟨g,p,hg',r⟩ := gen h.atlas sphere pure (h.envelope hd K hr _) hm
    (connected_completion h hd K hr sphere.toRegular .start)
  have ht := r.three h (fun u v e i j => three_connected h hd K hr fac hc u v e)
  have hy := r.realizes h
  have sm (i) : Rank.degree g i ≤ 6 := by rw [r.degree,h.atlas_degree]; exact hd.upper _
  have he (p : Equiv.Perm Vertex) : energy (Y ∘ p) < U :=
    (energy_congruent (show congruent (Y ∘ p) Y from ⟨1,p,fun _ => rfl⟩)).trans_lt hu
  have hist : ∀ g p, Realizes Y g p → Hist (Y ∘ p) g :=
    fun _ _ hr => Rank.histograms ha hs hcap hd (common_le h sphere.toRegular) hg hr
  obtain ⟨t,m,iso⟩ := initial_transfer hg' sm ht (he p) (hist _ _ hy)
  obtain ⟨f,hf⟩ := hy.rename iso
  have a : admissible (Y ∘ f) := ⟨ha.1.comp f.injective,fun _ => ha.2 _⟩
  have keep := Rank.Screen0.survivors m a (he f) (hist _ _ hf)
  exact ⟨t,Screen5.D0.survivors keep a (he f).le (pass _ _ hf),f,hf⟩

end T17.Maps
#print axioms T17.Maps.connected_ordered
#print axioms T17.Maps.connected_full_top

