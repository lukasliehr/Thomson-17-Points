import T17.MapWalkBy
import T17.MapDomain
import T17.MapWalkRemainder

/-! Direct family comparisons can eliminate graphs without a reference to
the archive. The remaining target list alone is handed to the rank stage. -/
noncomputable section
open T17.Drawing T17.Counts T17.Labels
namespace T17.Maps.Walk

variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
variable {Y : Config} {M : Map E F} {ts us : List Graph}

theorem Shortcut.refute {q : Graph} {p : Equiv.Perm Vertex} (h : Shortcut q)
    (hy : Realizes Y q p) (ha : admissible Y) (hu : energy Y < U)
    (hv : Rank.ValidCounts q)
    (pass : ∀ g p, Realizes Y g p → Screen5.Pass (Y ∘ p) g) : False :=
  have he : energy (Y ∘ p) < U :=
    (energy_congruent (show congruent (Y ∘ p) Y from ⟨1,p,fun _ => rfl⟩)).trans_lt hu
  h hv _ ⟨ha.1.comp p.injective,fun _ => ha.2 _⟩ he.le (pass q p hy)

theorem connectedBy (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (hc : FourConnected Y)
    (ha : admissible Y) (hu : energy Y < U) (hs : stationary Y)
    (hcap : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (hg : Rank.shortGap Y)
    (gen : GeneratedConnected) (walk : ReachesBy Pruned ts)
    (pass : ∀ g p, Realizes Y g p → Screen5.Pass (Y ∘ p) g) : Arrives Y ts := by
  obtain ⟨T,k,hT,pure,env,hk,path⟩ := h.completed hd K hr fac
  have weight := h.root_degree_sum hd K hr fac path pure hT
  obtain ⟨g,p,hg',r⟩ := gen T hT pure env weight
    (connected_completion h hd K hr hT.toRegular path)
  have en := h.envelope hd K hr 0
  obtain ⟨q,read,res⟩ := walk g ⟨hg',possible r en path hk⟩ T p r _ k hk path en
  have ht := read.three h (fun u v e i j => three_connected h hd K hr fac hc u v e)
  have hy := read.realizes h
  have small (i) : Rank.degree q i ≤ 6 := by rw [read.degree,h.atlas_degree]; exact hd.upper _
  have he : energy (Y ∘ p) < U :=
    (energy_congruent (show congruent (Y ∘ p) Y from ⟨1,p,fun _ => rfl⟩)).trans_lt hu
  have reg := h.regular hd K hr fac
  have hist := Rank.histograms ha hs hcap hd (common_le h reg) hg hy
  rcases res with res|s
  · obtain ⟨key,m,iso⟩ := res.lookup small ht he hist
    exact ⟨key,m,hy.rename iso⟩
  · exact False.elim (s.refute hy ha hu (hy.counts h reg hd) pass)

theorem orderedBy (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (hc : FourConnected Y)
    (ha : admissible Y) (hu : energy Y < U) (hs : stationary Y)
    (hcap : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (hg : Rank.shortGap Y)
    (gen : GeneratedConnected) (walk : ReachesBy Pruned ts)
    (pass : ∀ g p, Realizes Y g p → Screen5.Pass (Y ∘ p) g) (h10 : Survives Y ts) :
    forwarded Y := (connectedBy h hd K hr fac hc ha hu hs hcap hg gen walk pass).forward h10

theorem survives_of_compare (h : Contacts Y M) (hd : Degrees Y) (reg : h.atlas.Regular)
    (ha : admissible Y) (hu : energy Y < U)
    (pass : ∀ g p, Realizes Y g p → Screen5.Pass (Y ∘ p) g)
    (red : ∀ t ∈ ts, t ∈ us ∨ Shortcut t) (keep : Survives Y us) : Survives Y ts := by
  intro g hg p hy
  rcases red g hg with m|s
  · exact keep g m p hy
  · exact False.elim (s.refute hy ha hu (hy.counts h reg hd) pass)

theorem Gap.transferBy {gs rs : List Graph} (h : Gap gs rs)
    (r : ReachesBy (fun g => g ∈ rs) allFront) :
    ReachesBy (fun g => g ∈ gs) allFront :=
  fun g hg => (h g hg).elim (r g) Covered.byFront

end T17.Maps.Walk
#print axioms T17.Maps.Walk.orderedBy
