import T17.RankComplete
import T17.MapKeys
import T17.MapStack

/-! Leaf batches only need to cite a small local sublist of the graph6
    archive.  This avoids traversing the full list for a target lookup. -/
noncomputable section
open T17.Drawing T17.Counts T17.Labels
namespace T17.Maps

def LocalWalks (ts : List Graph) :=
  ∀ g, Root g → ∃ subset : List Graph, subset ⊆ ts ∧ ∃ t, check subset 6 g [] t = true

theorem Walked.localize {ts} (h : Walked ts) : LocalWalks ts :=
  fun g hg => ⟨ts,List.Subset.refl _,h g hg⟩

theorem Match.enlarge {ts us : List Graph} {g : Graph} (h : Match ts g) (sub : ts ⊆ us) :
    Match us g := let ⟨q,hq,i⟩ := h; ⟨q,sub hq,i⟩

theorem Resolved.enlarge {ts us : List Graph} {g : Graph} (h : Resolved ts g) (sub : ts ⊆ us) :
    Resolved us g :=
  h.imp_right (fun e => e.imp_right (fun t => t.imp_right (fun k => k.enlarge sub)))

variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
variable {Y : Config} {M : Map E F}

/-- Uniform C09 route to the explicit 2,399,639-entry list. -/
theorem arrive_all (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (hc : FourConnected Y)
    (ha : admissible Y) (hu : energy Y < U) (hs : stationary Y)
    (hcap : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (hg : Rank.shortGap Y)
    (gen : Generated) (walk : LocalWalks allFront) : Arrives Y allFront := by
  obtain ⟨T,k,hT,pure,env,hk,path⟩ := h.completed hd K hr fac
  have weight := h.root_degree_sum hd K hr fac path pure hT
  obtain ⟨g,p,hg',r⟩ := gen T hT pure env weight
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
theorem ordered (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (hc : FourConnected Y)
    (ha : admissible Y) (hu : energy Y < U) (hs : stationary Y)
    (hcap : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (hg : Rank.shortGap Y)
    (gen : Generated) (walk : LocalWalks allFront) (h10 : Survives Y allFront) :
    forwarded Y := (arrive_all h hd K hr fac hc ha hu hs hcap hg gen walk).forward h10

theorem top_forty_five (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (hc : FourConnected Y)
    (ha : admissible Y) (hu : energy Y < U) (hs : stationary Y)
    (hfull : Fintype.card E = 45)
    (hcap : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (hg : Rank.shortGap Y)
    (gen : Generated)
    (pass : ∀ g p, Realizes Y g p → Screen5.Pass (Y ∘ p) g) : Arrives Y Screen5.D0.top :=
  full_top Rank.checked h hd K hr fac hc ha hu hs hfull hcap hg gen pass

end T17.Maps
#print axioms T17.Maps.top_forty_five
#print axioms T17.Maps.ordered

