import T17.MapWalkBlocks
import T17.MapConnectedJoin

/-! Localize the remaining C09 terminal comparison to the unchecked or
positively marked entries. No filter evaluation is assumed here. -/
noncomputable section
open T17.Drawing T17.Counts T17.Labels
namespace T17.Maps.Walk

structure Chapter where
  block : HighBlock
  marks : List ℕ
  verified : Served block marks

def Pruned (g : Graph) := Root g ∧ impossible g = false

def Surviving (l : List Chapter) (g : Graph) : Prop :=
  viable0.contains g ∨ (∃ a ∈ l, Allows a.block a.marks g) ∨
    ∃ b ∈ highBlocks, b ∉ l.map Chapter.block ∧ b.contains g

theorem Pruned.inside {g} (h : Pruned g) (l : List Chapter) : Surviving l g := by
  rcases h.1 with e | ⟨b,hb,e⟩
  · exact Or.inl e
  · by_cases hm : b ∈ l.map Chapter.block
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact Or.inr (Or.inl ⟨a,ha,confined a.verified e h.2⟩)
    · exact Or.inr (Or.inr ⟨b,hb,hm,e⟩)

/-- A transfer test for any chosen list of graph representatives. -/
def Reaches (roots : Graph → Prop) (ts : List Graph) :=
  ∀ g, roots g → ∀ T p, Reads T g p → ∀ (A : Atlas) k, k ≤ 6 → T.Reverse A k →
    A.Envelope 0 → ∃ q, Reads A q p ∧ Resolved ts q

theorem Reaches.reduce {ts : List Graph} {l : List Chapter}
    (h : Reaches (Surviving l) ts) : Reaches Root ts :=
  fun g hg T p hr A k hk path he =>
    h g (Pruned.inside ⟨hg,possible hr he path hk⟩ l) T p hr A k hk path he

theorem Reaches.unprune {ts} (h : Reaches Pruned ts) : Reaches Root ts :=
  fun g hg T p hr A k hk path he => h g ⟨hg,possible hr he path hk⟩ T p hr A k hk path he

theorem Reaches.old {ts : List Graph} (h : LocalWalks ts) : Reaches Root ts := by
  intro g hg T p hr A k hk path he
  obtain ⟨subset,sub,t,ok⟩ := h g hg
  have ct : Checked subset (6-k+k) T p := by
    rw [Nat.sub_add_cancel hk]
    exact ⟨g,[],t,hr,by simp [Records],ok⟩
  have en : A.Envelope (6 - k) := by
    refine ⟨fun i => (he.1 i).trans ?_,he.2.1,he.2.2.trans ?_⟩ <;> omega
  obtain ⟨q,r,res⟩ := (ct.descend path en).terminal
  exact ⟨q,r,res.enlarge sub⟩

variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
variable {Y : Config} {M : Map E F}

theorem connected (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (hc : FourConnected Y)
    (ha : admissible Y) (hu : energy Y < U) (hs : stationary Y)
    (hcap : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (hg : Rank.shortGap Y)
    (gen : GeneratedConnected) (walk : Reaches Pruned allFront) : Arrives Y allFront := by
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
  have hist := Rank.histograms ha hs hcap hd (common_le h (h.regular hd K hr fac)) hg hy
  obtain ⟨key,m,iso⟩ := res.lookup small ht he hist
  exact ⟨key,m,hy.rename iso⟩

theorem ordered (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (hc : FourConnected Y)
    (ha : admissible Y) (hu : energy Y < U) (hs : stationary Y)
    (hcap : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (hg : Rank.shortGap Y)
    (gen : GeneratedConnected) (walk : Reaches Pruned allFront) (h10 : Survives Y allFront) :
    forwarded Y := (connected h hd K hr fac hc ha hu hs hcap hg gen walk).forward h10

end T17.Maps.Walk

#print axioms T17.Maps.Walk.ordered
