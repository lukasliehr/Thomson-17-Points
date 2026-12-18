import T17.MapRoots
import T17.MapPilot
import T17.MapPricePilot
import T17.MapFrontier
import T17.RankExample

/-! Concrete certificates and the remaining uniform C09 interface. -/
noncomputable section
open T17.Labels T17.Drawing T17.Counts
namespace T17.Maps

set_option maxRecDepth 10000

/-- The generation lemma needed before starting the reverse traversal. -/
def Generated : Prop :=
  ∀ T : Atlas, T.Sphere → T.Pure → T.Envelope 6 → (∑ i, T.degree i) = 90 →
    ∃ g p, Root g ∧ Reads T g p

def Walked (ts : List Graph) : Prop :=
  ∀ g, Root g → ∃ t, check ts 6 g [] t = true

theorem rootSupply {ts : List Graph} (gen : Generated) (walk : Walked ts) : RootSupply ts := by
  intro T hs hp he hm
  obtain ⟨g,p,hg,hr⟩ := gen T hs hp he hm
  obtain ⟨t,ht⟩ := walk g hg
  exact ⟨p,g,[],t,hr,by simp [Records],ht⟩

theorem pilot_source : Root pilot := by
  refine Or.inr ⟨high0,?_,rows0[0]'(by decide),?_,3,by decide,?_⟩
  · exact List.mem_of_getElem? (i := 0) (by rfl)
  · exact List.mem_of_getElem? (i := 0) (by rfl)
  · decide +kernel

theorem pricePilot_source : Root pricePilot := by
  refine Or.inr ⟨high13,?_,rows13[4]'(by decide),?_,76,by decide,?_⟩
  · exact List.mem_of_getElem? (i := 13) (by rfl)
  · exact List.mem_of_getElem? (i := 4) (by rfl)
  · decide +kernel

/-- One actual price exclusion in C10 uses the same index as the
    frontier in C09. -/
theorem record10 : front0[10]? = some Rank.graph0_10 := by decide +kernel

theorem no_path {k : ℕ} {A T : Atlas} {q : Graph} {p : Equiv.Perm Vertex} {t : Proof}
    (path : T.Reverse A k) (env : A.Envelope 0) (read : Reads T q p)
    (ck : check [] k q [] t = true) {Y : Config} (hu : energy Y < U)
    (hist : ∀ g, Reads A g p → Hist Y g) (conn : ∀ g, Reads A g p → Three g) : False := by
  obtain ⟨g,hr,hs⟩ := cap_reverse (ts := []) (t := t) (n := 0) (by simpa only [zero_add] using ck) read path env
  have lt (i) : Rank.degree g i ≤ 6 := by rw [hr.degree]; exact env.1 _
  obtain ⟨_,h,_⟩ := hs.lookup lt (conn _ hr) hu (hist _ hr)
  exact List.not_mem_nil h

theorem pilot_closed {k : ℕ} {A T : Atlas} {p : Equiv.Perm Vertex}
    (path : T.Reverse A k) (hk : k ≤ 6) (env : A.Envelope (6-k))
    (read : Reads T pilot p) :
    ∃ g, Reads A g p ∧ Resolved [] g :=
  cap_reverse (t := pilotProof) (n := 6-k) (by rw [Nat.sub_add_cancel hk]; exact pilotChecked)
    read path env

theorem pricePilot_closed {A T : Atlas} {p : Equiv.Perm Vertex}
    (path : T.Reverse A 1) (env : A.Envelope 0)
    (read : Reads T pricePilot p) {Y : Config} (hu : energy Y < U)
    (hist : ∀ g, Reads A g p → Hist Y g) (conn : ∀ g, Reads A g p → Three g) : False :=
  no_path path env read pricePilotChecked hu hist conn

variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
variable {Y : Config} {M : Map E F}

/-- At 45 edges the completed map already is the root.  Only generation
    remains in C09 here, since the entire depth-zero test is checked. -/
theorem saturated (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (hc : FourConnected Y)
    (gen : Generated) (full : Fintype.card E = 45)
    (hu : energy Y < U) (hist : ∀ g p, Realizes Y g p → Hist (Y ∘ p) g) :
    Arrives Y front0 := by
  have q := quad_count h hd K hr
  have count := h.pending_count hd K hr fac
  have emp : h.atlas.pending = ∅ := Finset.card_eq_zero.mp (by omega)
  have hs := h.sphere hd K hr fac
  have pure : h.atlas.Pure := by
    intro a b e
    exact (hs.short a b e).resolve_right (fun t => by
      have x := Atlas.mem_pending.mpr t
      simp [emp] at x)
  have hm : ∑ i, h.atlas.degree i = 90 := by
    simp_rw [h.atlas_degree]
    change sumDeg Y = 90
    rw [h.twice,full]
  obtain ⟨g,p,hg,read⟩ := gen h.atlas hs pure (h.envelope hd K hr _) hm
  have ht := read.three h (fun u v e i j => three_connected h hd K hr fac hc u v e)
  have hy := read.realizes h
  have small (i) : Rank.degree g i ≤ 6 := by
    rw [read.degree,h.atlas_degree]; exact hd.upper _
  have he : energy (Y ∘ p) < U :=
    (energy_congruent (show congruent (Y ∘ p) Y from ⟨1,p,fun _ => rfl⟩)).trans_lt hu
  obtain ⟨t,m,iso⟩ := initial_transfer hg small ht he (hist _ _ hy)
  exact ⟨t,m,hy.rename iso⟩

end T17.Maps
#print axioms T17.Maps.saturated
#print axioms T17.Maps.pilot_closed
#print axioms T17.Maps.pricePilot_closed

