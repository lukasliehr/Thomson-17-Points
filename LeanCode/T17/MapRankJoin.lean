import T17.MapCAPLink
import T17.RankFrontier

/-! Consume the three checked shared inequalities at exactly the
    contact and labeling conditions of C09. -/

noncomputable section
open T17.Labels T17.Drawing T17.Counts
namespace T17.Maps

variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
variable {Y : Config} {M : Map E F} {ts : List Graph}

omit [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] in
theorem shared_checked (hw : Rank.Checked) (h : Contacts Y M) (reg : h.atlas.Regular)
    (ha : admissible Y) (hs : stationary Y) (hd : Degrees Y)
    (hcap : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (hg : Rank.shortGap Y) :
    Shared Y := by
  intro q p hr _ _ s mem
  obtain ⟨_,h₃,h₅,h₆⟩ := Rank.histogram_all hw ha hs hcap hd (common_le h reg) hg hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact h₃
  · exact h₅
  · exact h₆

theorem rank_to_labels (hw : Rank.Checked) (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (hc : FourConnected Y)
    (ha : admissible Y) (hu : energy Y < U) (hs : stationary Y)
    (hcap : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (hg : Rank.shortGap Y)
    (gen : Generated) (walk : Walked ts) (next : Survives Y ts) : forwarded Y :=
  to_labels h hd K hr fac hc ha hu hcap hg
    (shared_checked hw h (h.regular hd K hr fac) ha hs hd hcap hg) gen walk next

theorem rank_to_labels_full (hw : Rank.Checked) (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (hc : FourConnected Y)
    (ha : admissible Y) (hu : energy Y < U) (hs : stationary Y)
    (hfull : Fintype.card E = 45)
    (hcap : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (hg : Rank.shortGap Y)
    (gen : Generated) (next : Survives Y front0) : forwarded Y :=
  to_labels_full h hd K hr fac hc ha hu hfull hcap hg
    (shared_checked hw h (h.regular hd K hr fac) ha hs hd hcap hg) gen next

/-- A concrete graph at this exact frontier index cannot realize a
    stationary configuration below the energy ceiling. -/
theorem remove_record10 (hw : Rank.Checked) (ha : admissible Y) (hs : stationary Y)
    (hu : energy Y < U) (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hd : Degrees Y) (hl : Rank.commonLimit Y) (hg : Rank.shortGap Y)
    {g : Graph} (idx : front0[10]? = some g)
    {p : Equiv.Perm Vertex} (hr : Realizes Y g p) : False := by
  have eq : g = Rank.graph0_10 := Option.some.inj (idx.symm.trans record10)
  subst g
  have hy : admissible (Y ∘ p) := ⟨ha.1.comp p.injective, fun _ => ha.2 _⟩
  have e := Rank.histogram_all hw ha hs hc hd hl hg hr
  have h10 := Rank.rank0_10 hy (fun _ _ lt => (e.1 _ _ lt).2.2) e.2.1
  have et : energy (Y ∘ p) = energy Y :=
    energy_congruent (show congruent (Y ∘ p) Y from ⟨1,p,fun _ => rfl⟩)
  exact (not_lt.mpr hu.le) (h10.trans_eq et)

end T17.Maps
#print axioms T17.Maps.rank_to_labels
#print axioms T17.Maps.remove_record10

