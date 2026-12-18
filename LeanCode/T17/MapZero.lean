import T17.MapRankJoin
import T17.RankScreen0
import T17.Screen5Zero

/-! Full contact case through the first two C10 screens. -/
noncomputable section
open T17.Labels T17.Drawing T17.Counts
namespace T17.Maps
variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
variable {Y : Config} {M : Map E F}

theorem full_top (hw : Rank.Checked) (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (hc : FourConnected Y)
    (ha : admissible Y) (hu : energy Y < U) (hs : stationary Y)
    (hfull : Fintype.card E = 45)
    (hcap : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (hg : Rank.shortGap Y)
    (gen : Generated)
    (pass : ∀ g p, Realizes Y g p → Screen5.Pass (Y ∘ p) g) : Arrives Y Screen5.D0.top := by
  have hist : ∀ g p, Realizes Y g p → Hist (Y ∘ p) g :=
    fun _ _ hq => Rank.histogram_all hw ha hs hcap hd (common_le h (h.regular hd K hr fac)) hg hq
  obtain ⟨q,hq,p,hp⟩ := saturated h hd K hr fac hc gen hfull hu hist
  have a : admissible (Y ∘ p) := ⟨ha.1.comp p.injective,fun _ => ha.2 _⟩
  have e : energy (Y ∘ p) < U :=
    (energy_congruent (show congruent (Y ∘ p) Y from ⟨1,p,fun _ => rfl⟩)).trans_lt hu
  have keep := Rank.Screen0.survivors hq a e (hist _ _ hp)
  exact ⟨q,Screen5.D0.survivors keep a e.le (pass _ _ hp),p,hp⟩

end T17.Maps
#print axioms T17.Maps.full_top

