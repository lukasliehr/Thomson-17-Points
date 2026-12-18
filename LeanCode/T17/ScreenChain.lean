import T17.Reduction
import T17.ScreenDomainPass
import T17.LabelsSeparation
import T17.MapBatchJoin
import T17.Valence
import T17.Screen5Link
import T17.DrawContact

/-! C09–C10. Every predicate uses exact graph6 payloads. A rejection
transfers from any graph labelling to the competitor by energy invariance. -/
namespace T17
open Labels Drawing
open scoped RealInnerProductSpace

structure GeometricInputs : Prop where
  anchors : Anchors.Local.Ordered

theorem Survivor.degrees {Y : Config} (h : Survivor Y) : Counts.Degrees Y :=
  Counts.valid_degrees (C05 h.minimum.1 h.stat h.cap) h.ceiling

theorem Survivor.reduced {Y : Config} (h : Survivor Y) (m : ContactMap Y) :
    Counts.Reduced (stats m.contact h.degrees m.K) :=
  Counts.reduce h.ceiling h.degrees _ (C06 h.minimum.1 h.stat h.cap m.contact h.degrees m.K m.facial)

theorem GeometricInputs.upper (a : GeometricInputs) (Y : Config) (h : Survivor Y)
    (s : ℕ) (hy : realizes Y s) : Pilot.Upper Y s :=
  let ⟨m,ho⟩ := contact_ordered Y h
  Screen5.pilot_of_contacts h.minimum.1 h.stat h.ceiling.le h.cap Labels.gap_polynomials.left.both
    a.anchors.unordered
    (Screen5.geometry_of_map m.contact h.degrees m.K (h.reduced m) m.facial ho h.cap) hy

theorem GeometricInputs.gap_bound (_a : GeometricInputs) {Y : Config} (h : Survivor Y) :
    Rank.shortGap Y :=
  Screen5.short_gap h.minimum.1 h.stat h.ceiling.le h.cap Labels.gap_polynomials.left.both

theorem GeometricInputs.pass (a : GeometricInputs) {Y : Config} (h : Survivor Y)
    {g p} (hx : Maps.Realizes Y g p) : Screen5.Pass (Y ∘ p) g :=
  let ⟨m,ho⟩ := contact_ordered Y h
  Screen5.pass_of_map m.contact h.degrees m.K (h.reduced m) m.facial ho
    h.minimum.1 h.stat h.ceiling.le h.cap Labels.gap_polynomials.left.both a.anchors.unordered hx

theorem GeometricInputs.hist (a : GeometricInputs) {Y : Config} (h : Survivor Y)
    {g p} (hx : Maps.Realizes Y g p) : Maps.Hist (Y ∘ p) g :=
  let ⟨m,_⟩ := contact_ordered Y h
  Rank.histograms h.minimum.1 h.stat h.cap h.degrees
    (Maps.common_le m.contact (m.contact.regular h.degrees m.K (h.reduced m) m.facial))
    (a.gap_bound h) hx

namespace Screen5
open Maps

def RankPass (a b : List (ℕ × ℕ)) : Prop :=
  ∀ q ∈ keysOf a, ∀ Y, admissible Y → energy Y < U → Hist Y q → q ∈ keysOf b

def TreesPass (c : List (ℕ × ℕ)) : Prop :=
  ∀ q ∈ keysOf c, ∀ Y, admissible Y → energy Y < U → Pass Y q →
    Match (targets.map Row.graph) q

theorem rankZero : RankPass Keys0.before Keys0.after := fun _ h _ ha hu hh =>
  keep0_eq ▸ Rank.Screen0.survivors (front0_eq.symm ▸ h) ha hu hh

theorem boxZero : Link Keys0.after (keysOf Keys0.finalRows) :=
  fun {_} h {_} ha hu hp =>
    top0_eq ▸ D0.survivors (keep0_eq.symm ▸ h) ha hu hp

end Screen5
end T17

