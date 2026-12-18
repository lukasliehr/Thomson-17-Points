import T17.LinksPropagation
import T17.AngleContract

/-! C12 and A17. Every recorded incidence uses one of the four checked tables.
The only geometric premises are the grids, the radial caps and the angular
laws for the actual point. -/
namespace T17.Links
open T17.Labels
noncomputable section

theorem consistent : Consistent := @Angle.contract

theorem incidence_origin {a : Incidence} (ha : a ∈ incidences) :
    ∃ f ∈ fans, ∃ k : Fin 3, a = f.inc k :=
  (List.mem_flatMap.mp ha).elim fun f ⟨hf,hm⟩ =>
    have he : a = f.first ∨ a = f.second ∨ a = f.third := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hm
    ⟨f, hf, he.elim (fun h => ⟨0,h⟩) (fun h => h.elim (fun h => ⟨1,h⟩) (fun h => ⟨2,h⟩))⟩

theorem checked_spans {a : Incidence} (ha : a ∈ incidences) :
    a.leftSpan < 2 ∧ a.rightSpan < 2 ∧ a.oppSpan = 2 :=
  (incidence_origin ha).elim fun _ ⟨hf,k,hk⟩ =>
    (graph_exists hf).elim fun _ ⟨hr,hg⟩ =>
      hk.symm ▸ span_ids (checked_incidence (valid_fan hr hf hg.symm) k)

theorem contract_all {a : Incidence} (ha : a ∈ incidences)
    {i j k : Nat} {p q t : ℝ} (hi : i < 32) (hj : j < 32) (hk : k < 32)
    (hp : p ≤ Angle.upper a.leftSpan i) (hq : q ≤ Angle.upper a.rightSpan j)
    (ht : grid a.oppSpan (k+1) ≤ t) (hs : Angle.admissibleStar p q t) :
    Angle.X a.leftSpan a.rightSpan i j ≤ k ∧ i < Angle.Y a.leftSpan a.rightSpan j k ∧
    j < Angle.Y a.rightSpan a.leftSpan i k :=
  let hw := checked_spans ha
  Angle.contract hw.1 hw.2.1 hi hj hk hp hq (hw.2.2 ▸ ht) hs

def rowLinks (r : Row) :=
  (fans.filter (fun f => f.graph == r.graph)).flatMap (fun f => [f.first, f.second, f.third])

theorem mem_incidences {r : Row} {a : Incidence} (ha : a ∈ rowLinks r) :
    a ∈ incidences :=
  (List.mem_flatMap.mp ha).elim fun f ⟨hf,hm⟩ =>
    List.mem_flatMap.mpr ⟨f,(List.mem_filter.mp hf).1,hm⟩

def geometry (g : Trees.Grid) (x : Trees.Chords) (a : Incidence) : Prop :=
  uses g a.leftCoord a.leftSpan ∧ uses g a.rightCoord a.rightSpan ∧
  uses g a.oppCoord a.oppSpan ∧
  gram x a.leftCoord ≤ (hi a.leftSpan : ℝ)/1000000 ∧
  gram x a.rightCoord ≤ (hi a.rightSpan : ℝ)/1000000 ∧
  Angle.admissibleStar (gram x a.leftCoord) (gram x a.rightCoord) (gram x a.oppCoord)

/-- This is the angular premise required by `T17.Trees.Sound`.
Each propagation step preserves all points on shared endpoints. -/
theorem A17 {r : Row} {g : Trees.Grid} {x : Trees.Chords}
    (h : ∀ a ∈ rowLinks r, geometry g x a) :
    ∀ b, Trees.Contains g x b →
      ∃ c, propagate (rowLinks r) b = some c ∧ Trees.Contains g x c :=
  propagate_sound consistent _ fun a ha =>
    let h1 := checked_spans (mem_incidences ha)
    let h2 := h a ha
    ⟨h1,h2.1,h2.2.1,h1.2.2 ▸ h2.2.2.1,h2.2.2.2.1,h2.2.2.2.2.1,h2.2.2.2.2.2⟩

end
end T17.Links

