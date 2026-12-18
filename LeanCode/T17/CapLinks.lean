import T17.AngleComplete
import T17.LinksExterior
import T17.ExteriorInstance

/-! Applying the verified angular tables to the actual fan incidences. -/
namespace T17
open Labels

def ShortArc (p q t : ℝ) : Prop :=
  ∃ (u v α β γ : ℝ), Angle.Star.Arc (1000*p) (1000*q) u v α β γ ∧
    1000000*t = Angle.Star.pair (1000*p) (1000*q) (α+β+γ)

def HasArcs (Y : Config) (r : Row) : Prop :=
  ∀ f ∈ Links.fans, f.graph = r.graph → ∀ k,
    ShortArc (ip Y f.center (f.left k)) (ip Y f.center (f.right k))
      (ip Y (f.left k) (f.right k))

theorem ShortArc.bounds {p q t : ℝ} (h : ShortArc p q t) : Angle.admissibleStar p q t :=
  let ⟨_, _, _, _, _, hs, he⟩ := h
  Angle.Star.simultaneous hs he

theorem HasArcs.laws {Y : Config} {r : Row} (h : HasArcs Y r) : starLaws Y r :=
  fun f hf hg k => (h f hf hg k).bounds

theorem exterior_of_arcs (hp : Exterior.Raw.PairsOK) (ht : Exterior.Raw.TriplesOK)
    {Y : Config} {r : Row} (ha : admissible Y) (hs : stationary Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hr : r ∈ targets) (hy : realizes Y r.additions)
    (hb : below Y (40/100)) (hD : 0.302^2 < gapSq (gram Y) referenceTable)
    (hz : noCommon Y r.additions) (hang : HasArcs Y r) :
    106.050406066385725208 ≤ energy Y :=
  C14_of_checks hp ht ha hs hc hr hy hb hD hz hang.laws

end T17
#print axioms T17.exterior_of_arcs

