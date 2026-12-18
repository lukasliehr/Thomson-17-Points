import T17.ExteriorPairComplete
import T17.ExteriorTripleAll
import T17.AngleLink

namespace T17

theorem C14_triples : Exterior.Raw.TriplesOK := Exterior.TripleBox.triples_ok

/-- The full C14 force calculation on the certified box. -/
theorem C14_box {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (hb : Exterior.boxes Y) (hD : 0.302^2 < gapSq (gram Y) referenceTable) :
    106.050406066385725208 ≤ energy Y :=
  C14_on_box C14_pairs C14_triples ha hs hb hD

/-- Apply the C14 calculation using the anchor exclusion for nonedges
without a common neighbor and the angular theorem for degree-six stars. -/
theorem C14_with_domains {Y : Config} {r : Labels.Row} (ha : admissible Y) (hs : stationary Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hr : r ∈ Labels.targets) (hy : Labels.realizes Y r.additions)
    (hb : Labels.below Y (40/100)) (hD : 0.302^2 < gapSq (gram Y) referenceTable)
    (hz : Labels.noCommon Y r.additions) :
    106.050406066385725208 ≤ energy Y :=
  C14_of_triples C14_triples ha hs hc hr hy hb hD hz (starLaws_of_realizes ha hc hr hy)

end T17

