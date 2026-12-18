import T17.ExteriorPairs

namespace T17

theorem C14_pairs : Exterior.Raw.PairsOK := Exterior.Minor.pairs_verified

/-- The exterior lower bound after all pair residual checks. -/
theorem C14_of_triples (ht : Exterior.Raw.TriplesOK)
    {Y : Config} {r : Labels.Row} (ha : admissible Y) (hs : stationary Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hr : r ∈ Labels.targets) (hy : Labels.realizes Y r.additions)
    (hb : Labels.below Y (40/100)) (hD : 0.302^2 < gapSq (gram Y) referenceTable)
    (hz : Labels.noCommon Y r.additions) (hang : Labels.starLaws Y r) :
    106.050406066385725208 ≤ energy Y :=
  C14_of_checks C14_pairs ht ha hs hc hr hy hb hD hz hang

end T17

