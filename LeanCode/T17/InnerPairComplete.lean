import T17.InnerMinorSound
import T17.InnerPairs

namespace T17

theorem C13_pairs : Inner.Raw.PairsOK :=
  fun i j h => Inner.Minor.sound h (Inner.Minor.row_identities i j h)

theorem C13_of_triples (ht : Inner.Raw.TriplesOK) {Y : Config} (ha : admissible Y)
    (hb : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hn : nearTable (gram Y) referenceTable 0.179999) : penalized Y :=
  C13_of_checks C13_pairs ht ha hb hn

end T17

