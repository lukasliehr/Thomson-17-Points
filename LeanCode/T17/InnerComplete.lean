import T17.InnerPairComplete
import T17.InnerTripleAll

noncomputable section
namespace T17

theorem C13 {Y : Config} (ha : admissible Y)
    (hb : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hn : nearTable (gram Y) referenceTable 0.179999) : penalized Y :=
  C13_of_checks C13_pairs Inner.TripleBox.triples_ok ha hb hn

end T17

