import T17.IsolatedPairs
import T17.IsolatedTripleAll
import T17.IsolatedDomains

/-! C15, the isolated equatorial maximum. This comparison does not
use stationarity. The marked interval is closed at both ends. -/
namespace T17.Isolated
open Labels

theorem narrow_bound {Z : Config} (ha : admissible Z) (hb : boxes Z) :
    106.050599771028708902 ≤ energy Z :=
  energy_bound Raw.narrow ⟨Minor.pairs_verified, TripleBox.triples_ok, Raw.narrow_bound⟩ ha hb

theorem mark_bound {Y : Config} {s : ℕ} {m : ℝ}
    (ha : admissible Y) (hc : capped Y) (he : Pilot.Upper Y s)
    (hp : s ∈ patterns false) (h : hasMark Y false s m)
    (hl : 38/100 ≤ m) (hu : m ≤ 44/100) (hd : isolated Y) :
    106.050599771028708902 ≤ energy Y :=
  (narrow_bound (admissible_congruent (Pilot.reorder Y) ha)
    (in_box ha hc he hp h hl hu hd)).trans_eq (energy_congruent (Pilot.reorder Y))

/-- Exclude an isolated equatorial maximum using the A11 pointwise bounds. -/
theorem exclude {Y : Config} {s : ℕ} {m : ℝ}
    (ha : admissible Y) (hE : energy Y ≤ U) (hc : capped Y) (he : Pilot.Upper Y s)
    (hp : s ∈ patterns false) (h : hasMark Y false s m)
    (hl : 38/100 ≤ m) (hu : m ≤ 44/100)
    (hd : ∀ i j, edge diagonals i j = true → joins (representative false) i j = false →
      ip Y i j ≤ 35/100) : False :=
  (show U < 106.050599771028708902 by norm_num [U]).not_ge
    ((mark_bound ha hc he hp h hl hu hd).trans hE)

end T17.Isolated

