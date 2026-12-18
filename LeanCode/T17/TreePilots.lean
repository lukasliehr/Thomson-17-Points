import T17.TreeV18Result
import T17.TreeV29Result
import T17.TreeV35Result

namespace T17.Pilot
open T17.Labels

/-- Four complete C16 trees with 2,604 strict energy leaves. -/
def known : List Job := [(true,18),(true,29),(true,34),(true,35)]

theorem known_direct {Y : Config} {s : ℕ} {m : ℝ} {p : Job}
    (hp : p ∈ known) (ha : admissible Y) (hu : energy Y ≤ U)
    (hc : capped Y) (he : Upper Y s) (hi : (patterns p.1)[p.2]? = some s)
    (h : hasMark Y p.1 s m) (hl : pilotFloor p.1 ≤ m) (hh : m ≤ 65/100) : False := by
  simp [known] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact v18_direct ha hu hc he hi h hl hh
  · exact v29_direct ha hu hc he hi h hl hh
  · exact v34_direct ha hu hc he hi h hl hh
  · exact v35_direct ha hu hc he hi h hl hh

end T17.Pilot

#print axioms T17.Pilot.known_direct
