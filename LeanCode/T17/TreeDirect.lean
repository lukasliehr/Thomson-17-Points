import T17.TreePilots
import T17.TreeV0Result
import T17.TreeE19Result
import T17.TreeE26Result
import T17.TreeE31Result
namespace T17.Pilot.Direct
open T17.Labels

def extra : List Job := [(true, 0), (false, 19), (false, 26), (false, 31)]

def checked : List Job := Pilot.known ++ extra

set_option maxHeartbeats 3000000 in
theorem subset : ∀ p ∈ checked, p ∈ Labels.direct := by decide +kernel

theorem priced {Y : Config} {s : ℕ} {m : ℝ} {p : Job}
    (hp : p ∈ checked) (ha : admissible Y) (hu : energy Y ≤ U)
    (hc : capped Y) (he : Upper Y s) (hi : (patterns p.1)[p.2]? = some s)
    (h : hasMark Y p.1 s m) (hl : pilotFloor p.1 ≤ m) (hh : m ≤ 65/100) : False := by
  rcases List.mem_append.mp hp with h₀ | h₁
  · exact known_direct h₀ ha hu hc he hi h hl hh
  · simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at h₁
    rcases h₁ with rfl | rfl | rfl | rfl
    · exact v0_direct ha hu hc he hi h hl hh
    · exact e19_direct ha hu hc he hi h hl hh
    · exact e26_direct ha hu hc he hi h hl hh
    · exact e31_direct ha hu hc he hi h hl hh

end T17.Pilot.Direct

