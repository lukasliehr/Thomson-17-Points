import T17.TreeCases
import T17.TreeLateAll
import T17.TreeV28Result
import T17.TreeV32Result
import T17.TreeV21Result
import T17.TreeV19Result
import T17.TreeV17Result
import T17.TreeV30Result
import T17.TreeE21Result
import T17.TreeE18Result
import T17.TreeV16Result
import T17.TreeV31Result
import T17.TreeV33Result
import T17.TreeV22Result
import T17.TreeE25Result
import T17.TreeE30Result
import T17.TreeV27Result
import T17.TreeE17Result
import T17.TreeV20Result
import T17.TreeE22Result
import T17.TreeE42Result
import T17.TreeE39Result

/-! Verified C15/C16 cases. Generated with tools/tree_current.py. -/
namespace T17.CertifiedTrees.Current
open T17.Labels

def selected (v : Bool) (s : ℕ) (b : Band) : Prop :=
  ∃ i, (patterns v)[i]? = some s ∧ Upper.Final.listed (v,i) (Upper.idOf b) = true

theorem upper {Y : Config} {v : Bool} {s : ℕ} {m : ℝ} {b : Band}
    (hsel : selected v s b) (ha : admissible Y) (hu : energy Y ≤ U)
    (hc : capped Y) (he : Pilot.Upper Y s) (hm : hasMark Y v s m)
    (hl : b.lo ≤ m) (hh : m ≤ b.hi) : False :=
  hsel.elim fun i ⟨hi, htest⟩ =>
    Upper.Final.listed_bound (p := (v,i)) b htest ha hu hc he hi hm hl hh

def extra : List Job := [(true,28), (true,32), (true,21), (true,19), (true,17), (true,30), (false,21), (false,18), (true,16), (true,31), (true,33), (true,22), (false,25), (false,30), (true,27), (false,17), (true,20), (false,22), (false,42), (false,39)]

def checked : List Job := extra ++ Pilot.Direct.checked

theorem pilot {Y : Config} {s : ℕ} {m : ℝ} {p : Job}
    (hp : p ∈ checked) (ha : admissible Y) (hu : energy Y ≤ U)
    (hc : capped Y) (he : Pilot.Upper Y s) (hi : (patterns p.1)[p.2]? = some s)
    (h : hasMark Y p.1 s m) (hl : pilotFloor p.1 ≤ m) (hh : m ≤ 65/100) : False := by
  rcases List.mem_append.mp hp with h₀ | h₁
  · simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at h₀
    rcases h₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Pilot.v28_direct ha hu hc he hi h hl hh
    · exact Pilot.v32_direct ha hu hc he hi h hl hh
    · exact Pilot.v21_direct ha hu hc he hi h hl hh
    · exact Pilot.v19_direct ha hu hc he hi h hl hh
    · exact Pilot.v17_direct ha hu hc he hi h hl hh
    · exact Pilot.v30_direct ha hu hc he hi h hl hh
    · exact Pilot.e21_direct ha hu hc he hi h hl hh
    · exact Pilot.e18_direct ha hu hc he hi h hl hh
    · exact Pilot.v16_direct ha hu hc he hi h hl hh
    · exact Pilot.v31_direct ha hu hc he hi h hl hh
    · exact Pilot.v33_direct ha hu hc he hi h hl hh
    · exact Pilot.v22_direct ha hu hc he hi h hl hh
    · exact Pilot.e25_direct ha hu hc he hi h hl hh
    · exact Pilot.e30_direct ha hu hc he hi h hl hh
    · exact Pilot.v27_direct ha hu hc he hi h hl hh
    · exact Pilot.e17_direct ha hu hc he hi h hl hh
    · exact Pilot.v20_direct ha hu hc he hi h hl hh
    · exact Pilot.e22_direct ha hu hc he hi h hl hh
    · exact Pilot.e42_direct ha hu hc he hi h hl hh
    · exact Pilot.e39_direct ha hu hc he hi h hl hh
  · exact Pilot.Direct.priced h₁ ha hu hc he hi h hl hh

def unpriced : List Job := direct.filter fun p => !(checked.contains p)

set_option maxHeartbeats 10000000 in
theorem counts : checked.length = 28 ∧ unpriced.length = 0 ∧ checked.Nodup ∧
    (∀ p ∈ checked, p ∈ direct) := by decide +kernel

end T17.CertifiedTrees.Current
