import T17.TreeDirect
import T17.TreeUpperCombinedResult

/-! Public adapters for the priced cases of Sections 15.1 and 15.2. -/
namespace T17.CertifiedTrees

open T17.Labels

def selected (v : Bool) (s : ℕ) (b : Band) : Prop :=
  ∃ i, (patterns v)[i]? = some s ∧ Upper.More.listed (v,i) (Upper.idOf b) = true

theorem upper {Y : Config} {v : Bool} {s : ℕ} {m : ℝ} {b : Band}
    (hsel : selected v s b) (ha : admissible Y) (hu : energy Y ≤ U)
    (hc : capped Y) (he : Pilot.Upper Y s) (hm : hasMark Y v s m)
    (hl : b.lo ≤ m) (hh : m ≤ b.hi) : False :=
  hsel.elim fun i ⟨hi, htest⟩ =>
    Upper.More.listed_bound (p := (v,i)) b htest ha hu hc he hi hm hl hh

theorem pilot {Y : Config} {s : ℕ} {m : ℝ} {p : Job}
    (hp : p ∈ Pilot.Direct.checked) (ha : admissible Y) (hu : energy Y ≤ U)
    (hc : capped Y) (he : Pilot.Upper Y s) (hi : (patterns p.1)[p.2]? = some s)
    (h : hasMark Y p.1 s m) (hl : pilotFloor p.1 ≤ m) (hh : m ≤ 65/100) : False :=
  Pilot.Direct.priced hp ha hu hc he hi h hl hh

def unpriced : List Job := direct.filter fun p => !(Pilot.Direct.checked.contains p)

theorem counts : Pilot.Direct.checked.length = 8 ∧ unpriced.length = 20 ∧
    ((Labels.pilot.filter (fun z => Pilot.Direct.checked.contains z.1)).map Prod.snd).sum = 12433 := by
  decide +kernel

end T17.CertifiedTrees

