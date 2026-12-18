import T17.TreeBandE5B2
import T17.TreeBandV9B1
import T17.TreeBandV2B2
import T17.TreeBandE38B2
import T17.TreeBandV6B2
import T17.TreeBandV15B2
import T17.TreeBandE19B1
import T17.TreeBandE33B1
import T17.TreeBandE35B2
import T17.TreeBandE29B2
import T17.TreeBandV14B2
import T17.TreeBandV7B2
import T17.TreeBandE23B2
import T17.TreeBandE21B2
import T17.TreeBandE18B2
import T17.TreeBandE24B1
import T17.TreeBandE39B1
import T17.TreeBandV1B1
import T17.TreeBandE42B2
import T17.TreeBandE3B1
import T17.TreeBandE1B2
import T17.TreeBandE8B2
import T17.TreeBandV13B2
import T17.TreeBandE41B2
import T17.TreeBandE22B2
import T17.TreeBandE34B2
import T17.TreeBandV10B1
import T17.TreeBandE0B2
import T17.TreeBandE36B2
import T17.TreeBandE2B2
import T17.TreeBandE9B2
import T17.TreeBandV12B2
import T17.TreeBandE17B2
import T17.TreeBandV8B1
import T17.TreeBandE20B2
import T17.TreeBandV4B2
import T17.TreeBandE7B2
import T17.TreeUpperCombinedResult

namespace T17.Upper.Tier

open T17.Labels
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

def additional : List TreeCase := [
  E5B2.myCase,
  V9B1.myCase,
  V2B2.myCase,
  E38B2.myCase,
  V6B2.myCase,
  V15B2.myCase,
  E19B1.myCase,
  E33B1.myCase,
  E35B2.myCase,
  E29B2.myCase,
  V14B2.myCase,
  V7B2.myCase,
  E23B2.myCase,
  E21B2.myCase,
  E18B2.myCase,
  E24B1.myCase,
  E39B1.myCase,
  V1B1.myCase,
  E42B2.myCase,
  E3B1.myCase,
  E1B2.myCase,
  E8B2.myCase,
  V13B2.myCase,
  E41B2.myCase,
  E22B2.myCase,
  E34B2.myCase,
  V10B1.myCase,
  E0B2.myCase,
  E36B2.myCase,
  E2B2.myCase,
  E9B2.myCase,
  V12B2.myCase,
  E17B2.myCase,
  V8B1.myCase,
  E20B2.myCase,
  V4B2.myCase,
  E7B2.myCase]

theorem additional_ok : additional.all test = true :=
    (Bool.and_eq_true ..).mpr ⟨E5B2.valid,
    (Bool.and_eq_true ..).mpr ⟨V9B1.valid,
    (Bool.and_eq_true ..).mpr ⟨V2B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E38B2.valid,
    (Bool.and_eq_true ..).mpr ⟨V6B2.valid,
    (Bool.and_eq_true ..).mpr ⟨V15B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E19B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E33B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E35B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E29B2.valid,
    (Bool.and_eq_true ..).mpr ⟨V14B2.valid,
    (Bool.and_eq_true ..).mpr ⟨V7B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E23B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E21B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E18B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E24B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E39B1.valid,
    (Bool.and_eq_true ..).mpr ⟨V1B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E42B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E3B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E1B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E8B2.valid,
    (Bool.and_eq_true ..).mpr ⟨V13B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E41B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E22B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E34B2.valid,
    (Bool.and_eq_true ..).mpr ⟨V10B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E0B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E36B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E2B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E9B2.valid,
    (Bool.and_eq_true ..).mpr ⟨V12B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E17B2.valid,
    (Bool.and_eq_true ..).mpr ⟨V8B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E20B2.valid,
    (Bool.and_eq_true ..).mpr ⟨V4B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E7B2.valid,rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def listed (p : Labels.Job) (k : Fin 3) : Bool :=
  Upper.More.listed p k || additional.any (fun z => ticketFor p k z.root)

def completedJobs : List Labels.Job := [(false,25), (false,26), (false,27), (false,28), (false,30), (false,31), (true,0), (true,16), (true,17), (true,18), (true,19), (true,20), (true,21), (true,22), (true,23), (true,24), (true,25), (true,26), (true,27), (true,28), (true,29), (true,30), (true,31), (true,32), (true,33), (true,34), (true,35)]

theorem all_bands : ∀ p ∈ completedJobs, ∀ k, listed p k = true := by decide +kernel

theorem counts : Upper.tickets.length + Upper.additional.length +
    Upper.More.additional.length + additional.length = 129 ∧
    completedJobs.length = 27 := by decide +kernel

variable {Y : Config} {m : ℝ} {s : ℕ} {p : Labels.Job}

theorem listed_bound (b : Band) (hcase : listed p (idOf b) = true)
    (ha : admissible Y) (hu : energy Y ≤ U) (hc : capped Y) (he : Pilot.Upper Y s)
    (hi : (patterns p.1)[p.2]? = some s) (h : hasMark Y p.1 s m)
    (hlo : b.lo ≤ m) (hhi : m ≤ b.hi) : False :=
  (Bool.or_eq_true_iff.mp hcase).elim
    (fun h₁ => Upper.More.listed_bound b h₁ ha hu hc he hi h hlo hhi)
    (fun h₂ =>
      let ⟨t, ht, hmask⟩ := List.any_eq_true.mp h₂
      let code : (t.key.1 = p.1 ∧ t.key.2 = p.2) ∧ t.band = idOf b :=
        by simpa only [ticketFor, TreeCase.root, Bool.and_eq_true, beq_iff_eq] using hmask
      tree_marked (List.all_eq_true.mp additional_ok t ht) ha hu hc he
        (by simpa only [code.1.1,code.1.2] using hi)
        (by simpa only [code.1.1] using h)
        (by simpa only [code.2,lower_id] using hlo)
        (by simpa only [code.2,upper_id] using hhi))

theorem all_upper (hp : p ∈ completedJobs) (b : Band)
    (ha : admissible Y) (hu : energy Y ≤ U) (hc : capped Y) (he : Pilot.Upper Y s)
    (hi : (patterns p.1)[p.2]? = some s) (h : hasMark Y p.1 s m)
    (hlo : b.lo ≤ m) (hhi : m ≤ b.hi) : False :=
  listed_bound b (all_bands p hp _) ha hu hc he hi h hlo hhi

end T17.Upper.Tier

