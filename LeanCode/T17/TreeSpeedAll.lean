import T17.TreeSpeedE4B2
import T17.TreeSpeedE13B2
import T17.TreeSpeedV10B0
import T17.TreeSpeedV15B1
import T17.TreeSpeedE1B1
import T17.TreeSpeedE12B2
import T17.TreeSpeedV7B1
import T17.TreeSpeedE22B1
import T17.TreeSpeedE21B0
import T17.TreeSpeedE8B1
import T17.TreeSpeedE0B1
import T17.TreeSpeedE41B1
import T17.TreeSpeedE20B1
import T17.TreeSpeedE38B0
import T17.TreeSpeedE34B1
import T17.TreeSpeedE36B1
import T17.TreeSpeedV8B0
import T17.TreeSpeedE11B1
import T17.TreeSpeedV12B1
import T17.TreeSpeedV4B1
import T17.TreeSpeedE17B1
import T17.TreeSpeedE9B1
import T17.TreeExtraAll

namespace T17.Upper.Accelerated

open T17.Labels
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

def additional : List TreeCase := [
  E4B2.myCase,
  E13B2.myCase,
  V10B0.myCase,
  V15B1.myCase,
  E1B1.myCase,
  E12B2.myCase,
  V7B1.myCase,
  E22B1.myCase,
  E21B0.myCase,
  E8B1.myCase,
  E0B1.myCase,
  E41B1.myCase,
  E20B1.myCase,
  E38B0.myCase,
  E34B1.myCase,
  E36B1.myCase,
  V8B0.myCase,
  E11B1.myCase,
  V12B1.myCase,
  V4B1.myCase,
  E17B1.myCase,
  E9B1.myCase]

theorem additional_ok : additional.all test = true :=
    (Bool.and_eq_true ..).mpr ⟨E4B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E13B2.valid,
    (Bool.and_eq_true ..).mpr ⟨V10B0.valid,
    (Bool.and_eq_true ..).mpr ⟨V15B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E1B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E12B2.valid,
    (Bool.and_eq_true ..).mpr ⟨V7B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E22B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E21B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E8B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E0B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E41B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E20B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E38B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E34B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E36B1.valid,
    (Bool.and_eq_true ..).mpr ⟨V8B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E11B1.valid,
    (Bool.and_eq_true ..).mpr ⟨V12B1.valid,
    (Bool.and_eq_true ..).mpr ⟨V4B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E17B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E9B1.valid,rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def listed (p : Labels.Job) (k : Fin 3) : Bool :=
  Upper.Remaining.listed p k || additional.any (fun z => ticketFor p k z.root)

def completedJobs : List Labels.Job := [(false,3), (false,19), (false,21), (false,24), (false,25), (false,26), (false,27), (false,28), (false,30), (false,31), (false,33), (false,38), (false,39), (true,0), (true,1), (true,8), (true,9), (true,10), (true,16), (true,17), (true,18), (true,19), (true,20), (true,21), (true,22), (true,23), (true,24), (true,25), (true,26), (true,27), (true,28), (true,29), (true,30), (true,31), (true,32), (true,33), (true,34), (true,35)]

theorem all_bands : ∀ p ∈ completedJobs, ∀ k, listed p k = true := by decide +kernel

theorem counts : Upper.tickets.length + Upper.additional.length +
    Upper.More.additional.length + Upper.Tier.additional.length + Upper.Remaining.additional.length + additional.length = 181 ∧
    completedJobs.length = 38 := by decide +kernel

variable {Y : Config} {m : ℝ} {s : ℕ} {p : Labels.Job}

theorem listed_bound (b : Band) (hcase : listed p (idOf b) = true)
    (ha : admissible Y) (hu : energy Y ≤ U) (hc : capped Y) (he : Pilot.Upper Y s)
    (hi : (patterns p.1)[p.2]? = some s) (h : hasMark Y p.1 s m)
    (hlo : b.lo ≤ m) (hhi : m ≤ b.hi) : False :=
  (Bool.or_eq_true_iff.mp hcase).elim
    (fun h₁ => Upper.Remaining.listed_bound b h₁ ha hu hc he hi h hlo hhi)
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

end T17.Upper.Accelerated

