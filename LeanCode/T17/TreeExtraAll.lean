import T17.TreeExtraE11B2
import T17.TreeExtraV9B0
import T17.TreeExtraE19B0
import T17.TreeExtraE37B1
import T17.TreeExtraV11B2
import T17.TreeExtraE33B0
import T17.TreeExtraE39B0
import T17.TreeExtraE38B1
import T17.TreeExtraE24B0
import T17.TreeExtraE21B1
import T17.TreeExtraE32B1
import T17.TreeExtraV2B1
import T17.TreeExtraV1B0
import T17.TreeExtraE29B1
import T17.TreeExtraE10B2
import T17.TreeExtraE40B2
import T17.TreeExtraE23B1
import T17.TreeExtraV3B2
import T17.TreeExtraE3B0
import T17.TreeExtraE15B2
import T17.TreeExtraE5B1
import T17.TreeExtraV5B2
import T17.TreeExtraE35B1
import T17.TreeExtraV6B1
import T17.TreeExtraV14B1
import T17.TreeExtraE6B2
import T17.TreeExtraE42B1
import T17.TreeExtraE18B1
import T17.TreeExtraV13B1
import T17.TreeExtraE14B2
import T17.TreeBandAll

namespace T17.Upper.Remaining

open T17.Labels
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

def additional : List TreeCase := [
  E11B2.myCase,
  V9B0.myCase,
  E19B0.myCase,
  E37B1.myCase,
  V11B2.myCase,
  E33B0.myCase,
  E39B0.myCase,
  E38B1.myCase,
  E24B0.myCase,
  E21B1.myCase,
  E32B1.myCase,
  V2B1.myCase,
  V1B0.myCase,
  E29B1.myCase,
  E10B2.myCase,
  E40B2.myCase,
  E23B1.myCase,
  V3B2.myCase,
  E3B0.myCase,
  E15B2.myCase,
  E5B1.myCase,
  V5B2.myCase,
  E35B1.myCase,
  V6B1.myCase,
  V14B1.myCase,
  E6B2.myCase,
  E42B1.myCase,
  E18B1.myCase,
  V13B1.myCase,
  E14B2.myCase]

theorem additional_ok : additional.all test = true :=
    (Bool.and_eq_true ..).mpr ⟨E11B2.valid,
    (Bool.and_eq_true ..).mpr ⟨V9B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E19B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E37B1.valid,
    (Bool.and_eq_true ..).mpr ⟨V11B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E33B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E39B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E38B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E24B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E21B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E32B1.valid,
    (Bool.and_eq_true ..).mpr ⟨V2B1.valid,
    (Bool.and_eq_true ..).mpr ⟨V1B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E29B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E10B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E40B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E23B1.valid,
    (Bool.and_eq_true ..).mpr ⟨V3B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E3B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E15B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E5B1.valid,
    (Bool.and_eq_true ..).mpr ⟨V5B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E35B1.valid,
    (Bool.and_eq_true ..).mpr ⟨V6B1.valid,
    (Bool.and_eq_true ..).mpr ⟨V14B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E6B2.valid,
    (Bool.and_eq_true ..).mpr ⟨E42B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E18B1.valid,
    (Bool.and_eq_true ..).mpr ⟨V13B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E14B2.valid,rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def listed (p : Labels.Job) (k : Fin 3) : Bool :=
  Upper.Tier.listed p k || additional.any (fun z => ticketFor p k z.root)

def completedJobs : List Labels.Job := [(false,3), (false,19), (false,24), (false,25), (false,26), (false,27), (false,28), (false,30), (false,31), (false,33), (false,39), (true,0), (true,1), (true,9), (true,16), (true,17), (true,18), (true,19), (true,20), (true,21), (true,22), (true,23), (true,24), (true,25), (true,26), (true,27), (true,28), (true,29), (true,30), (true,31), (true,32), (true,33), (true,34), (true,35)]

theorem all_bands : ∀ p ∈ completedJobs, ∀ k, listed p k = true := by decide +kernel

theorem counts : Upper.tickets.length + Upper.additional.length +
    Upper.More.additional.length + Upper.Tier.additional.length + additional.length = 159 ∧
    completedJobs.length = 34 := by decide +kernel

variable {Y : Config} {m : ℝ} {s : ℕ} {p : Labels.Job}

theorem listed_bound (b : Band) (hcase : listed p (idOf b) = true)
    (ha : admissible Y) (hu : energy Y ≤ U) (hc : capped Y) (he : Pilot.Upper Y s)
    (hi : (patterns p.1)[p.2]? = some s) (h : hasMark Y p.1 s m)
    (hlo : b.lo ≤ m) (hhi : m ≤ b.hi) : False :=
  (Bool.or_eq_true_iff.mp hcase).elim
    (fun h₁ => Upper.Tier.listed_bound b h₁ ha hu hc he hi h hlo hhi)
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

end T17.Upper.Remaining

