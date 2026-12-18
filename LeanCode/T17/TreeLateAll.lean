import T17.TreeLateE2B1
import T17.TreeLateE37B0
import T17.TreeLateE32B0
import T17.TreeLateE23B0
import T17.TreeLateE35B0
import T17.TreeLateE16B2
import T17.TreeLateV2B0
import T17.TreeLateE7B1
import T17.TreeLateE10B1
import T17.TreeLateE5B0
import T17.TreeLateE29B0
import T17.TreeLateE18B0
import T17.TreeLateV11B1
import T17.TreeLateE22B0
import T17.TreeLateV3B1
import T17.TreeLateE1B0
import T17.TreeLateE15B1
import T17.TreeLateE40B1
import T17.TreeLateE41B0
import T17.TreeLateE42B0
import T17.TreeLateV6B0
import T17.TreeLateE4B1
import T17.TreeLateE0B0
import T17.TreeLateE8B0
import T17.TreeLateE14B1
import T17.TreeLateV4B0
import T17.TreeLateV14B0
import T17.TreeLateE20B0
import T17.TreeLateE2B0
import T17.TreeLateE9B0
import T17.TreeLateE13B1
import T17.TreeLateV13B0
import T17.TreeLateE6B1
import T17.TreeLateE34B0
import T17.TreeLateE17B0
import T17.TreeLateE11B0
import T17.TreeLateE12B1
import T17.TreeLateV12B0
import T17.TreeLateE36B0
import T17.TreeLateV15B0
import T17.TreeLateV5B1
import T17.TreeLateV7B0
import T17.TreeLateE7B0
import T17.TreeLateE10B0
import T17.TreeLateV11B0
import T17.TreeLateE16B1
import T17.TreeLateE15B0
import T17.TreeLateE40B0
import T17.TreeLateE4B0
import T17.TreeLateE14B0
import T17.TreeLateE6B0
import T17.TreeLateE13B0
import T17.TreeLateV3B0
import T17.TreeLateE12B0
import T17.TreeLateV5B0
import T17.TreeLateE16B0
import T17.TreeSpeedAll

namespace T17.Upper.Final

open T17.Labels
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000

def additional : List TreeCase := [E2B1.myCase, E37B0.myCase, E32B0.myCase, E23B0.myCase, E35B0.myCase, E16B2.myCase, V2B0.myCase, E7B1.myCase, E10B1.myCase, E5B0.myCase, E29B0.myCase, E18B0.myCase, V11B1.myCase, E22B0.myCase, V3B1.myCase, E1B0.myCase, E15B1.myCase, E40B1.myCase, E41B0.myCase, E42B0.myCase, V6B0.myCase, E4B1.myCase, E0B0.myCase, E8B0.myCase, E14B1.myCase, V4B0.myCase, V14B0.myCase, E20B0.myCase, E2B0.myCase, E9B0.myCase, E13B1.myCase, V13B0.myCase, E6B1.myCase, E34B0.myCase, E17B0.myCase, E11B0.myCase, E12B1.myCase, V12B0.myCase, E36B0.myCase, V15B0.myCase, V5B1.myCase, V7B0.myCase, E7B0.myCase, E10B0.myCase, V11B0.myCase, E16B1.myCase, E15B0.myCase, E40B0.myCase, E4B0.myCase, E14B0.myCase, E6B0.myCase, E13B0.myCase, V3B0.myCase, E12B0.myCase, V5B0.myCase, E16B0.myCase]

theorem additional_ok : additional.all test = true :=
    (Bool.and_eq_true ..).mpr ⟨E2B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E37B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E32B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E23B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E35B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E16B2.valid,
    (Bool.and_eq_true ..).mpr ⟨V2B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E7B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E10B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E5B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E29B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E18B0.valid,
    (Bool.and_eq_true ..).mpr ⟨V11B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E22B0.valid,
    (Bool.and_eq_true ..).mpr ⟨V3B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E1B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E15B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E40B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E41B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E42B0.valid,
    (Bool.and_eq_true ..).mpr ⟨V6B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E4B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E0B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E8B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E14B1.valid,
    (Bool.and_eq_true ..).mpr ⟨V4B0.valid,
    (Bool.and_eq_true ..).mpr ⟨V14B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E20B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E2B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E9B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E13B1.valid,
    (Bool.and_eq_true ..).mpr ⟨V13B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E6B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E34B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E17B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E11B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E12B1.valid,
    (Bool.and_eq_true ..).mpr ⟨V12B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E36B0.valid,
    (Bool.and_eq_true ..).mpr ⟨V15B0.valid,
    (Bool.and_eq_true ..).mpr ⟨V5B1.valid,
    (Bool.and_eq_true ..).mpr ⟨V7B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E7B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E10B0.valid,
    (Bool.and_eq_true ..).mpr ⟨V11B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E16B1.valid,
    (Bool.and_eq_true ..).mpr ⟨E15B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E40B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E4B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E14B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E6B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E13B0.valid,
    (Bool.and_eq_true ..).mpr ⟨V3B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E12B0.valid,
    (Bool.and_eq_true ..).mpr ⟨V5B0.valid,
    (Bool.and_eq_true ..).mpr ⟨E16B0.valid,rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def listed (p : Labels.Job) (k : Fin 3) : Bool :=
  Upper.Accelerated.listed p k || additional.any (fun z => ticketFor p k z.root)

def completedJobs : List Labels.Job := [(false,0), (false,1), (false,2), (false,3), (false,4), (false,5), (false,6), (false,7), (false,8), (false,9), (false,10), (false,11), (false,12), (false,13), (false,14), (false,15), (false,16), (false,17), (false,18), (false,19), (false,20), (false,21), (false,22), (false,23), (false,24), (false,25), (false,26), (false,27), (false,28), (false,29), (false,30), (false,31), (false,32), (false,33), (false,34), (false,35), (false,36), (false,37), (false,38), (false,39), (false,40), (false,41), (false,42), (true,0), (true,1), (true,2), (true,3), (true,4), (true,5), (true,6), (true,7), (true,8), (true,9), (true,10), (true,11), (true,12), (true,13), (true,14), (true,15), (true,16), (true,17), (true,18), (true,19), (true,20), (true,21), (true,22), (true,23), (true,24), (true,25), (true,26), (true,27), (true,28), (true,29), (true,30), (true,31), (true,32), (true,33), (true,34), (true,35)]

theorem all_bands : ∀ p ∈ completedJobs, ∀ k, listed p k = true := by decide +kernel

theorem counts : Upper.tickets.length + Upper.additional.length + Upper.More.additional.length +
    Upper.Tier.additional.length + Upper.Remaining.additional.length +
    Upper.Accelerated.additional.length + additional.length = 237 ∧
    completedJobs.length = 79 := by decide +kernel

variable {Y : Config} {m : ℝ} {s : ℕ} {p : Labels.Job}

theorem listed_bound (b : Band) (hcase : listed p (idOf b) = true)
    (ha : admissible Y) (hu : energy Y ≤ U) (hc : capped Y) (he : Pilot.Upper Y s)
    (hi : (patterns p.1)[p.2]? = some s) (h : hasMark Y p.1 s m)
    (hlo : b.lo ≤ m) (hhi : m ≤ b.hi) : False :=
  (Bool.or_eq_true_iff.mp hcase).elim
    (fun h₁ => Upper.Accelerated.listed_bound b h₁ ha hu hc he hi h hlo hhi)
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

end T17.Upper.Final

