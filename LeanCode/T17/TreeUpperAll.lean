import T17.TreeUpperMulti000
import T17.TreeUpperMulti001
import T17.TreeUpperMulti002
import T17.TreeUpperMulti003
import T17.TreeUpperMulti004
import T17.TreeUpperMulti005
import T17.TreeUpperMulti006
import T17.TreeUpperMulti007

namespace T17.Upper
open T17.Trees
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 10000


theorem union_checks (s t : List TreeCase) (h : s.all test = true)
    (h' : t.all test = true) : (s ++ t).all test = true :=
  (List.all_append ..).trans ((Bool.and_eq_true ..).mpr ⟨h, h'⟩)

def union006 := shard006 ++ shard007
theorem pass006 : union006.all test = true :=
  union_checks shard006 shard007 shardOK006 shardOK007

def union005 := shard005 ++ union006
theorem pass005 : union005.all test = true :=
  union_checks shard005 union006 shardOK005 pass006

def union004 := shard004 ++ union005
theorem pass004 : union004.all test = true :=
  union_checks shard004 union005 shardOK004 pass005

def union003 := shard003 ++ union004
theorem pass003 : union003.all test = true :=
  union_checks shard003 union004 shardOK003 pass004

def union002 := shard002 ++ union003
theorem pass002 : union002.all test = true :=
  union_checks shard002 union003 shardOK002 pass003

def union001 := shard001 ++ union002
theorem pass001 : union001.all test = true :=
  union_checks shard001 union002 shardOK001 pass002

def union000 := shard000 ++ union001
theorem pass000 : union000.all test = true :=
  union_checks shard000 union001 shardOK000 pass001

def additional := union000
theorem additional_ok : additional.all test = true := pass000

def completedJobs : List Labels.Job := [
  (false,25), (false,26), (false,27), (false,31), (true,0), (true,17), (true,18), (true,19), (true,21), (true,26), (true,27), (true,28), (true,29), (true,30), (true,32), (true,33), (true,34), (true,35)
]

def listed (p : Labels.Job) (k : Fin 3) : Bool :=
  tickets.any (ticketFor p k) || additional.any (fun z => ticketFor p k z.root)

theorem all_bands : ∀ p ∈ completedJobs, ∀ k, listed p k = true := by
  decide +kernel

theorem counts :
    tickets.length + additional.length = 82 ∧
    completedJobs.length = 18 := by decide +kernel

end
end T17.Upper
