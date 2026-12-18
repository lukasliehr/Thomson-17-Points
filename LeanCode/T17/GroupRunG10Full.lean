import T17.GroupRunG10Second

namespace T17.GroupRun.G10.Full
open Trees V34Batch Grouped
noncomputable section

def plan := Second.plan
theorem verified : Speed.Ties.Replay (source row group) Second.orbit plan
    (Speed.Ties.empty [initial]) := Second.verified
theorem closed : Closed plan 1 := Second.closed
theorem actual : observed plan = ⟨60,458515,227769,1489⟩ :=
  Second.actual
end
end T17.GroupRun.G10.Full

#print axioms T17.GroupRun.G10.reduced

/-- info: 'T17.GroupRun.G10.reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms T17.GroupRun.G10.reduced

#print axioms T17.GroupRun.G10.take

/-- info: 'T17.GroupRun.G10.take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms T17.GroupRun.G10.take

#print axioms T17.GroupRun.G10.Full.verified

/-- info: 'T17.GroupRun.G10.Full.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms T17.GroupRun.G10.Full.verified

#print axioms T17.GroupRun.G10.Full.actual
