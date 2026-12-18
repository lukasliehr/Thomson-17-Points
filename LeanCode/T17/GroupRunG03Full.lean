import T17.GroupRunG03Second

namespace T17.GroupRun.G03.Full
open Trees V34Batch Grouped
noncomputable section

def plan := Second.plan
theorem verified : Speed.Ties.Replay (source row group) Second.orbit plan
    (Speed.Ties.empty [initial]) := Second.verified
theorem closed : Closed plan 1 := Second.closed
theorem actual : observed plan = ⟨19,114263,55917,1215⟩ :=
  Second.actual
end
end T17.GroupRun.G03.Full

#print axioms T17.GroupRun.G03.reduced

/-- info: 'T17.GroupRun.G03.reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms T17.GroupRun.G03.reduced

#print axioms T17.GroupRun.G03.take

/-- info: 'T17.GroupRun.G03.take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms T17.GroupRun.G03.take

#print axioms T17.GroupRun.G03.Full.verified

/-- info: 'T17.GroupRun.G03.Full.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms T17.GroupRun.G03.Full.verified

#print axioms T17.GroupRun.G03.Full.actual
