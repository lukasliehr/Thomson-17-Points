import T17.GroupRunG20FullJoin

namespace T17.GroupRun.G20
open Trees Grouped

theorem reduced : Speed.Orbit.Covered Full.row Full.group :=
  Speed.Orbit.Covered.checked Full.orbit_ok Full.closed Full.verified

theorem take {ids : List ℕ} (more : Speed.Orbit.Outstanding (Full.group.index :: ids)) :
    Speed.Orbit.Outstanding ids :=
  Speed.Orbit.take_group Full.target Full.listed Full.aligned reduced more

end T17.GroupRun.G20
#print axioms T17.GroupRun.G20.reduced
#print axioms T17.GroupRun.G20.take
#print axioms T17.GroupRun.G20.Full.actual
