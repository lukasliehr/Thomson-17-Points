import T17.GroupRunG10SecondJoin

namespace T17.GroupRun.G10
open Trees Grouped

theorem reduced : Speed.Ties.Covered Full.row Full.group :=
  Speed.Ties.Covered.checked Full.Second.orbit_ok Full.Second.closed Full.Second.verified

theorem take {ids : List ℕ} (more : Speed.Ties.Outstanding (Full.group.index :: ids)) :
    Speed.Ties.Outstanding ids :=
  Speed.Ties.take_group Full.target Full.listed Full.aligned reduced more

end T17.GroupRun.G10
#print axioms T17.GroupRun.G10.reduced
#print axioms T17.GroupRun.G10.take
#print axioms T17.GroupRun.G10.Full.Second.actual
