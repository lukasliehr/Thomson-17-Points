import T17.GroupRunG09FullJoin

namespace T17.GroupRun.G09
open Trees Grouped

theorem reduced : Speed.Ties.Covered Full.row Full.group :=
  Speed.Ties.Covered.checked Full.orbit_ok Full.closed Full.verified

theorem take {ids : List ℕ} (more : Speed.Ties.Outstanding (Full.group.index :: ids)) :
    Speed.Ties.Outstanding ids :=
  Speed.Ties.take_group Full.target Full.listed Full.aligned reduced more

end T17.GroupRun.G09
#print axioms T17.GroupRun.G09.reduced
#print axioms T17.GroupRun.G09.take
#print axioms T17.GroupRun.G09.Full.actual
