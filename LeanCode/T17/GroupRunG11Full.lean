import T17.GroupRunG11FullJoin
import T17.GroupShort

namespace T17.GroupRun.G11
open Trees Grouped

theorem reduced : Reduced Full.row Full.group :=
  Reduced.of_enabled Full.closed Full.verified

theorem take {ids : List ℕ} (more : Outstanding (Full.group.index :: ids)) :
    Outstanding ids :=
  take_group Full.target Full.listed Full.aligned reduced.covered more

end T17.GroupRun.G11
#print axioms T17.GroupRun.G11.reduced
#print axioms T17.GroupRun.G11.take
#print axioms T17.GroupRun.G11.Full.actual
