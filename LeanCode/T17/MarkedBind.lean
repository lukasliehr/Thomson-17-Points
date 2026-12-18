import T17.MarkedTransfer

/-! Transfer the exact marked coefficient checks and the accepted Bernstein
sign on the unit chart to the whole corresponding closed Gram box. -/
namespace T17.Anchors.MarkCode
open T17.Anchors.PlainProof

theorem bridge (i : Case) (j k : Band) (extra : Bool) (c : Certificate)
    (hc : c.Accepts i j k extra = true) (hs : Labels.Floor.Safe c.box c.x c.y) :
    Passed i j k extra :=
  on_chart (transferred i j k extra c hc hs)

end T17.Anchors.MarkCode
#print axioms T17.Anchors.MarkCode.bridge
