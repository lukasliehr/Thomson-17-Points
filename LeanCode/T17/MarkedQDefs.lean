import T17.MarkedWMove
import T17.LabelsMarkLink10
import T17.LabelsMarkLink11

/-! C08 case 8 has the unmarked third point of a one-common anchor.
The certificate treats both normal signs. -/
namespace T17.Anchors.MarkCode
open T17.Anchors.PlainProof
noncomputable section

def inputs8 (j k : Band) : Expand.Tables :=
  ⟨M10.table j k,M10.table j k,M11.table j k,
   M10.table_ok j k,M10.table_ok j k,M11.table_ok j k⟩

def Prepared8 (j k : Band) : Prop :=
  Expand.ready 8 j k (Expand.firstFactor 8 (inputs8 j k)) = true ∧
  Expand.ready 8 j k (Expand.secondFactor (inputs8 j k)) = true

end
end T17.Anchors.MarkCode
