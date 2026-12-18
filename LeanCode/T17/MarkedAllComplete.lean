import T17.MarkedAll
import T17.MarkedSigned
import T17.OrdinaryComplete

/-! # C08. The complete numerical comparison

All eleven ordinary slacks, the interpolated two-anchor tests and
both possible normal signs are now unconditional. The application
to actual marked configurations uses the geometric lemmas of A11.
-/
namespace T17

theorem C08 : Anchors.Local.Ordered :=
  Anchors.MarkCode.complete Anchors.MarkCode.allSigns Anchors.PlainProof.ordinary

theorem C08_boxes : Anchors.Local.BoxTests := C08.unordered

end T17

