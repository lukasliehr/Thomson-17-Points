import T17.MarkedWFormula
import T17.LabelsMarkedTables

/-! # C08 marked comparisons from exact coefficient tables

The anchor interpolation, linear charge and signed radical enclosures
are combined in physical coordinates before the final affine shift.
Each shifted coefficient comparison rounds downward by construction.
-/
namespace T17.Anchors.MarkCode
open T17.Anchors.PlainProof
noncomputable section
set_option maxRecDepth 64000
set_option maxHeartbeats 3000000

def source (i : Case) (j k : Band) : Expand.Tables :=
  ⟨evenData (firstID i) j k,evenData (nextID i) j k,oddData j k,
    even_ok _ _ _, even_ok _ _ _, odd_ok _ _⟩

theorem anchors (i : Case) :
    markAxis (firstID i) = anchor i ∧ markAxis (nextID i) = anchor i :=
  (by decide +kernel : ∀ i : Case, markAxis (firstID i) = anchor i ∧
    markAxis (nextID i) = anchor i) i

private theorem valid (i : Case) (j k : Band) (a b c : ℕ)
    (ha : CAP.Bernstein.dataOk markProto a = true)
    (hb : CAP.Bernstein.dataOk markProto b = true)
    (hc : CAP.Bernstein.dataOk oddProto c = true)
    (va : ∀ r s t : ℝ, CAP.Bernstein.pEval markProto a r s t =
      markUnit * fitP (firstID i) (markAxis (firstID i)) j k t r s)
    (vb : ∀ r s t : ℝ, CAP.Bernstein.pEval markProto b r s t =
      markUnit * fitP (nextID i) (markAxis (nextID i)) j k t r s)
    (vc : ∀ r s t : ℝ, CAP.Bernstein.pEval oddProto c r s t =
      markUnit * fitQ 10 j k t r s) :
    Expand.Correct ⟨a,b,c,ha,hb,hc⟩ i j k :=
  ⟨fun r s t => by simpa only [(anchors i).1] using! va r s t,
   fun r s t => by simpa only [(anchors i).2] using! vb r s t,vc⟩

theorem correct (i : Case) (j k : Band) :
    Expand.Correct (source i j k) i j k :=
  valid i j k (evenData (firstID i) j k) (evenData (nextID i) j k) (oddData j k)
    (even_ok _ _ _) (even_ok _ _ _) (odd_ok _ _) (even_eq _ _ _) (even_eq _ _ _) (odd_eq _ _)

def Certificate.Accepts (c : Certificate) (i : Case) (j k : Band) (e : Bool) : Bool :=
  Expand.accepts (source i j k) c i j k e

theorem transferred (i : Case) (j k : Band) (e : Bool) (c : Certificate)
    (hc : c.Accepts i j k e = true) (hs : Labels.Floor.Safe c.box c.x c.y) :
    InCube i j k e :=
  Expand.apply_mark (correct i j k) hc hs

end
end T17.Anchors.MarkCode

