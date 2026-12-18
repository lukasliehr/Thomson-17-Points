import T17.MarkedFitFormula
import T17.LabelsGridCheck

/-! Monomial data format for the marked C08 comparisons. All powers are
in physical Gram coordinates r,s,t, with r varying fastest. -/
namespace T17.Anchors.MarkCode
open T17.Anchors.PlainProof CAP.Bernstein
noncomputable section

def markUnit : ℕ := 2^256 * 5^190 * 3 * 867^24

def markProto : Params := ⟨14,2048,1024,0,1,0,1,0,1,0,1,0,1,0,1,0,1⟩

def oddProto := { markProto with n := 13 }

def markAxis (n : Fin 11) : Band :=
  if n.val < 8 then 2 else if n.val < 10 then 4 else 3

end
end T17.Anchors.MarkCode

