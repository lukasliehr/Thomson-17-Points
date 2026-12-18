import T17.InnerScalar
import T17.InnerRows
import CAP.Wsos.Cheb

/-! The concrete i180 typed witness, in the source's original label order. -/

noncomputable section
namespace T17.Inner.Raw

/-- The coordinate on the unit interval [-1,1] for normalized inner products. -/
def normalized (i j : I) (u : ℝ) := (2*u - lo i j - hi i j) / (hi i j - lo i j)

def ampRow (i j : I) (m : Fin 5) :=
  ampRows.getD (CAP.slot 10 ampIndex (5*(17*i.val + j.val) + m.val)) 0

def shareRow (i j k : I) :=
  shareRows.getD (CAP.slot 10 shareIndex (17*(17*i.val + j.val) + k.val)) 0

def amplitude : Amplitude := fun i m r j u =>
  ∑ d : Fin 5, (signed (CAP.slot 45 (ampRow i j m) (64*d.val+r.val)) : ℝ) / 2^40 *
    CAP.Wsos.tV (normalized i j u) d.val

def share : Share := fun i j k u =>
  ∑ d : Fin 9, (signed (CAP.slot 45 (shareRow i j k) d.val) : ℝ) / 2^40 *
    CAP.Wsos.tV (normalized i j u) d.val

def i180 := cert amplitude share

def PairsOK : Prop := ∀ i j : I, i < j → i180.PairValid i j

def TriplesOK : Prop := ∀ i j k : I, i < j → j < k → i180.TripleValid i j k

theorem i180_bound : target ≤ triples i180.c - i180.C0 - i180.Z0 - pairs i180.eps :=
  numeric amplitude share

end T17.Inner.Raw

namespace T17
open Inner.Raw

theorem C13_of_checks (hp : PairsOK) (ht : TriplesOK) {Y : Config} (ha : admissible Y)
    (hb : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hn : nearTable (gram Y) referenceTable 0.179999) : penalized Y :=
  Inner.of_certificate i180 ⟨hp, ht, i180_bound⟩ ha hb hn

end T17

