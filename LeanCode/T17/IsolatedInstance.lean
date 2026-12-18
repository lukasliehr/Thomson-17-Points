import T17.IsolatedScalar
import T17.IsolatedRows
import CAP.Wsos.Cheb

/-! The concrete narrow typed witness, in the paper label order. -/

noncomputable section
namespace T17.Isolated.Raw
open T17.Inner (pairs triples)

/-- The coordinate on the unit interval [-1,1] for normalized inner products. -/
def normalized (i j : I) (u : ℝ) := (2*u - (cell i j).lower - (cell i j).upper) / ((cell i j).upper - (cell i j).lower)

def ampRow (i j : I) (m : Fin 5) :=
  ampRows.getD (CAP.slot 10 ampIndex (5*(17*i.val + j.val) + m.val)) 0

def shareRow (i j k : I) :=
  shareRows.getD (CAP.slot 10 shareIndex (17*(17*i.val + j.val) + k.val)) 0

def amplitude : Amplitude := fun i m r j u =>
  ∑ d : Fin 5, (signed (CAP.slot 45 (ampRow i j m) (65*d.val+r.val)) : ℝ) / 2^40 *
    CAP.Wsos.tV (normalized i j u) d.val

def share : Share := fun i j k u =>
  ∑ d : Fin 9, (signed (CAP.slot 45 (shareRow i j k) d.val) : ℝ) / 2^40 *
    CAP.Wsos.tV (normalized i j u) d.val

def narrow := cert amplitude share

def PairsOK : Prop := ∀ i j : I, i < j → PairValid narrow i j

def TriplesOK : Prop := ∀ i j k : I, i < j → j < k → TripleValid narrow i j k

theorem narrow_bound : target ≤ triples narrow.c - narrow.C0 - narrow.Z0 - pairs narrow.eps :=
  numeric amplitude share

end T17.Isolated.Raw



