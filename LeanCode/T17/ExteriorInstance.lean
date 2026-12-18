import T17.ExteriorScalar
import T17.ExteriorRows
import CAP.Wsos.Cheb

/-! The concrete aim typed witness, in the showcase label order. -/

noncomputable section
namespace T17.Exterior.Raw
open T17.Inner (pairs triples)

/-- The coordinate on the unit interval [-1,1] for normalized inner products. -/
def normalized (i j : I) (u : ℝ) := (2*u - (cell i j).lower - (cell i j).upper) / ((cell i j).upper - (cell i j).lower)

def ampRow (i j : I) (m : Fin 6) :=
  ampRows.getD (CAP.slot 10 ampIndex (6*(17*i.val + j.val) + m.val)) 0

def shareRow (i j k : I) :=
  shareRows.getD (CAP.slot 10 shareIndex (17*(17*i.val + j.val) + k.val)) 0

def amplitude : Amplitude := fun i m r j u =>
  ∑ d : Fin 6, (signed (CAP.slot 45 (ampRow i j m) (81*d.val+r.val)) : ℝ) / 2^42 *
    CAP.Wsos.tV (normalized i j u) d.val

def share : Share := fun i j k u =>
  ∑ d : Fin 11, (signed (CAP.slot 45 (shareRow i j k) d.val) : ℝ) / 2^42 *
    CAP.Wsos.tV (normalized i j u) d.val

def aim := cert amplitude share

def PairsOK : Prop := ∀ i j : I, i < j → aim.PairValid i j

def TriplesOK : Prop := ∀ i j k : I, i < j → j < k → aim.TripleValid i j k

theorem aim_bound : bottom ≤ triples aim.c - aim.C0 - aim.Z0 - pairs aim.eps :=
  numeric amplitude share

end T17.Exterior.Raw

namespace T17
open Exterior.Raw

/-- C14 on its explicit pair domain. Polynomials are evaluated by the
kernel-checked radial fits at the true chords. The open finite inputs
are the 136 scalar pair and 680 scalar triple inequalities of `aim`. -/
theorem C14_on_box (hp : PairsOK) (ht : TriplesOK) {Y : Config}
    (ha : admissible Y) (hs : stationary Y) (hb : Exterior.boxes Y)
    (hD : 0.302^2 < gapSq (gram Y) referenceTable) :
    106.050406066385725208 ≤ energy Y :=
  Exterior.on_box ha hs hb hD (aim.energy_bound ⟨hp, ht, aim_bound⟩ ha hb)

/-- C14 given the scalar checks and the two earlier geometric exclusions. -/
theorem C14_of_checks (hp : PairsOK) (ht : TriplesOK)
    {Y : Config} {r : Labels.Row} (ha : admissible Y) (hs : stationary Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hr : r ∈ Labels.targets) (hy : Labels.realizes Y r.additions)
    (hb : Labels.below Y (40/100)) (hD : 0.302^2 < gapSq (gram Y) referenceTable)
    (hz : Labels.noCommon Y r.additions) (hang : Labels.starLaws Y r) :
    106.050406066385725208 ≤ energy Y :=
  C14_on_box hp ht ha hs (Labels.exterior_boxes hr ha hy
    (Exterior.capped_of_gram hc) hb hz hang) hD

end T17

