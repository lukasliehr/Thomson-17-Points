import T17.MapHullDomain
import T17.Screen6HullPrice
noncomputable section
open CAP T17.Labels T17.Drawing
namespace T17.Maps.Walk.Hull

def test (S : State) (s w : ℕ) :=
  layout S s && PriceHull.FastRoot.check ⟨s,[.price w]⟩

theorem finish {C : Cell} {ts : List Graph} {k s w : ℕ} (h : test C.state s w = true) :
    LocalBy ts k C :=
  fun _ _ hc _ _ _ _ path _ hex =>
    let ⟨q,r⟩ := hex
    let ⟨hl,hp⟩ := Bool.and_eq_true_iff.mp h
    ⟨q,r,Or.inr (fun hv _ ha hu hd =>
      hu.not_gt (PriceHull.FastRoot.valid (a := ⟨s,[.price w]⟩) hp ha
        (domain_valid hc.grid.toTrueAt path r hv hd hl)))⟩

theorem branch {C : Cell} {ts : List Graph} {k : ℕ} {a : PriceHull.Instance}
    (hl : layout C.state a.slots = true) (h : a.check = true) : LocalBy ts k C :=
  fun _ _ hc _ _ _ _ path _ hex =>
    let ⟨q,r⟩ := hex
    ⟨q,r,Or.inr (fun hv _ ha hu hd => hu.not_gt (PriceHull.Instance.valid h ha
      (domain_valid hc.grid.toTrueAt path r hv hd hl)))⟩

end T17.Maps.Walk.Hull
#print axioms T17.Maps.Walk.Hull.finish
#print axioms T17.Maps.Walk.Hull.branch
