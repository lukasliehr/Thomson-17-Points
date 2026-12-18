import T17.GroupRunG30Prices
import T17.GroupRunSingle
import T17.GroupRunG30RBase

/-! The only optional edge of group 30 is chord 83, labelled e23. -/
namespace T17.GroupRun.G30Costs
open Trees Grouped
noncomputable section

theorem one : Single G30.R.data 83 :=
  ⟨⟨G30.R.row.events[0]'(by decide),rfl,rfl,rfl⟩,rfl⟩

theorem direct {a b : ℕ} {f : Fragment} {s t : List ℕ}
    {en : Bool} {ops : List (Op ℕ)}
    (hf : layout f a b ops = true)
    (hp : ops.all (Speed.verify costs mask word) = true)
    (hs : straight 83 ops s = some t) :
    Piece G30.R.data en f a b s t :=
  single_piece (ops := ops) one hf (verify (ops := ops) hp) hs

end
end T17.GroupRun.G30Costs
#print axioms T17.GroupRun.G30Costs.direct
