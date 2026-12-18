import T17.ContractThick
import T17.ContractOct
import T17.MapQuotient
import T17.MapPick
import T17.MapConnected

/-! Reduction to the octahedron using contraction and the preserved
cycle separation property. This proof uses the checked vertex-split relation. -/
namespace T17.Maps.Layers
open T17.Drawing Finset
open scoped Classical

theorem reduce_mesh (n : ℕ) : ∀ G : AdjTable, Mesh G →
    Linked G (support G) → Separates G →
    (support G).card = n+6 →
    (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card →
    Stack (n+6) G := by
  induction n with
  | zero => exact fun _ m _ _ hn hw => .oct (Base.identify (Base.six_of_sum m hn hw))
  | succ n ih =>
    intro G m hc hs hn hw
    exact
      let ⟨u,v,a,b,c⟩ := m.contract hc hs (by omega) hw
      have hv : v ∈ support G := mem_support.mpr ⟨_,m.rev c.edge⟩
      have ne : (support (merge G u v)).card = n + 6 := by
        rw [c.merge_support,card_erase_of_mem hv,hn]
        omega
      Stack.contract c ne (ih _ (c.merge_mesh m) (c.merge_conn hc) (c.merge_separates m hs)
        ne (c.weight hw))

theorem connected_reduction : ConnectedReducible :=
  fun T ht hp _ hw hconn =>
    have s := relation_support ht.toRegular
    have he : (support (relation T)).card = 11 + 6 := by rw [s];decide
    have e : (∑ i ∈ support (relation T), (hood (relation T) i).card) + 12 =
        6 * (support (relation T)).card := by
      rw [s]
      exact (congrArg (· + 12) ((sum_congr rfl (fun i _ =>
        congrArg Finset.card (relation_hood T i))).trans hw)).trans
          (by decide : 90 + 12 = 6 * (univ : Finset Label).card)
    reduce_mesh 11 _ (relation_mesh ht.toRegular hp) hconn (sphere_separation ht hp) he e

end T17.Maps.Layers
#print axioms T17.Maps.Layers.connected_reduction

