import T17.ContractReduce
import T17.MapThrough15
import T17.ScreenChain
import T17.Screen6Top5

/-! The octahedron-to-fifteen table and the contraction argument are
proved. Only the last two split catalogues are needed to reach the roots. -/
namespace T17
namespace Maps.Layers

def LastLayers : Prop :=
  ∃ (src₁ src₂ : List Row) (dst : List Graph),
    output14 = src₁.map Row.g ∧ level 15 src₁ (src₂.map Row.g) = true ∧
    level 16 src₂ dst = true ∧
    ∀ g ∈ dst, ∃ t, Root t ∧ Iso g t

theorem LastLayers.supply (h : LastLayers) : GeneratedConnected :=
  let ⟨src₁,src₂,dst,he,h15,h16,hb⟩ := h
  have h₁ : Covers 15 (src₁.map Row.g) := he ▸ reach15
  have h₂ := h₁.extend (by decide) h15
  generate_connected (h₂.extend (by decide) h16) hb connected_reduction

end Maps.Layers

set_option maxRecDepth 10000 in
theorem treesFive : Screen5.TreesPass Screen5.Keys5.finalRows :=
  have hs : ∀ g ∈ Screen6.Top5.remaining, g ∈ Labels.targets.map Labels.Row.graph :=
    by decide +kernel
  fun q h _ ha hu hp =>
    ⟨q,hs q (Screen6.Top5.sound h ha hu.le hp),Maps.Iso.refl _⟩

end T17
#print axioms T17.Maps.Layers.LastLayers.supply
#print axioms T17.treesFive

