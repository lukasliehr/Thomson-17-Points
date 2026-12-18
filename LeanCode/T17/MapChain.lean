import T17.MapOctahedron
import T17.MapFastLayers

/-! A linked certificate from the exact octahedron.  The high bits of
    the newer packed format are erased only after proving that this leaves
    every graph6 bit unchanged. -/
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
open T17.Labels (Vertex edge upper allPairs_sound)

def plain (g : Graph) := g % 2^138

theorem upper_test (g i j : ℕ) :
    upper g i j = g.testBit (137 - (i + j * (j-1)/2)) := by
  let k := 137 - (i + j*(j-1)/2)
  change Nat.beq (1 &&& (g >>> k)) 1 = g.testBit k
  apply Bool.eq_iff_iff.mpr
  simp [Nat.one_and_eq_mod_two,Nat.beq_eq,Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]

theorem plain_edge (g : Graph) (i j : Vertex) : edge (plain g) i j = edge g i j := by
  have e (a b : ℕ) : upper (plain g) a b = upper g a b := by
    rw [upper_test,upper_test,plain,Nat.testBit_mod_two_pow,
      decide_eq_true (show 137 - (a + b*(b-1)/2) < 138 by omega),Bool.true_and]
  simp only [edge,e]

inductive Chain : ℕ → List Graph → Prop where
  | start (g : Graph) (h : ∀ i j, edge g i j = octahedral i j) : Chain 6 [g]
  | slots {n l} (h : Chain n (l.map plain)) : Chain n l
  | step {n l r} (h : Chain n l) (e : Exhausts n l r) : Chain (n+1) r

theorem through11 : Chain 11 output10 := by
  obtain ⟨a,b,c,d⟩ := links
  have e : Chain 6 (input6.map Row.g) := by
    rw [origin.1]
    exact .start _ fun i j => eq_of_beq (allPairs_sound origin.2 i j)
  have h₇ := e.step complete6
  rw [a] at h₇
  have h₈ := h₇.step complete7
  rw [b] at h₈
  have h₉ := h₈.step complete8
  rw [c] at h₉
  have h₁₀ := h₉.step complete9
  rw [d] at h₁₀
  exact h₁₀.step complete10

theorem transport {n : ℕ} {l : List Graph} (h : Chain n (l.map plain)) :
    Chain n l ∧ ∀ g ∈ l, ∀ i j, edge (plain g) i j = edge g i j :=
  ⟨.slots h,fun g _ => plain_edge g⟩

end T17.Maps.Layers
#print axioms T17.Maps.Layers.through11

