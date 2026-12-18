import T17.MapExpand
import T17.MapReach

/-! The bridge from legitimate contractions to the CAP generation lemma. -/
noncomputable section
open T17.Labels (Vertex edge vertex)
open T17.Drawing
open scoped Classical
namespace T17.Maps.Layers

inductive Stack : ℕ → AdjTable → Prop where
  | oct {G : AdjTable} (h : Same octahedral G) : Stack 6 G
  | contract {n : ℕ} {H : AdjTable} {u v a b : Vertex}
      (h : Contractible H u v a b)
      (size : (support (merge H u v)).card = n)
      (prev : Stack n (merge H u v)) : Stack (n+1) H

theorem Stack.built {n : ℕ} {H : AdjTable} (h : Stack n H) (hn : n ≤ 17)
    (budget : n = 17 → ∀ G, Same G H → eligible 16 G = true) : Built n H := by
  induction h with
  | oct e => exact .start e
  | @contract n H u v a b he hs _ ih =>
    refine .grow (ih (by omega) (fun t => False.elim (by omega)))
      (fun _ f p => he.inverse_split (by omega) hs f p) ?_
    intro G hg
    by_cases e : n = 16
    · rw [e]
      exact budget (by omega) G hg
    · simp [eligible,Nat.beq_eq,e]

def Reducible : Prop :=
  ∀ T : Atlas, T.Sphere → T.Pure → T.Envelope 6 → (∑ i, T.degree i) = 90 →
    Stack 17 (relation T)

theorem Reducible.decomposition (h : Reducible) : Decomposes :=
  fun T hs hp he hm => (h T hs hp he hm).built le_rfl (fun _ _ h' => final_budget he h')

theorem root_generation {l : List Graph} (h : Covers 17 l)
    (endpoints : ∀ g ∈ l, ∃ t, Root t ∧ Iso g t) (reduce : Reducible) : Generated :=
  generated h endpoints reduce.decomposition

end T17.Maps.Layers
#print axioms T17.Maps.Layers.root_generation

