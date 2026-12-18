import T17.MapMesh
import T17.MapBatchJoin

/-! The original connected component supplies a connected completion,
    so the reduction only needs to range over connected pure maps. -/
noncomputable section
open T17.Drawing T17.Counts T17.Labels
namespace T17.Maps

open Layers
open scoped Classical

def Layers.ConnectedReducible : Prop :=
  ∀ T : Atlas, T.Sphere → T.Pure → T.Envelope 6 → (∑ i, T.degree i) = 90 →
    Linked (relation T) (support (relation T)) → Stack 17 (relation T)

def GeneratedConnected : Prop :=
  ∀ T : Atlas, T.Sphere → T.Pure → T.Envelope 6 → (∑ i, T.degree i) = 90 →
    Linked (relation T) (support (relation T)) → ∃ g p, Root g ∧ Reads T g p

theorem Layers.generate_connected {l : List Graph} (h : Covers 17 l)
    (endpoints : ∀ g ∈ l, ∃ t, Root t ∧ Iso g t) (red : ConnectedReducible) :
    GeneratedConnected := by
  intro T hs hp he hm hconn
  obtain ⟨g,hg,p,e⟩ := h _ ((red T hs hp he hm hconn).built le_rfl
    (fun _ _ h' => final_budget he h'))
  obtain ⟨q,hq,j,r⟩ := endpoints g hg
  refine ⟨q,j.symm.trans p,hq,fun i k => ?_⟩
  have eq := (r (j.symm i) (j.symm k)).symm.trans (e _ _)
  simp only [j.apply_symm_apply,relation] at eq
  rw [eq,decide_eq_true_iff]
  rfl

theorem carries {A T : Atlas} {n : ℕ} (path : T.Reverse A n) (i j : Vertex)
    (e : A.edge i j) : T.edge i j := by
  induction path with
  | start => exact e
  | erase s hm can r ih => exact ih (Or.inl e)

variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
variable {Y : Config} {M : Map E F}

theorem connected_completion (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) {T : Atlas} (ht : T.Regular) {k : ℕ}
    (path : T.Reverse h.atlas k) : Linked (relation T) (support (relation T)) := by
  rw [relation_support ht]
  intro P cl x _ px y _
  have ind (i j) (e : Reach Y i j) : P i → P j := by
    induction e with
    | refl => exact id
    | tail _ e ih =>
      exact fun p => cl _ _ (Finset.mem_univ _) (Finset.mem_univ _)
        (relation_edge.mpr (carries path _ _ e)) (ih p)
  exact ind x y (reduced_connected h hd K hr x y) px

end T17.Maps
#print axioms T17.Maps.Layers.generate_connected

