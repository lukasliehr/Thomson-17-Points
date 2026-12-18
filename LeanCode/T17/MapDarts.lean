import T17.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Oriented darts for a spherical map.  Both sides of an edge are kept,
    including on a bridge.  Faces are the cycles of the successor permutation. -/

noncomputable section
open Matrix Module
namespace T17.Drawing

abbrev Dart (E : Type) := Bool × E
abbrev Label := Fin 17

variable {E F : Type}

def rev (d : Dart E) : Dart E := (!d.1, d.2)
@[simp] theorem rev_rev (d : Dart E) : rev (rev d) = d := by simp [rev]

structure Map (E F : Type) where
  src : Dart E → Label
  face : Dart E → F
  step : Equiv.Perm (Dart E)
  src_onto : Function.Surjective src
  face_onto : Function.Surjective face
  step_src : ∀ d, src (step d) = src (rev d)
  step_face : ∀ d, face (step d) = face d
  src_cycle : ∀ d e, src d = src e → ∃ n : ℕ, (step ∘ rev)^[n] d = e
  face_cycle : ∀ d e, face d = face e → ∃ n : ℕ, (⇑step)^[n] d = e

/-- A local test for spherical layout.  An auxiliary fan has one triangle
    for each oriented edge, with common apex away from the graph.  K d e
    is the signed coverage of the point just to the left of dart d by the
    fan triangle on edge e.  The first rule is the jump across an edge.
    The second rule expresses that between successive darts only fan spokes
    are crossed, each with the two opposite endpoint incidence signs. -/
structure Fan [DecidableEq E] (M : Map E F) where
  K : Dart E → E → ℝ
  jump : ∀ e k, K (false,e) k - K (true,e) k = if k = e then 1 else 0
  turn : ∀ d, ∃ x : Label → ℝ, ∀ k, K (M.step d) k - K d k =
    x (M.src (false,k)) - x (M.src (true,k))

def grad {A : Type} [DecidableEq A] (lab : Dart E → A) : Matrix E A ℝ :=
  Matrix.of fun e a => (if lab (false,e) = a then 1 else 0) -
                         (if lab (true,e) = a then 1 else 0)

theorem grad_apply {A : Type} [DecidableEq A] [Fintype A]
    (lab : Dart E → A) (x : A → ℝ) (e : E) :
    (grad lab).mulVecLin x e = x (lab (false,e)) - x (lab (true,e)) := by
  simp [grad, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem grad_ker {A : Type} [DecidableEq A] [Fintype A]
    (lab : Dart E → A) (x : A → ℝ) :
    x ∈ LinearMap.ker (grad lab).mulVecLin ↔ ∀ d, x (lab d) = x (lab (rev d)) :=
  ⟨fun h ⟨b,e⟩ =>
    have he := sub_eq_zero.mp ((grad_apply lab x e).symm.trans (congrFun (LinearMap.mem_ker.mp h) e))
    by cases b; exact he; exact he.symm,
   fun h => LinearMap.mem_ker.mpr (funext fun e =>
     (grad_apply lab x e).trans (sub_eq_zero.mpr (h (false,e))))⟩

theorem descend {A : Type} (lab : Dart E → A) (σ : Dart E → Dart E)
    (surj : Function.Surjective lab)
    (cyc : ∀ d e, lab d = lab e → ∃ n : ℕ, σ^[n] d = e)
    (x : Dart E → ℝ) (hx : ∀ d, x (σ d) = x d) :
    ∃ y : A → ℝ, ∀ d, y (lab d) = x d := by
  obtain ⟨s,hs⟩ := surj.hasRightInverse
  refine ⟨x ∘ s,fun d => ?_⟩
  have eqn : ∀ n : ℕ, x (σ^[n] d) = x d := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',hx,ih]
  obtain ⟨n,hn⟩ := cyc d (s (lab d)) (hs _).symm
  exact (congrArg x hn.symm).trans (eqn n)

def lift {A : Type} (lab : Dart E → A) : (A → ℝ) →ₗ[ℝ] (Dart E → ℝ) where
  toFun x := x ∘ lab
  map_add' _ _ := rfl
  map_smul' _ _ := rfl



def components (M : Map E F) : ℕ := finrank ℝ (LinearMap.ker (grad M.src).mulVecLin)

theorem components_pos (M : Map E F) : 0 < components M :=
  have he : (fun _ : Label => (1:ℝ)) ∈ LinearMap.ker (grad M.src).mulVecLin :=
    (grad_ker _ _).mpr fun _ => rfl
  finrank_pos_iff.mpr ⟨⟨⟨_,he⟩,0, fun h => by
    have e : (1:ℝ) = 0 := congrFun (congrArg Subtype.val h) 0
    exact one_ne_zero e⟩⟩


variable [Fintype F] [DecidableEq F]

theorem components_dual (M : Map E F) :
    components M = finrank ℝ (LinearMap.ker (grad M.face).mulVecLin) := by
  let A := LinearMap.ker (grad M.src).mulVecLin
  let B := LinearMap.ker (grad M.face).mulVecLin
  have eu : A.map (lift M.src) = B.map (lift M.face) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have he := (grad_ker _ _).mp hx
      obtain ⟨y,hy⟩ := descend M.face M.step M.face_onto M.face_cycle (x ∘ M.src) (fun d => by
        rw [Function.comp_apply,Function.comp_apply,M.step_src]; exact (he d).symm)
      exact ⟨y, (grad_ker _ _).mpr (fun d => by rw [hy,hy]; exact he d), funext hy⟩
    · rintro ⟨y,hy,rfl⟩
      have he := (grad_ker _ _).mp hy
      obtain ⟨x,hx⟩ := descend M.src (M.step ∘ rev) M.src_onto M.src_cycle
        (y ∘ M.face) (fun d => by
          simp only [Function.comp_apply, M.step_face]; exact (he d).symm)
      exact ⟨x, (grad_ker _ _).mpr (fun d => by rw [hx,hx]; exact he d), funext hx⟩
  have ea := (A.equivMapOfInjective (lift M.src) M.src_onto.injective_comp_right).finrank_eq
  have eb := (B.equivMapOfInjective (lift M.face) M.face_onto.injective_comp_right).finrank_eq
  rw [eu] at ea
  exact ea.trans eb.symm

end T17.Drawing

