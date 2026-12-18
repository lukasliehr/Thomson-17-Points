import T17.MapDarts

/-! Euler's identity from incidence matrices. The fan integrates an arbitrary
    circulation on the primal graph to a potential on its dual. -/

noncomputable section
open Matrix Module Finset
namespace T17.Drawing

variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

omit [DecidableEq E] in
theorem boundary_zero (M : Map E F) :
    LinearMap.range (grad M.face).mulVecLin ≤ LinearMap.ker (grad M.src)ᵀ.mulVecLin := by
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.mem_ker]
  ext v
  let f : Dart E → ℝ := fun d => (if M.src d = v then 1 else 0) * x (M.face d)
  have h : ∑ d, (f d - f (M.step d)) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp, sub_self]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib] at h
  rw [Matrix.mulVecLin_apply]
  change (∑ i, (grad M.src)ᵀ v i * (grad M.face).mulVecLin x i) = 0
  refine Eq.trans (sum_congr rfl (fun e _ => ?_)) h
  rw [grad_apply]
  simp only [grad, Matrix.transpose_apply, Matrix.of_apply, f, M.step_src,
    M.step_face, rev, Bool.not_true, Bool.not_false]
  ring

theorem integrate (M : Map E F) (K : Fan M) (x : E → ℝ)
    (hx : x ∈ LinearMap.ker (grad M.src)ᵀ.mulVecLin) :
    x ∈ LinearMap.range (grad M.face).mulVecLin := by
  let f : Dart E → ℝ := fun d => ∑ k, K.K d k * x k
  have hf (d : Dart E) : f (M.step d) = f d := by
    obtain ⟨a,ha⟩ := K.turn d
    have h : (grad M.src)ᵀ *ᵥ x = 0 := LinearMap.mem_ker.mp hx
    have ht : x ⬝ᵥ (grad M.src) *ᵥ a = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, h, zero_dotProduct]
    apply sub_eq_zero.mp
    unfold f
    rw [← sum_sub_distrib]
    change ∑ k, x k * ((grad M.src).mulVecLin a) k = 0 at ht
    refine Eq.trans (sum_congr rfl (fun k _ => ?_)) ht
    rw [← sub_mul, ha, grad_apply, mul_comm]
  obtain ⟨a,ha⟩ := descend M.face M.step M.face_onto M.face_cycle f hf
  refine ⟨a,funext fun e => ?_⟩
  rw [grad_apply,ha,ha]
  unfold f
  simp [← sum_sub_distrib, ← sub_mul, K.jump]

theorem euler (M : Map E F) (K : Fan M) :
    17 + Fintype.card F = Fintype.card E + 2 * components M := by
  have eqn : LinearMap.range (grad M.face).mulVecLin = LinearMap.ker (grad M.src)ᵀ.mulVecLin :=
    le_antisymm (boundary_zero M) (integrate M K)
  have v : (grad M.src).rank + components M = 17 := by
    simpa [Matrix.rank, components,finrank_pi] using (grad M.src).mulVecLin.finrank_range_add_finrank_ker
  have f : (grad M.face).rank + components M = Fintype.card F := by
    rw [components_dual M]
    simpa [Matrix.rank,finrank_pi] using (grad M.face).mulVecLin.finrank_range_add_finrank_ker
  have e : (grad M.src).rank + (grad M.face).rank = Fintype.card E := by
    have t := (grad M.src)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [← eqn, finrank_pi] at t
    rw [← Matrix.rank_transpose (grad M.src)]
    exact t
  omega

end T17.Drawing

