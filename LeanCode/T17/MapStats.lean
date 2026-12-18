import T17.MapIncidence

/-! A10. Counting the facial walks, including disconnected drawings. -/

noncomputable section
open Finset T17.Counts Module
namespace T17.Drawing
variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
variable {Y : Config} {M : Map E F}

def numFaces (M : Map E F) (n : ℕ) :=
  (univ.filter (fun f => (boundary M f).card = n)).card

def excess (M : Map E F) := ∑ f, ((boundary M f).card - 4)

omit [DecidableEq E] in
theorem face_sum (M : Map E F) : ∑ f, (boundary M f).card = 2 * Fintype.card E := by
  simpa [boundary,Dart] using (sum_fiberwise (univ : Finset (Dart E)) M.face (fun _ => (1:ℕ)))

theorem face_identity (h : Contacts Y M) (hd : Degrees Y) :
    2 * Fintype.card E + numFaces M 3 = 4 * Fintype.card F + excess M :=
  have eq (f : F) : (boundary M f).card + (if (boundary M f).card = 3 then 1 else 0) =
      4 + ((boundary M f).card - 4) := by have := h.three hd f; split <;> omega
  by simpa [sum_add_distrib,face_sum,numFaces,excess,mul_comm] using
       (sum_congr (s₁ := univ) rfl (fun f _ => eq f))

omit [DecidableEq E] in
theorem tri_incidence (M : Map E F) :
    3 * numFaces M 3 ≤ 2 * Fintype.card E :=
  have eq (f : F) : 3 * (if (boundary M f).card = 3 then 1 else 0) ≤
      (boundary M f).card := by split <;> omega
  by simpa only [← mul_sum, sum_boole, Nat.cast_id, face_sum,numFaces] using
       (sum_le_sum (s := univ) (fun f _ => eq f))

def stats (h : Contacts Y M) (hd : Degrees Y) (K : Fan M) : DrawingStats Y where
  edges := Fintype.card E
  triangles := numFaces M 3
  extraComponents := components M - 1
  excess := excess M
  twice := h.twice
  incidence := tri_incidence M
  euler := by
    have h₁ := euler M K
    have h₂ := face_identity h hd
    have h₃ := components_pos M
    omega

theorem small_faces (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (f : F) :
    (boundary M f).card = 3 ∨ (boundary M f).card = 4 :=
  have h₁ := h.three hd f
  have h₂ : excess M = 0 := hr.triQuad
  have h₃ : (boundary M f).card - 4 ≤ excess M :=
    single_le_sum (f := fun t => (boundary M t).card - 4) (fun _ _ => Nat.zero_le _) (mem_univ f)
  by omega

theorem quad_count (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) : numFaces M 4 + Fintype.card E = 45 := by
  have eq (f : F) : (if (boundary M f).card = 3 then 1 else 0 : ℕ) +
      (if (boundary M f).card = 4 then 1 else 0) = 1 := by
    rcases small_faces h hd K hr f with e|e <;> simp [e]
  have ht : numFaces M 3 + numFaces M 4 = Fintype.card F := by
    simpa [sum_add_distrib,numFaces] using sum_congr (s₁ := univ) rfl (fun f _ => eq f)
  have hc : components M - 1 = 0 := hr.connected
  have hs : excess M = 0 := hr.triQuad
  have h₁ := euler M K
  have h₂ := face_identity h hd
  have h₃ := components_pos M
  omega


def Adj (Y : Config) (i j : Label) : Prop := j ∈ neighbors Y i
abbrev Reach (Y : Config) := Relation.ReflTransGen (Adj Y)

omit [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] in
theorem connected (h : Contacts Y M) (hc : components M = 1) (i j : Label) : Reach Y i j := by
  classical
  let C := LinearMap.ker (grad M.src).mulVecLin
  let one : C := ⟨fun _ => 1, (grad_ker _ _).mpr (fun _ => rfl)⟩
  have ho : one ≠ 0 := fun e => one_ne_zero (show (1:ℝ) = 0 from congrFun (congrArg Subtype.val e) i)
  let x := fun v => if Reach Y i v then (1:ℝ) else 0
  have hx : x ∈ C := (grad_ker _ _).mpr fun d => by
    have eq : Reach Y i (M.src d) ↔ Reach Y i (M.src (rev d)) :=
      ⟨fun p => p.tail (h.adj d), fun p => p.tail (by simpa [Adj] using h.adj (rev d))⟩
    simp only [x,eq]
  have hs : (⟨x,hx⟩ : C) ∈ Submodule.span ℝ ({one} : Set C) := by
    rw [(finrank_eq_one_iff_of_nonzero one ho).mp hc]
    exact Submodule.mem_top
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hs
  have eu (v) : k = x v := by
    simpa [one] using congrFun (congrArg Subtype.val hk) v
  have hh := (eu i).symm.trans (eu j)
  by_contra hn
  simp [x,hn,show Reach Y i i from Relation.ReflTransGen.refl] at hh

theorem reduced_connected (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (i j : Label) : Reach Y i j :=
  have hc : components M - 1 = 0 := hr.connected
  have hp := components_pos M
  connected h (by omega) i j

end T17.Drawing

