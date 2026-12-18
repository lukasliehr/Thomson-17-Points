import T17.MapStats

/-! A10.  Removing one vertex does not disconnect the contact graph. -/

noncomputable section
open T17.Counts
namespace T17.Drawing

variable {E F : Type} {Y : Config} {M : Map E F}

def Away (Y : Config) (v i j : Label) : Prop := i ≠ v ∧ j ≠ v ∧ Adj Y i j
abbrev Avoid (Y : Config) (v : Label) := Relation.ReflTransGen (Away Y v)

theorem Contacts.reverse (h : Contacts Y M) {i j : Label} (he : Adj Y i j) : Adj Y j i := by
  obtain ⟨d,rfl,rfl⟩ := (h.edges _ _).mp he
  simpa [Adj] using h.adj (rev d)

theorem avoid_symm (h : Contacts Y M) {v i j : Label} (hp : Avoid Y v i j) : Avoid Y v j i := by
  induction hp with
  | refl => exact .refl
  | tail _ he ih => exact .head ⟨he.2.1,he.1,h.reverse he.2.2⟩ ih

theorem around_face (h : Contacts Y M)
    (simple : ∀ d e, M.face d = M.face e → M.src d = M.src e → d = e) (d : Dart E) :
    Avoid Y (M.src (M.step d)) (M.src d) (M.src (M.step (M.step d))) := by
  let v := M.src (M.step d)
  let w := M.step (M.step d)
  let Q := fun j => M.src j = v ∨ Avoid Y v (M.src w) (M.src j)
  have hf : M.face w = M.face d := by simp [w,M.step_face]
  have inv (n : ℕ) : M.face ((⇑M.step)^[n] w) = M.face d ∧ Q ((⇑M.step)^[n] w) := by
    induction n with
    | zero => exact ⟨hf,Or.inr .refl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(M.step_face _).trans ih.1,?_⟩
      by_cases hv : M.src ((⇑M.step)^[n] w) = v
      · have eq := simple _ (M.step d) (ih.1.trans (M.step_face d).symm) hv
        rw [eq]
        exact Or.inr .refl
      · by_cases he : M.src (M.step ((⇑M.step)^[n] w)) = v
        · exact Or.inl he
        · exact Or.inr ((ih.2.resolve_left hv).tail ⟨hv,he,by rw [M.step_src]; exact h.adj _⟩)
  obtain ⟨n,hn⟩ := M.face_cycle w d hf
  have hd : Q d := hn ▸ (inv n).2
  exact avoid_symm h (hd.resolve_left (Ne.symm (h.no_loop d)))

theorem neighbors_linked (h : Contacts Y M)
    (simple : ∀ d e, M.face d = M.face e → M.src d = M.src e → d = e)
    {v i j : Label} (hi : Adj Y v i) (hj : Adj Y v j) : Avoid Y v i j := by
  obtain ⟨d,hd,rfl⟩ := (h.edges _ _).mp hi
  obtain ⟨e,he,rfl⟩ := (h.edges _ _).mp hj
  let rot := (⇑M.step) ∘ rev
  have hk (k : Dart E) : M.src (rot k) = M.src k := by simp [rot,M.step_src]
  have hn (n : ℕ) : M.src (rot^[n] d) = v ∧
      Avoid Y v (M.src (rev d)) (M.src (rev (rot^[n] d))) := by
    induction n with
    | zero => exact ⟨hd,.refl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have eq := (hk _).trans ih.1
      refine ⟨eq,ih.2.trans ?_⟩
      have p := around_face h simple (rev (rot^[n] d))
      rw [M.step_src (M.step _),M.step_src,rev_rev,ih.1] at p
      exact p
  obtain ⟨n,eq⟩ := M.src_cycle d e (hd.trans he.symm)
  exact eq ▸ (hn n).2

theorem delete_vertex (h : Contacts Y M)
    (simple : ∀ d e, M.face d = M.face e → M.src d = M.src e → d = e)
    (v : Label) {i j : Label} (hi : i ≠ v) (hj : j ≠ v) (p : Reach Y i j) : Avoid Y v i j := by
  obtain ⟨d,hd⟩ := M.src_onto v
  let k := M.src (rev d)
  have hk : Adj Y v k := hd ▸ h.adj d
  let f (x : Label) := if x = v then k else x
  have link (x y : Label) (e : Adj Y x y) : Avoid Y v (f x) (f y) := by
    by_cases hx : x = v
    · subst x
      have hy := (mem_neighbors.mp e).1
      simpa [f,hy] using neighbors_linked h simple hk e
    by_cases hy : y = v
    · subst y
      simpa [f,hx] using neighbors_linked h simple (h.reverse e) hk
    simpa [f,hx,hy] using (Relation.ReflTransGen.single (show Away Y v x y from ⟨hx,hy,e⟩))
  have px : Avoid Y v (f i) (f j) := by
    clear hj
    induction p with
    | refl => exact .refl
    | tail _ h ih => exact ih.trans (link _ _ h)
  simpa [f,hi,hj] using px

variable [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
theorem no_cut_vertex (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (v : Label) {i j : Label} (hi : i ≠ v) (hj : j ≠ v) :
    Avoid Y v i j :=
  have hs (d e : Dart E) (hf : M.face d = M.face e) (he : M.src d = M.src e) : d = e :=
    have hl := small_faces h hd K hr (M.face e)
    h.simple_boundary hd (f := M.face e) (by omega) (mem_boundary.mpr hf) (mem_boundary.mpr rfl) he
  delete_vertex h hs v hi hj (reduced_connected h hd K hr i j)

end T17.Drawing

