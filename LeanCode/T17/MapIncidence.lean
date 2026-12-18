import T17.MapEuler
import T17.Degrees

/-! A10. Contact degrees and simple short facial walks. -/

noncomputable section
open Finset T17.Counts
namespace T17.Drawing

variable {E F : Type}

/-- Darts are exactly the ordered adjacent pairs with no multiplicity. -/
structure Contacts (Y : Config) (M : Map E F) : Prop where
  simple : ∀ d e, M.src d = M.src e → M.src (rev d) = M.src (rev e) → d = e
  edges : ∀ i j, j ∈ neighbors Y i ↔ ∃ d, M.src d = i ∧ M.src (rev d) = j

variable {Y : Config} {M : Map E F}

theorem Contacts.adj (h : Contacts Y M) (d : Dart E) :
    M.src (rev d) ∈ neighbors Y (M.src d) := (h.edges _ _).mpr ⟨d,rfl,rfl⟩

theorem Contacts.no_loop (h : Contacts Y M) (d : Dart E) : M.src (M.step d) ≠ M.src d :=
  (M.step_src d).symm ▸ (mem_neighbors.mp (h.adj d)).1

variable [Fintype E]

def outgoing (M : Map E F) (i : Label) : Finset (Dart E) := univ.filter fun d => M.src d = i

theorem Contacts.degree_eq (h : Contacts Y M) (i : Label) : (outgoing M i).card = degree Y i := by
  refine card_bij (fun d _ => M.src (rev d)) ?_ ?_ ?_
  · exact fun d hd => (h.edges _ _).mpr ⟨d,(mem_filter.mp hd).2,rfl⟩
  · exact fun d hd e he eq => h.simple d e ((mem_filter.mp hd).2.trans (mem_filter.mp he).2.symm) eq
  · intro j hj
    obtain ⟨d,hd,he⟩ := (h.edges _ _).mp hj
    exact ⟨d,mem_filter.mpr ⟨mem_univ _,hd⟩,he⟩

theorem Contacts.twice (h : Contacts Y M) : sumDeg Y = 2 * Fintype.card E := by
  simpa [sumDeg, ← h.degree_eq, outgoing, Dart] using
    (sum_fiberwise (univ : Finset (Dart E)) M.src (fun _ => (1:ℕ)))

theorem Contacts.no_return (h : Contacts Y M) (hd : Degrees Y) (d : Dart E) :
    M.src (M.step (M.step d)) ≠ M.src d := by
  intro he
  have hrev : M.step d = rev d := h.simple _ _ (M.step_src _) (by
    rw [rev_rev, ← M.step_src]; exact he)
  have fixed : (M.step ∘ rev) (rev d) = rev d := by simp [hrev]
  have eq : outgoing M (M.src (rev d)) = {rev d} := by
    ext e
    simp [outgoing]
    exact ⟨fun h' => by
      obtain ⟨n,hn⟩ := M.src_cycle (rev d) e h'.symm
      exact hn.symm.trans (Function.iterate_fixed fixed n),
      fun h' => congrArg M.src h'⟩
  have z := h.degree_eq (M.src (rev d))
  rw [eq,card_singleton] at z
  have k := hd.lower (M.src (rev d))
  omega

variable [DecidableEq E] [DecidableEq F]

def boundary (M : Map E F) (f : F) : Finset (Dart E) := univ.filter fun d => M.face d = f

omit [DecidableEq E] in
@[simp] theorem mem_boundary {d : Dart E} {f : F} : d ∈ boundary M f ↔ M.face d = f := by
  simp [boundary]

theorem Contacts.three (h : Contacts Y M) (hd : Degrees Y) (f : F) :
    3 ≤ (boundary M f).card := by
  obtain ⟨d,rfl⟩ := M.face_onto f
  have p : M.step d ≠ d := fun eq => h.no_loop _ (congrArg M.src eq)
  have q : M.step (M.step d) ≠ M.step d := fun eq => p (M.step.injective eq)
  have r : M.step (M.step d) ≠ d := fun eq => h.no_return hd _ (congrArg M.src eq)
  let s : Finset (Dart E) := {M.step (M.step d), M.step d, d}
  have hs : s.card = 3 := by simp [s,p,q,r]
  have he : s ⊆ boundary M (M.face d) := by
    intro e et
    simp only [s, mem_insert, mem_singleton] at et
    rcases et with rfl|rfl|rfl <;> simp [M.step_face]
  exact hs.ge.trans (card_le_card he)

theorem Contacts.simple_boundary (h : Contacts Y M) (hd : Degrees Y)
    {f : F} (hf : (boundary M f).card ≤ 4) :
    Set.InjOn M.src ↑(boundary M f) := by
  intro d hd' e he' eq
  by_contra ne
  have h₁ : M.step d ≠ d := fun e => h.no_loop _ (congrArg M.src e)
  have h₂ : M.step (M.step d) ≠ d := fun e => h.no_return hd _ (congrArg M.src e)
  have h₃ : M.step (M.step d) ≠ M.step d := fun e => h₁ (M.step.injective e)
  have h₄ : M.step d ≠ e := fun p => h.no_loop _ ((congrArg M.src p).trans eq.symm)
  have h₅ : M.step (M.step d) ≠ e := fun p => h.no_return hd _ ((congrArg M.src p).trans eq.symm)
  have h₆ : M.step e ≠ e := fun p => h.no_loop _ (congrArg M.src p)
  have h₇ : M.step e ≠ d := fun p => h.no_loop _ ((congrArg M.src p).trans eq)
  have h₈ : M.step e ≠ M.step d := fun p => ne (M.step.injective p.symm)
  have h₉ : M.step e ≠ M.step (M.step d) := fun p => h₄ (M.step.injective p.symm)
  let s : Finset (Dart E) := {M.step e, M.step (M.step d), M.step d, d, e}
  have hs : s.card = 5 := by simp [s,ne,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉]
  have he : s ⊆ boundary M f := by
    intro k hk
    have a := mem_boundary.mp hd'
    have b := mem_boundary.mp he'
    simp only [s, mem_insert, mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp [M.step_face,a,b]
  have := card_le_card he
  omega

end T17.Drawing

