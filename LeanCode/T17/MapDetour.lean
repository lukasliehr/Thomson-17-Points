import T17.MapRefine

/-! Reroute each crossing of the new edge onto one side of the quadrilateral. -/

noncomputable section
open scoped Classical
namespace T17.Drawing.Atlas

variable {A : Atlas} {x u y v a b i j : Label}

def detour (x u y : Label) : Route → Route
  | [] => []
  | (i,j) :: L =>
    let r := detour x u y L
    if i = x ∧ j = y then (x,u)::(u,y)::r
    else if i = y ∧ j = x then (y,u)::(u,x)::r
    else (i,j)::r

theorem detour_flux (x u y : Label) (L : Route) (i : Label) :
    flux (detour x u y L) i = flux L i := by
  induction L with
  | nil => rfl
  | cons ij L ih =>
    rcases ij with ⟨k,l⟩
    simp only [detour]
    unfold flux at ih ⊢
    split_ifs with h k
    · rcases h with ⟨rfl,rfl⟩; simp only [List.map_cons,List.sum_cons,ih]; ring
    · rcases k with ⟨rfl,rfl⟩; simp only [List.map_cons,List.sum_cons,ih]; ring
    · simp only [List.map_cons,List.sum_cons,ih]

theorem wind_step (i j a b : Label) (L : Route) :
    wind ((i,j)::L) a b = mark i j a b + wind L a b := by simp [wind]

theorem mark_rev (i j a b : Label) : mark j i a b = -mark i j a b := by
  unfold mark; ring

theorem mark_zero (hn : ¬Diagonal x y a b) : mark x y a b = 0 := by
  have f : ¬(x = a ∧ y = b) := fun z => hn (Or.inl ⟨z.1.symm,z.2.symm⟩)
  have g : ¬(x = b ∧ y = a) := fun z => hn (Or.inr ⟨z.2.symm,z.1.symm⟩)
  simp only [mark,hit]
  by_cases hx : x = a
  · rw [if_pos hx,if_neg (fun e => f ⟨hx,e⟩)]
    by_cases hy : x = b
    · rw [if_neg (fun e => g ⟨hy,e⟩)]; ring
    · rw [if_neg hy]; ring
  · rw [if_neg hx]
    by_cases hy : x = b
    · rw [if_neg (fun e => g ⟨hy,e⟩)]; ring
    · rw [if_neg hy]; ring

theorem detour_wind (u : Label) (xy : x ≠ y) (L : Route) (a b : Label) :
    wind (detour x u y L) a b =
    wind L a b + wind L x y * (mark x u a b + mark u y a b - mark x y a b) := by
  induction L with
  | nil => simp [detour,wind]
  | cons ij L ih =>
    rcases ij with ⟨i,j⟩
    simp only [detour,wind_step]
    split_ifs with h k
    · rcases h with ⟨rfl,rfl⟩
      rw [wind_step,wind_step,ih,show mark i j i j = 1 by simp [mark,hit,xy]]; ring
    · rcases k with ⟨rfl,rfl⟩
      rw [wind_step,wind_step,ih,mark_rev u i a b,mark_rev j u a b,
        mark_rev j i a b,show mark i j j i = -1 by simp [mark,hit,xy]]
      ring
    · have e : ¬Diagonal i j x y := by
        rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · exact h ⟨rfl,rfl⟩
        · exact k ⟨rfl,rfl⟩
      rw [wind_step,ih,mark_zero e]; ring

theorem Cut.fits (s : A.Cut x u y v) {L : Route} (fit : (A.split x u y v).Fits L) :
    A.Fits (detour x u y L) := by
  induction L with
  | nil => simp [Fits,detour]
  | cons ij L ih =>
    rcases ij with ⟨i,j⟩
    have hr := ih (fun e he => fit e (List.mem_cons_of_mem _ he))
    have ht : A.edge i j ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x) :=
      fit (i,j) List.mem_cons_self
    simp only [detour]
    split_ifs with h k
    · simpa [Fits,s.old.a.edge,s.old.b.edge] using hr
    · simpa [Fits,s.reg.rev s.old.b.edge,s.reg.rev s.old.a.edge] using hr
    · simpa [Fits,ht.resolve_right (fun z => z.elim h k)] using hr

end T17.Drawing.Atlas

