import T17.MapAtlas

/-! The initial A12 presentation, extracted from the dart drawing. -/

noncomputable section
open T17.Counts Matrix Finset
open scoped Classical
namespace T17.Drawing
variable {E F : Type} {Y : Config} {M : Map E F}

def Contacts.pick (h : Contacts Y M) (i j : Label) (e : Adj Y i j) :=
  Classical.choose ((h.edges i j).mp e)

theorem Contacts.pick_spec (h : Contacts Y M) (i j : Label) (e : Adj Y i j) :
    M.src (h.pick i j e) = i ∧ target M (h.pick i j e) = j :=
  Classical.choose_spec ((h.edges i j).mp e)

theorem Contacts.pick_dart (h : Contacts Y M) (d : Dart E) (e : Adj Y (M.src d) (target M d)) :
    h.pick _ _ e = d :=
  h.simple _ _ (h.pick_spec _ _ e).1 (h.pick_spec _ _ e).2

def Contacts.atlas (h : Contacts Y M) : Atlas where
  edge := Adj Y
  turn i j := if e : Adj Y i j then target M (M.step (h.pick i j e)) else i

theorem Contacts.recover (h : Contacts Y M) (d : Dart E) :
    h.atlas.turn (M.src d) (target M d) = target M (M.step d) := by
  simp only [atlas, dif_pos (show Adj Y (M.src d) (target M d) from h.adj d),h.pick_dart]

theorem Contacts.arc (h : Contacts Y M) (d : Dart E) :
    h.atlas.Arc (M.src d) (M.src (M.step d)) (M.src (M.step (M.step d))) := by
  rw [M.step_src (M.step d),M.step_src d]
  exact ⟨h.adj d,h.recover d⟩

theorem Contacts.tri (h : Contacts Y M) {x u y : Label} (t : Triangle M x u y) : h.atlas.Tri x u y := by
  obtain ⟨d,rfl,rfl,rfl,e⟩ := t
  exact ⟨h.arc d, by simpa only [e] using h.arc (M.step d),
    by simpa only [e] using h.arc (M.step (M.step d))⟩

theorem Contacts.box (h : Contacts Y M) {x u y v : Label} (q : Quad M x u y v) : h.atlas.Box x u y v := by
  obtain ⟨d,rfl,rfl,rfl,rfl,e⟩ := q
  exact ⟨h.arc d,h.arc (M.step d),by simpa only [e] using h.arc (M.step (M.step d)),
    by simpa only [e] using h.arc (M.step (M.step (M.step d)))⟩

theorem Contacts.local_cycle (h : Contacts Y M) : h.atlas.LocalCycle := by
  intro u P hp x hx px y hy
  obtain ⟨d,hd,tx⟩ := (h.edges _ _).mp (h.reverse hx)
  obtain ⟨e,he,ty⟩ := (h.edges _ _).mp (h.reverse hy)
  have hh : P (target M d) := by rw [target,tx]; exact px
  have hn (n : ℕ) : M.src ((rotate M)^[n] d) = u ∧ P (target M ((rotate M)^[n] d)) := by
    induction n with
    | zero => exact ⟨hd,hh⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(rotate_src M _).trans ih.1,?_⟩
      have e := h.recover (rev ((rotate M)^[n] d))
      have ax : h.atlas.edge (target M ((rotate M)^[n] d)) u := by
        rw [← ih.1]; exact h.reverse (h.adj _)
      have ha := hp _ ax ih.2
      simp only [target,rev_rev,ih.1] at e
      rw [target,rotate,← e]; exact ha
  obtain ⟨n,eq⟩ := M.src_cycle d e (hd.trans he.symm)
  rw [←ty,←eq]; exact (hn n).2

variable [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

theorem Contacts.regular (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) : h.atlas.Regular := by
  have n (i : Label) : h.atlas.nbr i = neighbors Y i := by
    ext j; rw [Atlas.mem_nbr]; rfl
  refine ⟨fun e => h.reverse e,fun e => Ne.symm (mem_neighbors.mp e).1,
    fun i => by rw [n]; exact hd.lower i,h.local_cycle,?_,?_⟩
  · intro x u xu
    obtain ⟨d,rfl,rfl⟩ := (h.edges _ _).mp xu
    rw [← M.step_src]
    rcases close_short h hd K hr d with e|e
    · exact Or.inl ⟨_,h.tri ⟨d,rfl,rfl,rfl,e⟩⟩
    · exact Or.inr ⟨_,_,h.box ⟨d,rfl,rfl,rfl,rfl,e⟩⟩
  · exact fun i j k a b c => (fac i j k a b c).imp h.tri h.tri

open Atlas

omit [Fintype F] [DecidableEq F] in
theorem Contacts.route (h : Contacts Y M) (L : Route) (fit : h.atlas.Fits L) :
    ∃ z : E → ℝ, (∀ v, (grad M.src)ᵀ.mulVecLin z v = flux L v) ∧
      ∀ d, value z d = wind L (M.src d) (target M d) := by
  induction L with
  | nil => exact ⟨0,by simp [flux],by simp [value,wind]⟩
  | cons ij L ih =>
    obtain ⟨z,hz,he⟩ := ih (fun e eh => fit e (List.mem_cons_of_mem _ eh))
    obtain ⟨d,hi,hj⟩ := (h.edges _ _).mp (fit ij List.mem_cons_self)
    have ej : target M d = ij.2 := hj
    refine ⟨pulse d + z,?_,?_⟩
    · intro v
      rw [map_add,Pi.add_apply,div_pulse,hz,hi,ej]
      simp [flux,hit]
    · intro k
      have e : value (pulse d + z) k = value (pulse d) k + value z k := by
        unfold value; split <;> simp [add_comm]
      rw [e, pulse_val h, hi,ej, he]
      simp [wind,mark,directed,hit,eq_comm,mul_ite,ite_and]
      split_ifs <;> simp_all

omit [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] in
theorem Contacts.read_face (h : Contacts Y M) (p : F → ℝ) :
    ∃ q : Label → Label → ℝ, ∀ d : Dart E, q (M.src d) (target M d) = p (M.face d) :=
  ⟨fun x u => if e : Adj Y x u then p (M.face (h.pick x u e)) else 0,
   fun d => by simp only [dif_pos (show Adj Y (M.src d) (target M d) from h.adj d),h.pick_dart]⟩

theorem Contacts.fill (h : Contacts Y M) (K : Fan M) : h.atlas.Fills := by
  intro L fit zero
  obtain ⟨z,hz,he⟩ := h.route L fit
  have hc : z ∈ LinearMap.ker (grad M.src)ᵀ.mulVecLin :=
    LinearMap.mem_ker.mpr (funext fun i => (hz i).trans (zero i))
  obtain ⟨p,hp⟩ := integrate M K z hc
  obtain ⟨q,hq⟩ := h.read_face p
  refine ⟨q,?_⟩
  intro x u xu
  obtain ⟨d,rfl,rfl⟩ := (h.edges _ _).mp xu
  have revq : q (target M d) (M.src d) = p (M.face (rev d)) := by
    simpa only [target,rev_rev] using hq (rev d)
  have ht : q (target M d) (target M (M.step d)) = p (M.face d) := by
    rw [← M.step_face d,← hq, M.step_src]; rfl
  change q (M.src d) (target M d) = q (target M d) (h.atlas.turn (M.src d) (target M d)) ∧
    q (M.src d) (target M d) - q (target M d) (M.src d) = wind L (M.src d) (target M d)
  rw [h.recover,ht,hq,revq,← he,←hp]
  rcases d with ⟨b,k⟩
  cases b <;> simp only [value,rev,grad_apply,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false,ite_true] <;> simp [neg_sub]

theorem Contacts.sphere (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) : h.atlas.Sphere :=
  ⟨h.regular hd K hr fac,h.fill K⟩

end T17.Drawing

