import T17.MapSquare

/-! Choose a contractible edge at a minimum-degree vertex.  In a
    link of length four or five one side of a separating chord is a
    singleton.  Its spoke would complete a forbidden small wheel. -/

noncomputable section
open T17.Labels (Vertex)
open Finset
open scoped Classical
namespace T17.Maps.Layers
variable {G : AdjTable} {x y z w a b c : Vertex}

theorem square_exhausts {i} (m : Mesh G) (q : Square G x y z w)
    (sub : four x y z w ⊆ hood G i) : hood G i = four x y z w := by
  have cl : ClosedOn G (hood G i) (· ∈ four x y z w) := by
    intro j k hj hk jk js
    have eq : hood G j ∩ four x y z w = hood G j ∩ hood G i :=
      eq_of_subset_of_card_le (inter_subset_inter (Subset.refl _) sub)
        (by rw [m.link_reg hj,(q.ring m).2.1 _ js])
    exact (mem_inter.mp (eq.symm ▸ (show k ∈ hood G j ∩ hood G i from
      mem_inter.mpr ⟨hood_mem.mpr jk,hk⟩))).2
  have xs : x ∈ four x y z w := by simp [four]
  exact Subset.antisymm (fun k hk => m.link i _ cl _ (sub xs) xs _ hk) sub

theorem center_four (m : Mesh G) (q : Square G x y z w)
    (xa : G x a = true) (ya : G y a = true) (za : G z a = true) (wa : G w a = true) :
    hood G a = four x y z w := by
  apply square_exhausts m q
  intro i hi
  rw [hood_mem]
  simp only [four,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> exact m.rev (by assumption)

theorem singleton_cut {S : Finset Vertex} (size : S.card ≤ 3) (P : Vertex → Prop)
    (i) (hi : i ∈ S) (j) (hj : j ∈ S) (pi : P i) (pj : ¬P j) :
    ∃ a ∈ S, ∀ k ∈ S, (P k ↔ P a) → k = a := by
  by_cases a : ∀ k ∈ S, (P k ↔ P i) → k = i
  · exact ⟨i,hi,a⟩
  push Not at a
  obtain ⟨k,hk,t,ki⟩ := a
  have pk := t.mpr pi
  refine ⟨j,hj,fun l hl e => ?_⟩
  by_contra ne
  have pl : ¬P l := mt e.mp pj
  have ij : i ≠ j := fun r => pj (r ▸ pi)
  have il : i ≠ l := fun r => pl (r ▸ pi)
  have kj : k ≠ j := fun r => pj (r ▸ pk)
  have kl : k ≠ l := fun r => pl (r ▸ pk)
  have sub : ({i,k,j,l} : Finset Vertex) ⊆ S :=
    insert_subset hi (insert_subset hk (insert_subset hj (singleton_subset_iff.mpr hl)))
  have card : ({i,k,j,l} : Finset Vertex).card = 4 := by
    simp [ki.symm,ij,il,kj,kl,Ne.symm ne]
  have := card_le_card sub
  omega

namespace Square
variable (q : Square G x y z w)
include q

theorem spoke (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (deg : (hood G x).card ≤ 5) (bad : ∀ i, G x i = true → ¬Mesh.Good G x i) :
    ∃ a b, Square G x a z b ∧ G y a = true ∧ G w a = true ∧ b ≠ y ∧ b ≠ w := by
  obtain ⟨P,cl,i,hi,j,hj,pi,pj⟩ := q.split_at m sup sep
  let S := hood G x \ four x y z w
  have size : S.card ≤ 3 := by
    have ht := card_sdiff_add_card_inter (hood G x) (four x y z w)
    rw [q.neighbors m] at ht
    unfold S;omega
  obtain ⟨a,ha,uniq⟩ := singleton_cut size P _ hi _ hj pi pj
  have xa := hood_mem.mp (mem_sdiff.mp ha).1
  have as' := (mem_sdiff.mp ha).2
  have am : a ∈ support G \ four x y z w := mem_sdiff.mpr ⟨m.vertex (m.rev xa),as'⟩
  have sub : hood G a ∩ hood G x ⊆ hood G x ∩ four x y z w := by
    intro k hk
    have ak := hood_mem.mp (mem_inter.mp hk).1
    refine mem_inter.mpr ⟨(mem_inter.mp hk).2,?_⟩
    by_contra kn
    have hm : k ∈ support G \ four x y z w := mem_sdiff.mpr ⟨m.vertex (m.rev ak),kn⟩
    have eq : P k ↔ P a := ⟨cl k a hm am (m.rev ak),cl a k am hm ak⟩
    exact m.distinct ak (uniq k (mem_sdiff.mpr ⟨(mem_inter.mp hk).2,kn⟩) eq).symm
  have hx : hood G a ∩ hood G x = {y,w} := by
    exact (eq_of_subset_of_card_le sub (by rw [q.neighbors m,m.adj _ _ (m.rev xa)])).trans (q.inside m)
  have ya := m.rev (hood_mem.mp (mem_inter.mp (show y ∈ hood G a ∩ hood G x by simp [hx])).1)
  have wa := m.rev (hood_mem.mp (mem_inter.mp (show w ∈ hood G a ∩ hood G x by simp [hx])).1)
  have sq : ∃ u v, Square G x a u v := by
    have t := mt (fun p => (show Mesh.Good G x a from ⟨xa,p⟩)) (bad a xa)
    push Not at t
    obtain ⟨v,u,va,ux,xv,av,xu,au,vu⟩ := t
    exact ⟨u,v,xa,au,m.rev (Bool.eq_true_of_not_eq_false vu),m.rev xv,xu,av,ux.symm,va.symm⟩
  obtain ⟨c,b,r⟩ := sq
  have by' : b ≠ y := fun e => Bool.false_ne_true (r.bd.symm.trans (m.rev (e.symm ▸ ya)))
  have bw : b ≠ w := fun e => Bool.false_ne_true (r.bd.symm.trans (m.rev (e.symm ▸ wa)))
  have bs : b ∈ S := by
    refine mem_sdiff.mpr ⟨hood_mem.mpr (m.rev r.d),?_⟩
    have bz : b ≠ z := fun e => Bool.false_ne_true (q.ac.symm.trans (e ▸ m.rev r.d))
    simp [four,by',bw,bz,m.distinct r.d]
  have cz : c = z := by
    by_contra cn
    have cy : c ≠ y := fun e => Bool.false_ne_true (r.ac.symm.trans (e.symm ▸ q.a))
    have cw : c ≠ w := fun e => Bool.false_ne_true (r.ac.symm.trans (e.symm ▸ m.rev q.d))
    have cm : c ∈ support G \ four x y z w :=
      mem_sdiff.mpr ⟨m.vertex r.c,by simp [four,r.xz.symm,cy,cw,cn]⟩
    have bm := mem_sdiff.mpr ⟨m.vertex r.d,(mem_sdiff.mp bs).2⟩
    have eq : P b ↔ P a :=
      ⟨fun h => cl _ _ cm am (m.rev r.b) (cl _ _ bm cm (m.rev r.c) h),
       fun h => cl _ _ cm bm r.c (cl _ _ am cm r.b h)⟩
    exact r.yw (uniq _ bs eq).symm
  subst c
  exact ⟨a,b,r,ya,wa,by',bw⟩

end Square
end T17.Maps.Layers

