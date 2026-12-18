import T17.MapSmall

/-! In a mesh with more than six vertices a minimum-degree vertex
    of degree four or five has a contractible spoke. -/
noncomputable section
open T17.Labels (Vertex)
open Finset
open scoped Classical
namespace T17.Maps.Layers
variable {G : AdjTable} {x y z w a b : Vertex}

theorem orbit_six (m : Mesh G) (sup : Linked G (support G))
    (q : Square G x y z w) (r : Square G x a z b)
    (ya : G y a = true) (wa : G w a = true) (by' : b ≠ y) (bw : b ≠ w)
    (deg : (hood G x).card ≤ 4) : (support G).card ≤ 6 := by
  have ay := (m.distinct ya).symm
  have aw := (m.distinct wa).symm
  have eq : hood G x = four y a w b := by
    have sz : (four y a w b).card = 4 := by
      simp [four,ay.symm,q.yw,by'.symm,aw,r.yw,bw.symm]
    have sub : four y a w b ⊆ hood G x := by
      intro i hi
      rw [hood_mem];simp only [four,mem_insert,mem_singleton] at hi
      rcases hi with k|k|k|k
      · rw [k];exact q.a
      · rw [k];exact r.a
      · rw [k];exact m.rev q.d
      · rw [k];exact m.rev r.d
    exact (eq_of_subset_of_card_le sub (deg.trans sz.ge)).symm
  have hb : hood G b ∩ hood G x = {y,w} := by
    have sub : hood G b ∩ hood G x ⊆ {y,w} := by
      intro i hi
      obtain ⟨bi,xi⟩ := mem_inter.mp hi
      have ne := m.distinct (hood_mem.mp bi)
      have no : a ≠ i := fun e => Bool.false_ne_true (r.bd.symm.trans (e.symm ▸ m.rev (hood_mem.mp bi)))
      rw [eq] at xi
      simpa [four,Ne.symm ne,Ne.symm no] using xi
    exact eq_of_subset_of_card_le sub (by simp [m.adj _ _ r.d,q.yw])
  have by1 := hood_mem.mp (mem_inter.mp (show y ∈ hood G b ∩ hood G x by simp [hb])).1
  have bw1 := hood_mem.mp (mem_inter.mp (show w ∈ hood G b ∩ hood G x by simp [hb])).1
  have ring : Square G y a w b := ⟨ya,m.rev wa,m.rev bw1,by1,q.bd,r.bd,q.yw,r.yw⟩
  have ez := center_four m ring q.b r.b (m.rev q.c) (m.rev r.c)
  have ea := center_four m q r.a ya (m.rev r.b) wa
  have eb := center_four m q (m.rev r.d) (m.rev by1) r.c (m.rev bw1)
  have ey := center_four m r q.a (m.rev ya) (m.rev q.b) by1
  have ew := center_four m r (m.rev q.d) (m.rev wa) q.c bw1
  let S := insert x (insert z (four y a w b))
  have cl : ClosedOn G (support G) (· ∈ S) := by
    intro i j _ _ ij hi
    have ji := hood_mem.mpr ij
    simp only [S,four,mem_insert,mem_singleton] at hi ⊢
    rcases hi with f|f|f|f|f|f <;> rw [f] at ji <;>
      simp only [eq,ez,ea,eb,ey,ew,four,mem_insert,mem_singleton] at ji <;> tauto
  have sub : support G ⊆ S := fun j hj => sup _ cl x (m.vertex q.a) (by simp [S]) _ hj
  have ht := (card_le_card sub).trans (card_insert_le _ _)
  have he := card_insert_le z (four y a w b)
  rw [ring.size m] at he
  omega

theorem Mesh.contract (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    ∃ u v a b, Contractible G u v a b := by
  obtain ⟨x,hx,lo⟩ := exists_min_image (support G) (fun i => (hood G i).card)
    (card_pos.mp (by omega))
  have deg : (hood G x).card ≤ 5 := by
    by_contra h
    have le := sum_le_sum (s := support G)
      (fun i hi => show 6 ≤ (hood G i).card from le_trans (by omega) (lo i hi))
    rw [sum_const,smul_eq_mul] at le
    omega
  obtain ⟨y,xy⟩ := mem_support.mp hx
  by_contra hbad
  have bad (i) (e : G x i = true) : ¬ Mesh.Good G x i :=
    fun h => hbad ⟨_,_,m.contract_of_good h⟩
  have non : ¬(∀ i j, i ≠ y → j ≠ x → G x i = true → G y i = false →
      G x j = false → G y j = true → G i j = false) := fun k => bad y xy ⟨xy,k⟩
  push Not at non
  obtain ⟨w,z,wy,zx,xw,yw,xz,yz,nw⟩ := non
  have q : Square G x y z w :=
    ⟨xy,yz,m.rev (Bool.eq_true_of_not_eq_false nw),m.rev xw,xz,yw,zx.symm,wy.symm⟩
  obtain ⟨a,b,r,ya,wa,by',bw⟩ := q.spoke m sup sep deg bad
  have ea := center_four m q r.a ya (m.rev r.b) wa
  have dl := lo a (m.vertex r.b)
  rw [ea,q.size m] at dl
  exact (not_le.mpr hn) (orbit_six m sup q r ya wa by' bw dl)

end T17.Maps.Layers
#print axioms T17.Maps.Layers.Mesh.contract

