import T17.MapActive

/-! An inverse contraction is one of the split operations checked by C09. -/
noncomputable section
open T17.Labels (Vertex edge vertex)
open scoped Classical

namespace T17.Maps.Layers
variable {H : AdjTable} {u v a b : Vertex} {n q : ℕ}

def exchange (u v : Vertex) (c : Bool) : Equiv.Perm Vertex :=
  if c then Equiv.refl _ else Equiv.swap u v

namespace Contractible
variable (h : Contractible H u v a b)
include h

theorem flag (x : Vertex) : ((x == a) || (x == b)) = (H u x && H v x) := by
  apply Bool.eq_iff_iff.mpr
  simp [h.common]

theorem inner (x : Vertex) (c : Bool) :
    innerArc (merge H u v) u a b (H v) c x =
    (merge H u v u x && !(H u x && H v x) && (H v x == c)) := by
  rw [← h.flag]
  unfold innerArc
  cases p : (x == a) <;> cases q : (x == b) <;>
    simp only [bne_eq,p,q,Bool.not_true,Bool.not_false,Bool.false_or,Bool.true_or,
      Bool.and_false,Bool.and_true]

theorem outside {x} (xu : x ≠ u) (xv : x ≠ v) :
    merge H u v u x = (H u x || H v x) ∧ ∀ c, exchange u v c x = x := by
  refine ⟨by simp [merge,h.distinct,xv,xu.symm],?_⟩
  intro c; cases c <;> simp [exchange,Equiv.swap_apply_of_ne_of_ne xu xv]

theorem near (x : Vertex) (c : Bool) :
    ((x == u) || (x == a) || (x == b) || innerArc (merge H u v) u a b (H v) c x) =
    H (exchange u v c v) (exchange u v c x) := by
  rw [Bool.or_assoc (x == u) (x == a),h.flag,h.inner]
  by_cases xu : x = u
  · subst x
    cases c <;> simp [exchange,h.edge,(h.sym v u).trans h.edge]
  by_cases xv : x = v
  · subst x
    cases c <;> simp [exchange,h.distinct.symm,h.loop,merge]
  obtain ⟨e,f⟩ := h.outside xu xv
  rw [e,f]
  cases c <;> cases p : H u x <;> cases q : H v x <;> simp [exchange,xu,p,q]

theorem stays (x : Vertex) (xv : x ≠ v) (c : Bool) :
    (merge H u v u x && !innerArc (merge H u v) u a b (H v) c x) =
    H (exchange u v c u) (exchange u v c x) := by
  by_cases xu : x = u
  · subst x
    simp [merge,h.loop]
  obtain ⟨e,f⟩ := h.outside xu xv
  rw [h.inner,e,f]
  cases c <;> cases p : H u x <;> cases q : H v x <;> simp [exchange,p,q]

theorem expand (hv : v.val = n) (c : Bool) :
    Same (detached (merge H u v) n u a b (H v) c) H := by
  refine ⟨exchange u v c,fun i j => ?_⟩
  unfold detached
  dsimp only
  have eq (z : Vertex) : (z.val == n) = true ↔ z = v := by
    rw [beq_iff_eq,← hv]; exact Fin.val_inj
  by_cases iv : i = v
  · rw [if_pos ((eq i).mpr iv),iv]
    exact h.near _ _
  rw [if_neg (mt (eq i).mp iv)]
  by_cases jv : j = v
  · rw [if_pos ((eq j).mpr jv),jv,h.sym]
    exact h.near _ _
  rw [if_neg (mt (eq j).mp jv)]
  by_cases iu : i = u
  · subst i
    by_cases ju : j = u
    · subst j; simp [merge,h.loop]
    simpa [show (j == u) = false by simp [ju]] using h.stays j jv c
  by_cases ju : j = u
  · subst j
    rw [h.merged_sym,h.sym]
    simpa [show (i == u) = false by simp [iu]] using h.stays i iv c
  rw [(h.outside iu iv).2,(h.outside ju jv).2]
  by_cases ij : i = j
  · subst j; simp [merge,h.loop]
  simp [merge,iv,jv,iu,ju,ij]

theorem inverse_split (hn : n < 17) (size : (support (merge H u v)).card = n)
    (e : Same (T17.Labels.edge q) (merge H u v)) (hq : Prefix n q) : SplitOf q n H := by
  obtain ⟨p,fresh,ep⟩ := hq.rename hn e size h.merged_sym merged_deleted
  have c := h.rename p
  have t : T17.Labels.edge q = merge (pull H p) (p.symm u) (p.symm v) := by
    rw [← pull_merge]
    exact funext fun i => funext fun j => ep i j
  have hv : (p.symm v).val = n :=
    have heq : p.symm v = vertex n := by rw [← fresh,p.symm_apply_apply]
    by rw [heq]; exact Nat.mod_eq_of_lt hn
  have hl : (p.symm u).val < n := by
    rw [← hq.positions hn size ep, p.apply_symm_apply]
    exact mem_support.mpr ⟨a,h.mark_a⟩
  refine ⟨p.symm u,p.symm a,p.symm b,(pull H p) (p.symm v),hl,?_,fun k => ?_⟩
  · rw [t]; exact c.active
  · rw [t]
    obtain ⟨r,hr⟩ := c.expand hv k
    exact ⟨r.trans p,hr⟩

end Contractible
end T17.Maps.Layers
#print axioms T17.Maps.Layers.Contractible.inverse_split

