import T17.MapOrbit

/-! A nonzero integral circulation supported on any nonempty induced
    two-regular subgraph. The face potential then separates the complement. -/

noncomputable section
open Finset T17.Drawing T17.Drawing.Atlas
open T17.Labels (Vertex)
open scoped Classical
namespace T17.Maps.Layers

variable {G : AdjTable} {s : Finset Vertex} {T : Atlas}

namespace Mesh
variable (m : Mesh G) (hs : RingSet G s)
include m hs

def walk : ℕ → Dir G s → Route
  | 0,_ => []
  | n+1,d => d.val :: walk n (m.advance hs d)

theorem walk_flux (n : ℕ) (d : Dir G s) (i : Vertex) :
    flux (m.walk hs n d) i = Atlas.hit d.val.1 i - Atlas.hit ((m.advance hs)^[n] d).val.1 i := by
  induction n generalizing d with
  | zero => simp [flux,walk]
  | succ n ih =>
    rw [walk,Function.iterate_succ_apply]
    change (Atlas.hit d.val.1 i - Atlas.hit d.val.2 i) + flux (m.walk hs n (m.advance hs d)) i = _
    rw [ih,(m.adv hs d).1];ring

theorem walk_edge (n : ℕ) (d : Dir G s) (e : Vertex × Vertex) (h : e ∈ m.walk hs n d) :
    e.1 ∈ s ∧ e.2 ∈ s ∧ G e.1 e.2 = true := by
  induction n generalizing d with
  | zero => simp [walk] at h
  | succ n ih =>
    rw [walk,List.mem_cons] at h
    exact h.elim (fun t => t.symm ▸ d.2) (ih _)

theorem walk_zero (n : ℕ) (d : Dir G s) (x y : Vertex) (hx : x ∉ s) :
    wind (m.walk hs n d) x y = 0 := by
  induction n generalizing d with
  | zero => simp [wind,walk]
  | succ n ih =>
    have f : d.val.1 ≠ x := fun e => hx (e ▸ d.2.1)
    have g : d.val.2 ≠ x := fun e => hx (e ▸ d.2.2.1)
    rw [walk]
    change mark d.val.1 d.val.2 x y + wind (m.walk hs n (m.advance hs d)) x y = 0
    rw [ih]; simp [mark,Atlas.hit,f,g]

theorem walk_pos (d : Dir G s) (n : ℕ) (hn : 0 < n) :
    0 < wind (m.walk hs n d) d.val.1 d.val.2 := by
  have ne := m.distinct d.2.2.2
  have nn (k l : ℕ) : 0 ≤ wind (m.walk hs k ((m.advance hs)^[l] d)) d.val.1 d.val.2 := by
    induction k generalizing l with
    | zero => simp [wind,walk]
    | succ k ih =>
      let e := (m.advance hs)^[l] d
      have odd : ¬(e.val.1 = d.val.2 ∧ e.val.2 = d.val.1) :=
        fun h => m.no_reverse hs d l (Subtype.ext (Prod.ext h.1 h.2))
      have hmark : 0 ≤ mark e.val.1 e.val.2 d.val.1 d.val.2 := by
        unfold mark Atlas.hit
        split_ifs <;> norm_num <;> tauto
      rw [walk]
      change 0 ≤ mark e.val.1 e.val.2 d.val.1 d.val.2 +
        wind (m.walk hs k (m.advance hs e)) d.val.1 d.val.2
      exact add_nonneg hmark (by simpa only [Function.iterate_succ_apply'] using ih (l+1))
  cases n with
  | zero => omega
  | succ k =>
    rw [walk]
    change 0 < mark d.val.1 d.val.2 d.val.1 d.val.2 +
      wind (m.walk hs k (m.advance hs d)) d.val.1 d.val.2
    exact add_pos_of_pos_of_nonneg (by simp [mark,Atlas.hit,ne,ne.symm]) (nn k 1)

end Mesh

theorem wind_separates (ht : T.Sphere) (pure : T.Pure)
    (hs : RingSet (relation T) s) : ¬Linked (relation T) (support (relation T) \ s) := by
  let m := relation_mesh ht.toRegular pure
  obtain ⟨d,n,hn,e⟩ := m.periodic hs
  let L := m.walk hs n d
  have fit : T.Fits L := fun t he => relation_edge.mp (m.walk_edge hs n d t he).2.2
  obtain ⟨p,hp⟩ := ht.fill L fit (fun i => by unfold L; rw [m.walk_flux,e,sub_self])
  have turn (i j) (ij : T.edge i j) := (hp i j ij).1
  have zero {x y} (hx : x ∉ s) (xy : T.edge x y) : p x y = p y x :=
    sub_eq_zero.mp ((hp _ _ xy).2.trans (m.walk_zero hs n d _ _ hx))
  have same {x i j} (hx : x ∉ s) (xi : T.edge x i) (xj : T.edge x j) :
      p x i = p x j := by
    simpa using trace_at ht.toRegular p turn x (fun _ => 0)
      (fun _ e => by rw [zero hx (ht.rev e), sub_self, sub_self]) xi xj
  rw [relation_support ht.toRegular]
  intro conn
  have rep (x y) (xy : T.edge x y) :
      ∃ i ∈ (univ \ s : Finset Vertex), ∃ j, T.edge i j ∧ p i j = p x y := by
    obtain ⟨z,q⟩ := pure _ _ xy
    by_cases a : x ∈ s
    · have b : p x y = p y z := (turn x y xy).trans (by rw [q.a.next])
      by_cases c : y ∈ s
      · have hz : z ∉ s := fun f => Bool.false_ne_true
          ((hs.2.2 x a y c z f (relation_edge.mpr xy) (relation_edge.mpr q.b.edge)).symm.trans
            (relation_edge.mpr q.c.edge))
        exact ⟨z,by simp [hz],x,q.c.edge,(b.trans ((turn _ _ q.b.edge).trans (by rw [q.b.next]))).symm⟩
      · exact ⟨y,by simp [c],z,q.b.edge,b.symm⟩
    · exact ⟨x,by simp [a],y,xy,rfl⟩
  let x := d.val.1
  let y := d.val.2
  have xy : T.edge x y := relation_edge.mp d.2.2.2
  obtain ⟨a,ha,b,ab,pab⟩ := rep x y xy
  obtain ⟨c,hc,f,cf,pcf⟩ := rep y x (ht.rev xy)
  let P := fun i => ∀ j, T.edge i j → p i j = p x y
  have step : ClosedOn (relation T) (univ \ s) P := by
    intro i j hi hj he hpi k jk
    have ij := relation_edge.mp he
    exact (same (mem_sdiff.mp hj).2 jk (ht.rev ij)).trans
      ((zero (mem_sdiff.mp hi).2 ij).symm.trans (hpi j ij))
  have pa : P a := fun _ ax => (same (mem_sdiff.mp ha).2 ax ab).trans pab
  have heq : p y x = p x y := pcf.symm.trans (conn P step a ha pa c hc f cf)
  have z : 0 < p x y - p y x := (m.walk_pos hs d n hn).trans_eq (hp x y xy).2.symm
  rw [heq,sub_self] at z
  exact (lt_irrefl _) z

theorem sphere_separation (ht : T.Sphere) (pure : T.Pure) : Separates (relation T) :=
  fun _ hs => wind_separates ht pure hs

end T17.Maps.Layers
#print axioms T17.Maps.Layers.sphere_separation

