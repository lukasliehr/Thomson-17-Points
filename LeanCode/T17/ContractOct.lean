import T17.MapParity
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

/-! Base of the split induction. A six-vertex graph with the given
degree sum is the complete graph minus a perfect matching. -/
noncomputable section
namespace T17.Maps.Layers
open T17.Labels (Vertex)
open Finset
open scoped Classical
namespace Base
variable {G : AdjTable}

def miss (G : AdjTable) (x : Vertex) := support G \ hood G x

structure Six (G : AdjTable) : Prop where
  graph : Mesh G
  size : (support G).card = 6
  deg : ∀ x ∈ support G, (hood G x).card = 4

theorem six_of_sum (m : Mesh G) (n : (support G).card = 6)
    (w : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) : Six G :=
  have h : (∑ _ ∈ support G, (4:ℕ)) = ∑ i ∈ support G, (hood G i).card := by
    rw [sum_const, smul_eq_mul]
    omega
  ⟨m, n, fun i hi => ((sum_eq_sum_iff_of_le m.min).mp h i hi).symm⟩

variable (m : Six G) {x y z : Vertex}
include m

theorem misses (hx : x ∈ support G) : (miss G x).card = 2 :=
  have hs : hood G x ⊆ support G :=
    fun _ hj => mem_support.mpr ⟨_,(m.graph.sym _ _).trans (hood_mem.mp hj)⟩
  by rw [miss,card_sdiff_of_subset hs,m.size,m.deg x hx]

theorem self_mem (hx : x ∈ support G) : x ∈ miss G x :=
  mem_sdiff.mpr ⟨hx, fun e => Bool.false_ne_true ((m.graph.loop _).symm.trans (hood_mem.mp e))⟩

theorem same (hx : x ∈ support G) (hy : y ∈ miss G x) : miss G y = miss G x :=
  have hs := (mem_sdiff.mp hy).1
  if e : x = y then by rw [e]
  else
    have f : x ∈ miss G y :=
      mem_sdiff.mpr ⟨hx, fun h => (mem_sdiff.mp hy).2
        (hood_mem.mpr ((m.graph.sym _ _).trans (hood_mem.mp h)))⟩
    have eq : ∀ S : Finset Vertex, S.card = 2 → x ∈ S → y ∈ S → S = {x,y} :=
      fun _ h hx hy => (eq_of_subset_of_card_le
        (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp [h,e])).symm
    (eq _ (misses m hs) f (self_mem m hs)).trans
      (eq _ (misses m hx) (self_mem m hx) hy).symm

theorem disjoint_of_distinct (hx : x ∈ support G) (hy : y ∈ support G)
    (hn : y ∉ miss G x) : Disjoint (miss G x) (miss G y) :=
  Finset.disjoint_left.mpr fun _ ha hb => hn
    (((same m hy hb).symm.trans (same m hx ha)) ▸ self_mem m hy)

theorem centers : ∃ p : Fin 3 → Vertex, (∀ i, p i ∈ support G) ∧
    ∀ i j, i ≠ j → Disjoint (miss G (p i)) (miss G (p j)) :=
  let ⟨x,hx⟩ := card_pos.mp (show 0 < (support G).card by rw [m.size]; decide)
  let ⟨y,hy,hny⟩ := exists_mem_notMem_of_card_lt_card
    (show (miss G x).card < (support G).card by rw [misses m hx,m.size];decide)
  have hxy := disjoint_of_distinct m hx hy hny
  have h : (miss G x ∪ miss G y).card < (support G).card := by
    rw [card_union_of_disjoint hxy,misses m hx,misses m hy,m.size]
    decide
  let ⟨z,hz,hnz⟩ := exists_mem_notMem_of_card_lt_card h
  have hxz := disjoint_of_distinct m hx hz (fun e => hnz (mem_union_left _ e))
  have hyz := disjoint_of_distinct m hy hz (fun e => hnz (mem_union_right _ e))
  ⟨![x,y,z], by intro i; fin_cases i <;> assumption, by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hxy,hxy.symm,hxz,hxz.symm,hyz,hyz.symm]⟩


def active (p : Fin 3 × Bool) : Vertex := ⟨2*p.1.val + p.2.toNat,
  by have := p.1.isLt; cases p.2 <;> simp <;> omega⟩

omit m in
theorem inj_active : Function.Injective active :=
  show ∀ ⦃a b⦄, active a = active b → a = b by decide

omit m in
theorem active_lt (i : Fin 3 × Bool) : (active i).val < 6 :=
  (show ∀ j, (active j).val < 6 by decide) i

omit m in
theorem active_pairs (i j : Fin 3 × Bool) :
    octahedral (active i) (active j) = true ↔ i.1 ≠ j.1 :=
  (show ∀ i j, octahedral (active i) (active j) = true ↔ i.1 ≠ j.1 by decide) i j

theorem index_pair : ∃ f : Fin 3 × Bool → Vertex,
    Function.Injective f ∧ (∀ i, f i ∈ support G) ∧
    ∀ i j, G (f i) (f j) = true ↔ i.1 ≠ j.1 :=
  let ⟨p,hp,dis⟩ := centers m
  have choose : ∀ i, ∃ g : Bool → Vertex, Function.Injective g ∧ ∀ j, g j ∈ miss G (p i) :=
    fun i =>
      let ⟨x,y,ne,e⟩ := card_eq_two.mp (misses m (hp i))
      ⟨fun j => if j then x else y,
        fun a b => by cases a <;> cases b <;> simp [ne,ne.symm],
        fun j => by cases j <;> simp [e]⟩
  let f := fun a : Fin 3 × Bool => (choose a.1).choose a.2
  have hit (a : Fin 3 × Bool) : f a ∈ miss G (p a.1) := (choose a.1).choose_spec.2 a.2
  have fs (a) : f a ∈ support G := (mem_sdiff.mp (hit a)).1
  have eq (a b : Fin 3 × Bool) (e : f a = f b) : a.1 = b.1 :=
    Classical.byContradiction fun n =>
      (disjoint_left.mp (dis _ _ n)) (hit a) (e.symm ▸ hit b)
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    have hi : i = j := eq _ _ e
    subst j
    exact congrArg (Prod.mk i) ((choose i).choose_spec.1 e)
  have iff (a b : Fin 3 × Bool) : f b ∈ miss G (f a) ↔ a.1 = b.1 :=
    (show f b ∈ miss G (f a) ↔ f b ∈ miss G (p a.1) by rw [same m (hp _) (hit a)]).trans
      ⟨fun h => Classical.byContradiction fun n => disjoint_left.mp (dis _ _ n) h (hit b),
       fun h => by rw [h]; exact hit b⟩
  ⟨f, inj, fs, fun a b => by
    simp only [miss, mem_sdiff, fs, true_and, hood_mem] at iff
    exact (not_not.symm.trans (not_congr (iff a b)))⟩


theorem identify : Same octahedral G :=
  let ⟨g,hg,hs,adj⟩ := index_pair m
  let ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair active g inj_active hg
  have im : univ.image g = support G :=
    eq_of_subset_of_card_le (fun _ hi => by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact hs j)
      (by rw [m.size,card_image_of_injective _ hg,card_univ];decide)
  have from_active (i : Vertex) (h : σ i ∈ support G) : ∃ j, active j = i :=
    let ⟨j,_,hj⟩ := mem_image.mp (show σ i ∈ univ.image g by rwa [im])
    ⟨j,σ.injective ((hσ j).trans hj)⟩
  have from_index (i : Vertex) (hi : i.val < 6) : ∃ j, active j = i :=
    (show ∀ k : Vertex, k.val < 6 → ∃ j, active j = k by decide) i hi
  have e (i j) : octahedral i j = G (σ i) (σ j) := by
    apply Bool.eq_iff_iff.mpr
    exact
      have both (ex : ∃ a, active a = i) (ey : ∃ b, active b = j) :
          octahedral i j = true ↔ G (σ i) (σ j) = true :=
        let ⟨a,ea⟩ := ex
        let ⟨b,eb⟩ := ey
        by rw [← ea, ← eb, hσ, hσ, active_pairs, adj]
      ⟨fun h =>
          have hv := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
          (both (from_index _ (Nat.blt_eq.mp hv.1)) (from_index _ (Nat.blt_eq.mp hv.2))).mp h,
        fun h => (both (from_active _ (mem_support.mpr ⟨_, h⟩))
          (from_active _ (mem_support.mpr ⟨_, (m.graph.sym _ _).trans h⟩))).mpr h⟩
  ⟨σ,e⟩

end Base
end T17.Maps.Layers
#print axioms T17.Maps.Layers.Base.identify

