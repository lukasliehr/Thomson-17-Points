import T17.MapSplitOrder
import T17.MapThrough13
import T17.MapSupply

/-! C09.  Every choice of open arcs is covered, even if the link
    orientations of the submitted certificates are changed. -/
noncomputable section
open CAP.Enum T17.Drawing
open T17.Labels (Vertex edge vertex allPairs_sound)
open scoped Classical

namespace T17.Maps.Layers

variable {n : ℕ} {q : Graph} {G H : AdjTable} {src : List Row} {dst : List Graph}

theorem split_sound (hn : n < 17) (e : level n src dst = true)
    (hq : q ∈ src.map Row.g) (hs : SplitOf q n H)
    (fit : ∀ G, Same G H → eligible n G = true) : ∃ g ∈ dst, Same (edge g) H := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
  obtain ⟨i,u,v,C,hi,c,graphs⟩ := hs
  have h := (allList_iff _ _).mp e a ha
  have t := (allBelow_iff _ _).mp h i.val hi
  rw [show vertex i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at t
  split at t
  · contradiction
  · rename_i R hr
    have hc := (Bool.and_eq_true_iff.mp t).1
    simp only [cycles,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hc
    obtain ⟨⟨⟨⟨hp,_⟩,hcard⟩,adj⟩,link⟩ := hc
    let p := R.order.perm hp
    have hl : Link (edge a.g) i R.d p := by
      refine ⟨hcard.trans hn,fun j => ?_,(allBelow_iff _ _).mp link⟩
      change edge _ _ (R.order.fn j) = true ↔ _
      rw [eq_of_beq (T17.Labels.allV_sound adj j),Nat.blt_eq]
    obtain ⟨s,r,h₁,h₂,h₃,h₄⟩ := convert_cut (R := R) hl (fun _ => rfl) c graphs
    obtain ⟨g,hg,f,hf⟩ := allSplits_sound t h₁ h₂ h₃ (fit _ h₄)
    obtain ⟨j,hj⟩ := h₄
    refine ⟨g,hg,f.symm.trans j,fun x y => ?_⟩
    simpa [Equiv.trans_apply] using
      (hf (f.symm x) (f.symm y)).symm.trans (hj (f.symm x) (f.symm y))

/-- The first n positions are active.  The graph may be supplied in any
    order on these positions, while index n must remain available for the
    new vertex. -/
def Prefix (n : ℕ) (q : Graph) : Prop :=
  ∀ i : Vertex, i.val < n → ∃ j, edge q i j = true

theorem prefix_of_level (e : level n src dst = true) (hq : q ∈ src.map Row.g) :
    Prefix n q := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
  intro i hi
  have h := (allList_iff _ _).mp e a ha
  have t := (allBelow_iff _ _).mp h i.val hi
  rw [show vertex i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at t
  split at t
  · contradiction
  · rename_i R hr
    have hc := (Bool.and_eq_true_iff.mp t).1
    simp only [cycles,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hc
    obtain ⟨⟨⟨⟨_,hd⟩,_⟩,adj⟩,_⟩ := hc
    refine ⟨R.order.fn 0,?_⟩
    rw [eq_of_beq (T17.Labels.allV_sound adj 0),Nat.blt_eq]
    change 0 < R.d
    omega

/-- A contraction argument would provide this inductive witness.  The
    predecessor can be supplied in any active labeling.  The detached side and
    the orientation of the link are not prescribed. -/
inductive Built : ℕ → AdjTable → Prop where
  | start {G : AdjTable} (h : Same octahedral G) : Built 6 G
  | grow {n : ℕ} {G H : AdjTable} (prev : Built n G)
      (split : ∀ q, Same (edge q) G → Prefix n q → SplitOf q n H)
      (fit : ∀ R, Same R H → eligible n R = true) : Built (n+1) H

def Covers (n : ℕ) (l : List Graph) : Prop :=
  ∀ H, Built n H → ∃ q ∈ l, Same (edge q) H

theorem initial : Covers 6 (input6.map Row.g) := by
  intro H h
  cases h with
  | start f =>
    rw [origin.1]
    obtain ⟨p,hp⟩ := f
    exact ⟨_,List.mem_singleton_self _,p,fun i j =>
      (eq_of_beq (allPairs_sound origin.2 i j)).trans (hp _ _)⟩
  | grow prev _ _ =>
    have small : ∀ n G, Built n G → 6 ≤ n := by
      intro n G h
      induction h <;> omega
    have := small _ _ prev
    omega

theorem Covers.extend (h : Covers n (src.map Row.g))
    (hn : 6 ≤ n ∧ n < 17) (e : level n src dst = true) : Covers (n+1) dst := by
  intro H he
  cases he with
  | start => omega
  | grow prev split fit =>
    obtain ⟨q,hq,hp⟩ := h _ prev
    exact split_sound hn.2 e hq (split q hp (prefix_of_level e hq)) fit

theorem Covers.packed {l : List Graph} (h : Covers n (l.map plain)) : Covers n l := by
  intro H he
  obtain ⟨q,hq,p,hp⟩ := h _ he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
  exact ⟨a,ha,p,fun i j => (plain_edge a i j).symm.trans (hp i j)⟩

