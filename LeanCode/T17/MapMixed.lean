import T17.MapNetwork

/-! A split may be checked either by literal permutations or by
    permutation networks. -/
noncomputable section
open CAP CAP.Enum T17.Labels
namespace T17.Maps.Layers

def accepted (b : Bank) (n : Nat) (r : Row) : Prop :=
  b.good = true → b.layouts = true → lookupRow b n r = true ∨ network b n r = true

theorem joint {b n} {r : Row} (hn : n < 17)
    (hb : Bank.good b = true) (hl : Bank.layouts b = true) (ok : accepted b n r)
    {H : AdjTable}
    (split : ∀ q, Same (edge q) (edge r.g) → Prefix n q → SplitOf q n H)
    (fit : ∀ G, Same G H → eligible n G = true) : ∃ q ∈ b.list, Same (edge q) H := by
  rcases ok hb hl with a|a
  · have z : level n [r] b.list = true :=
      lookup_level hb (b.layouts_sound hl) (by simpa only [allList_iff,List.forall_mem_singleton] using a)
    have mem : r.g ∈ [r].map Row.g := by simp
    exact split_sound hn z mem (split _ ⟨Equiv.refl _,fun _ _ => rfl⟩ (prefix_of_level z mem)) fit
  · exact network_sound hb hl hn a split fit

theorem Covers.mixed {n} {src : List Row} {b : Bank} (hs : Covers n (src.map Row.g))
    (hb : b.good = true) (hl : b.layouts = true) (hn : 6 ≤ n ∧ n < 17)
    (checks : ∀ r ∈ src, accepted b n r) : Covers (n+1) b.list := by
  intro H e
  cases e with
  | start => omega
  | grow prev split fit =>
    obtain ⟨g,hg,p,hp⟩ := hs _ prev
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
    refine joint hn.2 hb hl (checks _ hr) ?_ fit
    rintro q ⟨j,hj⟩
    exact split q ⟨j.trans p,fun i k => (hj i k).trans (hp _ _)⟩

end T17.Maps.Layers

