import T17.MapTranslate
noncomputable section
open T17.Labels (edge)
namespace T17.Maps.Layers

def Certifies (b : Bank) (n : ℕ) (s : List Row) :=
  ∀ r ∈ s, packedRow b n r = true ∨ network b n r = true

namespace Certifies
variable {n : ℕ} {b : Bank} {l r : List Row} {z : Row}
theorem nil : Certifies b n [] := fun _ h => nomatch h
theorem packed (a : packedRow b n z = true) (q : Certifies b n r) : Certifies b n (z::r) :=
  fun t h => (List.mem_cons.mp h).elim (fun e => Or.inl (e.symm ▸ a)) (q t)
theorem net (a : network b n z = true) (q : Certifies b n r) : Certifies b n (z::r) :=
  fun t h => (List.mem_cons.mp h).elim (fun e => Or.inr (e.symm ▸ a)) (q t)
theorem append (a : Certifies b n l) (q : Certifies b n r) : Certifies b n (l++r) :=
  fun t h => (List.mem_append.mp h).elim (a t) (q t)

theorem covers (a : Certifies b n l) (hs : Covers n (l.map Row.g))
    (hb : b.good = true) (hl : b.layouts = true) (hn : 6 ≤ n ∧ n < 17) :
    Covers (n+1) b.list := by
  intro H e
  cases e with
  | start => omega
  | grow prev split fit =>
    obtain ⟨g,hg,p,hp⟩ := hs _ prev
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
    have k : ∃ w : Row, r.g = w.g ∧ network b n w = true :=
      (a _ hr).elim (fun z => ⟨expandRow b r,rfl,translated hn.2 z⟩) (fun z => ⟨_,rfl,z⟩)
    obtain ⟨w,eq,ok⟩ := k
    refine network_sound hb hl hn.2 ok ?_ fit
    rintro q ⟨j,hj⟩
    rw [← eq] at hj
    exact split q ⟨j.trans p,fun i k => (hj i k).trans (hp _ _)⟩

end Certifies
end T17.Maps.Layers

