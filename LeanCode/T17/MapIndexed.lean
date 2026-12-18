import T17.MapJoint


/-! State certified split coverage directly on subtrees of the source
    bank. No reduction over the complete 30,926-row sequence is needed. -/

noncomputable section
open T17.Labels
namespace T17.Maps.Layers

def SectionOK (b t : Bank) (n : ℕ) :=
  ∀ g ∈ b.list, ∃ r : Row, r.g = g ∧ (packedRow t n r = true ∨ network t n r = true)

theorem SectionOK.of_rows {t b : Bank} {n : ℕ} {l : List Row}
    (eq : b.list = l.map Row.g) (c : Certifies t n l) : SectionOK b t n := by
  intro g hg
  rw [eq] at hg
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
  exact ⟨r,rfl,c _ hr⟩

theorem SectionOK.combine {a b t : Bank} {n k : ℕ}
    (ha : SectionOK a t n) (hb : SectionOK b t n) : SectionOK (.branch k a b) t n := by
  intro g hg
  rw [Bank.list,List.mem_append] at hg
  exact hg.elim (ha g) (hb g)

theorem SectionOK.cover {a b : Bank} {n : ℕ} (h : SectionOK a b n)
    (hs : Covers n a.list) (hb : b.good = true) (hl : b.layouts = true)
    (hn : 6 ≤ n ∧ n < 17) : Covers (n+1) b.list := by
  intro H e
  cases e with
  | start => omega
  | grow prev split fit =>
    obtain ⟨g,hg,p,hp⟩ := hs _ prev
    obtain ⟨r,rfl,ok⟩ := h _ hg
    have k : ∃ w : Row, r.g = w.g ∧ network b n w = true :=
      ok.elim (fun z => ⟨expandRow b r,rfl,translated hn.2 z⟩) (fun z => ⟨_,rfl,z⟩)
    obtain ⟨w,eq,ev⟩ := k
    refine network_sound hb hl hn.2 ev ?_ fit
    rintro q ⟨j,hj⟩
    rw [← eq] at hj
    exact split q ⟨j.trans p,fun i k => (hj i k).trans (hp _ _)⟩

end T17.Maps.Layers
#print axioms T17.Maps.Layers.SectionOK.cover

