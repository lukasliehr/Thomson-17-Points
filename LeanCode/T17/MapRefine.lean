import T17.MapSplit

noncomputable section
open Finset
open scoped Classical
namespace T17.Drawing.Atlas.Cut
variable {A : Atlas} {x u y v a b c d : Label}
variable (s : A.Cut x u y v)
include s

theorem covered (hs : Side x u y v a b ∨ Diagonal x y a b) :
    ∃ c, (A.split x u y v).Tri a b c := by
  rcases hs with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) | (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨_,s.new.1⟩
  · exact ⟨_,s.new.1.rot⟩
  · exact ⟨_,s.new.2⟩
  · exact ⟨_,s.new.2.rot⟩
  · exact ⟨_,s.new.2.rot.rot⟩
  · exact ⟨_,s.new.1.rot.rot⟩

theorem short : (A.split x u y v).Short := by
  intro a b e
  by_cases hn : Side x u y v a b ∨ Diagonal x y a b
  · exact Or.inl (s.covered hn)
  have old : A.edge a b := Or.resolve_right e (fun hd => hn (Or.inr hd))
  rcases s.reg.short _ _ old with ⟨c,t⟩|⟨c,d,q⟩
  · exact Or.inl ⟨c,s.keep_tri t⟩
  · exact Or.inr ⟨c,d,s.keep_box q (fun h => hn (Or.inl h))⟩

theorem at_diagonal (ha : (A.split x u y v).edge x a)
    (hb : (A.split x u y v).edge y a) : a = u ∨ a = v := by
  have ax := s.ne ha
  have ay := s.ne hb
  exact s.allow.exact_two a
    (Or.resolve_right ha (fun t => t.elim (fun e => ay e.2.symm) (fun e => ax e.2.symm)))
    (Or.resolve_right hb (fun t => t.elim (fun e => ay e.2.symm) (fun e => ax e.2.symm)))

theorem full : (A.split x u y v).Full := by
  let B := A.split x u y v
  have f {a b c} (ab : Diagonal x y a b) (bc : B.edge b c) (ca : B.edge c a) :
      B.Tri a b c ∨ B.Tri c b a := by
    rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rcases s.at_diagonal (s.rev ca) bc with rfl|rfl
      · exact Or.inr s.new.1.rot
      · exact Or.inl s.new.2.rot.rot
    · rcases s.at_diagonal bc (s.rev ca) with rfl|rfl
      · exact Or.inl s.new.1.rot.rot
      · exact Or.inr s.new.2.rot
  intro a b c ab bc ca
  rcases show A.edge a b ∨ Diagonal x y a b from ab with ab'|e
  · rcases show A.edge b c ∨ Diagonal x y b c from bc with bc'|e
    · rcases show A.edge c a ∨ Diagonal x y c a from ca with ca'|e
      · exact (s.reg.clique _ _ _ ab' bc' ca').imp s.keep_tri s.keep_tri
      · exact (f e ab bc).imp (fun t => t.rot) (fun t => t.rot.rot)
    · exact (f e ca ab).imp (fun t => t.rot.rot) (fun t => t.rot)
  · exact f e bc ca

theorem cycle : (A.split x u y v).LocalCycle := by
  intro j P next i e hi
  have advance {a b c} (t : (A.split x u y v).Arc a b c) (eq : b = j) (h : P a) : P c := by
    subst b
    exact t.next ▸ next _ t.edge h
  have old (k) (ek : A.edge k j) (hk : P k) : P (A.turn k j) := by
    by_cases inQ : Side x u y v k j
    · rcases inQ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [s.old.a.next]; exact advance s.new.1.a rfl hk
      · rw [s.old.b.next]; exact advance s.new.2.c rfl (advance s.new.1.b rfl hk)
      · rw [s.old.c.next]; exact advance s.new.2.a rfl hk
      · rw [s.old.d.next]; exact advance s.new.1.c rfl (advance s.new.2.b rfl hk)
    · rw [← s.away ek inQ]; exact next _ (Or.inl ek) hk
  obtain ⟨r,er,hr⟩ : ∃ r, A.edge r j ∧ P r := by
    rcases e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨i,e,hi⟩
    · exact ⟨_,s.reg.rev s.old.c.edge,advance s.new.2.c rfl hi⟩
    · exact ⟨_,s.reg.rev s.old.a.edge,advance s.new.1.c rfl hi⟩
  have all := s.reg.cycle j P old r er hr
  intro k ek
  rcases ek with ek|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact all _ ek
  · exact advance s.new.1.b rfl (all _ s.old.b.edge)
  · exact advance s.new.2.b rfl (all _ s.old.d.edge)

theorem regular : (A.split x u y v).Regular :=
  ⟨s.rev,s.ne,fun i => (s.reg.degree i).trans (card_le_card (fun _ e =>
    mem_nbr.mpr (Or.inl (mem_nbr.mp e)))),s.cycle,s.short,s.full⟩

end T17.Drawing.Atlas.Cut

