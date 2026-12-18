import T17.MapAdmissible

/-! Splitting a quadrilateral along one of its admissible diagonals. -/

noncomputable section
open Finset
open scoped Classical
namespace T17.Drawing.Atlas

variable {A : Atlas} {x u y v a b c d : Label}

def split (A : Atlas) (x u y v : Label) : Atlas where
  edge i j := A.edge i j ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x)
  turn i j := if i = u ∧ j = y then x else
    if i = v ∧ j = x then y else if i = x ∧ j = y then v else
    if i = y ∧ j = x then u else A.turn i j

def Side (x u y v a b : Label) : Prop :=
  (a = x ∧ b = u) ∨ (a = u ∧ b = y) ∨ (a = y ∧ b = v) ∨ (a = v ∧ b = x)

def Diagonal (x y a b : Label) : Prop :=
  (a = x ∧ b = y) ∨ (a = y ∧ b = x)

structure Cut (A : Atlas) (x u y v : Label) : Prop where
  sphere : A.Sphere
  allow : A.Allowed x u y v

namespace Cut
variable (s : A.Cut x u y v)
include s
theorem old : A.Box x u y v := s.allow.box
theorem reg : A.Regular := s.sphere.toRegular

theorem new : (A.split x u y v).Tri x u y ∧ (A.split x u y v).Tri y v x := by
  have q := s.old
  obtain ⟨xu,xy,xv,uy,uv,yv⟩ := q.dist s.reg
  refine ⟨⟨⟨Or.inl q.a.edge,?_⟩,⟨Or.inl q.b.edge,?_⟩,⟨Or.inr (Or.inr ⟨rfl,rfl⟩),?_⟩⟩,
    ⟨⟨Or.inl q.c.edge,?_⟩,⟨Or.inl q.d.edge,?_⟩,⟨Or.inr (Or.inl ⟨rfl,rfl⟩),?_⟩⟩⟩ <;>
    simp [split,xu,xy,xv,uy,yv,xu.symm,xy.symm,xv.symm,uy.symm,uv.symm,yv.symm,
      q.a.next,q.c.next]

theorem rev {i j} (e : (A.split x u y v).edge i j) : (A.split x u y v).edge j i := by
  rcases e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl (s.reg.rev e)
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)

theorem ne {i j} (e : (A.split x u y v).edge i j) : i ≠ j := by
  rcases e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact s.reg.ne e
  · exact (s.old.dist s.reg).2.1
  · exact (s.old.dist s.reg).2.1.symm

theorem not_diag (e : A.edge a b) : ¬ Diagonal x y a b := by
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact s.old.diag s.reg e
  · exact s.old.diag s.reg (s.reg.rev e)

theorem away (e : A.edge a b) (hn : ¬ Side x u y v a b) :
    (A.split x u y v).turn a b = A.turn a b := by
  have ha := s.not_diag e
  simp only [split]
  rw [if_neg (fun p => hn (Or.inr (Or.inl p))),if_neg (fun p => hn (Or.inr (Or.inr (Or.inr p)))),
    if_neg (fun p => ha (Or.inl p)),if_neg (fun p => ha (Or.inr p))]

theorem next_away (e : A.Arc a b c) (hn : ¬ Side x u y v a b) : ¬ Side x u y v b c := by
  have q := s.old
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact hn (Or.inr (Or.inr (Or.inr ⟨s.reg.inj e.edge q.d.edge (e.next.trans q.d.next.symm),rfl⟩)))
  · exact hn (Or.inl ⟨s.reg.inj e.edge q.a.edge (e.next.trans q.a.next.symm),rfl⟩)
  · exact hn (Or.inr (Or.inl ⟨s.reg.inj e.edge q.b.edge (e.next.trans q.b.next.symm),rfl⟩))
  · exact hn (Or.inr (Or.inr (Or.inl ⟨s.reg.inj e.edge q.c.edge (e.next.trans q.c.next.symm),rfl⟩)))

theorem keep (e : A.Arc a b c) (hn : ¬ Side x u y v a b) :
    (A.split x u y v).Arc a b c := ⟨Or.inl e.edge,(s.away e.edge hn).trans e.next⟩

theorem tri_away (t : A.Tri a b c) : ¬ Side x u y v a b := by
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact s.old.not_tri s.reg t
  · exact s.old.rot.not_tri s.reg t
  · exact s.old.rot.rot.not_tri s.reg t
  · exact s.old.rot.rot.rot.not_tri s.reg t

theorem keep_tri (t : A.Tri a b c) : (A.split x u y v).Tri a b c :=
  ⟨s.keep t.a (s.tri_away t),s.keep t.b (s.tri_away t.rot),s.keep t.c (s.tri_away t.rot.rot)⟩

theorem keep_box (q : A.Box a b c d) (hn : ¬ Side x u y v a b) :
    (A.split x u y v).Box a b c d :=
  have n₁ := s.next_away q.a hn
  have n₂ := s.next_away q.b n₁
  have n₃ := s.next_away q.c n₂
  ⟨s.keep q.a hn,s.keep q.b n₁,s.keep q.c n₂,s.keep q.d n₃⟩

end Cut
end T17.Drawing.Atlas

