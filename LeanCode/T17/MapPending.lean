import T17.MapSplitFill

/-! Each split retires exactly four quadrangular darts and replaces the
    chosen diagonal by an edge eligible for the reverse traversal. -/

noncomputable section
open Finset
open scoped Classical

namespace T17.Drawing.Atlas
variable {A : Atlas} {x u y v a b c d : Label}

def pending (A : Atlas) : Finset (Label × Label) :=
  univ.filter fun e => ∃ c d, A.Box e.1 e.2 c d

@[simp] theorem mem_pending : (a,b) ∈ A.pending ↔ ∃ c d, A.Box a b c d := by
  simp [pending]

def rim (x u y v : Label) : Finset (Label × Label) :=
  {(x,u),(u,y),(y,v),(v,x)}

@[simp] theorem mem_rim : (a,b) ∈ rim x u y v ↔ Side x u y v a b := by
  simp [rim,Side]

theorem Box.in_rim (q : A.Box x u y v) : rim x u y v ⊆ A.pending := by
  rintro ⟨a,b⟩ e
  rcases mem_rim.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact mem_pending.mpr ⟨_,_,q⟩
  · exact mem_pending.mpr ⟨_,_,q.rot⟩
  · exact mem_pending.mpr ⟨_,_,q.rot.rot⟩
  · exact mem_pending.mpr ⟨_,_,q.rot.rot.rot⟩

def Removable (A : Atlas) (x y u v : Label) : Prop :=
  A.edge x y ∧ 5 ≤ (A.nbr x).card ∧ 5 ≤ (A.nbr y).card ∧
  A.nbr x ∩ A.nbr y = {u,v} ∧ ¬ A.edge u v

namespace Cut
variable (s : A.Cut x u y v)
include s

theorem pending_split :
    (A.split x u y v).pending = A.pending \ rim x u y v := by
  ext ⟨a,b⟩
  rw [mem_sdiff,mem_pending,mem_pending,mem_rim]
  constructor
  · rintro ⟨c,d,q⟩
    have away : ¬(Side x u y v a b ∨ Diagonal x y a b) := fun e =>
      let ⟨_,t⟩ := s.covered e; q.not_tri s.regular t
    have old : A.edge a b := Or.resolve_right q.a.edge (fun e => away (Or.inr e))
    rcases s.reg.short _ _ old with ⟨k,t⟩ | t
    · exact False.elim (q.not_tri s.regular (s.keep_tri t))
    · exact ⟨t,fun e => away (Or.inl e)⟩
  · rintro ⟨⟨c,d,q⟩,ha⟩
    exact ⟨c,d,s.keep_box q ha⟩

theorem pending_card :
    (A.split x u y v).pending.card + 4 = A.pending.card := by
  obtain ⟨xu,xy,xv,uy,uv,yv⟩ := s.old.dist s.reg
  have he : (rim x u y v).card = 4 := by simp [rim,xu,xy,xv,uy,uv,yv]
  rw [s.pending_split,←he,card_sdiff_add_card_eq_card s.old.in_rim]

theorem nbr_x : (A.split x u y v).nbr x = insert y (A.nbr x) := by
  ext i
  have xy := (s.old.dist s.reg).2.1
  simp [split,xy,or_comm]

theorem nbr_y : (A.split x u y v).nbr y = insert x (A.nbr y) := by
  ext i
  have xy := (s.old.dist s.reg).2.1
  simp [split,xy.symm,or_comm]

theorem more_x : ((A.split x u y v).nbr x).card = (A.nbr x).card + 1 := by
  rw [s.nbr_x,card_insert_of_notMem (fun e => s.old.diag s.reg (mem_nbr.mp e))]

theorem more_y : ((A.split x u y v).nbr y).card = (A.nbr y).card + 1 := by
  rw [s.nbr_y,card_insert_of_notMem (fun e => s.old.diag s.reg (s.reg.rev (mem_nbr.mp e)))]

theorem can_delete : (A.split x u y v).Removable x y u v := by
  have q := s.old
  obtain ⟨xu,xy,xv,uy,uv,yv⟩ := q.dist s.reg
  refine ⟨Or.inr (Or.inl ⟨rfl,rfl⟩),?_,?_,?_,?_⟩
  · rw [s.more_x]; exact Nat.succ_le_succ (s.reg.degree _)
  · rw [s.more_y]; exact Nat.succ_le_succ (s.reg.degree _)
  · ext i
    rw [mem_inter,mem_nbr,mem_nbr,mem_insert,mem_singleton]
    refine ⟨fun z => s.at_diagonal z.1 z.2,?_⟩
    rintro (rfl|rfl)
    · exact ⟨Or.inl q.a.edge,Or.inl (s.reg.rev q.b.edge)⟩
    · exact ⟨Or.inl (s.reg.rev q.d.edge),Or.inl q.c.edge⟩
  · rintro (e|e|e)
    · exact q.rot.diag s.reg e
    · exact xu e.1.symm
    · exact uy e.1

end Cut
end T17.Drawing.Atlas

