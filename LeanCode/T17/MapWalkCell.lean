import T17.MapWalkLimits

/-! A search cell stores the packed atlas, the surviving edge markers, the
cached degree sums and the recorded diagonals, in that order. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}


structure Cell where
  state : State
  mask : ℕ
  sums : ℕ
  marks : Marks

def Cell.keys (C : Cell) (k : ℕ) :=
  band C.state C.mask C.sums k C.marks.head?

def Cell.down (C : Cell) (i j : Vertex) : Cell :=
  let d := C.state.drop i j
  ⟨d,unmark C.mask i j,Nat.sub C.sums (Nat.add (cross i) (cross j)),
    fresh d.M (i,j) ++ C.marks⟩

def Cell.good (C : Cell) (k : ℕ) (i j : Vertex) :=
  counted (C.state.drop i j) (i,j) C.marks k

structure On (C : Cell) (A : Atlas) (p : Equiv.Perm Vertex) : Prop where
  grid : GridAt C.state A p C.mask
  sums : C.sums = matrixDeg A p
  record : Records A p C.marks
  head : known A p C.marks.head?

variable {C : Cell}

theorem sorted_pair (s : A.Cut x u y v) (p : Equiv.Perm Vertex) :
    ∃ i j, i < j ∧ Ends p (i,j) x y := by
  have ne : p.symm x ≠ p.symm y := p.symm.injective.ne (s.old.dist s.reg).2.1
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨_,_,h,Or.inl ⟨p.apply_symm_apply _,p.apply_symm_apply _⟩⟩
  · exact ⟨_,_,h,Or.inr ⟨p.apply_symm_apply _,p.apply_symm_apply _⟩⟩

theorem On.down (s : A.Cut x u y v) (hl : A.Least x y) (o : Origin A n)
    (hn : n+1 ≤ 6) (hk : n ≤ k) (h : On C (A.split x u y v) p) :
    ∃ i j, (C.keys (k+1)).testBit (place i j) = true ∧
      C.good k i j = true ∧ On (C.down i j) A p := by
  obtain ⟨i,j,hij,he⟩ := sorted_pair s p
  have hit := band_hit s hl o hn hk h.grid h.head hij he
  have d : GridAt (C.state.drop i j) A p (unmark C.mask i j) := by
    rcases he with ⟨a,b⟩|⟨a,b⟩
    · exact GridAt.down s h.grid a b
    · exact GridAt.down_rev s h.grid b a
  obtain ⟨g,r⟩ := counted_ok s hl o hn hk d.toTrueAt he h.record
  refine ⟨i,j,by rwa [Cell.keys,h.sums],g,d,?_,r,?_⟩
  · change C.sums - (cross i + cross j) = _
    rw [h.sums]
    rcases he with ⟨a,b⟩|⟨a,b⟩
    · exact delta A p s a b
    · rw [add_comm (cross i)]
      exact delta A p s b a
  · change known A p (some (i,j))
    change (p i = x ∧ p j = y) ∨ (p i = y ∧ p j = x) at he
    rcases he with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨u,v,by rw [a,b];exact s.allow⟩
    · exact ⟨v,u,by
        rw [a,b]
        exact ⟨s.old.rot.rot,fun z yz xz => (s.allow.exact_two z xz yz).symm⟩⟩

def rootCell (g : Graph) :=
  let M := Layers.Decode.decode g
  Cell.mk (start M) (spread M) (sumGrid M) []

theorem On.root {g : Graph} (h : Reads A g p) : On (rootCell g) A p :=
  ⟨start_ok h,grid_ok h,by simp [Records,rootCell],trivial⟩

end T17.Maps.Walk
