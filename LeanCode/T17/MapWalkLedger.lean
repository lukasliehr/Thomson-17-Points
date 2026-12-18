import T17.MapWalkSecond

/-! A finite list of depth-six starting graphs, keeping each high-block row
at most once. Its exact length is audited independently of graph decoding. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}


def markedRow (n mask : ℕ) :=
  (List.range n).filter (fun j => Nat.beq (slot 1 mask j) 1)
def popAux (mask : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j n => Nat.add n (slot 1 mask j))

theorem markedRow_length (n mask : ℕ) : (markedRow n mask).length = popAux mask n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [markedRow,List.range_succ,List.filter_append,List.length_append]
    change (markedRow n mask).length + _ = popAux mask n + slot 1 mask n
    rw [ih]
    have h := slot_lt 1 mask n
    rcases (show slot 1 mask n = 0 ∨ slot 1 mask n = 1 by omega) with e|e <;>
      simp only [List.filter_cons,e] <;> rfl

def rowKeys (b : HighBlock) (a : List ℕ) (i : ℕ) : List Graph :=
  (markedRow b.n (a.getD i 0)).map (fun j => bigRow (atRow (b.rows.getD i 0) j))

def allRows (b : HighBlock) (a : List ℕ) :=
  (List.range b.rows.length).flatMap (rowKeys b a)

def openCount (b : HighBlock) (a : List ℕ) :=
  ((List.range b.rows.length).map fun i => popAux (a.getD i 0) b.n).sum

theorem allRows_length (b : HighBlock) (a : List ℕ) :
    (allRows b a).length = openCount b a := by
  simp only [allRows,List.length_flatMap,Function.comp_def,rowKeys,List.length_map,
    markedRow_length,openCount]

theorem OpenBlock.mem {b : HighBlock} {a : List ℕ} {g : Graph}
    (hg : OpenBlock b a g) : g ∈ allRows b a := by
  obtain ⟨i,hi,j,hj,e,rfl⟩ := hg
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr
    ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,by rw [e];rfl⟩,rfl⟩⟩

def regularStart := prices0.map Prod.fst ++ bij0.map Bijection.g

theorem regularStart_length : regularStart.length = 230 := by
  simp only [regularStart,List.length_append,List.length_map,front0_size.2.1,front0_size.2.2.1]

theorem regularStart_mem {g : Graph} (h : viable0.contains g) : g ∈ regularStart := by
  rcases h with ⟨_,h,_⟩|⟨q,h,rfl⟩|⟨q,h,rfl⟩|⟨_,h,_⟩
  · exact False.elim (List.not_mem_nil h)
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨q,h,rfl⟩))
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨q,h,rfl⟩))
  · exact False.elim (List.not_mem_nil h)

structure Page (u : Graph → Prop) where
  b : HighBlock
  marks : List ℕ
  proof : ∀ g, b.contains g → u g → OpenBlock b marks g

def Page.first (b : HighBlock) (xs : List ℕ) (h : Served b xs) : Page Pruned :=
  ⟨b,xs,fun _ hg p => narrow h hg p.2⟩

def Page.next (b : HighBlock) (xs ys : List ℕ) (h : Served b xs) (ht : trimmed b xs ys) :
    Page Available :=
  ⟨b,ys,fun _ hg p => tighten ht (narrow h hg p.1.2) p.2⟩

def listed {u : Graph → Prop} (l : List (Page u)) :=
  regularStart ++ l.flatMap (fun a => allRows a.b a.marks)

def listedSize {u : Graph → Prop} (l : List (Page u)) :=
  230 + (l.map (fun a => openCount a.b a.marks)).sum

theorem listed_length {u : Graph → Prop} (l : List (Page u)) :
    (listed l).length = listedSize l := by
  simp only [listed,List.length_append,List.length_flatMap,regularStart_length,
    Function.comp_def,allRows_length,listedSize]

theorem listed_mem {g : Graph} {u : Graph → Prop} {l : List (Page u)}
    (h : l.map Page.b = highBlocks) (hg : Root g) (hp : u g) : g ∈ listed l := by
  rcases hg with h₀|⟨b,hb,r⟩
  · exact List.mem_append.mpr (Or.inl (regularStart_mem h₀))
  · rw [← h] at hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨a,ha,(a.proof g r hp).mem⟩))

end T17.Maps.Walk
