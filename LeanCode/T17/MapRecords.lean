import T17.MapCAP

/-! Compact C09 terminal blocks.  A degree rejection stores one high-degree
    vertex. A hit supplies a code and an actual frontier index. -/
noncomputable section
open CAP.Enum T17.Labels T17.Rank
namespace T17.Maps

def Large (g : Graph) : Prop := ∃ i, 6 < Rank.degree g i
def Match (targets : List Graph) (g : Graph) : Prop := ∃ t ∈ targets, Iso g t

def Resolved (targets : List Graph) (g : Graph) : Prop :=
  Large g ∨ Excluded g ∨ ¬ Three g ∨ Match targets g

theorem Resolved.lookup {ts : List Graph} {g : Graph} {Y : Config} (hr : Resolved ts g)
    (hs : ∀ i, Rank.degree g i ≤ 6) (ht : Three g)
    (hu : energy Y < U) (hh : Hist Y g) : Match ts g := by
  rcases hr with ⟨i,hi⟩|he|hn|hm
  · exact False.elim (not_lt.mpr (hs i) hi)
  · exact False.elim (not_lt.mpr hu.le (he.energy hh))
  · exact False.elim (hn ht)
  · exact hm

def bigRow (w : Nat) : Graph := Nat.land (Nat.sub (Nat.shiftLeft 1 138) 1) w
def bad (w : Nat) : Bool :=
  Nat.blt 6 (Rank.degree (bigRow w) (vertex (Nat.land 31 (Nat.shiftRight w 138))))

def atRow (m k : Nat) := Nat.shiftRight m (Nat.mul k 143)
def badBlock (n m : Nat) : Bool := allBelow (fun k => bad (atRow m k)) n

theorem bad_sound {n m : Nat} (h : badBlock n m = true) (k : Nat) (hk : k < n) :
    Large (bigRow (atRow m k)) :=
  ⟨_, Nat.blt_eq.mp ((allBelow_iff _ _).mp h k hk)⟩

structure Bijection where
  g : Graph
  idx : Nat
  perm : Code

def hit (targets : List Graph) (b : Bijection) : Bool :=
  match targets[b.idx]? with
  | none => false
  | some t => matchGraph b.g t b.perm

theorem hit_sound {ts : List Graph} {b : Bijection} (h : hit ts b = true) :
    Match ts b.g := by
  unfold hit at h
  split at h
  · contradiction
  · rename_i t he
    exact ⟨t,List.mem_of_getElem? he,iso_sound h⟩

structure Block where
  n : Nat
  bigs : List Nat
  priced : List (Graph × Nat)
  hits : List Bijection
  cuts : List (Graph × Cut)

def Block.check (B : Block) (ts : List Graph) : Bool :=
  allList (badBlock B.n) B.bigs &&
  allList (fun p => priceTest p.1 p.2) B.priced &&
  allList (hit ts) B.hits &&
  allList (fun p => cutOK p.1 p.2) B.cuts

def Block.contains (B : Block) (g : Graph) : Prop :=
  (∃ m ∈ B.bigs, ∃ k < B.n, g = bigRow (atRow m k)) ∨
  (∃ p ∈ B.priced, g = p.1) ∨
  (∃ b ∈ B.hits, g = b.g) ∨
  (∃ p ∈ B.cuts, g = p.1)

theorem Block.sound {B : Block} {ts : List Graph} (h : B.check ts = true)
    {g : Graph} (hg : B.contains g) : Resolved ts g := by
  simp only [check,Bool.and_eq_true,allList_iff] at h
  obtain ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩ := h
  rcases hg with ⟨m,hm,k,hk,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨b,hb,rfl⟩ | ⟨p,hp,rfl⟩
  · exact Or.inl (bad_sound (h₀ _ hm) k hk)
  · exact Or.inr (Or.inl (priceTest_sound (h₁ _ hp)))
  · exact Or.inr (Or.inr (Or.inr (hit_sound (h₂ _ hb))))
  · exact Or.inr (Or.inr (Or.inl (cut_sound (h₃ _ hp))))

end T17.Maps

