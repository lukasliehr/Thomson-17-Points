import T17.MapRecords

/-! C09. The branch conditions of Reference/bulk/maps/erase.cpp.
    The supplied edge list is checked for coverage by Lean4CAP enumeration.
    Hashes and host-side search results never replace adjacency comparisons. -/

noncomputable section
open CAP.Enum T17.Labels
namespace T17.Maps

abbrev Marks := List Pair

def sumAux (f : Vertex → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i n => Nat.add n (f (vertex i)))

def sumV (f : Vertex → ℕ) := sumAux f 17

private theorem sumAux_eq (f : Vertex → ℕ) (n : ℕ) :
    sumAux f n = ∑ i : Fin n, f (vertex i.val) := by
  induction n with
  | zero => simp [sumAux]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (· + f (vertex n)) ih

theorem sumV_eq (f : Vertex → ℕ) : sumV f = ∑ i, f i := by
  simp [sumV,sumAux_eq,vertex,Nat.mod_eq_of_lt (Fin.isLt _)]

def neighborCost (g : Graph) (i : Vertex) := sumV fun j =>
  if edge g i j then 2 ^ (4 * (Rank.degree g j - 4)) else 0

def cost (g : Graph) (e : Pair) :=
  2^56 * (Rank.degree g e.1 + Rank.degree g e.2) +
  2^48 * Rank.degree g e.1 * Rank.degree g e.2 + neighborCost g e.1 + neighborCost g e.2

def keeps (g : Graph) (deleted other : Pair) : Bool :=
  if edge g other.1 other.2 || !(Rank.common g other.1 other.2 == 2)
  then true else Nat.ble (cost g deleted) (cost g other)

def fitsBudget (g : Graph) (n : ℕ) : Bool :=
  Nat.ble (sumV fun i => (Rank.degree g i == 4).toNat) 8 &&
  Nat.ble (sumV fun i => Rank.degree g i - 6) (2 * n)

/-- Every potentially removable unoriented edge must have a response.
    The response may disqualify it by an adjacent common-neighbor pair,
    a budget violation, or a strictly smaller admissible score. -/
def needs (g : Graph) (x y : Vertex) : Bool :=
  edge g x y && Nat.ble 5 (Rank.degree g x) &&
  Nat.ble 5 (Rank.degree g y) && (Rank.common g x y == 2)

structure Candidate where
  del : Pair
  alt : Pair
  child : Graph

def two (g : Graph) (c : Candidate) : Bool :=
  allV fun i => (edge g c.del.1 i && edge g c.del.2 i) ==
    ((i == c.alt.1) || (i == c.alt.2))

def removes (g : Graph) (c : Candidate) : Bool :=
  allPairs fun i j => edge c.child i j == (edge g i j && !joins c.del i j)

def Candidate.extend (c : Candidate) (m : Marks) : Marks := c.del::c.alt::m

def chosen (n : Nat) (c : Candidate) (m : Marks) : Bool :=
  fitsBudget c.child n && allList (keeps c.child c.del) (c.extend m)

inductive Verdict where
  | high (i : Vertex)
  | price (k : ℕ)
  | image (j : ℕ) (p : Code)
  | cut (s : Cut)

def Verdict.check (ts : List Graph) (g : Graph) : Verdict → Bool
  | .high i => Nat.blt 6 (Rank.degree g i)
  | .price k => priceTest g k
  | .image j p => hit ts ⟨g,j,p⟩
  | .cut s => cutOK g s

theorem Verdict.sound {ts : List Graph} {g : Graph} {v : Verdict}
    (h : v.check ts g = true) : Resolved ts g := by
  cases v with
  | high i => exact Or.inl ⟨i,Nat.blt_eq.mp h⟩
  | price k => exact Or.inr (Or.inl (priceTest_sound h))
  | image j p => exact Or.inr (Or.inr (Or.inr (hit_sound (b := ⟨g,j,p⟩) h)))
  | cut s => exact Or.inr (Or.inr (Or.inl (cut_sound h)))

inductive Proof where
  | node (here : Verdict) (branches : List (Candidate × Proof))

def Proof.here : Proof → Verdict
  | .node v _ => v

def Proof.branches : Proof → List (Candidate × Proof)
  | .node _ l => l

def respond (g : Graph) (x y : Vertex) (c : Candidate) (next : Bool) : Bool :=
  joins c.del x y && two g c && (edge g c.alt.1 c.alt.2 || (removes g c && next))

def check (ts : List Graph) : Nat → Graph → Marks → Proof → Bool
  | 0,g,_,t => t.here.check ts g
  | n+1,g,m,t => t.here.check ts g &&
      allPairs (fun x y => !needs g x y || t.branches.any fun r =>
        respond g x y r.1
          (!chosen n r.1 m || check ts n r.1.child (r.1.extend m) r.2))

theorem check_here {ts : List Graph} {n : ℕ} {g : Graph} {m : Marks} {t : Proof}
    (h : check ts n g m t = true) : Resolved ts g :=
  Verdict.sound (v := t.here) (by cases n with
    | zero => exact h
    | succ n => exact (Bool.and_eq_true_iff.mp h).1)

theorem branch {ts : List Graph} {n : ℕ} {g : Graph} {m : Marks} {t : Proof}
    (h : check ts (n+1) g m t = true) {x y : Vertex} (he : needs g x y = true) :
    ∃ (c : Candidate) (p : Proof), joins c.del x y = true ∧ two g c = true ∧
      (edge g c.alt.1 c.alt.2 = true ∨ (removes g c = true ∧
        (chosen n c m = true → check ts n c.child (c.extend m) p = true))) := by
  have ht := allPairs_sound (Bool.and_eq_true_iff.mp h).2 x y
  simp only [he,Bool.not_true,Bool.false_or,List.any_eq_true,respond,
    Bool.and_eq_true,Bool.or_eq_true] at ht
  obtain ⟨⟨c,p⟩,_,⟨ha,hb⟩,hc⟩ := ht
  refine ⟨c,p,ha,hb,hc.imp_right (fun z => ⟨z.1,fun hh => ?_⟩)⟩
  exact z.2.resolve_left (by simp [hh])

end T17.Maps

