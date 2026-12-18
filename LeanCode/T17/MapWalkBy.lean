import T17.MapWalkList
import T17.MapWalkLedger

/-! A reverse certificate may resolve a contact graph by a direct analytic
comparison. Only the graphs actually handed to the rank pass need membership
of its specified target list. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}


def Shortcut (q : Graph) : Prop :=
  Rank.ValidCounts q → ∀ Y : Config, admissible Y → energy Y ≤ U → Screen5.Pass Y q → False

def verdict (ts : List Graph) (q : Graph) : Prop := Resolved ts q ∨ Shortcut q

def LocalBy (ts : List Graph) (k : ℕ) (C : Cell) : Prop :=
  ∀ T p, On C T p → ∀ (A : Atlas) n, n ≤ k → n ≤ 6 → T.Reverse A n →
    A.Envelope 0 → (∃ q, Reads A q p) → ∃ q, Reads A q p ∧ verdict ts q

def CoveredBy (ts : List Graph) (g : Graph) : Prop :=
  ∀ T p, Reads T g p → ∀ (A : Atlas) k, k ≤ 6 → T.Reverse A k → A.Envelope 0 →
    ∃ q, Reads A q p ∧ verdict ts q

def ReachesBy (roots : Graph → Prop) (ts : List Graph) : Prop :=
  ∀ g, roots g → CoveredBy ts g

def CurrentBy (ts : List Graph) (C : Cell) : Prop :=
  ∀ T p q, On C T p → Reads T q p → T.Envelope 0 → verdict ts q

variable {C : Cell} {ts us : List Graph} {g : Graph} {roots : Graph → Prop}

theorem LocalBy.covers (h : LocalBy ts 6 (rootCell g)) : CoveredBy ts g :=
  fun _ _ r _ _ hk path he => h _ _ (On.root r) _ _ hk hk path he (read_exists r path)

theorem LocalDone.byFront (h : LocalDone k C) : LocalBy allFront k C := by
  intro T p hC A n hk hn path he hex
  obtain ⟨q,r,t⟩ := h T p hC A n hk hn path he hex
  exact ⟨q,r,.inl t⟩

theorem Covered.byFront (h : Covered g) : CoveredBy allFront g := by
  intro T p r A k hk path he
  obtain ⟨q,hq,t⟩ := h T p r A k hk path he
  exact ⟨q,hq,.inl t⟩

theorem LocalBy.enlarge (h : LocalBy ts k C) (sub : ts ⊆ us) : LocalBy us k C := by
  intro T p hC A n hk hn path he hex
  obtain ⟨q,r,t⟩ := h T p hC A n hk hn path he hex
  exact ⟨q,r,t.imp_left fun e => e.enlarge sub⟩

theorem ReachesBy.enlarge (h : ReachesBy roots ts) (sub : ts ⊆ us) : ReachesBy roots us := by
  intro g hg T p read A n hn path he
  obtain ⟨q,r,t⟩ := h g hg T p read A n hn path he
  exact ⟨q,r,t.imp_left fun e => e.enlarge sub⟩

theorem Reaches.byVerdict (h : Reaches roots ts) : ReachesBy roots ts := by
  intro g hg T p read A n hn path he
  obtain ⟨q,r,t⟩ := h g hg T p read A n hn path he
  exact ⟨q,r,.inl t⟩

theorem ReachesBy.unprune (h : ReachesBy Pruned ts) : ReachesBy Root ts :=
  fun g hg T p r A k hk path he => h g ⟨hg,possible r he path hk⟩ T p r A k hk path he

theorem ReachesBy.addSecond (h : ReachesBy Available ts) : ReachesBy Pruned ts :=
  fun g hg T p r A k hk path he => h g ⟨hg,fertile r he path hk⟩ T p r A k hk path he

theorem ReachesBy.ofList {l : List (Page Available)} (hl : l.map Page.b = highBlocks)
    (h : ReachesBy (fun g => g ∈ listed l) ts) : ReachesBy Available ts :=
  fun _ hg => h _ (listed_mem hl hg.1.1 hg)

theorem CurrentBy.ofHandles {f : Finish} (hf : Handles f ts)
    (here : leafCheck f C.state 1 ≠ 0) : CurrentBy ts C := by
  intro T p q h r he
  rw [leafCheck,high_eq,if_neg (fun e => (Nat.blt_eq.mp e).not_ge
        (top_le h.grid.toTrueAt 6 he.1))] at here
  exact .inl (hf _ _ _ _ h.grid.toTrueAt r he _ here)

theorem LocalBy.branch (here : CurrentBy ts C)
    (next : ∀ i j, (C.keys (k+1)).testBit (place i j) = true →
      C.good k i j = true → LocalBy ts k (C.down i j)) :
    LocalBy ts (k+1) C := by
  intro T p h A n hk hn path he hex
  cases n with
  | zero =>
    cases path with
    | start =>
      obtain ⟨q,r⟩ := hex
      exact ⟨q,r,here _ _ _ h r he⟩
  | succ n =>
    obtain ⟨B,x,u,y,v,rfl,s,hl,b⟩ := peel path
    have o : Origin B n := by simpa using Origin.lift b (.base he)
    obtain ⟨i,j,hij,good,h'⟩ := On.down s hl o hn (Nat.le_of_succ_le_succ hk) h
    exact next i j hij good B p h' A n (by omega) (by omega) b he hex

theorem LocalBy.last (here : CurrentBy ts C) : LocalBy ts 0 C := by
  intro T p h A n hk hn path he hex
  obtain rfl := Nat.eq_zero_of_le_zero hk
  cases path with
  | start =>
    obtain ⟨q,r⟩ := hex
    exact ⟨q,r,here _ _ _ h r he⟩

def ListBy (ts : List Graph) (k : ℕ) (C : Cell) (xs : List Pair) : Prop :=
  ∀ e ∈ xs, LocalBy ts k (C.down e.1 e.2)

theorem ListBy.cons {xs : List Pair} (h : LocalBy ts k (C.down i j)) (t : ListBy ts k C xs) :
    ListBy ts k C ((i,j)::xs) := by
  intro e m
  rcases List.mem_cons.mp m with e|e
  · subst e;exact h
  · exact t _ e

theorem ListBy.nil : ListBy ts k C [] := by simp [ListBy]

theorem LocalBy.join {xs : List Pair} (here : CurrentBy ts C)
    (b : includes C k xs = true) (hc : ListBy ts k C xs) : LocalBy ts (k+1) C := by
  refine .branch here ?_
  intro i j hit good
  have eq : dashKeys C (k+1) = C.keys (k+1) := by
    simp only [dashKeys,minSum,high_eq];rfl
  unfold includes at b
  rw [eq] at b
  have hi := keyed_sound b hit
  rw [Cell.good] at good
  simp only [leanAdmit_eq,good,Bool.not_true,Bool.false_or,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq] at hi
  obtain ⟨⟨a,b⟩,m,x,y⟩ := hi
  simp only at x y
  subst a b
  exact hc _ m

end T17.Maps.Walk
#print axioms T17.Maps.Walk.LocalBy.join
