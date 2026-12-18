import T17.MapWalkCell

/-! Stream terminal witnesses through the reverse search in decreasing order
of packed keys. Zero signals failure. A successful stream need not be exhausted,
but every eligible edge must be checked and its child must itself succeed. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}


abbrev Finish := State → ℕ → ℕ

def accept (f : Finish) (S : State) (t : ℕ) :=
  if Nat.blt 6 (top S) then t else f S t

def Settles (f : Finish) (ts : List Graph) : Prop :=
  ∀ A p S, TrueAt S A p → A.Envelope 0 → ∀ t, f S t ≠ 0 →
    ∃ q, Reads A q p ∧ Resolved ts q

def foldBits (f : Vertex → Vertex → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun bits t => if Nat.beq bits 0 then t else 0)
    (fun _ go bits t =>
      if Nat.beq t 0 then 0 else
      if Nat.beq bits 0 then t else
      let z := bl11 bits
      let k := Nat.div z 6
      go (Nat.xor bits (Nat.shiftLeft 1 z)) (f (vertex (Nat.div k 17)) (vertex k) t))

theorem foldBits_init {f : Vertex → Vertex → ℕ → ℕ} {b t m : ℕ}
    (h : foldBits f m b t ≠ 0) : t ≠ 0 := by
  intro e
  subst t
  cases m with
  | zero =>
    change (if Nat.beq b 0 then 0 else 0) ≠ 0 at h
    simp at h
  | succ m => exact h rfl

theorem foldBits_hit {f : Vertex → Vertex → ℕ → ℕ} {b t m : ℕ}
    (h : foldBits f m b t ≠ 0) (hb : b.testBit (place i j) = true) :
    ∃ u, f i j u ≠ 0 := by
  have nz : ¬Nat.beq b 0 = true := fun he => by
    rw [Nat.eq_of_beq_eq_true he] at hb
    simp at hb
  induction m generalizing b t with
  | zero =>
    change (if Nat.beq b 0 then t else 0) ≠ 0 at h
    exact (h (if_neg nz)).elim
  | succ m ih =>
    have ht := foldBits_init h
    let z := bl11 b
    let k := Nat.div z 6
    change (if Nat.beq t 0 then 0 else if Nat.beq b 0 then t else
      foldBits f m (Nat.xor b (Nat.shiftLeft 1 z)) (f (vertex (Nat.div k 17)) (vertex k) t)) ≠ 0 at h
    rw [if_neg (ht ∘ Nat.eq_of_beq_eq_true),if_neg nz] at h
    by_cases he : z = place i j
    · have hh := foldBits_init h
      rw [show k = Nat.div (place i j) 6 by rw [← he],(decode6 i j).1,(decode6 i j).2] at hh
      exact ⟨t,hh⟩
    · have hb' : (Nat.xor b (Nat.shiftLeft 1 z)).testBit (place i j) = true := by
        change (b ^^^ (1 <<< z)).testBit _ = true
        rw [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_false he,hb]
        rfl
      exact ih h hb' (fun he' => by rw [Nat.eq_of_beq_eq_true he'] at hb';simp at hb')

def roll (f : Finish) : ℕ → Cell → ℕ → ℕ
  | 0,C,t => accept f C.state t
  | k+1,C,t =>
    foldBits (fun i j u => if C.good k i j then roll f k (C.down i j) u else u)
      45 (C.keys (k+1)) (accept f C.state t)

variable {f : Finish} {C : Cell} {t : ℕ} {ts : List Graph}

theorem roll_terminal (hr : Settles f ts) (h : roll f k C t ≠ 0)
    (hc : On C A p) (he : A.Envelope 0) : ∃ q, Reads A q p ∧ Resolved ts q := by
  have ht : accept f C.state t ≠ 0 := by
    cases k with
    | zero => exact h
    | succ k => rw [roll] at h; exact foldBits_init h
  rw [accept,if_neg (fun e => (Nat.blt_eq.mp e).not_ge (top_le hc.grid.toTrueAt 6 he.1))] at ht
  exact hr A p C.state hc.grid.toTrueAt he t ht

theorem roll_next (h : roll f (k+1) C t ≠ 0)
    (hit : (C.keys (k+1)).testBit (place i j) = true) (g : C.good k i j = true) :
    ∃ u, roll f k (C.down i j) u ≠ 0 := by
  rw [roll] at h
  obtain ⟨u,hu⟩ := foldBits_hit h hit
  exact ⟨u,by simpa only [g,if_true] using hu⟩

def Done (f : Finish) (k : ℕ) (A : Atlas) (p : Equiv.Perm Vertex) :=
  ∃ C t, On C A p ∧ roll f k C t ≠ 0

theorem Done.descend (path : T.Reverse A n) (o : Origin A m) (hn : m+n ≤ 6)
    (hk : m ≤ k) (h : Done f (k+n) T p) : Done f k A p := by
  induction path generalizing k m with
  | start => exact h
  | @erase B x u y v n s hl _ _ ih =>
    rw [show k+(n+1) = k+1+n by omega] at h
    obtain ⟨C,t,hC,hf⟩ := ih (.add s hl o) (by omega) (by omega) h
    obtain ⟨i,j,hit,g,hd⟩ := On.down s hl o (by omega) hk hC
    obtain ⟨u,hu⟩ := roll_next hf hit g
    exact ⟨_,u,hd,hu⟩

theorem complete {g : Graph} (hr : Settles f ts) (h : roll f 6 (rootCell g) 1 ≠ 0)
    (read : Reads T g p) (hk : n ≤ 6) (path : T.Reverse A n) (he : A.Envelope 0) :
    ∃ q, Reads A q p ∧ Resolved ts q := by
  have start : Done f (6-n+n) T p := by
    rw [Nat.sub_add_cancel hk]
    exact ⟨_,_,On.root read,h⟩
  obtain ⟨C,t,hC,hf⟩ := start.descend path (.base he) (by omega) (by omega)
  exact roll_terminal hr hf hC he

theorem Reaches.byRoll {roots : Graph → Prop}
    (h : ∀ g, roots g → ∃ f, Settles f ts ∧ roll f 6 (rootCell g) 1 ≠ 0) :
    Reaches roots ts := by
  intro g hg T p r A k hk path he
  obtain ⟨f,fin,a⟩ := h g hg
  exact complete fin a r hk path he

end T17.Maps.Walk
#print axioms T17.Maps.Walk.Reaches.byRoll
