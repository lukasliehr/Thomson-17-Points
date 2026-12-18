import T17.MapWalkPriority

/-! Two-sided simultaneous bounds on a packed list of prospective deletions.
The low-degree case has only three possible endpoint degree sums. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}


def bottom (S : State) (k : ℕ) :=
  if Nat.blt 6 (top S) then lowBound S k
  else if Nat.ble 8 S.four then 12 else if Nat.ble 7 S.four then 11 else 10

def ceiling (S : State) : Option Pair → ℕ
  | none => 32
  | some e => Nat.add 3 (Nat.add (S.degAt e.1) (S.degAt e.2))

def band (S : State) (m w k : ℕ) (prev : Option Pair) :=
  let lo := Nat.add w (Nat.mul (ones 6 289) (Nat.sub 32 (bottom S k)))
  let hi := Nat.add w (Nat.mul (ones 6 289) (Nat.sub 32 (ceiling S prev)))
  Nat.land m (Nat.xor lo hi)

theorem bottom_le (s : A.Cut x u y v) (o : Origin A n) (hn : n+1 ≤ 6)
    (hk : n ≤ k) (h : TrueAt S (A.split x u y v) p) :
    bottom S (k+1) ≤ A.degree x + A.degree y + 2 := by
  rw [bottom]
  split
  · rename_i high
    exact low_ok s o hn h (Nat.blt_eq.mp high) hk
  have hd := (TrueAt.drop s h (p.apply_symm_apply x) (p.apply_symm_apply y)).count
  change S.four + ((Nat.beq (S.degAt (p.symm x)) 5).toNat +
    (Nat.beq (S.degAt (p.symm y)) 5).toNat) = fours A at hd
  have d₁ : S.degAt (p.symm x) = A.degree x+1 := by
    simp [h.degAt,s.deg,(s.old.dist s.reg).2.1]
  have d₂ : S.degAt (p.symm y) = A.degree y+1 := by
    simp [h.degAt,s.deg,(s.old.dist s.reg).2.1.symm]
  rw [d₁,d₂] at hd
  have f : fours A ≤ 8 := o.env.2.1
  have a : 4 ≤ A.degree x := s.reg.degree x
  have b : 4 ≤ A.degree y := s.reg.degree y
  have z (r : ℕ) : (Nat.beq (r+1) 5).toNat = if r=4 then 1 else 0 := by
    by_cases t : r = 4
    · rw [t]; rfl
    rw [if_neg t,Bool.eq_false_iff.mpr (show ¬(r+1).beq 5=true from
      fun hc => by have := Nat.eq_of_beq_eq_true hc; omega)]
    rfl
  rw [z,z] at hd
  simp only [Nat.ble_eq]
  split_ifs at hd ⊢ <;> omega

theorem ceiling_gt (s : A.Cut x u y v) (hl : A.Least x y) (o : Origin A n)
    (hn : n+1 ≤ 6) (h : TrueAt S (A.split x u y v) p) {q : Option Pair}
    (hm : known (A.split x u y v) p q) :
    A.degree x + A.degree y + 2 < ceiling S q ∧ ceiling S q ≤ 32 := by
  have hd : ∀ i, A.degree i ≤ 12 := fun i => by have := o.env.1 i; omega
  have hb : ∀ i, (A.split x u y v).degree i ≤ 12 :=
    fun i => by have := (s.bounds o.env).1 i; omega
  cases q with
  | none => rw [ceiling]; have := hd x; have := hd y; omega
  | some e =>
    obtain ⟨a,b,hb'⟩ := hm
    have he := degree_le hd (hl _ _ _ _ (carries s hb'))
    change _ < 3 + (S.degAt e.1 + S.degAt e.2) ∧ 3 + (S.degAt e.1 + S.degAt e.2) ≤ 32
    rw [h.degAt,h.degAt]
    constructor
    · rw [s.deg,s.deg]; omega
    · have := hb (p e.1);have := hb (p e.2); omega

theorem grid_miss {d : ℕ} (hd : d ≤ 32)
    (ha : ∀ i, A.degree i ≤ 12) (i j : Vertex) (he : A.degree (p i) + A.degree (p j) < d) :
    (matrixDeg A p + ones 6 289 * (32-d)).testBit (place i j) = false := by
  rw [mul_comm (ones 6 289),← grid_scalar,matrixDeg,← grid_add]
  have hit : ∀ i j, A.degree (p i) + A.degree (p j) + (32-d) < 2^6 :=
    fun i j => by have := ha (p i); have := ha (p j); omega
  rw [grid_bit hit,Nat.testBit_eq_decide_div_mod_eq]
  exact decide_eq_false (by omega)

theorem band_hit (s : A.Cut x u y v) (hl : A.Least x y) (o : Origin A n)
    (hn : n+1 ≤ 6) (hk : n ≤ k) (h : GridAt S (A.split x u y v) p m)
    {q : Option Pair} (hm : known (A.split x u y v) p q)
    (hij : i < j) (he : Ends p (i,j) x y) :
    (band S m (matrixDeg (A.split x u y v) p) (k+1) q).testBit (place i j) = true := by
  have hd : ∀ i, (A.split x u y v).degree i ≤ 12 :=
    fun i => by have := (s.bounds o.env).1 i; omega
  have lt := bottom_le s o hn hk h.toTrueAt
  obtain ⟨gt,ht⟩ := ceiling_gt s hl o hn h.toTrueAt hm
  have edge : (A.split x u y v).edge (p i) (p j) := by
    change (p i = x ∧ p j = y) ∨ (p i = y ∧ p j = x) at he
    rcases he with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact s.can_delete.1
    · exact s.rev s.can_delete.1
  have eq : (A.split x u y v).degree (p i) + (A.split x u y v).degree (p j) =
      A.degree x + A.degree y + 2 := by
    change (p i = x ∧ p j = y) ∨ (p i = y ∧ p j = x) at he
    rcases he with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b,s.deg,s.deg] <;>
      simp only [if_neg (s.old.dist s.reg).2.1,if_neg (s.old.dist s.reg).2.1.symm,if_true] <;> omega
  rw [← eq] at lt gt
  change (m &&& ((matrixDeg (A.split x u y v) p + ones 6 289 * (32-bottom S (k+1))) ^^^
    (matrixDeg (A.split x u y v) p + ones 6 289 * (32-ceiling S q)))).testBit _ = _
  rw [Nat.testBit_and,Nat.testBit_xor,h.marks _ _ hij edge,grid_hit (by omega) hd i j lt,
    grid_miss ht hd i j gt]
  rfl

end T17.Maps.Walk
