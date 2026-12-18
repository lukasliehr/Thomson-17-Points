import T17.MapWalkMask

/-! Degree words and deletion budgets. Every state in a reverse run
must denote the atlas at the corresponding point of the forward path. -/
noncomputable section
open CAP T17.Labels T17.Drawing Finset
open scoped Classical
namespace T17.Maps.Walk

structure State where
  M : ℕ
  deg : ℕ
  pop : ℕ
  four : ℕ
  ex : ℕ

def lane (i : ℕ) := Nat.shiftLeft 1 (Nat.mul 5 i)
theorem lane_eq (i : ℕ) : lane i = 2^(5*i) := Nat.one_shiftLeft _

def packDeg (A : Atlas) (p : Equiv.Perm Vertex) :=
  packSum 5 17 (fun i => A.degree (p (vertex i)))
def bucket (A : Atlas) := ∑ i, lane (A.degree i)

def State.degAt (S : State) (i : Vertex) := slot 5 S.deg i.val

structure TrueAt (S : State) (A : Atlas) (p : Equiv.Perm Vertex) : Prop extends At A p S.M where
  packed : S.deg = packDeg A p
  population : S.pop = bucket A
  count : S.four = fours A
  excess : S.ex = A.surplus

def State.drop (S : State) (i j : Vertex) : State :=
  let d := S.degAt i
  let e := S.degAt j
  ⟨remove S.M i j,
    Nat.sub (Nat.sub S.deg (lane i.val)) (lane j.val),
    Nat.add (Nat.add (Nat.sub (Nat.sub S.pop (lane d)) (lane e)) (lane (Nat.sub d 1)))
      (lane (Nat.sub e 1)),
    Nat.add S.four (Nat.add (Nat.beq d 5).toNat (Nat.beq e 5).toNat),
    Nat.sub S.ex (Nat.add (Nat.blt 6 d).toNat (Nat.blt 6 e).toNat)⟩

variable {A : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex}

theorem TrueAt.degAt (h : TrueAt S A p) (i : Vertex) : S.degAt i = A.degree (p i) := by
  rw [State.degAt,h.packed,packDeg,slot_packSum]
  · simp [vertex,Nat.mod_eq_of_lt i.isLt]
  · exact fun _ _ => (card_le_univ _).trans_lt (by decide : Fintype.card Label < 2^5)
  · exact i.isLt

theorem totals (s : A.Cut x u y v) (f : ℕ → ℕ) :
    (∑ i,f ((A.split x u y v).degree i)) + (f (A.degree x) + f (A.degree y)) =
      (∑ i, f (A.degree i)) + (f (A.degree x+1) + f (A.degree y+1)) := by
  have ne := (s.old.dist s.reg).2.1
  exact
    have e : (∑ k ∈ (univ.erase x).erase y, f ((A.split x u y v).degree k)) =
        ∑ k ∈ (univ.erase x).erase y, f (A.degree k) :=
      sum_congr rfl fun k hk => by
        simp only [s.deg,if_neg (mem_erase.mp hk).1,if_neg (mem_erase.mp (mem_erase.mp hk).2).1,
          add_zero]
    by rw [same_degree _ x y ne f,same_degree A x y ne f,e,s.deg,s.deg]
       simp only [if_neg ne.symm,if_neg ne,if_true,add_zero]
       omega

theorem packed_eq (s : A.Cut x u y v) (hx : p i = x) (hy : p j = y) :
    packDeg (A.split x u y v) p = packDeg A p + lane i.val + lane j.val := by
  have h (k : Vertex) : (packSum 5 17 (fun n => if vertex n = k then 1 else 0)) = lane k.val := by
    rw [lane_eq,← one_mul (2^(5*k.val)),← packSum_single 5 17 k.val 1 k.isLt]
    exact packSum_congr _ _ fun n hn => by simp [← Fin.val_inj,vertex,Nat.mod_eq_of_lt hn]
  simp only [packDeg,s.deg,packSum_add]
  simp only [← hx,← hy,p.injective.eq_iff,h]

theorem pop_drop (s : A.Cut x u y v) :
    bucket (A.split x u y v) - lane (A.degree x+1) - lane (A.degree y+1) +
      lane (A.degree x) + lane (A.degree y) = bucket A := by
  have he := totals s lane
  have ht : lane (A.degree x) + lane (A.degree y) ≤ bucket A := by
    rw [bucket,same_degree A x y (s.old.dist s.reg).2.1 lane]
    omega
  unfold bucket at ht ⊢
  omega

theorem four_drop (s : A.Cut x u y v) :
    fours (A.split x u y v) +
    ((Nat.beq (A.degree x+1) 5).toNat + (Nat.beq (A.degree y+1) 5).toNat) = fours A := by
  have he := totals s (fun n => if n=4 then 1 else 0)
  have h (k : Label) : (Nat.beq (A.degree k+1) 5).toNat = if A.degree k=4 then 1 else 0 := by
    by_cases hk : A.degree k=4
    · simp [hk]
    · rw [show Nat.beq (A.degree k+1) 5 = false from
        Bool.eq_false_iff.mpr (fun he => hk (by have := Nat.eq_of_beq_eq_true he; omega)),if_neg hk]
      rfl
  have hx : 4 ≤ A.degree x := s.reg.degree x
  have hy : 4 ≤ A.degree y := s.reg.degree y
  simpa only [if_neg (show A.degree x + 1 ≠ 4 by omega),
    if_neg (show A.degree y + 1 ≠ 4 by omega), sum_boole, Nat.cast_id, add_zero, h, fours] using he

theorem ex_drop (s : A.Cut x u y v) :
    (A.split x u y v).surplus -
      ((Nat.blt 6 (A.degree x+1)).toNat + (Nat.blt 6 (A.degree y+1)).toNat) = A.surplus := by
  have he := totals s (fun n => n-6)
  have h (k : Label) : (Nat.blt 6 (A.degree k+1)).toNat = if A.degree k < 6 then 0 else 1 := by
    simp [Bool.toNat,Nat.blt_eq]
    split_ifs <;> omega
  rw [h,h,Atlas.surplus,Atlas.surplus]
  split_ifs <;> omega


theorem TrueAt.drop (s : A.Cut x u y v) (h : TrueAt S (A.split x u y v) p)
    {i j : Vertex} (hx : p i = x) (hy : p j = y) : TrueAt (S.drop i j) A p := by
  have a : S.degAt i = A.degree x + 1 := by
    simp only [h.degAt, hx, s.deg,if_true,if_neg (s.old.dist s.reg).2.1,add_zero]
  have b : S.degAt j = A.degree y + 1 := by
    simp only [h.degAt,hy,s.deg,if_true,if_neg (s.old.dist s.reg).2.1.symm,add_zero]
  exact
    have hg := packed_eq s hx hy
    ⟨At.down s h.toAt hx hy,
      by change S.deg - lane i.val - lane j.val = _; rw [h.packed,hg]; omega,
      by
        change S.pop - lane (S.degAt i) - lane (S.degAt j) +
          lane (S.degAt i - 1) + lane (S.degAt j - 1) = _
        rw [h.population,a,b,Nat.add_sub_cancel,Nat.add_sub_cancel,pop_drop s],
      by simpa only [State.drop, h.count, a, b] using! four_drop s,
      by simpa only [State.drop, h.excess, a, b] using! ex_drop s⟩

theorem high_pop (A : Atlas) (k : ℕ) (h : ∀ i, A.degree i < k) :
    bucket A < lane k := by
  have hk : 1 ≤ k := Nat.le_trans (by omega : 1 ≤ A.degree 0+1) (h 0)
  calc
    _ ≤ ∑ _i : Label, 2^(5*(k-1)) := sum_le_sum fun i _ => by
      rw [lane_eq]; exact Nat.pow_le_pow_right (by decide) (by have := h i; omega)
    _ = 17 * 2^(5*(k-1)) := by simp [Label]
    _ < 32 * 2^(5*(k-1)) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = lane k := by rw [lane_eq,show 5*k = 5 + 5*(k-1) by omega,pow_add]; rfl

def top (S : State) := Nat.div (Nat.log2 S.pop) 5
theorem top_le (h : TrueAt S A p) (d : ℕ) (hd : ∀ i, A.degree i ≤ d) :
    top S ≤ d := by
  have hp := high_pop A (d+1) (fun i => Nat.lt_succ_iff.mpr (hd i))
  rw [← h.population,lane_eq] at hp
  exact
    if e : S.pop = 0 then by simp only [top,e]; exact Nat.zero_le _
    else
      have hx := (Nat.log2_lt e).mpr hp
      by change S.pop.log2 / 5 ≤ d; omega
end T17.Maps.Walk
