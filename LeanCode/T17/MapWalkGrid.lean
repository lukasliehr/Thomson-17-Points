import T17.MapWalkSpread

noncomputable section
open CAP T17.Labels T17.Drawing Finset
namespace T17.Maps.Walk

def cross (i : Vertex) :=
  Nat.add (Nat.shiftLeft (ones 6 17) (Nat.mul 102 i.val))
    (Nat.shiftLeft (ones 102 17) (Nat.mul 6 i.val))

def matrixDeg (A : Atlas) (p : Equiv.Perm Vertex) :=
  grid (fun i j => A.degree (p i) + A.degree (p j))

theorem grid_decomp (f : Vertex → Vertex → ℕ) :
    grid f = ∑ i : Vertex, ∑ j : Vertex, f i j * 2^(6*(17*i.val+j.val)) := by
  rw [grid,packSum,show 289 = 17*17 by decide,sum_range_mul' 17]
  simp only [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [add_comm j.val]
    exact congrArg (fun a => a * 2 ^ (6*(17*i.val+j.val)))
      (congrArg₂ f (decode i j).1 (decode i j).2)

theorem cross_eq (u : Vertex) :
    grid (fun i j => (if i=u then 1 else 0) + (if j=u then 1 else 0)) = cross u := by
  rw [grid_add,grid_decomp,grid_decomp]
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,if_true, Nat.mul_add,pow_add,← mul_sum,← sum_mul]
  change _ = ((ones 6 17) <<< (102*u.val)) + ((ones 102 17) <<< (6*u.val))
  simp only [ones_eq _ _ (by decide : 0 < 6),ones_eq _ _ (by decide : 0 < 102),
    packSum, ← Fin.sum_univ_eq_sum_range, one_mul, Nat.shiftLeft_eq, ← Nat.mul_assoc]
  rw [show 6*17 = 102 from rfl,mul_comm (2^(102*u.val))]

theorem matrix_form (A : Atlas) (p : Equiv.Perm Vertex) :
    matrixDeg A p = ∑ i, A.degree (p i) * cross i := by
  simp only [matrixDeg,grid_decomp, ← cross_eq]
  simp only [mul_sum,←mul_assoc,mul_add,mul_ite,mul_one,mul_zero]
  rw [show (∑ x : Vertex, ∑ i : Vertex, ∑ j : Vertex,
      ((if i=x then A.degree (p x) else 0)+(if j=x then A.degree (p x) else 0)) *
        2^(6*17*i.val+6*j.val)) = ∑ i : Vertex, ∑ j : Vertex, ∑ x : Vertex,
      ((if i=x then A.degree (p x) else 0)+(if j=x then A.degree (p x) else 0)) *
        2^(6*17*i.val+6*j.val) from by
          rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_comm]
  simp only [← sum_mul,sum_add_distrib,sum_ite_eq,mem_univ,if_true]

theorem delta (A : Atlas) (p : Equiv.Perm Vertex) {x u y v : Label} (s : A.Cut x u y v)
    {i j : Vertex} (hx : p i = x) (hy : p j = y) :
    matrixDeg (A.split x u y v) p - (cross i + cross j) = matrixDeg A p := by
  simp only [matrix_form,s.deg]
  simp [← hx,← hy,p.injective.eq_iff,add_mul,ite_mul,sum_add_distrib,add_assoc]

def active (S : State) (mask sums n : ℕ) :=
  Nat.land mask (Nat.add sums (Nat.mul (ones 6 289) (Nat.sub 32 (lowBound S n))))

theorem grid_hit {A : Atlas} {p : Equiv.Perm Vertex} {d : ℕ} (hd : d ≤ 32)
    (ha : ∀ i, A.degree i ≤ 12) (i j : Vertex) (he : d ≤ A.degree (p i) + A.degree (p j)) :
    (matrixDeg A p + ones 6 289 * (32-d)).testBit (place i j) = true := by
  rw [mul_comm (ones 6 289),← grid_scalar,matrixDeg,← grid_add]
  have hit : ∀ i j, A.degree (p i) + A.degree (p j) + (32-d) < 2^6 :=
    fun i j => by have := ha (p i); have := ha (p j); omega
  rw [grid_bit hit,Nat.testBit_eq_decide_div_mod_eq]
  exact decide_eq_true (by have := hit i j; omega)


structure GridAt (S : State) (A : Atlas) (p : Equiv.Perm Vertex) (mask : ℕ) : Prop
    extends TrueAt S A p where
  marks : ∀ i j : Vertex, i < j → A.edge (p i) (p j) → mask.testBit (place i j) = true

variable {A : Atlas} {p : Equiv.Perm Vertex} {S : State} {x u y v : Label}
    {mask : ℕ} {i j : Vertex}

theorem GridAt.down (s : A.Cut x u y v) (h : GridAt S (A.split x u y v) p mask)
    (hx : p i = x) (hy : p j = y) :
    GridAt (S.drop i j) A p (unmark mask i j) := by
  refine ⟨TrueAt.drop s h.toTrueAt hx hy,fun a b hab he => ?_⟩
  exact (unmark_other mask i j a b fun e => s.not_diag he
    (Or.inl ⟨e.1 ▸ hx,e.2 ▸ hy⟩)).trans (h.marks _ _ hab (Or.inl he))

theorem low_ok (s : A.Cut x u y v) {n k : ℕ} (o : Origin A n) (hn : n+1 ≤ 6)
    (h : TrueAt S (A.split x u y v) p) (ht : 6 < top S) (hnk : n ≤ k) :
    lowBound S (k+1) ≤ A.degree x + A.degree y + 2 := by
  have hs := step_room s (new_room o (by omega) s) le_rfl
  exact
    have mx := top_child s o (by omega) h ht
    have ex : A.degree x + A.degree y ≤ 11 → S.ex ≤ n+1 := by rw [h.excess]; exact hs.remaining
    have bal : A.degree x + A.degree y ≤ 10 → S.four + S.ex ≤ 8 := by
      rw [h.count,h.excess]; exact hs.balance
    by
      change (if Nat.blt (5+top S) (if Nat.blt (k+1) S.ex then 14 else
          if Nat.blt 8 (S.four+S.ex) then 13 else 12)
        then (if Nat.blt (k+1) S.ex then 14 else if Nat.blt 8 (S.four+S.ex) then 13 else 12)
        else 5+top S) ≤ _
      simp only [Nat.blt_eq]
      split_ifs <;> omega


theorem active_hit (s : A.Cut x u y v) {n k : ℕ} (o : Origin A n) (hn : n+1 ≤ 6)
    (h : GridAt S (A.split x u y v) p mask) (ht : 6 < top S) (hnk : n ≤ k)
    (hx : p i = x) (hy : p j = y) (hij : i < j) :
    (active S mask (matrixDeg (A.split x u y v) p) (k+1)).testBit (place i j) = true := by
  have he : ∀ i, (A.split x u y v).degree i ≤ 12 :=
    fun i => by have := (s.bounds o.env).1 i; omega
  exact
    have ld : lowBound S (k+1) ≤ (A.split x u y v).degree (p i) +
        (A.split x u y v).degree (p j) := by
      rw [hx,hy,s.deg,s.deg]
      simp only [if_neg (s.old.dist s.reg).2.1,if_neg (s.old.dist s.reg).2.1.symm,if_true,add_zero]
      have := low_ok s o hn h.toTrueAt ht hnk
      omega
    have hm := h.marks _ _ hij (by rw [hx,hy]; exact s.can_delete.1)
    have hb := grid_hit (by have := he (p i); have := he (p j); omega :
      lowBound S (k+1) ≤ 32) he i j ld
    by
      change (mask &&& (matrixDeg (A.split x u y v) p + ones 6 289 * (32-lowBound S (k+1)))).testBit _ = _
      rw [Nat.testBit_and,hm,hb]; rfl
end T17.Maps.Walk
