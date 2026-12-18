import T17.MapWalkGrid

/-! Packed search over a 289-lane degree mask. Even the index function
may be replaced by any heuristic, since acceptance requires consuming every
eligible marker. The depth only bounds rejection work, not the graph theorem. -/
noncomputable section
open CAP T17.Drawing T17.Labels Finset
namespace T17.Maps.Walk

def bl0 (_ : ℕ) : ℕ := 0
def bl1 (x : ℕ) := if Nat.blt x 0x2 then bl0 x else
  Nat.add 1 (bl0 (Nat.shiftRight x 1))
def bl2 (x : ℕ) := if Nat.blt x 0x4 then bl1 x else
  Nat.add 2 (bl1 (Nat.shiftRight x 2))
def bl3 (x : ℕ) := if Nat.blt x 0x10 then bl2 x else
  Nat.add 4 (bl2 (Nat.shiftRight x 4))
def bl4 (x : ℕ) := if Nat.blt x 0x100 then bl3 x else
  Nat.add 8 (bl3 (Nat.shiftRight x 8))
def bl5 (x : ℕ) := if Nat.blt x 0x10000 then bl4 x else
  Nat.add 16 (bl4 (Nat.shiftRight x 16))
def bl6 (x : ℕ) := if Nat.blt x 0x100000000 then bl5 x else
  Nat.add 32 (bl5 (Nat.shiftRight x 32))
def bl7 (x : ℕ) := if Nat.blt x 0x10000000000000000 then bl6 x else
  Nat.add 64 (bl6 (Nat.shiftRight x 64))
def bl8 (x : ℕ) := if Nat.blt x 0x100000000000000000000000000000000 then bl7 x else
  Nat.add 128 (bl7 (Nat.shiftRight x 128))
def bl9 (x : ℕ) := if Nat.blt x 0x10000000000000000000000000000000000000000000000000000000000000000 then bl8 x else
  Nat.add 256 (bl8 (Nat.shiftRight x 256))
def bl10 (x : ℕ) := if Nat.blt x 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 then bl9 x else
  Nat.add 512 (bl9 (Nat.shiftRight x 512))
def bl11 (x : ℕ) := if Nat.blt x 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 then bl10 x else
  Nat.add 1024 (bl10 (Nat.shiftRight x 1024))


def keyed (f : Vertex → Vertex → Bool) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun bits => Nat.beq bits 0)
    (fun _ go bits =>
      if Nat.beq bits 0 then true else
      let t := bl11 bits
      let k := Nat.div t 6
      f (vertex (Nat.div k 17)) (vertex k) &&
        go (Nat.xor bits (Nat.shiftLeft 1 t)))

theorem decode6 (i j : Vertex) :
    vertex (Nat.div (Nat.div (place i j) 6) 17) = i ∧ vertex (Nat.div (place i j) 6) = j :=
  (by decide +kernel : ∀ i j : Vertex, vertex (Nat.div (Nat.div (place i j) 6) 17) = i ∧
    vertex (Nat.div (place i j) 6) = j) i j

theorem keyed_sound {f : Vertex → Vertex → Bool} {m b : ℕ}
    (h : keyed f m b = true) {i j : Vertex} (hb : b.testBit (place i j) = true) :
    f i j = true := by
  induction m generalizing b with
  | zero =>
    have e : b=0 := Nat.eq_of_beq_eq_true h
    simp [e] at hb
  | succ n ih =>
    change (if Nat.beq b 0 then true else
      f (vertex (Nat.div (Nat.div (bl11 b) 6) 17)) (vertex (Nat.div (bl11 b) 6)) &&
        keyed f n (Nat.xor b (Nat.shiftLeft 1 (bl11 b)))) = true at h
    exact
      have nz : b ≠ 0 := fun e => by simp [e] at hb
      let he := Bool.and_eq_true_iff.mp ((if_neg (fun e => nz (Nat.eq_of_beq_eq_true e))).symm.trans h)
      if eq : bl11 b = place i j then
        by simpa only [eq,(decode6 i j).1,(decode6 i j).2] using he.1
      else ih he.2 (by
        change (b ^^^ (1 <<< bl11 b)).testBit _ = true
        rw [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_false eq,hb]
        rfl)

def fast : ℕ → State → ℕ → ℕ → Option Pair → Bool
  | 0,S,_,_,_ => Nat.blt 6 (top S)
  | n+1,S,m,w,p => Nat.blt 6 (top S) &&
    keyed (fun i j => !(costsOK S n p i j) || fast n (S.drop i j)
      (unmark m i j) (Nat.sub w (Nat.add (cross i) (cross j))) (some (i,j)))
      45 (active S m w (n+1))

variable {A : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {prev : Option Pair}

theorem fast_high (h : fast k S m w prev = true) : 6 < top S := by
  cases k with
  | zero => exact Nat.blt_eq.mp h
  | succ k => exact Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h).1

theorem fast_child (h : fast (k+1) S m w prev = true)
    (hi : (active S m w (k+1)).testBit (place i j) = true) (hc : costsOK S k prev i j = true) :
    fast k (S.drop i j) (unmark m i j) (w-(cross i+cross j)) (some (i,j)) = true := by
  rw [fast] at h
  simpa only [hc,Bool.not_true,Bool.false_or] using! keyed_sound (Bool.and_eq_true_iff.mp h).2 hi

theorem GridAt.down_rev (s : A.Cut x u y v) (h : GridAt S (A.split x u y v) p m)
    (hx : p i = x) (hy : p j = y) :
    GridAt (S.drop j i) A p (unmark m j i) := by
  rw [drop_sym]
  exact ⟨TrueAt.drop s h.toTrueAt hx hy, fun a b hab he =>
    (unmark_other m j i a b fun e => s.not_diag he
      (Or.inr ⟨e.1 ▸ hy,e.2 ▸ hx⟩)).trans (h.marks _ _ hab (Or.inl he))⟩

theorem active_hit_rev (s : A.Cut x u y v) (o : Origin A n) (hn : n+1 ≤ 6)
    (h : GridAt S (A.split x u y v) p m) (ht : 6 < top S) (hnk : n ≤ k)
    (hx : p i = x) (hy : p j = y) (hij : j < i) :
    (active S m (matrixDeg (A.split x u y v) p) (k+1)).testBit (place j i) = true := by
  have he : ∀ i, (A.split x u y v).degree i ≤ 12 :=
    fun i => by have := (s.bounds o.env).1 i; omega
  exact
    have ld : lowBound S (k+1) ≤ (A.split x u y v).degree (p j) +
        (A.split x u y v).degree (p i) := by
      rw [hx,hy,s.deg,s.deg]
      simp only [if_neg (s.old.dist s.reg).2.1,if_neg (s.old.dist s.reg).2.1.symm,if_true,add_zero]
      have := low_ok s o hn h.toTrueAt ht hnk
      omega
    have hm := h.marks _ _ hij (by rw [hx,hy]; exact s.rev s.can_delete.1)
    have hb := grid_hit (by have := he (p i); have := he (p j); omega :
      lowBound S (k+1) ≤ 32) he j i ld
    by
      change (m &&& (matrixDeg (A.split x u y v) p + ones 6 289 * (32-lowBound S (k+1)))).testBit _ = _
      rw [Nat.testBit_and,hm,hb]; rfl

theorem fast_sound (o : Origin A n) (hn : n ≤ 6) (hk : n ≤ k)
    (ha : GridAt S A p m) (hp : known A p prev)
    (h : fast k S m (matrixDeg A p) prev = true) : False := by
  induction o generalizing k S m prev with
  | base he => exact (fast_high h).not_ge (top_le ha.toTrueAt 6 he.1)
  | @add A x u y v n s hl o ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hx := p.apply_symm_apply x
      exact
        let i := p.symm x
        let j := p.symm y
        have hy := p.apply_symm_apply y
        have ne : i ≠ j := p.symm.injective.ne (s.old.dist s.reg).2.1
        have ht := fast_high h
        have ready' := ready s hl o (by omega) ha.toTrueAt hp ht hx hy (k := k) (by omega)
        have hstep := delta A p s hx hy
        (lt_or_gt_of_ne ne).elim
          (fun hij => ih (k := k) (by omega) (by omega) (GridAt.down s ha hx hy)
            (show known A p (some (i,j)) from ⟨u,v, by simp only [i,j,p.apply_symm_apply]; exact s.allow⟩)
            (by simpa only [hstep] using fast_child h (active_hit s o hn ha ht (by omega) hx hy hij) ready'))
          (fun hji => ih (k := k) (by omega) (by omega)
            (GridAt.down_rev s ha hx hy)
            (show known A p (some (j,i)) from ⟨v,u,by
              simp only [i,j,p.apply_symm_apply]
              exact ⟨s.old.rot.rot,fun z yz xz => (s.allow.exact_two z xz yz).symm⟩⟩)
            (by
              have hz : costsOK S k prev j i = true := (costs_sym S k prev j i).trans ready'
              have hq := fast_child h (active_hit_rev s o hn ha ht (by omega) hx hy hji) hz
              rw [Nat.add_comm (cross (p.symm y)) (cross (p.symm x)),hstep] at hq
              exact hq))

end T17.Maps.Walk
