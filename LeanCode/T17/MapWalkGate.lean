import T17.MapWalkState

/-! The fast gate for a single potential reverse deletion. The previous
diagonal is kept because the split cannot create a new common neighbour
in the reverse direction. -/
noncomputable section
open CAP T17.Labels T17.Drawing Finset
open scoped Classical
namespace T17.Maps.Walk

def short (x y : ℕ) := Nat.add (Nat.mul 256 (Nat.add x y)) (Nat.mul x y)
def priority (S : State) (i j : Vertex) := short (S.degAt i) (S.degAt j)
def known (A : Atlas) (p : Equiv.Perm Vertex) : Option Pair → Prop
  | none => True
  | some (i,j) => ∃ u v, A.Allowed (p i) u (p j) v

def previous (S : State) (q : ℕ) : Option Pair → Bool
  | none => true
  | some (i,j) => Nat.ble q (priority S i j)

def compareAlt (S : State) (i j : Vertex) (q : ℕ) : Bool :=
  let m := commonMask S.M i j
  let a := first m
  let b := second m
  (a != b) && Nat.beq m (twoBits a b) &&
    (!(Nat.beq (commonMask S.M a b) (twoBits i j)) || Nat.ble q (priority S a b))

def roomOK (S : State) (n d : ℕ) : Bool :=
  Nat.ble S.four 8 && Nat.ble S.ex (Nat.mul 2 n) &&
  (Nat.blt 11 d || Nat.ble S.ex n) &&
  (Nat.blt 10 d || Nat.ble (Nat.add S.four S.ex) 8)

def costsOK (S : State) (n : ℕ) (prev : Option Pair) (i j : Vertex) : Bool :=
  let d := S.degAt i
  let e := S.degAt j
  let h := Nat.add d e
  let q := short (Nat.sub d 1) (Nat.sub e 1)
  Nat.ble 5 d && Nat.ble 5 e && Nat.ble (Nat.add (top S) 5) h &&
    roomOK (S.drop i j) n (Nat.sub h 2) &&
    compareAlt (S.drop i j) i j q &&
    previous (S.drop i j) q prev

variable {A : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n : ℕ} {prev : Option Pair}

theorem short_bound {i j : Label} (h : ∀ i, A.degree i ≤ 12) (he : A.score x y ≤ A.score i j) :
    short (A.degree x) (A.degree y) ≤ short (A.degree i) (A.degree j) := by
  have hi := penalty_bound A h i
  exact
    have hj := penalty_bound A h j
    have hxy := degree_le h he
    have prod : A.degree x * A.degree y ≤ 12*12 := Nat.mul_le_mul (h x) (h y)
    by
      change 256 * (A.degree x + A.degree y) + A.degree x * A.degree y ≤
        256 * (A.degree i + A.degree j) + A.degree i * A.degree j
      simp only [Atlas.score,Nat.mul_assoc] at he
      omega

theorem previous_ok (s : A.Cut x u y v) (h : A.Least x y)
    (he : ∀ i, A.degree i ≤ 12) (hp : known (A.split x u y v) p prev)
    (hc : TrueAt S A p) :
    previous S (short (A.degree x) (A.degree y)) prev = true := by
  cases prev with
  | none => rfl
  | some z =>
    obtain ⟨i,j⟩ := z
    exact
      let ⟨a,b,q⟩ := hp
      (Nat.ble_eq).mpr (by
        rw [priority,hc.degAt,hc.degAt]
        exact short_bound he (h _ _ _ _ (carries s q)))

theorem room_ok (s : A.Cut x u y v) (o : Origin A n) (hn : n ≤ 6)
    (hc : TrueAt S A p) :
    roomOK S n (A.degree x + A.degree y) = true := by
  have h := new_room o hn s
  simp only [roomOK,Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq,
    hc.excess,hc.count]
  exact ⟨⟨o.env.2,(lt_or_ge _ _).imp_right h.remaining⟩,(lt_or_ge _ _).imp_right h.balance⟩

theorem post_mask (s : A.Cut x u y v) (h : At A p S.M)
    {a b : Vertex} (hx : p i = x) (hy : p j = y) (hu : p a = u) (hv : p b = v) :
    commonMask S.M i j = twoBits a b := by
  apply common_two h
  rw [hx,hy,hu,hv]
  ext k
  simp only [Finset.mem_inter,Atlas.mem_nbr,Finset.mem_insert,Finset.mem_singleton]
  exact ⟨fun h => s.allow.exact_two _ h.1 h.2,fun h => h.elim
    (fun e => e.symm ▸ ⟨s.old.a.edge,s.reg.rev s.old.b.edge⟩)
    (fun e => e.symm ▸ ⟨s.reg.rev s.old.d.edge,s.old.c.edge⟩)⟩

theorem altScore (s : A.Cut x u y v) (hl : A.Least x y) (h : TrueAt S A p)
    (he : ∀ i, A.degree i ≤ 12) {a b : Vertex}
    (hx : p i = x) (hy : p j = y) (hu : p a = u) (hv : p b = v)
    (ha : commonMask S.M a b = twoBits i j) :
    short (A.degree x) (A.degree y) ≤ priority S a b := by
  have ht := common_card h.toAt ha (show i ≠ j from
    fun e => (s.old.dist s.reg).2.1 (by rw [← hx,← hy,e]))
  rw [priority,h.degAt,h.degAt]
  exact short_bound he (hl _ _ _ _
    (allowed_of_card s.reg (by rw [hu,hv]; exact s.old.rot) ht))

theorem pr_sym (S : State) (i j : Vertex) : priority S i j = priority S j i := by
  change 256 * (S.degAt i + S.degAt j) + S.degAt i * S.degAt j =
    256 * (S.degAt j + S.degAt i) + S.degAt j * S.degAt i
  ring

theorem alt_sym (S : State) (i j : Vertex) (q : ℕ) :
    compareAlt S i j q = compareAlt S j i q := by
  rw [compareAlt,compareAlt,
    show commonMask S.M i j = commonMask S.M j i from Nat.and_comm _ _,
    show twoBits i j = twoBits j i from Nat.or_comm _ _]

theorem compareAlt_ok (s : A.Cut x u y v) (hl : A.Least x y)
    (he : ∀ i, A.degree i ≤ 12) (h : TrueAt S A p)
    (hx : p i = x) (hy : p j = y) :
    compareAlt S i j (short (A.degree x) (A.degree y)) = true := by
  let a := p.symm u
  let b := p.symm v
  have hu : p a = u := p.apply_symm_apply _
  exact
    have hv : p b = v := p.apply_symm_apply _
    have ne : a ≠ b := fun e => (s.old.dist s.reg).2.2.2.2.1 (by rw [← hu,← hv,e])
    have m := post_mask s h.toAt hx hy hu hv
    have test : commonMask S.M a b = twoBits i j → short (A.degree x) (A.degree y) ≤ priority S a b :=
      altScore s hl h he hx hy hu hv
    by
      rw [compareAlt,m]
      rcases recover2 a b ne with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] <;>
        simp only [bne_iff_ne.mpr ne,bne_iff_ne.mpr ne.symm,Bool.true_and]
      · simp only [Bool.and_eq_true,Nat.beq_eq,Bool.or_eq_true,Bool.not_eq_true',Nat.ble_eq]
        exact ⟨trivial,or_iff_not_imp_left.mpr fun hn => test
          (Nat.eq_of_beq_eq_true (Bool.eq_true_of_not_eq_false hn))⟩
      · rw [show twoBits b a = twoBits a b from Nat.or_comm _ _,
          show commonMask S.M b a = commonMask S.M a b from Nat.and_comm _ _,pr_sym S b a]
        simp only [Bool.and_eq_true,Nat.beq_eq,Bool.or_eq_true,Bool.not_eq_true',Nat.ble_eq]
        exact ⟨trivial,or_iff_not_imp_left.mpr fun hn => test
          (Nat.eq_of_beq_eq_true (Bool.eq_true_of_not_eq_false hn))⟩


theorem top_child (s : A.Cut x u y v) (o : Origin A n) (hn : n ≤ 6)
    (h : TrueAt S (A.split x u y v) p) (h₀ : 6 < top S) :
    top S + 3 ≤ A.degree x + A.degree y := by
  have hx : 4 ≤ A.degree x := s.reg.degree _
  exact
    have t : top S ≤ max 6 (A.degree x + A.degree y - 3) := top_le h _ fun i =>
      if e : 6 < (A.split x u y v).degree i then
        le_max_of_le_right (by have := high_floor o hn s i e; omega)
      else le_max_of_le_left (le_of_not_gt e)
    by omega

theorem room_mono (S : State) {n k d : ℕ} (hn : n ≤ k) (h : roomOK S n d = true) :
    roomOK S k d = true := by
  simp only [roomOK, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h ⊢
  exact ⟨⟨⟨h.1.1.1,h.1.1.2.trans (Nat.mul_le_mul_left 2 hn)⟩,
    h.1.2.imp_right (fun he => he.trans hn)⟩,h.2⟩

theorem ready (s : A.Cut x u y v) (hl : A.Least x y)
    (o : Origin A n) (hn : n ≤ 6) (h : TrueAt S (A.split x u y v) p)
    (hp : known (A.split x u y v) p prev) (h₀ : 6 < top S)
    (hx : p i = x) (hy : p j = y) {k : ℕ} (hk : n ≤ k) :
    costsOK S k prev i j = true := by
  have hd := TrueAt.drop s h hx hy
  have hi : S.degAt i = A.degree x+1 := by
    simp only [h.degAt,hx,s.deg,if_true,if_neg (s.old.dist s.reg).2.1,add_zero]
  have hj : S.degAt j = A.degree y+1 := by
    simp only [h.degAt,hy,s.deg,if_true,if_neg (s.old.dist s.reg).2.1.symm,add_zero]
  simp only [costsOK,hi,hj,Bool.and_eq_true,Nat.ble_eq]
  exact
    have he : ∀ i, A.degree i ≤ 12 := fun i => by have := o.env.1 i; omega
    have eq : Nat.sub (Nat.add (A.degree x+1) (A.degree y+1)) 2 = A.degree x + A.degree y :=
      by change (A.degree x + 1 + (A.degree y+1))-2 = _; omega
    ⟨⟨⟨⟨⟨Nat.add_le_add_right (s.reg.degree x) 1,Nat.add_le_add_right (s.reg.degree y) 1⟩,
      by change top S + 5 ≤ A.degree x + 1 + (A.degree y+1)
         have := top_child s o hn h h₀
         omega⟩,by rw [eq]; exact room_mono _ hk (room_ok s o hn hd)⟩,
      compareAlt_ok s hl he hd hx hy⟩,previous_ok s hl he hp hd⟩

theorem drop_sym (S : State) (i j : Vertex) : S.drop i j = S.drop j i := by
  simp only [State.drop]
  congr 1
  · exact congrArg (Nat.xor S.M) (Nat.or_comm _ _)
  · exact Nat.sub_right_comm _ _ _
  · exact (congrArg (fun w => w + lane (S.degAt i-1) + lane (S.degAt j-1))
      (Nat.sub_right_comm S.pop (lane (S.degAt i)) (lane (S.degAt j)))).trans
      (Nat.add_right_comm _ _ _)
  · exact congrArg (Nat.add S.four) (Nat.add_comm _ _)
  · exact congrArg (Nat.sub S.ex) (Nat.add_comm _ _)

theorem costs_sym (S : State) (n : ℕ) (prev : Option Pair) (i j : Vertex) :
    costsOK S n prev i j = costsOK S n prev j i := by
  simp only [costsOK,drop_sym S j i]
  have comm (x y : ℕ) : short x y = short y x := by
    change 256*(x+y)+x*y = 256*(y+x)+y*x
    ring
  rw [Bool.and_comm (Nat.ble 5 (S.degAt i)),show Nat.add (S.degAt i) (S.degAt j) =
    Nat.add (S.degAt j) (S.degAt i) from Nat.add_comm _ _, comm,alt_sym _ i j]

end T17.Maps.Walk
