import T17.MapWalkLink

/-! Recover the analytic priority, including ties, directly from a packed
adjacency matrix. Only pairs recorded during undoing a split are compared. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}


def adjacent (M : ℕ) (i j : Vertex) := Nat.beq (Nat.land (Nat.shiftRight M (addr i j)) 1) 1

theorem adjacent_eq (M : ℕ) (i j : Vertex) : adjacent M i j = M.testBit (addr i j) := by
  change ((M >>> addr i j) &&& 1).beq 1 = _
  rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq]
  exact Bool.eq_iff_iff.mpr (by simp)

def charge (S : State) (i : Vertex) :=
  sumV (fun j => if adjacent S.M i j then Nat.shiftLeft 1 (Nat.mul 4 (Nat.sub (S.degAt j) 4)) else 0)

def score (S : State) (e : Pair) :=
  Nat.add (Nat.shiftLeft (priority S e.1 e.2) 48)
    (Nat.add (charge S e.1) (charge S e.2))

theorem charge_eq (h : TrueAt S A p) (i : Vertex) : charge S i = A.penalty (p i) := by
  rw [charge,sumV_eq,Atlas.penalty,Atlas.nbr,sum_filter]
  rw [← Equiv.sum_comp p (fun t => if A.edge (p i) t then
      2 ^ (4 * (A.degree t - 4)) else (0:ℕ))]
  exact sum_congr rfl fun j _ => by
    simp only [adjacent_eq,h.degAt,← h.read i j]
    exact if_congr Iff.rfl (Nat.one_shiftLeft _) rfl

theorem score_eq (h : TrueAt S A p) (e : Pair) :
    score S e = A.score (p e.1) (p e.2) := by
  change (priority S e.1 e.2 <<< 48) + (charge S e.1 + charge S e.2) = _
  rw [priority,h.degAt,h.degAt,charge_eq h,charge_eq h,Nat.shiftLeft_eq]
  change (256 * (_+_) + _ * _) * 2^48 + (_+_) = _
  unfold Atlas.score
  ring

theorem count_common (h : At A p m) (i j : Vertex) :
    countWord (commonMask m i j) = (A.nbr (p i) ∩ A.nbr (p j)).card := by
  rw [count_eq _ (common_small _ _ _)]
  let P := fun z => A.edge (p i) z ∧ A.edge (p j) z
  calc
    _ = ∑ z, if P (p z) then 1 else 0 := sum_congr rfl fun t _ => by
      have hq := common_read h i j t
      simp only [P,← hq]
      cases (commonMask m i j).testBit t.val <;> rfl
    _ = _ := by
      rw [Equiv.sum_comp p (fun t => if P t then (1:ℕ) else 0),sum_boole,Nat.cast_id]
      exact congrArg card (by ext t; simp [P])

def admitted (S : State) (best : ℕ) (e : Pair) :=
  !(Nat.beq (countWord (commonMask S.M e.1 e.2)) 2) ||
    Nat.ble best (score S e)

theorem admitted_all (ha : A.Regular) (h : TrueAt S A p) (r : Records A p L)
    (e : Pair) (he : A.Least (p e.1) (p e.2)) :
    allList (admitted S (score S e)) L = true := by
  rw [allList_iff]
  intro z hz
  obtain ⟨u,v,b⟩ := r z hz
  rw [admitted,Bool.or_eq_true,score_eq h,score_eq h,count_common h.toAt]
  by_cases hc : (A.nbr (p z.1) ∩ A.nbr (p z.2)).card = 2
  · exact Or.inr (Nat.ble_eq.mpr (he _ _ _ _ (allowed_of_card ha b hc)))
  · exact Or.inl (by rw [Bool.not_eq_eq_eq_not]; exact Bool.eq_false_iff.mpr (hc ∘ Nat.eq_of_beq_eq_true))

def alternate (M : ℕ) (e : Pair) : Pair :=
  let a := commonMask M e.1 e.2
  (first a,second a)

def fresh (M : ℕ) (e : Pair) : Marks := [e,alternate M e]

theorem found (s : A.Cut x u y v) (h : At A p m) {e : Pair}
    (he : Ends p e x y) :
    Ends p (alternate m e) u v ∧ ¬ adjacent m (alternate m e).1 (alternate m e).2 ∧
    (alternate m e).1 ≠ (alternate m e).2 ∧
    commonMask m e.1 e.2 = twoBits (alternate m e).1 (alternate m e).2 := by
  let a := p.symm u
  let b := p.symm v
  have ha : p a = u := p.apply_symm_apply _
  have hb : p b = v := p.apply_symm_apply _
  have ne : a ≠ b := fun l => (s.old.dist s.reg).2.2.2.2.1 (by rw [← ha,← hb,l])
  have n : ¬ A.edge u v := fun e => s.can_delete.2.2.2.2 (Or.inl e)
  have eq : commonMask m e.1 e.2 = twoBits a b := by
    rcases he with ⟨hx,hy⟩|⟨hy,hx⟩
    · exact post_mask (S := ⟨m,0,0,0,0⟩) s h hx hy ha hb
    · rw [show commonMask m e.1 e.2 = commonMask m e.2 e.1 from Nat.and_comm _ _]
      exact post_mask (S := ⟨m,0,0,0,0⟩) s h hx hy ha hb
  simp only [alternate,eq,adjacent_eq,h.read]
  rcases recover2 a b ne with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
  · exact ⟨Or.inl ⟨ha,hb⟩,by rwa [ha,hb],ne,rfl⟩
  · exact ⟨Or.inr ⟨hb,ha⟩,by rw [ha,hb]; exact fun z => n (s.reg.rev z),ne.symm,Nat.or_comm _ _⟩

def counted (S : State) (e : Pair) (L : Marks) (n : ℕ) : Bool :=
  let d := S.degAt e.1
  let r := S.degAt e.2
  let z := alternate S.M e
  Nat.ble 4 d && Nat.ble 4 r &&
    roomOK S n (Nat.add d r) &&
    (z.1 != z.2) && (Nat.beq (commonMask S.M e.1 e.2) (twoBits z.1 z.2)) &&
    (!adjacent S.M z.1 z.2) &&
    allList (admitted S (score S e)) (z::L)

theorem counted_ok (s : A.Cut x u y v) (hl : A.Least x y) (o : Origin A n)
    (hn : n+1 ≤ 6) (hk : n ≤ k) (h : TrueAt S A p)
    {e : Pair} (he : Ends p e x y) (hL : Records (A.split x u y v) p L) :
    counted S e L k = true ∧ Records A p (fresh S.M e ++ L) := by
  obtain ⟨ha,nh,ne,eq⟩ := found s h.toAt he
  have hq : Records A p (fresh S.M e ++ L) :=
    carry_marks (c := ⟨e,alternate S.M e,0⟩) s hL he ha
  have hw : Records A p (alternate S.M e::L) :=
    fun t ht => hq t (List.mem_cons_of_mem _ ht)
  have d : S.degAt e.1 + S.degAt e.2 = A.degree x + A.degree y := by
    rw [h.degAt,h.degAt]
    rcases he with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> omega
  have hw' : roomOK S k (Nat.add (S.degAt e.1) (S.degAt e.2)) = true :=
    by change roomOK S k (S.degAt e.1 + S.degAt e.2) = true; rw [d]; exact room_mono _ hk (room_ok s o (by omega) h)
  refine ⟨?_,hq⟩
  simp only [counted,Bool.and_eq_true,Nat.ble_eq,bne_iff_ne,Nat.beq_eq,Bool.not_eq_eq_eq_not]
  exact ⟨⟨⟨⟨⟨⟨by rw [h.degAt]; exact s.reg.degree _,by rw [h.degAt];exact s.reg.degree _⟩,
    hw'⟩,ne⟩,eq⟩,Bool.eq_false_iff.mpr nh⟩,admitted_all s.reg h hw e (he.least hl)⟩

end T17.Maps.Walk
