import T17.MapFastLayers

/-! A checked link works for every split of its two open arcs.
The order in the certificate need not be canonical.  Removing the two
shared neighbors leaves two intervals, one of which can wrap around zero. -/

noncomputable section
open T17.Labels (Vertex edge vertex Code)
namespace T17.Maps.Layers

abbrev AdjTable := Vertex → Vertex → Bool

structure Link (G : AdjTable) (i : Vertex) (d : ℕ) (p : Equiv.Perm Vertex) : Prop where
  size : d < 17
  nbr : ∀ j, G i (p j) = true ↔ j.val < d
  step : ∀ j < d, G (p (vertex j)) (p (vertex ((j+1)%d))) = true

def ActiveCut (G : AdjTable) (i u v : Vertex) (C : Vertex → Bool) : Prop :=
  G i u = true ∧ G i v = true ∧ u ≠ v ∧ G u v = false ∧
    (∀ a b, G i a = true → G i b = true → a ≠ u → a ≠ v → b ≠ u → b ≠ v →
      G a b = true → C a = C b) ∧
    (∃ a, G i a = true ∧ a ≠ u ∧ a ≠ v ∧ C a = true) ∧
    (∃ b, G i b = true ∧ b ≠ u ∧ b ≠ v ∧ C b = false)

private theorem interval {f : ℕ → Bool} {s r : ℕ} (le : s ≤ r)
    (step : ∀ k, s ≤ k → k < r → f k = f (k+1)) : f s = f r := by
  induction r, le using Nat.le_induction with
  | base => rfl
  | succ r h ih => exact (ih (fun k a b => step k a (by omega))).trans (step r h (by omega))

def between (s r k : ℕ) := Nat.blt s k && Nat.blt k r

theorem two_arcs {f : ℕ → Bool} {s r d : ℕ} (sr : s < r) (rd : r < d)
    (step : ∀ k < d, k ≠ s → k ≠ r → (k+1)%d ≠ s → (k+1)%d ≠ r →
      f k = f ((k+1)%d)) (a b : ℕ) (ad : a < d) (bd : b < d)
    (as' : a ≠ s) (ar : a ≠ r) (bs : b ≠ s) (br : b ≠ r)
    (eq : between s r a = between s r b) : f a = f b := by
  have adv (k : ℕ) (l : k+1 < d) (a : k ≠ s) (b : k ≠ r)
      (c : k+1 ≠ s) (e : k+1 ≠ r) : f k = f (k+1) := by
    have z := step k (by omega) a b
    rw [Nat.mod_eq_of_lt l] at z
    exact z c e
  have mid (k) (h : s < k) (t : k < r) : f (s+1) = f k :=
    interval h (fun i hi ii => adv i (by omega) (by omega) (by omega) (by omega) (by omega))
  have left (k) (h : k < s) : f 0 = f k :=
    interval (Nat.zero_le _) (fun i _ ii => adv i (by omega) (by omega) (by omega) (by omega) (by omega))
  have right (k) (h : r < k) (t : k < d) : f k = f (d-1) :=
    interval (by omega) (fun i hi ii => adv i (by omega) (by omega) (by omega) (by omega) (by omega))
  have wrap (hs : 0 < s) (ht : r < d-1) : f (d-1) = f 0 := by
    have z := step (d-1) (by omega) (by omega) (by omega)
    rw [show d-1+1 = d by omega,Nat.mod_self] at z
    exact z (by omega) (by omega)
  have et : between s r a = true ↔ between s r b = true := by rw [eq]
  simp only [between,Bool.and_eq_true,Nat.blt_eq] at et
  rcases lt_or_gt_of_ne as' with h|h
  · rcases lt_or_gt_of_ne bs with k|k
    · exact (left _ h).symm.trans (left _ k)
    · exact (left _ h).symm.trans ((wrap (by omega) (by omega)).symm.trans (right _ (by omega) bd).symm)
  rcases lt_or_gt_of_ne ar with l|l
  · exact (mid _ h l).symm.trans (mid _ (by omega) (by omega))
  rcases lt_or_gt_of_ne bs with k|k
  · exact (right _ l ad).trans ((wrap (by omega) (by omega)).trans (left _ k))
  · exact (right _ l ad).trans (right _ (by omega) bd).symm

def off (G : AdjTable) (i u v x : Vertex) := G i x = true ∧ x ≠ u ∧ x ≠ v

theorem color_choice {E : Type} {p : E → Prop} (f g : E → Bool)
    (h : ∀ i j, p i → p j → f i = f j → g i = g j)
    (a : ∃ i, p i ∧ g i = true) (b : ∃ j, p j ∧ g j = false) :
    ∃ c : Bool, ∀ i, p i → f i = (g i == c) := by
  obtain ⟨i,pi,gi⟩ := a
  obtain ⟨j,pj,gj⟩ := b
  have ne : f i ≠ f j := fun e => (by decide : true ≠ false) (gi.symm.trans ((h i j pi pj e).trans gj))
  refine ⟨f i,fun x px => ?_⟩
  by_cases e : f x = f i
  · rw [h x i px pi e,gi,e]; cases f i <;> rfl
  have z : f x = f j := by
    cases a : f x <;> cases b : f i <;> cases c : f j <;> simp_all
  rw [h x j px pj z,gj]
  cases a : f x <;> cases b : f i <;> simp_all

variable {G : AdjTable} {i u v : Vertex} {d : ℕ} {p : Equiv.Perm Vertex} {C : Vertex → Bool}

theorem ActiveCut.swap (h : ActiveCut G i u v C) (sym : ∀ a b, G a b = G b a) :
    ActiveCut G i v u C := by
  obtain ⟨a,b,ne,no,step,⟨j,hj,ju,jv,cj⟩,⟨k,hk,ku,kv,ck⟩⟩ := h
  exact ⟨b,a,ne.symm,(sym _ _).trans no,
    fun x y hx hy xv xu yv yu e => step x y hx hy xu xv yu yv e,
    ⟨j,hj,jv,ju,cj⟩,⟨k,hk,kv,ku,ck⟩⟩

theorem choice_in_order (sym : ∀ a b, G a b = G b a) (link : Link G i d p) (cut : ActiveCut G i u v C)
    (lt : (p.symm u).val < (p.symm v).val) :
    let s := (p.symm u).val
    let r := (p.symm v).val
    s+2 ≤ r ∧ r < d ∧ ¬(s = 0 ∧ r+1 = d) ∧ ∃ c : Bool, ∀ a,
      off G i u v a → between s r (p.symm a).val = (C a == c) := by
  obtain ⟨x,y,ne,no,jump,⟨j,hj,ju,jv,cj⟩,⟨k,hk,ku,kv,ck⟩⟩ := cut
  let s := (p.symm u).val
  let r := (p.symm v).val
  let q (m) := p (vertex m)
  have index (m) (hm : m < d) : (p.symm (q m)).val = m := by
    simp [q, vertex, Nat.mod_eq_of_lt (hm.trans link.size)]
  have recov (a : Vertex) : q (p.symm a).val = a := by
    unfold q
    rw [show vertex (p.symm a).val = p.symm a by
      exact Fin.ext (Nat.mod_eq_of_lt (p.symm a).isLt), p.apply_symm_apply]
  have adj (a) : G i a = true ↔ (p.symm a).val < d := by
    simpa using link.nbr (p.symm a)
  have sr : s < r := lt
  have rd : r < d := (adj _).mp y
  have valid (m) (hm : m < d) (ms : m ≠ s) (mr : m ≠ r) : off G i u v (q m) :=
    ⟨(adj _).mpr ((index m hm).trans_lt hm),
      fun e => ms ((index m hm).symm.trans (congrArg (fun a => (p.symm a).val) e)),
      fun e => mr ((index m hm).symm.trans (congrArg (fun a => (p.symm a).val) e))⟩
  have step (m) (hm : m < d) (ms : m ≠ s) (mr : m ≠ r)
      (ms' : (m+1)%d ≠ s) (mr' : (m+1)%d ≠ r) :
      C (q m) = C (q ((m+1)%d)) :=
    have a := valid m hm ms mr
    have b := valid _ (Nat.mod_lt _ (by omega)) ms' mr'
    jump _ _ a.1 b.1 a.2.1 a.2.2 b.2.1 b.2.2 (link.step m hm)

  change s+2 ≤ r ∧ r < d ∧ ¬(s = 0 ∧ r+1 = d) ∧ ∃ c : Bool, ∀ a,
      off G i u v a → between s r (p.symm a).val = (C a == c)
  refine ⟨?_,rd,?_,color_choice _ _ ?_ ⟨j,⟨hj,ju,jv⟩,cj⟩ ⟨k,⟨hk,ku,kv⟩,ck⟩⟩
  · by_contra bad
    have e : s+1 = r := by omega
    have a : G (q s) (q ((s+1)%d)) = true := link.step s (by omega)
    rw [e, Nat.mod_eq_of_lt rd,show q s = u from recov _,show q r = v from recov _,no] at a
    contradiction
  · rintro ⟨hs,hr⟩
    have a : G (q r) (q ((r+1)%d)) = true := link.step r rd
    rw [hr,Nat.mod_self,← hs,show q s = u from recov _,show q r = v from recov _,sym,no] at a
    contradiction
  · intro a b ha hb e
    have inj {x y} (ne : x ≠ y) : (p.symm x).val ≠ (p.symm y).val :=
      fun t => ne (p.symm.injective (Fin.ext t))
    have tt := two_arcs (f := fun l => C (q l)) sr rd step _ _
      ((adj a).mp ha.1) ((adj b).mp hb.1)
      (inj ha.2.1) (inj ha.2.2) (inj hb.2.1) (inj hb.2.2) e
    simpa only [recov] using tt

end T17.Maps.Layers

