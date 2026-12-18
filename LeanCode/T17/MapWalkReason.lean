import T17.MapWalkTrace

/-! A two-bit hint per attempted deletion. Zero asks to visit the child,
one and two choose a single earlier mark or the alternate diagonal,
and three applies the complete test. The cursor is just an integer.
Neither offsets nor alignment of the two streams are assumed correct. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels T17.Screen5 Finset
namespace T17.Maps.Walk
namespace Reasons

open Prune Direct

def checkOne (S : State) (e z : Pair) :=
  let q := priority S e.1 e.2
  choose (flat S.deg) (coolX S (temp S.deg) q e z)
    (choose (low14 S.deg) (cheapX S q e z) (hot S (heatWord S.deg) (weighted S (heatWord S.deg) e) z))

def frontMark (S : State) (e : Pair) : Marks → Bool :=
  List.rec (motive := fun _ => Bool) true (fun z _ _ => checkOne S e z)

def skip (C : Cell) (k : ℕ) (i j : Vertex) (a : ℕ) :=
  let S := C.state.drop i j
  choose (Nat.beq a 1) (frontMark S (i,j) C.marks)
    (choose (Nat.beq a 2) (checkOne S (i,j) (pairOf S i j))
      (easy C.state S (i,j) C.marks k))

def routed (tips : ℕ) (call : Cell → ℕ → ℕ → ℕ) (k : ℕ) (C : Cell) (w : ℕ)
    (i j : Vertex) (u : ℕ) :=
  let S := C.state.drop i j
  let a := slot 2 tips (Nat.land u 65535)
  pickN (Nat.beq a 0)
    (call (step C S i j) (Nat.lor w (blocks S i j)) (Nat.add u 1))
    (pickN (skip C k i j a) 0 (Nat.add u 1))

def tick (P : Catalog) (J : Journal) (S : State) (t : ℕ) :=
  pickN (high S) (Nat.add t 65536)
    (frcN (Direct.scan J (Nat.shiftRight t 16)) fun w =>
      pickN (sideDecision P S w) (Nat.add t 65536) 0)

def travel (tips : ℕ) (P : Catalog) (J : Journal) : ℕ → Cell → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => Cell → ℕ → ℕ → ℕ)
    (fun C _ t => tick P J C.state t)
    (fun k rec C w t =>
      let a := tick P J C.state t
      pickN (canGrow C (k+1))
        (Direct.fold (routed tips rec k C w) 45 (omitBits (dashKeys C (k+1)) w) a) a)

variable {A T : Atlas} {p : Equiv.Perm Vertex} {i j : Vertex}
variable {n k w t tips : ℕ} {C : Cell} {P : Catalog} {J : Journal} {ts : List Graph}

theorem checkOne_eq (S : State) (e z : Pair) :
    checkOne S e z = admitted S (score S e) z := by
  simp only [checkOne,choose_eq]
  split
  · rename_i h
    rw [coolX_eq h,cheapX_eq]
    exact cheapCompare_eq e z (flat_low14 h)
  · split
    · rw [cheapX_eq]
      exact cheapCompare_eq e z ‹_›
    · rw [heatWord_eq,weighted_eq,hot_eq]

theorem skip_ok (good : C.good k i j = true) (a : ℕ) : skip C k i j a = true := by
  have hh : cheapAdmit (C.state.drop i j) (i,j) C.marks k = true := by
    rw [cheapAdmit_eq,leanAdmit_eq]
    exact good
  have hf : fastGate (C.state.drop i j) (i,j) C.marks k = true := by
    rw [fastGate_eq,hh]
  have he := accepted hf
  have h := (Bool.and_eq_true_iff.mp hh).2
  rw [tests_eq] at h
  have hz := (allList_iff _ _).mp h
  simp only [skip,choose_eq]
  split
  · cases hx : C.marks with
    | nil => rfl
    | cons x xs =>
      change checkOne _ _ x = true
      rw [checkOne_eq]
      exact hz x (List.mem_cons_of_mem _ (by rw [hx];exact List.mem_cons_self ..))
  · split
    · rw [he,checkOne_eq]
      exact hz _ (List.mem_cons_self ..)
    · rw [easy_eq,nextGate_eq,hf]

theorem travel_step (tips : ℕ) (P : Catalog) (J : Journal) (k : ℕ) (C : Cell) (w t : ℕ) :
    travel tips P J (k+1) C w t =
      if canGrow C (k+1) then
        foldBits (routed tips (travel tips P J k) k C w)
          45 (omitBits (dashKeys C (k+1)) w) (tick P J C.state t)
      else tick P J C.state t := by
  simp only [←pickN_eq,←fastFold_eq,←Direct.fold_eq]
  rfl

theorem tick_ok (h : travel tips P J k C w t ≠ 0) : tick P J C.state t ≠ 0 := by
  cases k with
  | zero => exact h
  | succ k =>
    rw [travel_step] at h
    split at h
    · exact foldBits_init h
    · exact h

theorem visit_child (h : travel tips P J (k+1) C w t ≠ 0)
    (g : canGrow C (k+1) = true)
    (hit : (omitBits (C.keys (k+1)) w).testBit (place i j) = true)
    (good : C.good k i j = true) :
    ∃ u, travel tips P J k (C.down i j)
      (Nat.lor w (blocked (C.state.drop i j) i j)) u ≠ 0 := by
  have eq : dashKeys C (k+1) = C.keys (k+1) := by simp only [dashKeys,minSum,high_eq];rfl
  rw [travel_step,if_pos g,eq] at h
  obtain ⟨u,hu⟩ := foldBits_hit h hit
  have hg : Direct.fastGate (C.state.drop i j) (i,j) C.marks k = true := by
    rw [Direct.fastGate_eq,cheapAdmit_eq,leanAdmit_eq]
    exact good
  have hs := Direct.accepted hg
  have he : Direct.step C (C.state.drop i j) i j = C.down i j := by
    simp only [Direct.step,hs,shortcutAlt_eq];rfl
  have hb : Direct.blocks (C.state.drop i j) i j = blocked (C.state.drop i j) i j := by
    simp only [Direct.blocks,hs,blocked]
  rw [routed,pickN_eq] at hu
  split at hu
  · rw [he,hb] at hu
    exact ⟨Nat.add u 1,hu⟩
  · rw [skip_ok good] at hu
    exact (hu rfl).elim

theorem current (hf : Handles (rate P J) ts) (h : travel tips P J k C w t ≠ 0) :
    CurrentBy ts C := by
  intro T p q hc r he
  have hu := tick_ok h
  rw [tick,pickN_eq,high_eq,if_neg (fun e => (Nat.blt_eq.mp e).not_ge
    (top_le hc.grid.toTrueAt 6 he.1))] at hu
  rw [force_once,pickN_eq] at hu
  split at hu
  · rename_i hw
    have ok : rate P J C.state (Nat.shiftRight t 16 + 1) ≠ 0 := by
      rw [rate,force_once,Nat.sub_eq,Nat.add_sub_cancel,pickN_eq,if_pos hw,Nat.add_eq]
      exact Nat.succ_ne_zero _
    exact .inl (hf _ _ _ _ hc.grid.toTrueAt r he _ ok)
  · exact (hu rfl).elim

theorem walks (hf : Handles (rate P J) ts)
    (run : travel tips P J k C w t ≠ 0) (hc : On C T p) (hs : Safe w T p)
    (hk : n ≤ k) (hn : n ≤ 6) (path : T.Reverse A n) (he : A.Envelope 0)
    (hex : ∃ q, Reads A q p) : ∃ q, Reads A q p ∧ verdict ts q := by
  induction n generalizing k T w C t with
  | zero =>
    cases path with
    | start =>
      obtain ⟨q,r⟩ := hex
      exact ⟨q,r,current hf run _ _ _ hc r he⟩
  | succ n ih =>
    obtain ⟨B,x,u,y,v,rfl,s,hl,b⟩ := peel path
    have o : Origin B n := by simpa using Origin.lift b (.base he)
    cases k with
    | zero => omega
    | succ k =>
      have g := canGrow_true s hl o hn (Nat.le_of_succ_le_succ hk) hc
      obtain ⟨i,j,hij,good,h',safe⟩ := masked_down s hl o hn (Nat.le_of_succ_le_succ hk) hc hs
      obtain ⟨u',run'⟩ := visit_child run g hij good
      exact ih run' h' safe (by omega) (by omega) b

end Reasons

def reasonReplay (P : Catalog) (k : ℕ) (C : Cell) (J : Journal) (tips : ℕ) :=
  !(Nat.beq (Reasons.travel tips P J k C (Prune.prior C) 1) 0)

theorem reasonReplay_ok {P : Catalog} {k : ℕ} {C : Cell} {J : Journal} {tips : ℕ}
    (h : reasonReplay P k C J tips = true) : LocalBy (keysOf P.packets) k C := by
  have hf : Handles (rate P J) (keysOf P.packets) :=
    (rate_eq P J).symm ▸ Hybrid.read_ok P J
  have run : Reasons.travel tips P J k C (Prune.prior C) 1 ≠ 0 := fun e => by
    rw [reasonReplay,e] at h;contradiction
  intro T p hc A n hk hn path he hex
  cases n with
  | zero =>
    cases path with
    | start =>
      obtain ⟨q,r⟩ := hex
      exact ⟨q,r,Reasons.current hf run _ _ _ hc r he⟩
  | succ n =>
    have hh : T.Sphere := by
      obtain ⟨B,x,u,y,v,hB,s,_⟩ := peel path
      exact hB.symm ▸ s.sphere_split
    exact Reasons.walks hf run hc (Prune.prior_ok hh hc) hk hn path he hex

end T17.Maps.Walk
#print axioms T17.Maps.Walk.reasonReplay_ok
