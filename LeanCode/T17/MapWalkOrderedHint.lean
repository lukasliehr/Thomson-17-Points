import T17.MapWalkReason

/-! Give every trial an untrusted edge address in addition to a two-bit reason.
Success requires consuming all marked bits, so a false or duplicated address
can never bypass a true deletion. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open T17.Screen5
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}

namespace Hinted
open Prune Direct Reasons

def digitAt (tips t : ℕ) := slot 11 tips (Nat.land t 65535)
def offset (tips t : ℕ) := Nat.shiftRight (digitAt tips t) 2
def tag (a : ℕ) := Nat.add 5 (Nat.mul 6 a)

def consume (tips : ℕ) (f : Vertex → Vertex → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun bits t => pickN (Nat.beq bits 0) t 0)
    (fun _ go bits t =>
      pickN (Nat.beq t 0) 0 <|
      pickN (Nat.beq bits 0) t <|
      frcN (offset tips t) fun a =>
      go (Nat.xor bits (Nat.shiftLeft 1 (tag a))) (f (vertex (Nat.div a 17)) (vertex a) t))

theorem consume_seed {f : Vertex → Vertex → ℕ → ℕ} {b t m tips : ℕ}
    (h : consume tips f m b t ≠ 0) : t ≠ 0 := by
  intro e
  subst t
  cases m with
  | zero =>
    change pickN (Nat.beq b 0) 0 0 ≠ 0 at h
    simp [pickN_eq] at h
  | succ m => exact h rfl

theorem consume_hits {f : Vertex → Vertex → ℕ → ℕ} {b t m tips : ℕ}
    (h : consume tips f m b t ≠ 0) (hb : b.testBit (place i j) = true) :
    ∃ u, f i j u ≠ 0 := by
  have nz : ¬Nat.beq b 0 = true := fun he => by
    rw [Nat.eq_of_beq_eq_true he] at hb
    simp at hb
  induction m generalizing b t with
  | zero =>
    change pickN (Nat.beq b 0) t 0 ≠ 0 at h
    rw [pickN_eq,if_neg nz] at h
    exact (h rfl).elim
  | succ m ih =>
    have ht := consume_seed h
    let a := offset tips t
    change pickN (Nat.beq t 0) 0 (pickN (Nat.beq b 0) t
      (consume tips f m (Nat.xor b (Nat.shiftLeft 1 (tag a)))
        (f (vertex (Nat.div a 17)) (vertex a) t))) ≠ 0 at h
    rw [pickN_eq,pickN_eq,if_neg (ht ∘ Nat.eq_of_beq_eq_true),if_neg nz] at h
    by_cases he : tag a = place i j
    · have hh := consume_seed h
      have e : a = addr i j := by
        change 5+6*a = 5+6*(addr i j) at he
        omega
      rw [e,(decode i j).1,(decode i j).2] at hh
      exact ⟨t,hh⟩
    · have hb' : (Nat.xor b (Nat.shiftLeft 1 (tag a))).testBit (place i j) = true := by
        change (b ^^^ (1 <<< tag a)).testBit _ = true
        rw [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_false he,hb]
        rfl
      exact ih h hb' (fun he' => by rw [Nat.eq_of_beq_eq_true he'] at hb';simp at hb')

def routed (tips : ℕ) (call : Cell → ℕ → ℕ → ℕ) (k : ℕ) (C : Cell) (w : ℕ)
    (i j : Vertex) (u : ℕ) :=
  let S := C.state.drop i j
  let a := Nat.land (digitAt tips u) 3
  pickN (Nat.beq a 0)
    (call (step C S i j) (Nat.lor w (blocks S i j)) (Nat.add u 1))
    (pickN (skip C k i j a) 0 (Nat.add u 1))

def travel (tips : ℕ) (P : Catalog) (J : Journal) : ℕ → Cell → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => Cell → ℕ → ℕ → ℕ)
    (fun C _ t => tick P J C.state t)
    (fun k rec C w t =>
      let a := tick P J C.state t
      pickN (canGrow C (k+1))
        (consume tips (routed tips rec k C w) 45 (omitBits (dashKeys C (k+1)) w) a) a)

variable {A T : Atlas} {p : Equiv.Perm Vertex} {i j : Vertex}
variable {n k w t tips : ℕ} {C : Cell} {P : Catalog} {J : Journal} {ts : List Graph}

theorem travel_step (tips : ℕ) (P : Catalog) (J : Journal) (k : ℕ) (C : Cell) (w t : ℕ) :
    travel tips P J (k+1) C w t =
      if canGrow C (k+1) then
        consume tips (routed tips (travel tips P J k) k C w)
          45 (omitBits (dashKeys C (k+1)) w) (tick P J C.state t)
      else tick P J C.state t := by
  simp only [←pickN_eq]
  rfl

theorem tick_ok (h : travel tips P J k C w t ≠ 0) : tick P J C.state t ≠ 0 := by
  cases k with
  | zero => exact h
  | succ k =>
    rw [travel_step] at h
    split at h
    · exact consume_seed h
    · exact h

theorem visit_child (h : travel tips P J (k+1) C w t ≠ 0)
    (g : canGrow C (k+1) = true)
    (hit : (omitBits (C.keys (k+1)) w).testBit (place i j) = true)
    (good : C.good k i j = true) :
    ∃ u, travel tips P J k (C.down i j)
      (Nat.lor w (blocked (C.state.drop i j) i j)) u ≠ 0 := by
  have eq : dashKeys C (k+1) = C.keys (k+1) := by simp only [dashKeys,minSum,high_eq];rfl
  rw [travel_step,if_pos g,eq] at h
  obtain ⟨u,hu⟩ := consume_hits h hit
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

end Hinted

def wordReplay (P : Catalog) (k : ℕ) (C : Cell) (J : Journal) (tips : ℕ) :=
  !(Nat.beq (Hinted.travel tips P J k C (Prune.prior C) 1) 0)

theorem wordReplay_ok {P : Catalog} {k : ℕ} {C : Cell} {J : Journal} {tips : ℕ}
    (h : wordReplay P k C J tips = true) : LocalBy (keysOf P.packets) k C := by
  have hf : Handles (rate P J) (keysOf P.packets) :=
    (rate_eq P J).symm ▸ Hybrid.read_ok P J
  have run : Hinted.travel tips P J k C (Prune.prior C) 1 ≠ 0 := fun e => by
    rw [wordReplay,e] at h;contradiction
  intro T p hc A n hk hn path he hex
  cases n with
  | zero =>
    cases path with
    | start =>
      obtain ⟨q,r⟩ := hex
      exact ⟨q,r,Hinted.current hf run _ _ _ hc r he⟩
  | succ n =>
    have hh : T.Sphere := by
      obtain ⟨B,x,u,y,v,hB,s,_⟩ := peel path
      exact hB.symm ▸ s.sphere_split
    exact Hinted.walks hf run hc (Prune.prior_ok hh hc) hk hn path he hex

end T17.Maps.Walk
#print axioms T17.Maps.Walk.wordReplay_ok
