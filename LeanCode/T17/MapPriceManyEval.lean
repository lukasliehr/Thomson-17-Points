import T17.MapPriceManyDot

/-! Uniform packed exact cost evaluation for a finite table of signed price jumps. -/
noncomputable section
open CAP T17.Labels T17.Drawing Finset
namespace T17.Maps.Walk.Price.Many
set_option maxHeartbeats 2000000

def entry (t : Cuts) (i : ℕ) := t[i]?.getD (0,0)
def height (t : Cuts) (i : ℕ) := (entry t i).1.val
def jump (t : Cuts) (i : ℕ) := (entry t i).2

theorem mass_eq (z : ℕ) (t : Cuts) :
    mass z t = ∑ i ∈ range t.length, jump t i * countGE z (height t i) := by
  induction t with
  | nil => simp [mass,eval]
  | cons a t ih =>
    obtain ⟨k,w⟩ := a
    rw [List.length_cons,sum_range_succ',add_comm]
    change w*countGE z k.val + mass z t = _
    rw [ih]
    rfl

def shift (q : ℕ) (t : Cuts) := 64*(q*t.length+1)
def offsets (q : ℕ) (t : Cuts) := packSum (shift q t) t.length (fun j => offset8 (height t j))

def total (q : ℕ) (t : Cuts) (z : ℕ) :=
  let n := t.length
  let w := shift q t
  let hits := flags w n z (offsets q t)
  let values := Nat.mod (counts w n hits) (mask (64*n))
  slot 64 (Nat.mul (reverse n (jump t)) values) (n-1)

def Safe (q : ℕ) (t : Cuts) : Prop :=
  0 < t.length ∧ t.length ≤ 70 ∧ 2314 ≤ shift q t ∧
    ∀ i : Fin t.length, jump t i.val < 2^48

instance (q : ℕ) (t : Cuts) : Decidable (Safe q t) := by unfold Safe; infer_instance

theorem total_eq {q : ℕ} {t : Cuts} (hs : Safe q t) {z : ℕ} (hz : z < 2^2312) :
    total q t z = mass z t := by
  obtain ⟨hn,hn',hw,hb⟩ := hs
  have h (j : ℕ) : markers z (height t j) ≤ upper8 := Nat.and_le_right
  have hc (j : ℕ) : markers z (height t j) % 255 < 256 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 255)) (by decide)
  unfold total offsets
  simp only [flags_eq hw hz (height t),counts_eq hw h,Nat.mul_eq]
  have em : mask (64*t.length) = 2^(64*t.length)-1 :=
    congrArg (fun x : ℕ => x-1) (Nat.one_shiftLeft _)
  rw [em]
  change slot 64 (reverse t.length (jump t) *
    ((packSum (shift q t) t.length (fun i => markers z (height t i) % 255)) %
      (2^(64*t.length)-1))) (t.length-1) = _
  rw [shift,squash hn hc,dot hn hn' hc (fun i hi => hb ⟨i,hi⟩),mass_eq]
  rfl

end T17.Maps.Walk.Price.Many
#print axioms T17.Maps.Walk.Price.Many.total_eq
