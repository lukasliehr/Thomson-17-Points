import T17.Trees
import CAP.Core.PackedLemmas
import CAP.UniPos.Sound

/-! C17. Check all pending stack heights in a fragment in a single
packed integer equality. Every opcode consumes one box. A split produces
two boxes and a terminal instruction produces none. The numerical meaning
of a terminal instruction is checked separately from this invariant. -/
namespace T17.Grouped
open CAP Finset

structure Fragment where
  n : ℕ
  branches : ℕ
  exitSize : ℕ
  exceptions : List ℕ

def bits (k m x : ℕ) : Bool :=
  Nat.blt x (1 <<< (9*m)) && Nat.beq (x &&& ((512 - (1 <<< k))*ones 9 m)) 0

/-- The packed partial sums of the signed steps. Their construction need
not be trusted. We recheck every step, the two endpoints and positivity
before every pop. -/
def heights (f : Fragment) (src : ℕ) : ℕ :=
  let e := f.exitSize <<< (9*f.n)
  let before := (e + (ones 9 f.n <<< 9) - (src + (f.branches <<< 10))) / 511
  before + e

def valid (f : Fragment) (src : ℕ) : Bool :=
  let H := heights f src
  let first := H &&& mask (9*f.n)
  bits 1 f.n f.branches && bits 8 (f.n+1) H &&
    Nat.beq (slot 9 H 0) src && Nat.beq (slot 9 H f.n) f.exitSize &&
    UniPos.geTest 9 f.n first (ones 9 f.n) &&
    Nat.beq ((H >>> 9) + ones 9 f.n) (first + 2*f.branches) &&
    decide f.exceptions.Nodup &&
    f.exceptions.all (fun i => Nat.blt i f.n && Nat.beq (slot 9 f.branches i) 0)

def splitAt (f : Fragment) := slot 9 f.branches

structure Balanced (f : Fragment) (src : ℕ) : Prop where
  start : slot 9 (heights f src) 0 = src
  finish : slot 9 (heights f src) f.n = f.exitSize
  legal : ∀ i < f.n, splitAt f i < 2
  live : ∀ i < f.n, 0 < slot 9 (heights f src) i
  transition : ∀ i < f.n, slot 9 (heights f src) (i+1) + 1 =
    slot 9 (heights f src) i + 2*splitAt f i
  unique : f.exceptions.Nodup
  marked : ∀ i ∈ f.exceptions, i < f.n ∧ splitAt f i = 0

theorem bits_sound {k m x : ℕ} (hk : k ≤ 9) (hx : bits k m x = true) :
    packSum 9 m (slot 9 x) = x ∧ ∀ i < m, slot 9 x i < 2^k :=
  have ho : x < 2^(9*m) :=
    by simpa only [Nat.blt_eq, Nat.one_shiftLeft] using (Bool.and_eq_true_iff.mp hx).1
  have he := packSum_slot 9 m x ho
  have hb : packSum 9 m (slot 9 x) &&& ((2^9-2^k)*packSum 9 m (fun _ => 1)) = 0 :=
    by
      rw [he, ← ones_eq 9 m (by decide)]
      simpa only [Nat.one_shiftLeft, show (2:ℕ)^9 = 512 by decide] using
        Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp hx).2
  ⟨he, slots_lt_of_and_hi 9 k m _ hk (fun i _ => slot_lt 9 x i) hb⟩

theorem steps {n H W : ℕ} (hh : bits 8 (n+1) H = true) (hw : bits 1 n W = true)
    (hl : UniPos.geTest 9 n (H &&& mask (9*n)) (ones 9 n) = true)
    (he : (H >>> 9) + ones 9 n = (H &&& mask (9*n)) + 2*W) :
    (∀ i < n, 0 < slot 9 H i) ∧
    (∀ i < n, slot 9 H (i+1) + 1 = slot 9 H i + 2 * slot 9 W i) :=
  let ⟨eh,bh⟩ := bits_sound (by decide : 8 ≤ 9) hh
  let ⟨ew,bw⟩ := bits_sound (by decide : 1 ≤ 9) hw
  have ok : ∀ i, i < n+1 → slot 9 H i < 2^9 :=
    fun i hi => (bh i hi).trans (by decide)
  have front : H &&& mask (9*n) = packSum 9 n (slot 9 H) := by
    rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod]
    exact (congrArg (· % 2^(9*n)) eh.symm).trans
      (packSum_mod 9 n (n+1) (slot 9 H) (by omega) (fun i hi => ok i (by omega)))
  have back : (H >>> 9) = packSum 9 n (fun i => slot 9 H (i+1)) :=
    have hv := packSum_div 9 1 (n+1) (slot 9 H) (by omega) (fun i hi => ok i (by omega))
    by simpa only [eh, Nat.mul_one, Nat.add_sub_cancel, Nat.shiftRight_eq_div_pow] using hv
  have live := UniPos.geTest_sound 9 n (slot 9 H) (fun _ => 1)
    (by decide) (fun i hi => bh i (by omega)) (fun _ _ => by decide)
    (by rw [← front, ← ones_eq 9 n (by decide)]; exact hl)
  have eq :=
    packSum_injective 9 n (fun i => slot 9 H (i+1) + 1) (fun i => slot 9 H i + 2*slot 9 W i)
      (fun i hi => by have := bh (i+1) (by omega); omega)
      (fun i hi => by have := bh i (by omega); have := bw i hi; omega)
      (by
        rw [packSum_add, packSum_add, packSum_mul, ew, ← back, ← front, ← ones_eq 9 n (by decide)]
        exact he)
  ⟨live, eq⟩

theorem balanced {f : Fragment} {src : ℕ} (h : valid f src = true) : Balanced f src := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hw,hh⟩,hs⟩,he⟩,hl⟩,ht⟩,hn⟩,hd⟩ := h
  exact
    let k := steps hh hw hl (Nat.eq_of_beq_eq_true ht)
    ⟨Nat.eq_of_beq_eq_true hs, Nat.eq_of_beq_eq_true he, (bits_sound (by decide) hw).2,
     k.1, k.2, hn, fun i hi =>
       let p := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hd i hi)
       ⟨by simpa only [Nat.blt_eq] using p.1, Nat.eq_of_beq_eq_true p.2⟩⟩


def leaves (f : Fragment) : Finset ℕ := (range f.n).filter fun i => splitAt f i = 0

def prices (f : Fragment) : Finset ℕ := leaves f \ f.exceptions.toFinset

theorem Balanced.exits {f : Fragment} {src : ℕ} (hb : Balanced f src) :
    f.exitSize + f.n = src + 2 * ∑ i ∈ range f.n, splitAt f i :=
  have ht : ∀ m ≤ f.n, slot 9 (heights f src) m + m =
      src + 2 * ∑ i ∈ range m, splitAt f i := by
    intro m
    induction m with
    | zero => exact fun _ => by simp [hb.start]
    | succ i ih =>
      exact fun h =>
        have hi := hb.transition i h
        have hj := ih (Nat.le_of_succ_le h)
        by
          rw [sum_range_succ, Nat.mul_add]
          omega
  by simpa only [hb.finish] using ht f.n le_rfl


theorem Balanced.partition {f : Fragment} {src : ℕ} (hb : Balanced f src) :
    (leaves f).card + ∑ i ∈ range f.n, splitAt f i = f.n :=
  have h : ∀ i ∈ range f.n, (if splitAt f i = 0 then 1 else 0) + splitAt f i = 1 :=
    fun i hi => by have := hb.legal i (mem_range.mp hi); split <;> omega
  by simpa [leaves, sum_add_distrib] using sum_congr rfl h

theorem Balanced.special {f : Fragment} {src : ℕ} (hb : Balanced f src) :
    (prices f).card + f.exceptions.length = (leaves f).card :=
  have he : f.exceptions.toFinset ⊆ leaves f :=
    fun i hi =>
      let ⟨a,b⟩ := hb.marked i (List.mem_toFinset.mp hi)
      mem_filter.mpr ⟨mem_range.mpr a,b⟩
  by rw [prices, card_sdiff_of_subset he, List.toFinset_card_of_nodup hb.unique]
     exact Nat.sub_add_cancel (by simpa [List.toFinset_card_of_nodup hb.unique] using card_le_card he)


/-- The number of exits is forced by the start, the end and the instruction count. -/
def terminal (f : Fragment) (src : ℕ) : ℕ := (src + f.n - f.exitSize) / 2

theorem Balanced.terminal_count {f : Fragment} {src : ℕ} (hb : Balanced f src) :
    terminal f src = (leaves f).card :=
  have h1 := hb.exits
  have h2 := hb.partition
  by unfold terminal; omega

theorem Balanced.price_count {f : Fragment} {src : ℕ} (hb : Balanced f src) :
    terminal f src - f.exceptions.length = (prices f).card :=
  by rw [hb.terminal_count, ← hb.special, Nat.add_sub_cancel]

end T17.Grouped

