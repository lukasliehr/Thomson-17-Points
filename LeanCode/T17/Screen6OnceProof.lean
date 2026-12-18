import T17.Screen6Once
/-! The packed matrix uses graph6 labels in both coordinates. -/
noncomputable section
namespace T17.Screen6.Once
open CAP Labels Finset
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 16000

def adjBit (q i j : ℕ) := (edge q (vertex j) (vertex i)).toNat

theorem width (q i j : ℕ) : adjBit q i j < 2^40 :=
  (Rank.Fast.small q (vertex j) i).trans (by decide)

theorem eq_vertex {i : ℕ} (hi : i < 17) : (vertex i).val = i :=
  Nat.mod_eq_of_lt hi

theorem row_eq {q : ℕ} (hq : q < 2^138) (i : ℕ) (hi : i < 17) :
    row q i = packSum 40 17 (fun j => adjBit q j i) :=
  (Fast.addUp_eq 17 _).trans (sum_congr rfl fun j hj =>
    (Nat.shiftLeft_eq (Raw.bit q i j) (40*j)).trans
      (congrArg (· * 2^(40*j))
        ((congrArg₂ (Raw.bit q) (eq_vertex hi).symm
          (eq_vertex (mem_range.mp hj)).symm).trans (Raw.bit_eq hq (vertex i) (vertex j)))))

theorem row_lt {q : ℕ} (hq : q < 2^138) (i : ℕ) (hi : i < 17) : row q i < 2^680 :=
  (row_eq hq i hi).trans_lt (packSum_lt 40 17 _ fun j _ => width q j i)

theorem word_eq (q : ℕ) : rows q = packSum 680 17 (row q) :=
  (rows_eq q).trans ((Fast.addUp_eq 17 _).trans
    (sum_congr rfl fun i _ => Nat.shiftLeft_eq (row q i) (680*i)))

theorem word_row {q : ℕ} (hq : q < 2^138) (i : ℕ) (hi : i < 17) :
    slot 680 (rows q) i = row q i :=
  (congrArg (fun x => slot 680 x i) (word_eq q)).trans
    (slot_packSum 680 17 (row q) (row_lt hq) i hi)

private theorem shift_pack (v : ℕ → ℕ) : (Fast.addUp 17 fun i =>
    Nat.shiftLeft (v i) (Nat.mul 720 i)) = packSum 720 17 v :=
  (Fast.addUp_eq 17 _).trans (sum_congr rfl fun i _ =>
    Nat.shiftLeft_eq (v i) (720*i))

theorem adj_eq {q : ℕ} (hq : q < 2^138) : adj (rows q) = Fast.mat (adjBit q) :=
  (shift_pack (slot 680 (rows q))).trans
    (packSum_congr 720 17 fun i hi => (word_row hq i hi).trans (row_eq hq i hi))

theorem prod_eq {q : ℕ} (hq : q < 2^138) (k : ℕ) (hk : k < 17) :
    outer (row q k) = Fast.mat (fun i j => adjBit q i k * adjBit q j k) :=
  let b := fun i => adjBit q i k
  let e : row q k = packSum 40 17 b := row_eq hq k hk
  have he : Fast.sparse (row q k) = packSum 720 17 b :=
    (Fast.sparse_eq _ (row_lt hq k hk)).trans
      (packSum_congr _ _ fun i hi => (congrArg (fun x => slot 40 x i) e).trans
        (slot_packSum 40 17 b (fun j _ => width q j k) i hi))
  (congrArg₂ (· * ·) e he).trans (Fast.mat_outer b b).symm

def cnt (q i j : ℕ) := ∑ k ∈ range 17, adjBit q i k * adjBit q j k

theorem gram_eq {q : ℕ} (hq : q < 2^138) :
    gramRows (rows q) = Fast.mat (cnt q) :=
  (Fast.addUp_eq 17 _).trans
    ((sum_congr rfl fun k hk => (Fast.force (slot 680 (rows q) k) outer).trans
      ((congrArg outer (word_row hq k (mem_range.mp hk))).trans
        (prod_eq hq k (mem_range.mp hk)))).trans
      (Fast.mat_sum 17 (fun k i j => adjBit q i k * adjBit q j k)).symm)

end T17.Screen6.Once
