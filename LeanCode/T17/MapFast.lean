import T17.MapLayers
import CAP.Core.PackedLemmas

/-! E5. Validate an adjacency bijection in two passes over 17 packed
    rows/columns. Only the pivot and new vertex need individual bit tests. -/
noncomputable section
open CAP CAP.Enum T17.Labels
namespace T17.Maps.Layers

def matrix (g : Graph) := Nat.shiftRight g 138
def aligned (p : Code) := Nat.shiftRight p.fwd 85

def layout (g : Graph) := allPairs fun i j =>
  (Nat.beq (slot 1 (matrix g) (17*i.val+j.val)) 1) == edge g i j

theorem layout_bit {g : Graph} (h : layout g = true) (i j : Vertex) :
    (matrix g).testBit (17*i.val+j.val) = edge g i j := by
  rw [← eq_of_beq (allPairs_sound h i j),slot_eq,Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp [Nat.beq_eq]

theorem slot_bit (a : ℕ) (i j : Vertex) :
    (slot 17 a i.val).testBit j.val = a.testBit (17*i.val+j.val) := by
  change ((a >>> (17*i.val)) &&& (2^17-1)).testBit j.val = _
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,
    decide_eq_true j.isLt,Bool.and_true]

def gaps (i : Vertex) (n : Nat) : Nat :=
  Nat.xor (Nat.xor (ones 17 17) (Nat.shiftLeft 1 (17*i.val))) (Nat.shiftLeft 1 (17*n))

theorem gap_ordinary (i k : Vertex) (n : Nat) (hk : k ≠ i) (hn : k.val ≠ n) :
    (gaps i n).testBit (17*k.val) = true := by
  have kt : (ones 17 17).testBit (17*k.val) = true := by
    have ht := slot_bit (ones 17 17) k 0
    rw [ones_eq 17 17 (by decide),slot_packSum _ _ _ (by intros;decide) _ k.isLt] at ht
    rw [ones_eq 17 17 (by decide)]
    simpa using ht.symm
  change ((ones 17 17 ^^^ (1 <<< (17 * i.val))) ^^^ (1 <<< (17*n))).testBit _ = true
  have h₁ : 17*i.val ≠ 17*k.val := fun he => hk (Fin.ext (by omega))
  have h₂ : 17*n ≠ 17*k.val := by omega
  simp only [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,kt,
    decide_eq_false h₁,decide_eq_false h₂,Bool.xor_false]

def col (m : Nat) (i : Vertex) (n a : Nat) := Nat.land (Nat.shiftRight a m) (gaps i n)

theorem col_bit (m : Nat) (i k : Vertex) (n a : Nat) (hk : k ≠ i) (hn : k.val ≠ n) :
    (col m i n a).testBit (17*k.val) = a.testBit (17*k.val+m) := by
  change ((a >>> m) &&& gaps i n).testBit (17*k.val) = _
  rw [Nat.testBit_and,gap_ordinary _ _ _ hk hn,Bool.and_true,Nat.testBit_shiftRight,add_comm]

theorem edge_sym (q : Graph) (a b : Vertex) : edge q a b = edge q b a := by
  rcases lt_trichotomy a.val b.val with h|h|h
  · simp [edge,Nat.blt_eq,h,not_lt_of_ge h.le]
  · rw [Fin.ext h]
  · simp [edge,Nat.blt_eq,h,not_lt_of_ge h.le]

theorem newEdge_sym (q n i R s r) (a b : Vertex) :
    newEdge q n i R s r a b = newEdge q n i R s r b a := by
  unfold newEdge
  dsimp only
  split_ifs with h k
  · rw [show a = b by exact Fin.ext ((beq_iff_eq.mp h).trans (beq_iff_eq.mp k).symm)]
  · rfl
  · rfl
  · rw [edge_sym q a b,Bool.or_comm]

def matrixMatch (q t : Graph) (n : Nat) (i : Vertex) (R : Ring) (s r : Nat) (p : Code) :=
  allV fun j =>
    Nat.beq (slot 17 (aligned p) j.val) (slot 17 (matrix t) (p.fn j).val) &&
    ((j == i) || (j.val == n) ||
      Nat.beq (col (p.fn j).val i n (aligned p)) (col j.val i n (matrix q))) &&
    (newEdge q n i R s r i j == edge t (p.fn i) (p.fn j)) &&
    (newEdge q n i R s r (vertex n) j == edge t (p.fn (vertex n)) (p.fn j))

theorem matrix_sound {q t : Graph} {n : Nat} {i : Vertex} {R : Ring} {s r : Nat} {p : Code}
    (hq : layout q = true) (ht : layout t = true)
    (h : matrixMatch q t n i R s r p = true) (a b : Vertex) :
    newEdge q n i R s r a b = edge t (p.fn a) (p.fn b) := by
  have e := allV_sound h
  have row (j) := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (e j)).1).1)
  have pi (j) := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (e j)).1).2
  have pn (j) := eq_of_beq (Bool.and_eq_true_iff.mp (e j)).2
  by_cases ai : a = i
  · rw [ai]; exact pi b
  by_cases an : a.val = n
  · have ae : a = vertex n := Fin.ext (by rw [← an];exact (Nat.mod_eq_of_lt a.isLt).symm)
    rw [ae]; exact pn b
  by_cases bi : b = i
  · rw [bi,newEdge_sym,edge_sym]; exact pi a
  by_cases bn : b.val = n
  · have be : b = vertex n := Fin.ext (by rw [← bn];exact (Nat.mod_eq_of_lt b.isLt).symm)
    rw [be,newEdge_sym,edge_sym]; exact pn a
  have ha := Nat.eq_of_beq_eq_true (row a).1
  have hb : col (p.fn b).val i n (aligned p) = col b.val i n (matrix q) := by
    apply Nat.eq_of_beq_eq_true
    simpa [bi,bn] using (row b).2
  have mm := congrArg (fun m : ℕ => m.testBit (17*a.val)) hb
  rw [col_bit _ _ _ _ _ ai an,col_bit _ _ _ _ _ ai an,layout_bit hq,
    ← slot_bit (aligned p) a (p.fn b),ha,slot_bit,layout_bit ht] at mm
  simpa [newEdge,an,bn,show (a == i) = false by simp [ai],
    show (b == i) = false by simp [bi]] using mm.symm

end T17.Maps.Layers

