import T17.MapNetwork

/-! C09 packed degree cutoff for the last split. One lookup for each
    of three limbs, with the 64-entry table checked by the kernel. -/
noncomputable section
open T17.Labels CAP CAP.Enum
namespace T17.Maps.Layers

def digits : Nat := 0xd6cb23b238dab238da8da691b238da8da6918da691691448
def pop6 (z : Nat) := Nat.land 7 (Nat.shiftRight digits (Nat.mul 3 z))
def six (z : Nat) := bit z 0 + bit z 1 + bit z 2 + bit z 3 + bit z 4 + bit z 5
def population (z : Nat) :=
  Nat.add (pop6 (Nat.land 63 z))
    (Nat.add (pop6 (Nat.land 63 (Nat.shiftRight z 6)))
             (pop6 (Nat.land 31 (Nat.shiftRight z 12))))

theorem small_table : allBelow (fun z => Nat.beq (pop6 z) (six z)) 64 = true := by
  decide +kernel

theorem bit_of_test (z j : ℕ) : bit z j = (z.testBit j).toNat := by
  change 1 &&& (z >>> j) = _
  rw [Nat.one_and_eq_mod_two,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_lt (z / 2^j) (show 0 < 2 by decide)
  rcases (show z / 2^j % 2 = 0 ∨ z / 2^j % 2 = 1 by omega) with e|e <;> simp [e]

theorem pop6_bits (z : ℕ) : pop6 (Nat.land 63 z) = six z := by
  have eq := Nat.eq_of_beq_eq_true ((allBelow_iff _ _).mp small_table _
    (show Nat.land 63 z < 64 by exact lt_of_le_of_lt (show 63 &&& z ≤ 63 from Nat.and_le_left) (by decide)))
  rw [eq]
  change six ((2^6-1) &&& z) = _
  simp only [six,bit_of_test,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  rfl

theorem pop5_bits (z : ℕ) : pop6 (Nat.land 31 z) =
    bit z 0 + bit z 1 + bit z 2 + bit z 3 + bit z 4 := by
  have eq := Nat.eq_of_beq_eq_true ((allBelow_iff _ _).mp small_table _
    (show Nat.land 31 z < 64 by exact lt_of_le_of_lt (show 31 &&& z ≤ 31 from Nat.and_le_left) (by decide)))
  rw [eq]
  change six ((2^5-1) &&& z) = _
  simp only [six,bit_of_test,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  rfl

theorem pop17 (z : ℕ) : population z = sumV (fun j => (z.testBit j.val).toNat) := by
  change pop6 (Nat.land 63 z) + (pop6 (Nat.land 63 (z >>> 6)) + pop6 (Nat.land 31 (z >>> 12))) = _
  rw [pop6_bits,pop6_bits,pop5_bits,sumV_eq]
  norm_num [six,Fin.sum_univ_succ,bit_of_test,Nat.testBit_shiftRight]
  omega

def splitRow (q n : Nat) (i : Vertex) (R : Ring) (s r a : Nat) :=
  let p := activeRow i n R s r
  let f := freshRow i R s r
  if Nat.beq a i.val then p
  else if Nat.beq a n then f
  else
    let mask := Nat.xor (Nat.xor 131071 (Nat.shiftLeft 1 i.val)) (Nat.shiftLeft 1 n)
    Nat.lor (Nat.land (slot 17 (matrix q) a) mask)
      (Nat.lor (Nat.shiftLeft (bit p a) i.val) (Nat.shiftLeft (bit f a) n))

variable {q : Graph} {n : Nat} {i : Vertex} {R : Ring} {s r : ℕ}

theorem localized (x i j a : ℕ) :
    (bit x a <<< i).testBit j = (decide (i = j) && x.testBit a) := by
  rw [bit_of_test]
  cases h : x.testBit a
  · simp
  · change (1 <<< i).testBit _ = _
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.and_true]

theorem splitRow_bit (hq : layout q = true) (hn : n < 17) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d) (a b : Vertex) :
    (splitRow q n i R s r a.val).testBit b.val = newEdge q n i R s r a b := by
  by_cases ai : a = i
  · subst a
    simp only [splitRow, Nat.beq_refl, ite_true]
    exact active_eq hn hi hc hp hs hr _
  by_cases an : a.val = n
  · rw [splitRow,if_neg (mt (fun e => Fin.ext (Nat.beq_eq.mp e)) ai),if_pos (Nat.beq_eq.mpr an)]
    have ae : a = vertex n := Fin.ext (an.trans (Nat.mod_eq_of_lt hn).symm)
    rw [ae]
    exact fresh_eq hn hc hp hs hr _
  rw [splitRow,if_neg (mt (fun e => Fin.ext (Nat.beq_eq.mp e)) ai),if_neg (mt Nat.beq_eq.mp an)]
  let p := activeRow i n R s r
  let f := freshRow i R s r
  change (((slot 17 (matrix q) a.val) &&& (((2^17-1) ^^^ (1 <<< i.val)) ^^^ (1 <<< n))) |||
    (((bit p a.val) <<< i.val) ||| ((bit f a.val) <<< n))).testBit b.val = _
  rw [Nat.testBit_or,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one,decide_eq_true b.isLt,Nat.one_shiftLeft,Nat.one_shiftLeft,
    Nat.testBit_two_pow,Nat.testBit_two_pow,localized,localized,slot_bit,layout_bit hq]
  by_cases bi : b = i
  · subst b
    simp [hi.ne.symm,p,active_eq hn hi hc hp hs hr,newEdge_sym q n i R s r i a]
  by_cases bn : b.val = n
  · have be : b = vertex n := Fin.ext (bn.trans (Nat.mod_eq_of_lt hn).symm)
    rw [bn,decide_eq_false hi.ne,decide_eq_true rfl,be]
    simp [f,fresh_eq hn hc hp hs hr,newEdge_sym q n i R s r (vertex n) a]
  rw [decide_eq_false (mt Fin.ext (Ne.symm bi)),decide_eq_false (Ne.symm bn)]
  simp [newEdge,an,bn,show (a == i) = false by simp [ai],show (b == i) = false by simp [bi]]

def bounded (q n : Nat) (i : Vertex) (R : Ring) (s r : ℕ) :=
  if Nat.beq n 16 then
    let d := fun i' : Vertex => population (splitRow q n i R s r i'.val)
    allV (fun i => Nat.ble (d i) 12) &&
      Nat.ble (sumV fun i => (d i == 4).toNat) 8 &&
      Nat.ble (sumV fun i => d i - 6) 12
  else true

theorem eligibility (hq : layout q = true) (hn : n < 17) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true) (hs : s+2 ≤ r) (hr : r < R.d) :
    bounded q n i R s r = eligible n (newEdge q n i R s r) := by
  simp only [bounded,eligible,pop17,splitRow_bit hq hn hi hc hp hs hr]

end T17.Maps.Layers

