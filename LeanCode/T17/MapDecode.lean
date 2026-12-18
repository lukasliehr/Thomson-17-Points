import T17.MapChain
import T17.MapShuffle

/-! C09. Decode both triangles of a graph6 payload by routing copies of
    its 136 bits. The finite proof checks the 289 origins only once. -/
noncomputable section
open CAP CAP.Enum T17.Labels
namespace T17.Maps.Layers.Decode

def switches6 : List (ℕ × ℕ) := [
  (1,0x54001555000005555540000001555555545410545104411511444111044544451111),
  (2,0x133211133220223322223321111111333310302032110321030302030213020320211),
  (4,0x90e0f0a00060f0f0e09070b03030701090909090b07000d08040f000c0003030000050709),
  (8,0x9600b000ab005d0015002700b300b2003600b6002600dd007600c1005800c2008200b00066),
  (16,0x55050000cce60000e7f20000e9710000696100004cf000008d65000089a50000a10f),
  (32,0x714d5e1e00000000590d5eaa00000000510c5e8000000000f94c23ef00000000eeea5e3e),
  (64,0x41054a180ca0b7e00000000000000000cda769395da4ffe000000000000000002e97ea754b3fb5e0),
  (128,0x80016000000040002100000000000000000000000000000000000006315c84c04a9a1e030481686a043001f),
  (256,0x8001600000004000210000041054a1804a0a1e03048100680020001),
  (128,0x800160000000400021000000000000000000000000000000000000000000000000000000000000000000000),
  (64,0x41054a180ca0b7e000000000000000005350884a04a8214a00000000000000000000000000000000),
  (32,0x714dc81e00000000510c4e8400000000a200b00d00000000408904080000000000000000),
  (16,0x2041000024c30000580f0000e7e200003301000015660000e0c700006c0300000000),
  (8,0x960020003000b20051000e003f004f00e3000500a200cd002c006f00500095007200b00000),
  (4,0x8090900000600000101020a080606000501090002000c080e0f050a09050e0907040d0a00),
  (2,0x11111000132230222110011002020032002111321013132110302100101302022020),
  (1,0x40004000040004000540044000040044005540444000040444055544444000040000)]


def mix : List (ℕ × ℕ) → ℕ → ℕ
  | [],x => x
  | (d,m)::l,x => mix l (swapWord x d m)

def routeIndex : List (ℕ × ℕ) → ℕ → ℕ
  | [],j => j
  | (d,m)::l,j => peer d m (routeIndex l j)

def isolated (e : ℕ × ℕ) := Nat.beq (Nat.land e.2 (Nat.shiftLeft e.2 e.1)) 0

theorem mix_sound (l : List (ℕ × ℕ)) (ok : allList isolated l = true) (x j : ℕ) :
    (mix l x).testBit j = x.testBit (routeIndex l j) := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨d,m⟩ := e
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    have ne : m &&& (m <<< d) = 0 := Nat.eq_of_beq_eq_true head
    let i := routeIndex l j
    rw [mix,ih tail,routeIndex]
    change (swapWord x d m).testBit i = x.testBit (peer d m i)
    rw [peer]
    split_ifs with h k
    · refine swap_forward h (fun t => ?_)
      have z := congrArg (fun z : ℕ => z.testBit i) ne
      simpa [Nat.testBit_and,Nat.testBit_shiftLeft,h,t] using z
    · exact swap_back (Bool.eq_false_iff.mpr h) k.1 k.2
    · exact swap_idle (Bool.eq_false_iff.mpr h)
        (fun t => Bool.eq_false_iff.mpr fun f => k ⟨t,f⟩)

def loc (i j : Vertex) := 137 - (i.val + j.val*(j.val-1)/2)
def origin (i j : Vertex) :=
  if Nat.blt i.val j.val then loc i j
  else if Nat.blt j.val i.val then 138 + loc j i else 276 + i.val

set_option maxHeartbeats 3000000 in
theorem certified : allList isolated switches6 = true ∧
    allPairs (fun i j => Nat.beq (routeIndex switches6 (17*i.val+j.val)) (origin i j)) = true :=
  by decide +kernel

def copies (g : Graph) := Nat.lor (plain g) (Nat.shiftLeft (plain g) 138)
def decode (g : Graph) := mix switches6 (copies g)
def valid (g : Graph) := Nat.beq (matrix g) (decode g)

theorem origin_bit (g : Graph) (i j : Vertex) :
    (copies g).testBit (origin i j) = edge g i j := by
  change ((g % 2^138) ||| ((g % 2^138) <<< 138)).testBit _ = _
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  unfold edge origin
  split_ifs with h k
  · have l : loc i j < 138 := by unfold loc;omega
    rw [decide_eq_true l,decide_eq_false (not_le.mpr l),Bool.true_and,Bool.false_and,
      Bool.or_false,upper_test]; rfl
  · have l : loc j i < 138 := by unfold loc;omega
    rw [decide_eq_false (show ¬138 + loc j i < 138 by omega),
      decide_eq_true (show 138 + loc j i ≥ 138 by omega),Nat.add_sub_cancel_left,decide_eq_true l,
      k,Bool.false_and,Bool.true_and,Bool.true_and,Bool.false_or,Bool.true_and,upper_test];rfl
  · rw [decide_eq_false (show ¬276 + i.val < 138 by omega),
      decide_eq_false (show ¬276 + i.val - 138 < 138 by omega)]
    simp [Bool.eq_false_iff.mpr k]

theorem sound {g : Graph} (h : valid g = true) : layout g = true := by
  have t (i j : Vertex) : (matrix g).testBit (17*i.val+j.val) = edge g i j := by
    rw [Nat.eq_of_beq_eq_true h,decode,mix_sound switches6 certified.1,
      Nat.eq_of_beq_eq_true (allPairs_sound certified.2 i j),origin_bit]
  unfold layout allPairs allV
  refine (allBelow_iff _ _).mpr (fun i _ => (allBelow_iff _ _).mpr fun j _ => ?_)
  apply beq_iff_eq.mpr
  rw [← t,slot_eq,Nat.testBit_eq_decide_div_mod_eq]
  exact Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq])

end T17.Maps.Layers.Decode
#print axioms T17.Maps.Layers.Decode.sound

