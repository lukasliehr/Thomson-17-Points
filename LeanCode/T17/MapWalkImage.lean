import T17.MapWalkImageIndex

/-! C09 endpoint matching. Every stage uses a subset of a *fixed* disjoint
set of swap positions. Extraneous bits are ignored, so every proposed code
induces a genuine permutation. The comparison still uses the full matrix. -/
noncomputable section
open CAP T17.Labels T17.Drawing
namespace T17.Maps.Walk
namespace Image
open T17.Maps.Layers

theorem masked {m d : ℕ} (h : StageOK d m) (p : ℕ) : StageOK d (Nat.land p m) :=
  let ⟨hv,hw⟩ := Bool.and_eq_true_iff.mp h.legal
  have hz : m <<< d &&& m = 0 := Nat.eq_of_beq_eq_true hw
  have h₁ : (p &&& m) <<< d ≤ m <<< d := by
    simp only [Nat.shiftLeft_eq]
    exact Nat.mul_le_mul_right _ Nat.and_le_right
  have h₂ : (p &&& m) <<< d &&& (p &&& m) = 0 := by
    rw [Nat.shiftLeft_and_distrib]
    exact (show p <<< d &&& m <<< d &&& (p &&& m) = p <<< d &&& p &&& (m <<< d &&& m)
      by ac_rfl).trans (by rw [hz,Nat.and_zero])
  ⟨Nat.and_le_right.trans_lt h.small, Bool.and_eq_true_iff.mpr
    ⟨Nat.blt_eq.mpr (h₁.trans_lt (Nat.blt_eq.mp hv)),by simp only [Nat.beq_eq];exact h₂⟩⟩

def Shuffle (x y : ℕ) : Prop :=
  ∃ f : Equiv.Perm Vertex, ∀ i j, y.testBit (addr i j) = x.testBit (addr (f i) (f j))

theorem Shuffle.next {d m x y : ℕ} (h : Shuffle x y)
    (hd : StageOK d m) (p : ℕ) : Shuffle x (stage y d (Nat.land p m)) :=
  let ⟨f,hf⟩ := h
  let h₀ := masked hd p
  ⟨h₀.perm.trans f,fun i j => (h₀.transform y i j).trans (hf _ _)⟩

private theorem pass1 : StageOK 1 0x5555 := ⟨by decide, by decide⟩
private theorem pass2 : StageOK 2 0x3333 := ⟨by decide, by decide⟩
private theorem pass4 : StageOK 4 0xf0f := ⟨by decide, by decide⟩
private theorem pass8 : StageOK 8 0xff := ⟨by decide, by decide⟩
private theorem pass16 : StageOK 16 1 := ⟨by decide, by decide⟩

def fixed (p x : Nat) :=
  let a := stage x 1 (Nat.land p 0x5555)
  let b := stage a 2 (Nat.land (Nat.shiftRight p 16) 0x3333)
  let c := stage b 4 (Nat.land (Nat.shiftRight p 32) 0xf0f)
  let d := stage c 8 (Nat.land (Nat.shiftRight p 48) 0xff)
  let e := stage d 16 (Nat.land (Nat.shiftRight p 64) 1)
  let f := stage e 8 (Nat.land (Nat.shiftRight p 80) 0xff)
  let g := stage f 4 (Nat.land (Nat.shiftRight p 96) 0xf0f)
  let h := stage g 2 (Nat.land (Nat.shiftRight p 112) 0x3333)
  stage h 1 (Nat.land (Nat.shiftRight p 128) 0x5555)


theorem fixed_perm (p x : ℕ) : Shuffle x (fixed p x) :=
  have h : Shuffle x x := ⟨1,fun _ _ => rfl⟩
  let a := h.next pass1 p
  let b := a.next pass2 (Nat.shiftRight p 16)
  let c := b.next pass4 (Nat.shiftRight p 32)
  let d := c.next pass8 (Nat.shiftRight p 48)
  let e := d.next pass16 (Nat.shiftRight p 64)
  let f := e.next pass8 (Nat.shiftRight p 80)
  let g := f.next pass4 (Nat.shiftRight p 96)
  let k := g.next pass2 (Nat.shiftRight p 112)
  k.next pass1 (Nat.shiftRight p 128)

def scatter (g : ℕ) : ℕ :=
  let X0 := Decode.copies g
  let X1 := swapWord X0 1 0x54001555000005555540000001555555545410545104411511444111044544451111
  let X2 := swapWord X1 2 0x133211133220223322223321111111333310302032110321030302030213020320211
  let X3 := swapWord X2 4 0x90e0f0a00060f0f0e09070b03030701090909090b07000d08040f000c0003030000050709
  let X4 := swapWord X3 8 0x9600b000ab005d0015002700b300b2003600b6002600dd007600c1005800c2008200b00066
  let X5 := swapWord X4 16 0x55050000cce60000e7f20000e9710000696100004cf000008d65000089a50000a10f
  let X6 := swapWord X5 32 0x714d5e1e00000000590d5eaa00000000510c5e8000000000f94c23ef00000000eeea5e3e
  let X7 := swapWord X6 64 0x41054a180ca0b7e00000000000000000cda769395da4ffe000000000000000002e97ea754b3fb5e0
  let X8 := swapWord X7 128 0x80016000000040002100000000000000000000000000000000000006315c84c04a9a1e030481686a043001f
  let X9 := swapWord X8 256 0x8001600000004000210000041054a1804a0a1e03048100680020001
  let X10 := swapWord X9 128 0x800160000000400021000000000000000000000000000000000000000000000000000000000000000000000
  let X11 := swapWord X10 64 0x41054a180ca0b7e000000000000000005350884a04a8214a00000000000000000000000000000000
  let X12 := swapWord X11 32 0x714dc81e00000000510c4e8400000000a200b00d00000000408904080000000000000000
  let X13 := swapWord X12 16 0x2041000024c30000580f0000e7e200003301000015660000e0c700006c0300000000
  let X14 := swapWord X13 8 0x960020003000b20051000e003f004f00e3000500a200cd002c006f00500095007200b00000
  let X15 := swapWord X14 4 0x8090900000600000101020a080606000501090002000c080e0f050a09050e0907040d0a00
  let X16 := swapWord X15 2 0x11111000132230222110011002020032002111321013132110302100101302022020
  let X17 := swapWord X16 1 0x40004000040004000540044000040044005540444000040444055544444000040000
  X17

theorem scatter_eq (g : ℕ) : scatter g = Decode.decode g := rfl



end Image

def fastImage (c : Catalog) (M j code : ℕ) : Bool :=
  let n := Image.seek c j
  Nat.blt 0 n && Nat.beq M (Image.fixed code (Image.scatter (Nat.sub n 1)))

theorem fastImage_ok {A : Atlas} {p : Equiv.Perm Vertex} {m q j code : ℕ} {c : Catalog}
    (h : At A p m) (read : Reads A q p) (ok : fastImage c m j code = true) :
    Match (T17.Screen5.keysOf c.packets) q :=
  let a := Nat.sub (Image.seek c j) 1
  let ⟨hn,he⟩ := Bool.and_eq_true_iff.mp ok
  have hm : m = Image.fixed code (Image.scatter a) := Nat.eq_of_beq_eq_true he
  let ⟨f,hf⟩ := Image.fixed_perm code (Image.scatter a)
  ⟨a,Image.seek_mem c j (Nat.blt_eq.mp hn),f,fun i j => ((h.adj read i j).symm.trans
    (congrArg (fun z : ℕ => z.testBit (addr i j)) hm)).trans
      ((hf i j).trans ((congrArg (fun z : ℕ => z.testBit (addr (f i) (f j)))
        (Image.scatter_eq a)).trans (decoded a _ _)))⟩

end T17.Maps.Walk
#print axioms T17.Maps.Walk.fastImage_ok
