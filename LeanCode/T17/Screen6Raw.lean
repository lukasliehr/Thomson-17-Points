import T17.Screen6Slots

/-! C10. Use the graph6 bit offsets and the upper-triangle address
table directly in the exact pair checker. -/
noncomputable section
namespace T17.Screen6.Raw
open CAP Screen5 Labels

def address := 0x8a02030405060708090a0b0c0d0e0f1011028a12131415161718191a1b1c1d1e1f2003128a2122232425262728292a2b2c2d2e0413218a2f303132333435363738393a3b0514222f8a3c3d3e3f4041424344454647061523303c8a48494a4b4c4d4e4f505152071624313d488a535455565758595a5b5c081725323e49538a5d5e5f606162636465091826333f4a545d8a666768696a6b6c6d0a192734404b555e668a6e6f70717273740b1a2835414c565f676e8a75767778797a0c1b2936424d5760686f758a7b7c7d7e7f0d1c2a37434e58616970767b8a808182830e1d2b38444f59626a71777c808a8485860f1e2c3945505a636b72787d81848a8788101f2d3a46515b646c73797e8285878a8911202e3b47525c656d747a7f838688898a
def bit (q i j : ℕ) :=
  Nat.land (Nat.shiftRight q (slot 8 address (Nat.add (Nat.mul 17 i) j))) 1

def rawRows (q : ℕ) :=
  Fast.addUp 17 fun i =>
    Nat.shiftLeft (Fast.addUp 17 fun j =>
      Nat.shiftLeft (bit q i j) (Nat.mul 8 j)) (Nat.mul 136 i)

def choose (strong : Bool) (edge n : ℕ) :=
  if Nat.beq edge 1 then n else if strong && Nat.beq n 1 then 10 else Nat.add 3 n

def atAddr (strong : Bool) (slots z p i j : ℕ) :=
  frcN (slot 136 z i) fun a =>
  frcN (slot 4 slots p) fun v =>
    Nat.blt v 11 && Nat.beq v
      (choose strong (slot 8 a j) (Rank.Fast.count (Nat.land a (slot 136 z j))))

def atPair (strong : Bool) (slots z p : ℕ) :=
  frcN (slot 9 Fast.address p) fun a =>
    atAddr strong slots z p (Nat.mod a 18) (Nat.div a 18)

def slotsOK (strong : Bool) (q slots : ℕ) :=
  Nat.blt q (Nat.pow 2 138) &&
  frcN (rawRows q) fun z => CAP.Enum.allBelow (atPair strong slots z) 136

end T17.Screen6.Raw
