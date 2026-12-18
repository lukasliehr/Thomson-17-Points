import T17.Screen6HullData
import T17.Screen5Types
import CAP.Enum.ListSound

/-! Interval selectors for hulls covering several contact graphs. -/
noncomputable section
namespace T17.PriceHull
open CAP Packed
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

def InDomain (slots : ℕ) (Y : Config) : Prop :=
  ∀ i j : Fin 17, i < j →
    (interval (Fin.ofNat 11 (slot 4 slots (index i j).val))).Mem (gram Y i j)

def raw (test : ℕ → Bool) (slots : ℕ) :=
    (test (Nat.land (Nat.shiftRight slots 540) 15) &&
    (test (Nat.land (Nat.shiftRight slots 536) 15) &&
    (test (Nat.land (Nat.shiftRight slots 532) 15) &&
    (test (Nat.land (Nat.shiftRight slots 528) 15) &&
    (test (Nat.land (Nat.shiftRight slots 524) 15) &&
    (test (Nat.land (Nat.shiftRight slots 520) 15) &&
    (test (Nat.land (Nat.shiftRight slots 516) 15) &&
    (test (Nat.land (Nat.shiftRight slots 512) 15) &&
    (test (Nat.land (Nat.shiftRight slots 508) 15) &&
    (test (Nat.land (Nat.shiftRight slots 504) 15) &&
    (test (Nat.land (Nat.shiftRight slots 500) 15) &&
    (test (Nat.land (Nat.shiftRight slots 496) 15) &&
    (test (Nat.land (Nat.shiftRight slots 492) 15) &&
    (test (Nat.land (Nat.shiftRight slots 488) 15) &&
    (test (Nat.land (Nat.shiftRight slots 484) 15) &&
    (test (Nat.land (Nat.shiftRight slots 480) 15) &&
    (test (Nat.land (Nat.shiftRight slots 476) 15) &&
    (test (Nat.land (Nat.shiftRight slots 472) 15) &&
    (test (Nat.land (Nat.shiftRight slots 468) 15) &&
    (test (Nat.land (Nat.shiftRight slots 464) 15) &&
    (test (Nat.land (Nat.shiftRight slots 460) 15) &&
    (test (Nat.land (Nat.shiftRight slots 456) 15) &&
    (test (Nat.land (Nat.shiftRight slots 452) 15) &&
    (test (Nat.land (Nat.shiftRight slots 448) 15) &&
    (test (Nat.land (Nat.shiftRight slots 444) 15) &&
    (test (Nat.land (Nat.shiftRight slots 440) 15) &&
    (test (Nat.land (Nat.shiftRight slots 436) 15) &&
    (test (Nat.land (Nat.shiftRight slots 432) 15) &&
    (test (Nat.land (Nat.shiftRight slots 428) 15) &&
    (test (Nat.land (Nat.shiftRight slots 424) 15) &&
    (test (Nat.land (Nat.shiftRight slots 420) 15) &&
    (test (Nat.land (Nat.shiftRight slots 416) 15) &&
    (test (Nat.land (Nat.shiftRight slots 412) 15) &&
    (test (Nat.land (Nat.shiftRight slots 408) 15) &&
    (test (Nat.land (Nat.shiftRight slots 404) 15) &&
    (test (Nat.land (Nat.shiftRight slots 400) 15) &&
    (test (Nat.land (Nat.shiftRight slots 396) 15) &&
    (test (Nat.land (Nat.shiftRight slots 392) 15) &&
    (test (Nat.land (Nat.shiftRight slots 388) 15) &&
    (test (Nat.land (Nat.shiftRight slots 384) 15) &&
    (test (Nat.land (Nat.shiftRight slots 380) 15) &&
    (test (Nat.land (Nat.shiftRight slots 376) 15) &&
    (test (Nat.land (Nat.shiftRight slots 372) 15) &&
    (test (Nat.land (Nat.shiftRight slots 368) 15) &&
    (test (Nat.land (Nat.shiftRight slots 364) 15) &&
    (test (Nat.land (Nat.shiftRight slots 360) 15) &&
    (test (Nat.land (Nat.shiftRight slots 356) 15) &&
    (test (Nat.land (Nat.shiftRight slots 352) 15) &&
    (test (Nat.land (Nat.shiftRight slots 348) 15) &&
    (test (Nat.land (Nat.shiftRight slots 344) 15) &&
    (test (Nat.land (Nat.shiftRight slots 340) 15) &&
    (test (Nat.land (Nat.shiftRight slots 336) 15) &&
    (test (Nat.land (Nat.shiftRight slots 332) 15) &&
    (test (Nat.land (Nat.shiftRight slots 328) 15) &&
    (test (Nat.land (Nat.shiftRight slots 324) 15) &&
    (test (Nat.land (Nat.shiftRight slots 320) 15) &&
    (test (Nat.land (Nat.shiftRight slots 316) 15) &&
    (test (Nat.land (Nat.shiftRight slots 312) 15) &&
    (test (Nat.land (Nat.shiftRight slots 308) 15) &&
    (test (Nat.land (Nat.shiftRight slots 304) 15) &&
    (test (Nat.land (Nat.shiftRight slots 300) 15) &&
    (test (Nat.land (Nat.shiftRight slots 296) 15) &&
    (test (Nat.land (Nat.shiftRight slots 292) 15) &&
    (test (Nat.land (Nat.shiftRight slots 288) 15) &&
    (test (Nat.land (Nat.shiftRight slots 284) 15) &&
    (test (Nat.land (Nat.shiftRight slots 280) 15) &&
    (test (Nat.land (Nat.shiftRight slots 276) 15) &&
    (test (Nat.land (Nat.shiftRight slots 272) 15) &&
    (test (Nat.land (Nat.shiftRight slots 268) 15) &&
    (test (Nat.land (Nat.shiftRight slots 264) 15) &&
    (test (Nat.land (Nat.shiftRight slots 260) 15) &&
    (test (Nat.land (Nat.shiftRight slots 256) 15) &&
    (test (Nat.land (Nat.shiftRight slots 252) 15) &&
    (test (Nat.land (Nat.shiftRight slots 248) 15) &&
    (test (Nat.land (Nat.shiftRight slots 244) 15) &&
    (test (Nat.land (Nat.shiftRight slots 240) 15) &&
    (test (Nat.land (Nat.shiftRight slots 236) 15) &&
    (test (Nat.land (Nat.shiftRight slots 232) 15) &&
    (test (Nat.land (Nat.shiftRight slots 228) 15) &&
    (test (Nat.land (Nat.shiftRight slots 224) 15) &&
    (test (Nat.land (Nat.shiftRight slots 220) 15) &&
    (test (Nat.land (Nat.shiftRight slots 216) 15) &&
    (test (Nat.land (Nat.shiftRight slots 212) 15) &&
    (test (Nat.land (Nat.shiftRight slots 208) 15) &&
    (test (Nat.land (Nat.shiftRight slots 204) 15) &&
    (test (Nat.land (Nat.shiftRight slots 200) 15) &&
    (test (Nat.land (Nat.shiftRight slots 196) 15) &&
    (test (Nat.land (Nat.shiftRight slots 192) 15) &&
    (test (Nat.land (Nat.shiftRight slots 188) 15) &&
    (test (Nat.land (Nat.shiftRight slots 184) 15) &&
    (test (Nat.land (Nat.shiftRight slots 180) 15) &&
    (test (Nat.land (Nat.shiftRight slots 176) 15) &&
    (test (Nat.land (Nat.shiftRight slots 172) 15) &&
    (test (Nat.land (Nat.shiftRight slots 168) 15) &&
    (test (Nat.land (Nat.shiftRight slots 164) 15) &&
    (test (Nat.land (Nat.shiftRight slots 160) 15) &&
    (test (Nat.land (Nat.shiftRight slots 156) 15) &&
    (test (Nat.land (Nat.shiftRight slots 152) 15) &&
    (test (Nat.land (Nat.shiftRight slots 148) 15) &&
    (test (Nat.land (Nat.shiftRight slots 144) 15) &&
    (test (Nat.land (Nat.shiftRight slots 140) 15) &&
    (test (Nat.land (Nat.shiftRight slots 136) 15) &&
    (test (Nat.land (Nat.shiftRight slots 132) 15) &&
    (test (Nat.land (Nat.shiftRight slots 128) 15) &&
    (test (Nat.land (Nat.shiftRight slots 124) 15) &&
    (test (Nat.land (Nat.shiftRight slots 120) 15) &&
    (test (Nat.land (Nat.shiftRight slots 116) 15) &&
    (test (Nat.land (Nat.shiftRight slots 112) 15) &&
    (test (Nat.land (Nat.shiftRight slots 108) 15) &&
    (test (Nat.land (Nat.shiftRight slots 104) 15) &&
    (test (Nat.land (Nat.shiftRight slots 100) 15) &&
    (test (Nat.land (Nat.shiftRight slots 96) 15) &&
    (test (Nat.land (Nat.shiftRight slots 92) 15) &&
    (test (Nat.land (Nat.shiftRight slots 88) 15) &&
    (test (Nat.land (Nat.shiftRight slots 84) 15) &&
    (test (Nat.land (Nat.shiftRight slots 80) 15) &&
    (test (Nat.land (Nat.shiftRight slots 76) 15) &&
    (test (Nat.land (Nat.shiftRight slots 72) 15) &&
    (test (Nat.land (Nat.shiftRight slots 68) 15) &&
    (test (Nat.land (Nat.shiftRight slots 64) 15) &&
    (test (Nat.land (Nat.shiftRight slots 60) 15) &&
    (test (Nat.land (Nat.shiftRight slots 56) 15) &&
    (test (Nat.land (Nat.shiftRight slots 52) 15) &&
    (test (Nat.land (Nat.shiftRight slots 48) 15) &&
    (test (Nat.land (Nat.shiftRight slots 44) 15) &&
    (test (Nat.land (Nat.shiftRight slots 40) 15) &&
    (test (Nat.land (Nat.shiftRight slots 36) 15) &&
    (test (Nat.land (Nat.shiftRight slots 32) 15) &&
    (test (Nat.land (Nat.shiftRight slots 28) 15) &&
    (test (Nat.land (Nat.shiftRight slots 24) 15) &&
    (test (Nat.land (Nat.shiftRight slots 20) 15) &&
    (test (Nat.land (Nat.shiftRight slots 16) 15) &&
    (test (Nat.land (Nat.shiftRight slots 12) 15) &&
    (test (Nat.land (Nat.shiftRight slots 8) 15) &&
    (test (Nat.land (Nat.shiftRight slots 4) 15) &&
    (test (Nat.land (Nat.shiftRight slots 0) 15) &&
    true))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem raw_eq (test : ℕ → Bool) (slots : ℕ) :
    raw test slots = CAP.Enum.allBelow (fun i => test (slot 4 slots i)) 136 := rfl

def slotOK (slots : ℕ) := raw (fun i => Nat.blt i 11) slots

theorem slot_sound {slots : ℕ} (h : slotOK slots = true) (p : Trees.Pair) :
    slot 4 slots p.val < 11 :=
  Nat.blt_eq.mp ((CAP.Enum.allBelow_iff _ 136).mp
    ((raw_eq (fun i => Nat.blt i 11) slots).symm.trans h) p.val p.isLt)

structure Instance where
  slots : ℕ
  ops : List (Trees.Op ℕ)

end T17.PriceHull
