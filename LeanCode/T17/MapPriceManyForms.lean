import T17.MapPriceManyEval
import T17.MapWalkDirectFeed

/-! Parallel price evaluation against the signed certificates from MapPriceForms. -/
noncomputable section
open CAP T17.Labels T17.Drawing Finset
namespace T17.Maps.Walk.Price.Many
set_option maxHeartbeats 2000000

def cmp (s : Rank.Shares) (q r : ℕ) (a b : Cuts) (z : ℕ) :=
  let c := s.base + 136*s.entry 0
  Nat.ble (Nat.add (-c).toNat (total r b z)) (Nat.add c.toNat (total q a z))

theorem cmp_eq {s : Rank.Shares} {q r : ℕ} {a b : Cuts} {z : ℕ}
    (ha : Safe q a) (hb : Safe r b) (hz : z < 2^2312) :
    cmp s q r a b z = compareAt s a b z := by
  rw [cmp,total_eq hb hz,total_eq ha hz,compareAt]

def fee3 := cmp Rank.h3 2 1 pos3 neg3
theorem fee3_eq {z : ℕ} (hz : z < 2^2312) : fee3 z = Price.cmp3 z :=
  cmp_eq (s := Rank.h3) (q := 2) (r := 1) (a := pos3) (b := neg3)
    (by decide +kernel) (by decide +kernel) hz

def fee5 := cmp Rank.h5 2 2 pos5 neg5
theorem fee5_eq {z : ℕ} (hz : z < 2^2312) : fee5 z = Price.cmp5 z :=
  cmp_eq (s := Rank.h5) (q := 2) (r := 2) (a := pos5) (b := neg5)
    (by decide +kernel) (by decide +kernel) hz

def fee6 := cmp Rank.h6 2 2 pos6 neg6
theorem fee6_eq {z : ℕ} (hz : z < 2^2312) : fee6 z = Price.cmp6 z :=
  cmp_eq (s := Rank.h6) (q := 2) (r := 2) (a := pos6) (b := neg6)
    (by decide +kernel) (by decide +kernel) hz


def check (k z : ℕ) :=
  Direct.choose (Nat.beq k 0) (fee3 z)
    (Direct.choose (Nat.beq k 1) (fee5 z) (fee6 z))

theorem check_eq (k : ℕ) {z : ℕ} (hz : z < 2^2312) : check k z = Price.check k z := by
  rw [check,Direct.choose_eq,Direct.choose_eq,fee3_eq hz,fee5_eq hz,fee6_eq hz,Price.check]

end T17.Maps.Walk.Price.Many
#print axioms T17.Maps.Walk.Price.Many.check_eq
