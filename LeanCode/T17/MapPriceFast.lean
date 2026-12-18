import T17.MapPricePacked
noncomputable section
open CAP T17.Drawing T17.Labels T17.Rank
namespace T17.Maps.Walk
namespace Price
set_option maxHeartbeats 2800000
set_option maxRecDepth 9500
set_option Elab.async false

def triangular (f : ℕ → ℕ) :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (f 1)) (f 2)) (f 3)) (f 4)) (f 5)) (f 6)) (f 7)) (f 8)) (f 9)) (f 10)) (f 11)) (f 12)) (f 13)) (f 14)) (f 15)) (f 16))) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (f 19)) (f 20)) (f 21)) (f 22)) (f 23)) (f 24)) (f 25)) (f 26)) (f 27)) (f 28)) (f 29)) (f 30)) (f 31)) (f 32)) (f 33))) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (f 37)) (f 38)) (f 39)) (f 40)) (f 41)) (f 42)) (f 43)) (f 44)) (f 45)) (f 46)) (f 47)) (f 48)) (f 49)) (f 50))) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (f 55)) (f 56)) (f 57)) (f 58)) (f 59)) (f 60)) (f 61)) (f 62)) (f 63)) (f 64)) (f 65)) (f 66)) (f 67))) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (f 73)) (f 74)) (f 75)) (f 76)) (f 77)) (f 78)) (f 79)) (f 80)) (f 81)) (f 82)) (f 83)) (f 84))) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (f 91)) (f 92)) (f 93)) (f 94)) (f 95)) (f 96)) (f 97)) (f 98)) (f 99)) (f 100)) (f 101))) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (f 109)) (f 110)) (f 111)) (f 112)) (f 113)) (f 114)) (f 115)) (f 116)) (f 117)) (f 118))) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (f 127)) (f 128)) (f 129)) (f 130)) (f 131)) (f 132)) (f 133)) (f 134)) (f 135))) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (f 145)) (f 146)) (f 147)) (f 148)) (f 149)) (f 150)) (f 151)) (f 152))) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (f 163)) (f 164)) (f 165)) (f 166)) (f 167)) (f 168)) (f 169))) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (f 181)) (f 182)) (f 183)) (f 184)) (f 185)) (f 186))) (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (f 199)) (f 200)) (f 201)) (f 202)) (f 203))) (Nat.add (Nat.add (Nat.add (Nat.add 0 (f 217)) (f 218)) (f 219)) (f 220))) (Nat.add (Nat.add (Nat.add 0 (f 235)) (f 236)) (f 237))) (Nat.add (Nat.add 0 (f 253)) (f 254))) (Nat.add 0 (f 271))) 0)

theorem triangular_eq (f : ℕ → ℕ) :
    triangular f = purchases (fun i j => f (addr i j)) := rfl

def costs (t z : ℕ) :=
  triangular fun k => Nat.land (Nat.shiftRight t
    (Nat.mul 64 (Nat.land (Nat.shiftRight z (Nat.mul 8 k)) 255))) 18446744073709551615

theorem costs_eq (t z : ℕ) : costs t z = amount t z :=
  triangular_eq (fun k => slot 64 t (slot 8 z k))

def fastOK (s : Shares) (z : ℕ) :=
  Nat.ble ((136 * 9223372036854775808 - s.base).toNat) (costs s.entries z)

theorem fastOK_eq (s : Shares) : fastOK s = costOK s :=
  funext fun z => congrArg (Nat.ble ((136 * 9223372036854775808 - s.base).toNat))
    (costs_eq s.entries z)

end Price

def priceFast (S : State) (k : ℕ) : Bool :=
  Price.degreeOK S &&
    frcN (Price.bytes S.M) (fun z => frcN (Price.matrix z) (Price.fastOK (Price.pick k)))

theorem priceFast_eq (S : State) (k : ℕ) : priceFast S k = pricePacked S k :=
  congrArg (fun c => Price.degreeOK S &&
    frcN (Price.bytes S.M) (fun z => frcN (Price.matrix z) c)) (Price.fastOK_eq _)

theorem priceFast_ok {S : State} {A : Atlas} {p : Equiv.Perm Vertex} {q : Graph} {k : ℕ}
    (h : TrueAt S A p) (r : Reads A q p) (he : A.Envelope 0)
    (hk : priceFast S k = true) : Excluded q :=
  pricePacked_ok (k := k) h r he ((priceFast_eq S k).symm.trans hk)

end T17.Maps.Walk
#print axioms T17.Maps.Walk.priceFast_ok

