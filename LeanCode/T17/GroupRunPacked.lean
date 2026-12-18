import T17.GroupRunUntouched
import CAPNumeral.Hex

/-! Compact certificate transport. Every decoded operation must still pass
the position, price and pending-stack checks, including both child lists. -/
namespace T17.GroupRun
open Trees Grouped CAP
noncomputable section

def readOps : ℕ → ℕ → List (Op ℕ)
  | 0, _ => []
  | k+1, n =>
    frcN (Nat.land n 255) fun tag =>
    if Nat.beq tag 255 then
      frcN (Nat.land (Nat.shiftRight n 8) (mask 8568)) fun p =>
        .price p :: frcN (Nat.shiftRight n 8576) (readOps k)
    else if Nat.beq tag 253 then
      .noMaximum :: frcN (Nat.shiftRight n 8) (readOps k)
    else if Nat.blt tag 136 then
      frcN (Nat.land (Nat.shiftRight n 8) 255) fun v =>
        .split (Fin.ofNat 136 tag) (Fin.ofNat 33 (Nat.land v 127)) (Nat.ble 128 v) ::
          frcN (Nat.shiftRight n 16) (readOps k)
    else .noAngle :: frcN (Nat.shiftRight n 8) (readOps k)

def readStack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n => frcN (Nat.land n (mask 1632)) fun p =>
      p :: frcN (Nat.shiftRight n 1632) (readStack k)

def layout (f : Fragment) (a b : ℕ) (ops : List (Op ℕ)) :=
  Nat.beq (Nat.add a ops.length) b && flags f a ops

theorem packed_piece {a b : ℕ} {f : Fragment} {s t : List ℕ}
    {d : Data} {en : Bool} {ops : List (Op ℕ)} {slots : ℕ}
    (he : slots = Maximum.word d.row)
    (hf : layout f a b ops = true)
    (hp : ops.all (Fast.Guard.ok V34Batch.colData slots) = true)
    (hs : scan d en ops s = some t) : Piece d en f a b s t :=
  let ⟨hn,hg⟩ := Bool.and_eq_true_iff.mp hf
  have hc : ops.all (Fast.Guard.ok d.prices.cols d.prices.slots) = true :=
    (congrArg (fun w => ops.all (Fast.Guard.ok V34Batch.colData w)) he).symm.trans hp
  scan_piece (Nat.eq_of_beq_eq_true hn) hg (Fast.Guard.all_good hc) hs

end
end T17.GroupRun
#print axioms T17.GroupRun.packed_piece
