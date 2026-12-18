import T17.RankJumpPrice

/-! Every rank record may now supply support-leaf indices.
Invalid indices can only weaken the certified comparison. -/
noncomputable section
namespace T17.Rank.Fast.Jump
open CAP Stripe

def checkTicket (z w : ℕ) (r : Packed) :=
  fit r.B && (fit r.Z && (fit r.Y && (sym r.Z &&
    (decide (0 < r.h) && (decide (0 ≤ r.threshold) && (aligned r &&
    (Stripe.low r && (Stripe.high r &&
      Nat.blt (Bin.negative r.z r.threshold.toNat) (positive r.graph z w)))))))))

theorem imply {z w : ℕ} {r : Packed} (hc : checkTicket z w r = true)
    (h : ∀ i j, i < j → pairType r.graph i j < 70) :
    Stripe.check z r = true := by
  simp only [checkTicket, Stripe.check, Bool.and_eq_true, Nat.blt_eq] at hc ⊢
  obtain ⟨a,b,c,d,e,f,g,h',k,s⟩ := hc
  exact ⟨a,b,c,d,e,f,g,h',k,s.trans_le (positive_le h)⟩

abbrev Ticket := Small × ℕ

def test (t : Ticket) :=
  Nat.blt t.1.Z (Nat.shiftLeft 1 9248) && t.1.withPacked (checkTicket t.1.Z t.2)

def graph (t : Ticket) := t.1.graph

set_option exponentiation.threshold 10000 in
theorem reject {t : Ticket} (h : test t = true) : Record.Eliminated (graph t) := by
  intro Y ha hd hh
  let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  have test' := (Small.withPacked_eq (checkTicket t.1.Z t.2) t.1).symm.trans h2
  have h' := imply test' (fun i j e => (hd i j e).1)
  have hz : Stripe.wire t.1 = true :=
    Bool.and_eq_true_iff.mpr ⟨h1,(Small.withPacked_eq (Stripe.check t.1.Z) t.1).trans h'⟩
  exact Stripe.wire_sound hz Y ha hd hh

theorem discard {r : List Ticket} (h : CAP.Enum.allList test r = true) :
    Discards (r.map graph) :=
  fun _ hq =>
    let ⟨w,hw,he⟩ := List.mem_map.mp hq
    he ▸ reject ((CAP.Enum.allList_iff _ _).mp h w hw)

end T17.Rank.Fast.Jump
#print axioms T17.Rank.Fast.Jump.discard

