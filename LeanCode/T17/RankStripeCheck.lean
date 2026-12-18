import T17.RankStripeOps
import T17.RankStripeWiden

/-! Verify all three matrix products and the two row bounds. -/
noncomputable section
namespace T17.Rank.Fast.Stripe
open CAP CAP.PSD Finset Labels Matrix
open scoped Matrix

def each (a b : ℕ) (f : Label → ℕ → Bool) : Bool :=
  frcN (coeff b) fun totals =>
    allV fun i => frcN (strip (row a i) b totals) (f i)

theorem each_sound {a b : ℕ} {f : Label → ℕ → Bool} (h : each a b f = true) (i : Label) :
    f i (mark a b i) = true :=
  have he (v : ℕ) (g : ℕ → Label → ℕ) :
      (frcN v fun c => allV fun j => frcN (g c j) (f j)) =
        allV (fun j => f j (g v j)) := rfl
  have hg : allV (fun j => f j (strip (row a j) b (coeff b))) = true :=
    (he (coeff b) (fun c j => strip (row a j) b c)).symm.trans h
  allV_sound hg i

def low (r : Packed) := each r.B r.B (fun i d =>
  Nat.ble (Nat.add (off d i) (Nat.add r.h.toNat pad)) (slot stride d i.val))
def high (r : Packed) := each r.Y r.B (fun i d =>
  Nat.ble (Nat.add (off d i) (slot stride d i.val))
      (Nat.add (Nat.mul r.h.toNat (slot 64 r.z i.val)) pad))

def aligned (r : Packed) := each r.B r.Z (fun i d =>
  Nat.beq d (Nat.add (widenY (row r.Y i)) (Nat.mul (Nat.sub pad bias) (ones stride 17))))

theorem low_ground {r : Packed} (hb : fit r.B = true) (hp : 0 < r.h) (hl : low r = true) :
    dominant (product r.B r.B - r.h • (1 : Raw)) :=
  low_claim _ (fun i => off (mark r.B r.B i) i)
    (fun i => slot stride (mark r.B r.B i) i.val) (fun _ => pad) r.h hp
    (each_sound (a := r.B) (b := r.B) (f := fun i d =>
      Nat.ble (Nat.add (off d i) (Nat.add r.h.toNat pad)) (slot stride d i.val)) hl) (off_eq hb hb) (fun i => by
      rw [at_slot hb hb i i, actual hb hb, add_sub_cancel_right])

theorem high_ground {r : Packed} (hb : fit r.B = true) (hy : fit r.Y = true)
    (hp : 0 < r.h) (hh : high r = true) :
    dominant (r.h • diagonal (candidate r).z - product r.Y r.B) :=
  high_claim _ (fun i => off (mark r.Y r.B i) i)
    (fun i => slot stride (mark r.Y r.B i) i.val) (fun _ => pad) (fun i => slot 64 r.z i.val)
    r.h hp (each_sound (a := r.Y) (b := r.B) (f := fun i d =>
      Nat.ble (Nat.add (off d i) (slot stride d i.val))
        (Nat.add (Nat.mul r.h.toNat (slot 64 r.z i.val)) pad)) hh) (off_eq hy hb) (fun i => by
      rw [at_slot hy hb i i, actual hy hb, add_sub_cancel_right])

private theorem unbias {n w : ℕ} {d : ℤ} (hn : (n : ℤ) = d + pad) (he : n = w + (pad-bias)) :
    d = (w:ℤ)-bias := by
  have hh : bias ≤ pad := by decide
  omega

theorem aligned_ground {r : Packed} (hb : fit r.B = true) (hz : fit r.Z = true)
    (hy : fit r.Y = true) (hp : aligned r = true) :
    product r.B r.Z = raw r.Y := by
  ext i j
  have hu := Nat.eq_of_beq_eq_true (each_sound (a := r.B) (b := r.Z) (f := fun i d =>
    Nat.beq d (Nat.add (widenY (row r.Y i)) (Nat.mul (Nat.sub pad bias) (ones stride 17)))) hp i)
  have hy' : colOk width 17 65 (row r.Y i) = true := allV_sound (fit_low hy) i
  change mark r.B r.Z i = widenY (row r.Y i) + (pad-bias)*ones stride 17 at hu
  rw [widenY_eq hy', constant_rep, ← packSum_add] at hu
  have hcap : ∀ k < 17, slot width (row r.Y i) k + (pad-bias) < 2^stride :=
    fun k hk =>
      have h1 := (colOk_sound width 17 65 _ (by decide) (by decide) hy').2 k hk
      (Nat.add_lt_add_right h1 _).trans_le (by decide +kernel)
  have hval : elem r.B r.Z i j.val = slot width (row r.Y i) j.val + (pad-bias) :=
    (at_slot hb hz i j).symm.trans
      ((congrArg (fun x => slot stride x j.val) hu).trans
        (slot_packSum stride 17 _ hcap j.val j.isLt))
  exact unbias (actual hb hz i j) hval

end T17.Rank.Fast.Stripe

