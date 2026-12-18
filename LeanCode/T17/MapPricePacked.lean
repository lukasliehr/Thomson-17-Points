import T17.MapPriceTags

/-! Signed histogram prices via the matrix of all 289 pair types.
The unchanged rank tables store every signed price with a common 64-bit bias. -/
noncomputable section
open CAP T17.Labels T17.Drawing Finset T17.Rank
namespace T17.Maps.Walk
namespace Price

def purchases (f : Vertex → Vertex → ℕ) :=
  sumV (fun i => sumV (fun j => if Nat.blt i.val j.val then f i j else 0))

def unitCost (t z : ℕ) (i j : Vertex) :=
  slot 64 t (slot 8 z (addr i j))

def amount (t z : ℕ) := purchases (unitCost t z)

theorem cost_cast (f : Vertex → Vertex → ℕ) :
    (purchases f : ℤ) = Packed.pairs (fun i j => (f i j : ℤ)) := by
  simp only [purchases,sumV_eq,Nat.blt_eq,Nat.cast_sum,
    apply_ite (fun x : ℕ => (x:ℤ)),Nat.cast_zero,Packed.pairs]
  rfl

theorem unit_eq (s : Shares) (n : ℕ) :
    (slot 64 s.entries n : ℤ) = s.entry n + 9223372036854775808 :=
  have e : s.entry n = (slot 64 s.entries n:ℤ) - 9223372036854775808 := rfl
  sub_eq_iff_eq_add.mp e.symm

theorem fixed_fee :
    Packed.pairs (fun _ _ => (9223372036854775808:ℤ)) = 136 * 9223372036854775808 :=
  (cost_cast (fun _ _ => 9223372036854775808)).symm.trans (by decide +kernel)

theorem add_prices (f : Vertex → Vertex → ℤ) (b : ℤ) :
    Packed.pairs (fun i j => f i j + b) =
      Packed.pairs f + Packed.pairs (fun _ _ => b) := by
  simp only [Packed.pairs,←sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> simp

variable {S : State} {A : Atlas} {p : Equiv.Perm Vertex} {q : Graph}

theorem amount_eq (s : Shares) (h : TrueAt S A p) (r : Reads A q p)
    (he : A.Envelope 0) (hd : degreeOK S = true) :
    (amount s.entries (matrix (bytes S.M)):ℤ) =
      Packed.pairs (fun i j => s.entry (pairType q i j)) + 136 * 9223372036854775808 :=
  let f := fun i j => s.entry (pairType q i j)
  have e : (fun i j => (unitCost s.entries (matrix (bytes S.M)) i j : ℤ)) =
      (fun i j => f i j + 9223372036854775808) :=
    funext fun i => funext fun j =>
      (congrArg (fun v => (slot 64 s.entries v : ℤ)) (tag_read h r he hd i j)).trans
        (unit_eq s (pairType q i j))
  (cost_cast _).trans ((congrArg Packed.pairs e).trans
    ((add_prices f _).trans (congrArg (Packed.pairs f + ·) fixed_fee)))

def costOK (s : Shares) (z : ℕ) : Bool :=
  Nat.ble ((136 * 9223372036854775808 - s.base).toNat) (amount s.entries z)

theorem cost_ok {s : Shares} (h : TrueAt S A p) (r : Reads A q p) (he : A.Envelope 0)
    (hd : degreeOK S = true) (hcost : costOK s (matrix (bytes S.M)) = true) :
    0 ≤ s.tableSum (pairType q) :=
  have ha := amount_eq s h r he hd
  have hm : (136 * 9223372036854775808 - s.base).toNat ≤ amount s.entries (matrix (bytes S.M)) :=
    Nat.ble_eq.mp hcost
  by unfold Shares.tableSum; omega

def pick (k : ℕ) := if Nat.beq k 0 then h3 else if Nat.beq k 1 then h5 else h6

theorem give {k : ℕ} (h : 0 ≤ (pick k).tableSum (pairType q)) : Excluded q := by
  unfold pick at h
  split at h
  · exact .inl h
  · split at h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

end Price

theorem force_cost (n : ℕ) (f : ℕ → ℕ) (c : ℕ → Bool) :
    frcN n (fun z => frcN (f z) c) = c (f n) := rfl

def pricePacked (S : State) (k : ℕ) : Bool :=
  Price.degreeOK S &&
    frcN (Price.bytes S.M) (fun z => frcN (Price.matrix z) (Price.costOK (Price.pick k)))

theorem pricePacked_ok {S : State} {A : Atlas} {p : Equiv.Perm Vertex} {q : Graph} {k : ℕ}
    (h : TrueAt S A p) (read : Reads A q p) (he : A.Envelope 0)
    (hk : pricePacked S k = true) : Excluded q :=
  let ⟨hd,hc⟩ := Bool.and_eq_true_iff.mp hk
  have ok : Price.costOK (Price.pick k) (Price.matrix (Price.bytes S.M)) = true :=
    (force_cost (Price.bytes S.M) Price.matrix (Price.costOK (Price.pick k))).symm.trans hc
  Price.give (k := k) (Price.cost_ok (s := Price.pick k) h read he hd ok)

end T17.Maps.Walk
#print axioms T17.Maps.Walk.pricePacked_ok
