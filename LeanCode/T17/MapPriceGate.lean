import T17.MapPriceForms

/-! A byte-wide comparison of all the histogram entries against each
breakpoint of the piecewise constant table of lower bounds. -/
noncomputable section
open CAP T17.Labels T17.Rank T17.Drawing
namespace T17.Maps.Walk
namespace Price

def directDots (z d a b : ℕ) :=
  (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul (Nat.add (Nat.land (Nat.shiftRight z 0) d) a) (Nat.add (Nat.land (Nat.shiftRight z 0) 87112285931760246646623899502532662132735) b))) (Nat.mul (Nat.add (Nat.land (Nat.shiftRight z 8) d) a) (Nat.add (Nat.land (Nat.shiftRight z 136) 87112285931760246646623899502532662132735) b))) (Nat.mul (Nat.add (Nat.land (Nat.shiftRight z 16) d) a) (Nat.add (Nat.land (Nat.shiftRight z 272) 87112285931760246646623899502532662132735) b))) (Nat.mul (Nat.add (Nat.land (Nat.shiftRight z 24) d) a) (Nat.add (Nat.land (Nat.shiftRight z 408) 87112285931760246646623899502532662132735) b))) (Nat.mul (Nat.add (Nat.land (Nat.shiftRight z 32) d) a) (Nat.add (Nat.land (Nat.shiftRight z 544) 87112285931760246646623899502532662132735) b))) (Nat.mul (Nat.add (Nat.land (Nat.shiftRight z 40) d) a) (Nat.add (Nat.land (Nat.shiftRight z 680) 87112285931760246646623899502532662132735) b))) (Nat.mul (Nat.add (Nat.land (Nat.shiftRight z 48) d) a) (Nat.add (Nat.land (Nat.shiftRight z 816) 87112285931760246646623899502532662132735) b))) (Nat.mul (Nat.add (Nat.land (Nat.shiftRight z 56) d) a) (Nat.add (Nat.land (Nat.shiftRight z 952) 87112285931760246646623899502532662132735) b))) (Nat.mul (Nat.add (Nat.land (Nat.shiftRight z 64) d) a) (Nat.add (Nat.land (Nat.shiftRight z 1088) 87112285931760246646623899502532662132735) b))) (Nat.mul (Nat.add (Nat.land (Nat.shiftRight z 72) d) a) (Nat.add (Nat.land (Nat.shiftRight z 1224) 87112285931760246646623899502532662132735) b))) (Nat.mul (Nat.add (Nat.land (Nat.shiftRight z 80) d) a) (Nat.add (Nat.land (Nat.shiftRight z 1360) 87112285931760246646623899502532662132735) b))) (Nat.mul (Nat.add (Nat.land (Nat.shiftRight z 88) d) a) (Nat.add (Nat.land (Nat.shiftRight z 1496) 87112285931760246646623899502532662132735) b))) (Nat.mul (Nat.add (Nat.land (Nat.shiftRight z 96) d) a) (Nat.add (Nat.land (Nat.shiftRight z 1632) 87112285931760246646623899502532662132735) b))) (Nat.mul (Nat.add (Nat.land (Nat.shiftRight z 104) d) a) (Nat.add (Nat.land (Nat.shiftRight z 1768) 87112285931760246646623899502532662132735) b))) (Nat.mul (Nat.add (Nat.land (Nat.shiftRight z 112) d) a) (Nat.add (Nat.land (Nat.shiftRight z 1904) 87112285931760246646623899502532662132735) b))) (Nat.mul (Nat.add (Nat.land (Nat.shiftRight z 120) d) a) (Nat.add (Nat.land (Nat.shiftRight z 2040) 87112285931760246646623899502532662132735) b))) (Nat.mul (Nat.add (Nat.land (Nat.shiftRight z 128) d) a) (Nat.add (Nat.land (Nat.shiftRight z 2176) 87112285931760246646623899502532662132735) b)))

def dots (z : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.mul 35 z)
    (directDots z (ones 136 17) (Nat.mul 7 (ones 136 17)) (Nat.mul 7 (ones 8 17)))) (Nat.mul 889 (ones 8 289))


theorem dots_eq (z : ℕ) : dots z = matrix z := rfl

def checkDegree (d : ℕ) :=
  let w := Nat.mul 4 (ones 5 17)
  Nat.beq (Nat.land d w) w

theorem degree_good {d : ℕ} (h : checkDegree d = true) (i : Vertex) :
    4 ≤ slot 5 d i.val :=
  have eq : d &&& (4 * ones 5 17) = 4 * ones 5 17 := Nat.eq_of_beq_eq_true h
  have e : slot 5 (4 * ones 5 17) i.val = 4 := by
    rw [ones_eq _ _ (by decide),←packSum_const 5 17 4,slot_packSum _ _ _ (fun _ _ => by decide) _ i.isLt]
  have ha : slot 5 (d &&& (4 * ones 5 17)) i.val ≤ slot 5 d i.val := by
    simp only [slot,Nat.land_eq,Nat.shiftRight_eq,Nat.shiftRight_and_distrib]
    rw [Nat.and_assoc,Nat.and_comm _ (mask 5),← Nat.and_assoc]
    exact Nat.and_le_left
  by rwa [eq,e] at ha

theorem all_checked {S : State} (h : checkDegree S.deg = true) : degreeOK S = true :=
  (CAP.Enum.allBelow_iff (fun i => Nat.ble 4 (S.degAt (vertex i))) 17).mpr
    fun i _ => Nat.ble_eq.mpr (degree_good h (vertex i))

end Price

def priceMask (S : State) (k : ℕ) :=
  Price.checkDegree S.deg &&
  frcN (Price.bytes S.M) fun z => frcN (Price.dots z) (Price.check k)

theorem priceMask_ok {S : State} {A : Atlas} {p : Equiv.Perm Vertex} {q : Graph} {k : ℕ}
    (h : TrueAt S A p) (read : Reads A q p) (he : A.Envelope 0)
    (hk : priceMask S k = true) : Excluded q :=
  let ⟨hd,hc⟩ := Bool.and_eq_true_iff.mp hk
  have yes := (force_cost (Price.bytes S.M) Price.dots (Price.check k)).symm.trans hc
  have hm := (Price.dots_eq (Price.bytes S.M)).trans
    (Price.matrix_eq h read (Price.enough h read (Price.all_checked hd)))
  Price.check_ok (k := k) (Price.small70 read he)
    ((congrArg (Price.check k) hm).symm.trans yes)

end T17.Maps.Walk
#print axioms T17.Maps.Walk.priceMask_ok
