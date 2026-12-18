import T17.MarkedWFormula

/-! Arithmetic of a direct lower enclosure in untransformed unit
variables. The polynomial is already evaluated in Kronecker form, so
the coefficient comparison needs no symbolic expansion. -/
namespace T17.Anchors.MarkCode.Expand
noncomputable section
open CAP CAP.Bernstein T17.Labels T17.Bern T17.Separation.Poly

def floorCheck (P : Params) (W c d : ℕ) (a : Atom W (P.n+1)) : Bool :=
  let B := Nat.mul (Nat.shiftLeft 1 (Nat.sub P.aH 1)) (ones W (cube P.n))
  Nat.ble 1 P.V && Nat.ble 1 W && Nat.ble (cube P.n) (Nat.shiftLeft 1 15) &&
  dataOk P d && Nat.ble a.degree P.n &&
  Nat.blt (Nat.add a.bound (Nat.mul c (Nat.shiftLeft 1 P.aH)))
    (Nat.shiftLeft 1 (Nat.sub W 1)) &&
  UniPos.geTest W (cube P.n) (Nat.add a.x (Nat.mul c B))
    (Nat.add a.y (Nat.mul c (repack P.V W 15 (cube P.n) d)))

theorem floorCheck_sound {P : Params} {W c d : ℕ} {a : Atom W (P.n+1)}
    (h : floorCheck P W c d a = true) : Floor.passes P d c W 15 a.e = true :=
  let ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hc,hd⟩ := Bool.and_eq_true_iff.mp ha
  let ⟨he,hf⟩ := Bool.and_eq_true_iff.mp hc
  have hm : a.degree ≤ P.n := Nat.ble_eq.mp hf
  have hg : degOK (P.n+1) a.e = true := by
    simp only [degOK,Bool.and_eq_true,Nat.blt_eq]
    exact ⟨⟨Nat.lt_succ_of_le ((a.deg 0).trans hm),
      Nat.lt_succ_of_le ((a.deg 1).trans hm)⟩, Nat.lt_succ_of_le ((a.deg 2).trans hm)⟩
  have hu : Nat.blt (Nat.add (magnitude a.e) (Nat.mul c (Nat.shiftLeft 1 P.aH)))
      (Nat.shiftLeft 1 (Nat.sub W 1)) = true :=
    Nat.blt_eq.mpr ((Nat.add_le_add_right a.mag _).trans_lt (Nat.blt_eq.mp hd))
  by
    simp only [Floor.passes, a.eval, Nat.succ_eq_add_one]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨he,hg⟩,hu⟩,hb⟩

theorem point {P : Params} {W d : ℕ} {a : Code W (P.n+1)}
    (h : floorCheck P W (a.den / 2^74) d a.numerator = true)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hd : 0 ≤ pEval P d x y z) : 0 ≤ a.value x y z :=
  div_nonneg ((mul_nonneg (Nat.cast_nonneg _) hd).trans
    (Floor.sound (floorCheck_sound h) hx hy hz)) (Nat.cast_nonneg _)


end
end T17.Anchors.MarkCode.Expand
