import T17.AngleSector
import T17.AngleTrees
import T17.AngleLaws
import CAP.Enum.Sound

/-! C12. All simultaneous upper bounds for a star with three successive
gaps on a shorter azimuthal arc. The two spoke coordinates are ordered
only to reduce the size of the subdivision. -/
namespace T17.Angle.Star
open CAP.Enum
noncomputable section
variable {p q u v α β γ : ℝ} {P Q : Cell} {t : ℤ} {e : Bound}

theorem law_last {w : ℕ} (hw : ¬w < 78) : law w = law 77 := by
  simp (disch := omega) only [law, Nat.blt_eq, if_neg]

def Limit (p q s : ℝ) (e : Bound) : Prop :=
  1000*p ≤ e.capX → 1000*q ≤ e.capY → s ≤ e.k*p + e.l*q + e.bias

theorem LawOK.sound (h : LawOK P Q t e) (ip : Inside P p) (iq : Inside Q q)
    {s : ℝ} (hs : s ≤ t) : Limit p q s e :=
  fun hp hq =>
    have hx : ¬(330 < P.lo ∧ (e.capX : ℤ) ≤ 1000 * P.lo) :=
      fun bad =>
        have z : (e.capX : ℝ) ≤ 1000 * (P.lo : ℝ) := by exact_mod_cast bad.2
        by linarith only [z, ip.strict bad.1, hp]
    have hy : ¬(330 < Q.lo ∧ (e.capY : ℤ) ≤ 1000 * Q.lo) :=
      fun bad =>
        have z : (e.capY : ℝ) ≤ 1000 * (Q.lo : ℝ) := by exact_mod_cast bad.2
        by linarith only [z, iq.strict bad.1, hq]
    have hz := (h.resolve_left hx).resolve_left hy
    have hh : (t:ℝ) ≤ (e.k:ℝ)*P.lo + (e.l:ℝ)*Q.lo + e.bias := by exact_mod_cast hz
    hs.trans (hh.trans (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left ip.low (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left iq.low (Nat.cast_nonneg _))) _))

theorem Plan.sound (g : Arc p q u v α β γ) (horder : p ≤ q) :
    ∀ d : Plan, ∀ P Q, Inside P p → Inside Q q → d.ok P Q = true →
    ∀ w : ℕ, w < 78 → Limit p q (pair p q (α+β+γ)) (law w) :=
  Plan.rec (motive := fun d => ∀ P Q, Inside P p → Inside Q q → d.ok P Q = true →
    ∀ w : ℕ, w < 78 → Limit p q (pair p q (α+β+γ)) (law w))
    (fun m _ _ il ir _ _ ip iq ho =>
      let ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ho
      (ip.split m).elim (fun h => il _ _ h iq hl) (fun h => ir _ _ h iq hr))
    (fun m _ _ il ir _ _ ip iq ho =>
      let ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ho
      (iq.split m).elim (fun h => il _ _ ip h hl) (fun h => ir _ _ ip h hr))
    (fun t s P Q ip iq ho w hw =>
      let ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp ho
      have lawOK : LawOK P Q t (law w) := of_decide_eq_true ((allBelow_iff _ _).mp h0 w hw)
      lawOK.sound ip iq (Sector.sound g ip iq s _ _ (Inside.base_mem g.hu) (Inside.base_mem g.hv) h1))
    (fun P Q ip iq ho =>
      let ⟨h₁,h₂⟩ := of_decide_eq_true ho
      have hh : (Q.hi : ℝ) ≤ P.lo := by exact_mod_cast h₂
      False.elim ((ip.strict h₁).not_ge (horder.trans (iq.high.trans hh))))

theorem Arc.limit (g : Arc p q u v α β γ) (hpq : p ≤ q) (w : ℕ) :
    Limit p q (pair p q (α+β+γ)) (law w) :=
  let ⟨d,hd⟩ := star_checked
  have h := Plan.sound g hpq d base base (Inside.base_mem g.hp) (Inside.base_mem g.hq) hd
  if hw : w < 78 then h w hw else (law_last hw).symm ▸ h 77 (by decide)

theorem Arc.reverse (g : Arc p q u v α β γ) :
    Arc q p v u γ β α :=
  ⟨g.hq,g.hp,g.hv,g.hu,g.hc,g.hb,g.ha,by linarith only [g.hpi],
    (pair_swap _ _ _).trans_le g.vq, (pair_swap _ _ _).trans_le g.uv,
    (pair_swap _ _ _).trans_le g.pu,by simpa only [add_comm γ β] using g.qu,
    by simpa only [add_comm β α] using g.pv⟩

theorem Arc.ordered (g : Arc p q u v α β γ) (w : ℕ) :
    Limit (min p q) (max p q) (pair p q (α+β+γ)) (law w) :=
  (le_total p q).elim
    (fun h => by simpa only [min_eq_left h, max_eq_right h] using g.limit h w)
    (fun h => by simpa only [min_eq_right h, max_eq_left h, pair_swap q p,
      show γ+β+α = α+β+γ by ring] using g.reverse.limit h w)

/-- C12. All 78 constant and affine comparison rows, including both orders of the radii. -/
theorem simultaneous {s : ℝ} (g : Arc (1000*p) (1000*q) u v α β γ)
    (he : 1000000*s = pair (1000*p) (1000*q) (α+β+γ)) :
    admissibleStar p q s :=
  fun w hx hy =>
    have hm : min (1000*p) (1000*q) = 1000 * min p q :=
      (mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1000)).symm
    have hM : max (1000*p) (1000*q) = 1000 * max p q :=
      (mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1000)).symm
    have h := g.ordered w
    have hl : Limit (1000 * min p q) (1000 * max p q) (1000000*s) (law w) :=
      by simpa only [hm,hM,he] using h
    have hu := hl (by linarith only [hx]) (by linarith only [hy])
    by linarith only [hu]

end
end T17.Angle.Star

#print axioms T17.Angle.Star.simultaneous

