import T17.CountTax
import T17.CountSumWitness
import T17.CountSumOrder

/-! Four typed boxes cover the two structural comparisons.
The polynomial identity and the Gram determinant check have independent proofs. -/
noncomputable section
namespace T17.Counts.Code
open Rank Rank.Fraction CAP.Bernstein

def mh : Constants :=
  ⟨87770750951512,36929802831384,-18464901415692,0,-1107894084941521,
   3900,750,5500,250⟩
def mv : Constants :=
  ⟨87759759727127,31074822611396,0,-3107482261140,-792407976590607,
   3500,3500,3500,3500⟩

theorem bh : Bind mh dataH := by
  constructor <;> norm_num [mh, dataH]
theorem bv : Bind mv dataV := by
  constructor <;> norm_num [mv, dataV]

theorem chartH : ChartOK dataH := by
  intro e; cases e <;> exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem chartV : ChartOK dataV := by
  intro e; cases e <;> exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

def expr (D : Data) (M : Constants) (a b c : Bool) : Fraction :=
  slack D ⟨a,0⟩ ⟨b,1⟩ ⟨c,2⟩ M

def bindOK (r : Fraction) (P : Params) (data scale : ℕ) : Bool :=
  let g := Nat.gcd r.den scale
  r.liftOk P data (r.den/g) (scale/g)

def sorted (D : Data) (a b c : Bool) : Prop :=
  ∀ x y z, (span a).contains x → (span b).contains y → (span c).contains z →
    0 ≤ Bern.det x y z → 0 ≤ D.slack ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩

theorem sorted_of_check {D : Data} {M : Constants} {a b c : Bool}
    (hchart : ChartOK D) (hb : Bind M D)
    {P : Params} {X Y d : ℕ}
    (hc : Bern.ConeOK P Y d (span a) (span b) (span c))
    (hs : Bern.Sign P X Y) (heat : bindOK (expr D M a b c) P X d = true) :
    sorted D a b c :=
  fun x y z h1 h2 h3 hd =>
    let ⟨h0,wa,wb,wc,hok⟩ := hc
    let ⟨hx,ex⟩ := Bern.Span.param wa h1
    let ⟨hy,ey⟩ := Bern.Span.param wb h2
    let ⟨hz,ez⟩ := Bern.Span.param wc h3
    have hpos := hs _ _ _ hx hy hz
      (Bern.negDet_le h0 hok (by rw [ex,ey,ez]; exact hd))
    have e := lift_sound _ _ _ (a := expr D M a b c) (c := (expr D M a b c).den /
      Nat.gcd (expr D M a b c).den d) (d := d / Nat.gcd (expr D M a b c).den d) heat hpos
    by
      rw [expr, slack_val _ _ _ _ _ _ _ _ hchart hb] at e
      simpa [Input.point,chart,ex,ey,ez] using e

theorem combine {D : Data} (h₀ : sorted D false false false)
    (h₁ : sorted D false false true) (h₂ : sorted D false true true)
    (h₃ : sorted D true true true) : D.Checked :=
  have h : ∀ a b c : Bool, a.toNat ≤ b.toNat → b.toNat ≤ c.toNat → sorted D a b c
    | false, false, false, _, _ => h₀
    | false, false, true, _, _ => h₁
    | false, true, true, _, _ => h₂
    | true, true, true, _, _ => h₃
    | true, false, _, hp, _ => False.elim ((by decide : ¬ (true.toNat ≤ false.toNat)) hp)
    | _, true, false, _, hp => False.elim ((by decide : ¬ (true.toNat ≤ false.toNat)) hp)
  D.checked_of_ordered fun x y z ha hb hx hy hz =>
    h x.e y.e z.e ha hb x.t y.t z.t (Side.in_box hx) (Side.in_box hy) (Side.in_box hz)

end T17.Counts.Code

