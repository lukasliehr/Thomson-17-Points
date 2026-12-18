import T17.RankScheme
import T17.BernBox

/-! Reuse the four sorted triples by relabeling their three vertices. -/
noncomputable section
namespace T17.Rank
open Labels T17.Inner

def span (e : Bool) : Bern.Span := if e then ⟨330,734⟩ else ⟨-1000,330⟩

theorem Side.in_box {x : Side} (h : x.allowed) : (span x.e).contains x.t := by
  cases e : x.e <;> simp [Side.allowed, e, span, Bern.Span.contains] at h ⊢ <;>
    constructor <;> linarith

theorem Side.bonus_symm (x y z : Side) (s : Shares) :
    x.bonus s y z = x.bonus s z y := by rw [Side.bonus, Side.bonus, Nat.add_comm]

namespace Scheme

def proven (D : Scheme) (a b c : Bool) : Prop :=
  ∀ Y : Config, admissible Y → ∀ i j k,
    (span a).contains (gram Y i j) → (span b).contains (gram Y i k) →
    (span c).contains (gram Y j k) →
    0 ≤ D.slack ⟨a,gram Y i j⟩ ⟨b,gram Y i k⟩ ⟨c,gram Y j k⟩

variable {D : Scheme} {a b c : Bool}

theorem swap12 (x y z : Side) : D.slack x y z = D.slack y x z := by
  rw [slack, slack, mixed, mixed, z.bonus_symm x y]
  ring

theorem swap23 (x y z : Side) : D.slack x y z = D.slack x z y := by
  rw [slack, slack, mixed, mixed, x.bonus_symm y z]
  ring

theorem proven.swap12 (h : D.proven a b c) : D.proven b a c :=
  fun Y hy i j k h1 h2 h3 =>
    have e : gram Y k j = gram Y j k := real_inner_comm _ _
    by simpa only [e, Scheme.swap12 (D := D) ⟨a,gram Y i k⟩ ⟨b,gram Y i j⟩]
      using! h Y hy i k j h2 h1 (by rwa [e])

theorem proven.swap23 (h : D.proven a b c) : D.proven a c b :=
  fun Y hy i j k h1 h2 h3 =>
    have e : gram Y j i = gram Y i j := real_inner_comm _ _
    by simpa only [e, Scheme.swap23 (D := D) ⟨a,gram Y i j⟩ ⟨b,gram Y j k⟩]
      using! h Y hy j i k (by rwa [e]) h3 h2

structure Checked (D : Scheme) : Prop where
  zero : D.proven false false false
  one : D.proven false false true
  two : D.proven false true true
  three : D.proven true true true

theorem Checked.all (h : D.Checked) : ∀ a b c, D.proven a b c
  | false,false,false => h.zero
  | false,false,true => h.one
  | false,true,false => h.one.swap23
  | true,false,false => h.one.swap23.swap12
  | false,true,true => h.two
  | true,false,true => h.two.swap12
  | true,true,false => h.two.swap12.swap23
  | true,true,true => h.three

theorem Checked.on_points (h : D.Checked) {Y : Config} {q : ℕ}
    (ha : admissible Y) (hr : contactGraph Y q)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    {i j k : Label} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 ≤ D.slack (side q Y i j) (side q Y i k) (side q Y j k) :=
  h.all _ _ _ Y ha i j k
    (Side.in_box (allowed_of ha hr hc hij)) (Side.in_box (allowed_of ha hr hc hik)) (Side.in_box (allowed_of ha hr hc hjk))

end Scheme
end T17.Rank

