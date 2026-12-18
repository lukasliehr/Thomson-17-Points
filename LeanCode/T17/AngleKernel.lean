import T17.AngleData

/-! Integer certificate format for the continuous inequalities in Section 13.
Cells contain radial products in milli-units. Cosines are scaled by 10⁸.
An upper bound for the final product is in micro-units. -/
namespace T17.Angle.Star

open CAP.Enum

structure Cell where
  lo : Int
  hi : Int

def base : Cell := ⟨330,734⟩
def S : Int := 100000000
def J : Int := 1000000

def C (z : Int) : Prop := -S ≤ z ∧ z ≤ S
def V (p q : Int) : Int := (J-p^2)*(J-q^2)

/-- Sign-aware comparison n ≤ z √d. -/
def Radical (n z d : Int) : Prop :=
  (0 ≤ z ∧ (n ≤ 0 ∨ n^2 ≤ z^2*d)) ∨ (z ≤ 0 ∧ n ≤ 0 ∧ z^2*d ≤ n^2)

def Corner (p q c z : Int) := Radical ((1000*c-p*q)*S) z (V p q)

def Ang (P Q : Cell) (c z : Int) : Prop :=
  330 ≤ P.lo ∧ P.hi ≤ 734 ∧ 330 ≤ Q.lo ∧ Q.hi ≤ 734 ∧
  C z ∧ Corner P.lo Q.lo c z ∧
  (z ≤ 0 ∨ (Corner P.lo Q.hi c z ∧ Corner P.hi Q.lo c z ∧ Corner P.hi Q.hi c z))

def Plus (x y z : Int) : Prop :=
  C z ∧ Radical (x*y-z*S) 1 ((S^2-x^2)*(S^2-y^2))

def Final (P Q : Cell) (z t : Int) : Prop :=
  P.hi ≤ 734 ∧ Q.hi ≤ 734 ∧ z ≤ 0 ∧
  Radical ((P.hi*Q.hi-t)*S) (-z) (V P.hi Q.hi)

instance (x : Int) : Decidable (C x) :=
  inferInstanceAs (Decidable (-S ≤ x ∧ x ≤ S))
instance (n z d : Int) : Decidable (Radical n z d) :=
  inferInstanceAs (Decidable ((0 ≤ z ∧ (n ≤ 0 ∨ n^2 ≤ z^2*d)) ∨
    (z ≤ 0 ∧ n ≤ 0 ∧ z^2*d ≤ n^2)))
instance (p q c z : Int) : Decidable (Corner p q c z) :=
  inferInstanceAs (Decidable (Radical ((1000*c-p*q)*S) z (V p q)))
instance (P Q : Cell) (c z : Int) : Decidable (Ang P Q c z) :=
  inferInstanceAs (Decidable (330 ≤ P.lo ∧ P.hi ≤ 734 ∧ 330 ≤ Q.lo ∧ Q.hi ≤ 734 ∧
    C z ∧ Corner P.lo Q.lo c z ∧
    (z ≤ 0 ∨ (Corner P.lo Q.hi c z ∧ Corner P.hi Q.lo c z ∧ Corner P.hi Q.hi c z))))
instance (x y z : Int) : Decidable (Plus x y z) :=
  inferInstanceAs (Decidable (C z ∧ Radical (x*y-z*S) 1 ((S^2-x^2)*(S^2-y^2))))
instance (P Q : Cell) (z t : Int) : Decidable (Final P Q z t) :=
  inferInstanceAs (Decidable (P.hi ≤ 734 ∧ Q.hi ≤ 734 ∧ z ≤ 0 ∧
    Radical ((P.hi*Q.hi-t)*S) (-z) (V P.hi Q.hi)))

inductive Sector where
  | su (m : Int) (l r : Sector)
  | sv (m : Int) (l r : Sector)
  | left (x y z : Int)
  | right (x y z : Int)
  | three (x y z h w : Int)

noncomputable def Sector.ok (P Q : Cell) (t : Int) (s : Sector) (U V : Cell) : Bool :=
  match s with
  | .su m l r => l.ok P Q t ⟨U.lo,m⟩ V && r.ok P Q t ⟨m,U.hi⟩ V
  | .sv m l r => l.ok P Q t U ⟨V.lo,m⟩ && r.ok P Q t U ⟨m,V.hi⟩
  | .left x y z => decide (Ang P V 330 x ∧ Ang V Q 734 y ∧ Plus x y z ∧ Final P Q z t)
  | .right x y z => decide (Ang Q U 330 x ∧ Ang U P 734 y ∧ Plus x y z ∧ Final P Q z t)
  | .three x y z h w =>
    decide (Ang P U 734 x ∧ Ang U V 734 y ∧ Ang V Q 734 z ∧
      Plus x y h ∧ Plus h z w ∧ Final P Q w t)

def LawOK (P Q : Cell) (t : Int) (e : Bound) : Prop :=
  (330 < P.lo ∧ (e.capX : Int) ≤ 1000*P.lo) ∨
  (330 < Q.lo ∧ (e.capY : Int) ≤ 1000*Q.lo) ∨
  t ≤ (e.k : Int)*P.lo + (e.l : Int)*Q.lo + e.bias

instance (P Q : Cell) (t : Int) (e : Bound) : Decidable (LawOK P Q t e) :=
  inferInstanceAs (Decidable ((330 < P.lo ∧ (e.capX : Int) ≤ 1000*P.lo) ∨
    (330 < Q.lo ∧ (e.capY : Int) ≤ 1000*Q.lo) ∨
    t ≤ (e.k : Int)*P.lo + (e.l : Int)*Q.lo + e.bias))

inductive Plan where
  | sp (m : Int) (l r : Plan)
  | sq (m : Int) (l r : Plan)
  | bound (t : Int) (s : Sector)
  | void

noncomputable def Plan.ok (d : Plan) (P Q : Cell) : Bool :=
  match d with
  | .sp m l r => l.ok ⟨P.lo,m⟩ Q && r.ok ⟨m,P.hi⟩ Q
  | .sq m l r => l.ok P ⟨Q.lo,m⟩ && r.ok P ⟨m,Q.hi⟩
  | .bound t s =>
    allBelow (fun w => decide (LawOK P Q t (law w))) 78 && s.ok P Q t base base
  | .void => decide (330 < P.lo ∧ Q.hi ≤ P.lo)

end T17.Angle.Star
