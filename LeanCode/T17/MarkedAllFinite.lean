import T17.MarkedDomain

/-! Finite coverage of all admissible chart pairs. Independent of the
polynomial checker and of the contents of the certificates. -/
namespace T17.Anchors.MarkCode.Chart
open T17.Anchors.PlainProof

theorem allCases (p : Case → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (h4 : p 4)
    (h5 : p 5)
    (h6 : p 6)
    (h7 : p 7)
    (h8 : p 8)
    (h9 : p 9)
    (i : Case) : p i := by
  fin_cases i <;> assumption

theorem coverR0 (p : Band → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (a : Band) (ha : okR 0 a) : p a := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 0 4) ha)
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 0 5) ha)

theorem coverS0 (p : Band → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (h4 : p 4)
    (h5 : p 5)
    (a : Band) (ha : okS 0 a) : p a := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem coverR1 (p : Band → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (a : Band) (ha : okR 1 a) : p a := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 1 4) ha)
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 1 5) ha)

theorem coverS1 (p : Band → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (h4 : p 4)
    (h5 : p 5)
    (a : Band) (ha : okS 1 a) : p a := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem coverR2 (p : Band → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (a : Band) (ha : okR 2 a) : p a := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 2 4) ha)
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 2 5) ha)

theorem coverS2 (p : Band → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (h4 : p 4)
    (h5 : p 5)
    (a : Band) (ha : okS 2 a) : p a := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem coverR3 (p : Band → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (a : Band) (ha : okR 3 a) : p a := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 3 4) ha)
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 3 5) ha)

theorem coverS3 (p : Band → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (h4 : p 4)
    (h5 : p 5)
    (a : Band) (ha : okS 3 a) : p a := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem coverR4 (p : Band → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (a : Band) (ha : okR 4 a) : p a := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 4 4) ha)
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 4 5) ha)

theorem coverS4 (p : Band → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (h4 : p 4)
    (h5 : p 5)
    (a : Band) (ha : okS 4 a) : p a := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem coverR5 (p : Band → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (a : Band) (ha : okR 5 a) : p a := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 5 4) ha)
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 5 5) ha)

theorem coverS5 (p : Band → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (h4 : p 4)
    (h5 : p 5)
    (a : Band) (ha : okS 5 a) : p a := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem coverR6 (p : Band → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (a : Band) (ha : okR 6 a) : p a := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 6 4) ha)
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 6 5) ha)

theorem coverS6 (p : Band → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (h4 : p 4)
    (h5 : p 5)
    (a : Band) (ha : okS 6 a) : p a := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem coverR7 (p : Band → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (a : Band) (ha : okR 7 a) : p a := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 7 4) ha)
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 7 5) ha)

theorem coverS7 (p : Band → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (h4 : p 4)
    (h5 : p 5)
    (a : Band) (ha : okS 7 a) : p a := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem coverR8 (p : Band → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (a : Band) (ha : okR 8 a) : p a := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 8 4) ha)
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 8 5) ha)

theorem coverS8 (p : Band → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (h4 : p 4)
    (h5 : p 5)
    (a : Band) (ha : okS 8 a) : p a := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem coverR9 (p : Band → Prop)
    (h3 : p 3)
    (h4 : p 4)
    (h5 : p 5)
    (a : Band) (ha : okR 9 a) : p a := by
  fin_cases a
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 9 0) ha)
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 9 1) ha)
  · exact False.elim ((by unfold okR; decide +kernel : ¬ okR 9 2) ha)
  · exact h3
  · exact h4
  · exact h5

theorem coverS9 (p : Band → Prop)
    (h3 : p 3)
    (h4 : p 4)
    (h5 : p 5)
    (a : Band) (ha : okS 9 a) : p a := by
  fin_cases a
  · exact False.elim ((by unfold okS; decide +kernel : ¬ okS 9 0) ha)
  · exact False.elim ((by unfold okS; decide +kernel : ¬ okS 9 1) ha)
  · exact False.elim ((by unfold okS; decide +kernel : ¬ okS 9 2) ha)
  · exact h3
  · exact h4
  · exact h5

end T17.Anchors.MarkCode.Chart
