import T17.OrdinaryCover

namespace T17.Anchors.PlainProof

theorem upto0 (f : Band → Prop)
    (h0 : f 0)
    (i : Band) : i ≤ 0 → f i := by
  intro h
  fin_cases i <;> first | assumption | exact absurd h (by decide)

theorem upto1 (f : Band → Prop)
    (h0 : f 0)
    (h1 : f 1)
    (i : Band) : i ≤ 1 → f i := by
  intro h
  fin_cases i <;> first | assumption | exact absurd h (by decide)

theorem upto2 (f : Band → Prop)
    (h0 : f 0)
    (h1 : f 1)
    (h2 : f 2)
    (i : Band) : i ≤ 2 → f i := by
  intro h
  fin_cases i <;> first | assumption | exact absurd h (by decide)

theorem upto3 (f : Band → Prop)
    (h0 : f 0)
    (h1 : f 1)
    (h2 : f 2)
    (h3 : f 3)
    (i : Band) : i ≤ 3 → f i := by
  intro h
  fin_cases i <;> first | assumption | exact absurd h (by decide)

theorem upto4 (f : Band → Prop)
    (h0 : f 0)
    (h1 : f 1)
    (h2 : f 2)
    (h3 : f 3)
    (h4 : f 4)
    (i : Band) : i ≤ 4 → f i := by
  intro h
  fin_cases i <;> first | assumption | exact absurd h (by decide)

theorem upto5 (f : Band → Prop)
    (h0 : f 0)
    (h1 : f 1)
    (h2 : f 2)
    (h3 : f 3)
    (h4 : f 4)
    (h5 : f 5)
    (i : Band) : i ≤ 5 → f i := by
  intro h
  fin_cases i <;> assumption

end T17.Anchors.PlainProof
