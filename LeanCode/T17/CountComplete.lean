import T17.CountSum
import T17.CountProvedH
import T17.CountProvedV

namespace T17
open Counts Drawing

/-- Section 6.2. The count bounds follow from the two checked polynomial
certificates, for each drawing satisfying the hypotheses of the section. -/
theorem C06 {Y : Config} {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
    {M : Drawing.Map E F} (ha : admissible Y) (hs : stationary Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (h : Contacts Y M)
    (hd : Degrees Y) (K : Fan M) (fac : Facial Y M) : CountTests (stats h hd K) :=
  countTests ha hs hc h hd K fac checkedH checkedV

end T17

#print axioms T17.C06

