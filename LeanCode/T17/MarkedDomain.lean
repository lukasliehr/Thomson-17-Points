import T17.MarkedRational
import T17.OrdinaryFitData
import T17.MarkedPolarData

/-! Marked Gram domains, complete and closed, in units of 10⁻¹⁰. -/
noncomputable section
namespace T17.Anchors.MarkCode
open T17.Anchors.Local T17.Anchors.PlainProof
open T17.Labels.Many T17.Separation

abbrev Case := Fin 10
def firstID : Case → Fin 11 := ![0,1,2,3,4,5,6,8,10,10]
def nextID : Case → Fin 11 := ![1,2,3,4,5,6,7,9,10,10]

def anchor (i : Case) : Band := if i.val < 7 then 2 else if i.val = 7 then 4 else 3
def lowT : Case → ℤ := ![-230,-220,-210,-200,-190,-180,-170,550,250,250]
def highT : Case → ℤ := ![-220,-210,-200,-190,-180,-170,-140,560,295,295]

def small (i : Case) : Bool := i.val < 8
def unique (i : Case) : Bool := i.val == 9

def leftR (i : Case) : ℤ := if unique i then 3300000000 else -10000000000
def rightR (i : Case) : ℤ := if unique i then 7340000001 else 3300000000
def top : ℤ := 7340000001

def xlow (i : Case) (j : Band) := max (leftR i) (endpoint j.castSucc)
def xhigh (i : Case) (j : Band) := min (rightR i) (endpoint j.succ)
def ylow (i : Case) (k : Band) := max (leftR i) (endpoint k.castSucc)
def yhigh (k : Band) := endpoint k.succ

def okR (i : Case) (j : Band) := xlow i j < xhigh i j
def okS (i : Case) (k : Band) := ylow i k < yhigh k

theorem charts :
    ∀ i : Case,
    (row (firstID i)).lo ≤ lowT i ∧ highT i ≤ (row (firstID i)).hi ∧
    lowT i ≤ highT i ∧ (row (nextID i)).lo ≤ lowT i ∧ highT i ≤ (row (nextID i)).hi ∧
    endpoint (anchor i).castSucc ≤ lowT i * 10^7 ∧ highT i * 10^7 ≤ endpoint (anchor i).succ ∧
    lowT i < highT i := by decide +kernel

theorem bands_ok : ∀ (i : Case) (j : Band),
    (xlow i j < xhigh i j ∨ xhigh i j < xlow i j) ∧
    (ylow i j < yhigh j ∨ yhigh j < ylow i j) := by decide +kernel

theorem endpoints_covered (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ (top:ℝ)/10^10) :
    ∃ i : Band, t ∈ Set.Icc (left i) (right i) :=
  have h₀ : left 0 ≤ t := (show left 0 = -1 by norm_num [left,show endpoint 0 = -10000000000 by decide]).le.trans hl
  have h₅ : t ≤ right 5 := hu.trans_eq (by norm_num [right,endpoint,top,Fin.succ])
  have mid : ∀ (i j : Band), i.val+1 = j.val → right i = left j :=
    fun _ _ e => congrArg (fun k => (endpoint k : ℝ)/10^10) (Fin.ext e)
  (le_total t (right 0)).elim (fun h => ⟨0,h₀,h⟩) fun h₁ =>
  (le_total t (right 1)).elim (fun h => ⟨1,(mid 0 1 rfl).ge.trans h₁,h⟩) fun h₂ =>
  (le_total t (right 2)).elim (fun h => ⟨2,(mid 1 2 rfl).ge.trans h₂,h⟩) fun h₃ =>
  (le_total t (right 3)).elim (fun h => ⟨3,(mid 2 3 rfl).ge.trans h₃,h⟩) fun h₄ =>
  (le_total t (right 4)).elim (fun h => ⟨4,(mid 3 4 rfl).ge.trans h₄,h⟩) fun h =>
  ⟨5,(mid 4 5 rfl).ge.trans h,h₅⟩

structure Geom (i : Case) (j k : Band) (t r s : ℝ) : Prop where
  hx : okR i j
  hy : okS i k
  ht : (lowT i : ℝ)/1000 ≤ t ∧ t ≤ (highT i : ℝ)/1000
  hr : (xlow i j : ℝ)/10^10 ≤ r ∧ r ≤ (xhigh i j : ℝ)/10^10
  hs : (ylow i k : ℝ)/10^10 ≤ s ∧ s ≤ (yhigh k : ℝ)/10^10
  hd : 0 ≤ Δ t r s

def Domain (i : Case) (t r s : ℝ) : Prop :=
  (lowT i:ℝ)/1000 ≤ t ∧ t ≤ (highT i:ℝ)/1000 ∧
  (leftR i:ℝ)/10^10 ≤ r ∧ r ≤ (rightR i:ℝ)/10^10 ∧
  (leftR i:ℝ)/10^10 ≤ s ∧ s ≤ (top:ℝ)/10^10 ∧
  0 ≤ Δ t r s

variable {i : Case} {j k : Band} {t r s : ℝ}

theorem Domain.cell (g : Domain i t r s) : ∃ j k, Geom i j k t r s :=
  have l : -1 ≤ (leftR i : ℝ)/10^10 := by
    unfold leftR
    split <;> norm_num
  have u : (rightR i : ℝ)/10^10 ≤ (top:ℝ)/10^10 := by
    unfold rightR
    split <;> norm_num [top]
  let ⟨j,hj⟩ := endpoints_covered r (l.trans g.2.2.1) (g.2.2.2.1.trans u)
  let ⟨k,hk⟩ := endpoints_covered s (l.trans g.2.2.2.2.1) g.2.2.2.2.2.1
  have hr : (xlow i j : ℝ)/10^10 ≤ r ∧ r ≤ (xhigh i j : ℝ)/10^10 := by
    simp only [xlow,xhigh,Int.cast_max,Int.cast_min,← min_div_div_right (by norm_num : (0:ℝ) ≤ 10^10),
      ← max_div_div_right (by norm_num : (0:ℝ) ≤ 10^10),max_le_iff,le_min_iff]
    exact ⟨⟨g.2.2.1,hj.1⟩,g.2.2.2.1,hj.2⟩
  have hs : (ylow i k : ℝ)/10^10 ≤ s ∧ s ≤ (yhigh k : ℝ)/10^10 := by
    simp only [ylow,Int.cast_max,← max_div_div_right (by norm_num : (0:ℝ) ≤ 10^10),max_le_iff]
    exact ⟨⟨g.2.2.2.2.1,hk.1⟩,hk.2⟩
  have cmp {p q : ℤ} (e : (p:ℝ)/10^10 ≤ (q:ℝ)/10^10) : ¬ q < p :=
    (Int.cast_le.mp ((div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 10^10)).mp e)).not_gt
  ⟨j,k, ((bands_ok _ _).1.resolve_right (cmp (hr.1.trans hr.2))),
    (bands_ok _ _).2.resolve_right (cmp (hs.1.trans hs.2)),
    ⟨g.1,g.2.1⟩,hr,hs,g.2.2.2.2.2.2⟩

end T17.Anchors.MarkCode
