import T17.LinksData
import T17.LabelsChecks

namespace T17.Links
open T17.Labels CAP.Enum
noncomputable section

def neighbors (s : Nat) (z : Vertex) :=
  (List.finRange 17).filter (augmented s z)

def common (s : Nat) (i j : Vertex) :=
  (neighbors s i).filter (augmented s j)

def Fan.atPos (f : Fan) (k : Fin 6) : Vertex := applyCode f.cycle (vertex k.val)

def Fan.inc (f : Fan) (k : Fin 3) :=
  if k.val == 0 then f.first else if k.val == 1 then f.second else f.third

def Fan.start (f : Fan) (k : Fin 3) := f.atPos ⟨k.val,by omega⟩
def Fan.finish (f : Fan) (k : Fin 3) := f.atPos ⟨k.val+3,by omega⟩
def Fan.left (f : Fan) (k : Fin 3) := if f.start k < f.finish k then f.start k else f.finish k
def Fan.right (f : Fan) (k : Fin 3) := if f.start k < f.finish k then f.finish k else f.start k

def consecutive (i j : Fin 6) : Bool :=
  (((i.val + 1) % 6) == j.val) || (((j.val + 1) % 6) == i.val)

/-- Index of an unordered pair in the 136 chord coordinates, lexicographic
with the smaller vertex first. This differs from graph6 bit order. -/
def pairIndex (i j : Vertex) : Nat :=
  let x := min i.val j.val
  let y := max i.val j.val
  (33 - x) * x / 2 + (y - x - 1)

def spokeSpan (s : Nat) (z i : Vertex) := if edge s z i then 1 else 0

def incidenceOK (s : Nat) (f : Fan) (k : Fin 3) : Bool :=
  let i := f.left k
  let j := f.right k
  let z := f.center
  let a := f.inc k
  (a.leftCoord.val == pairIndex z i) &&
  ((a.rightCoord.val == pairIndex z j) &&
  ((a.oppCoord.val == pairIndex i j) &&
  ((a.leftSpan == spokeSpan s z i) &&
  ((a.rightSpan == spokeSpan s z j) &&
  ((a.oppSpan == 2) &&
  ((common s i j == [z]) &&
  ((!augmented s i j) &&
  ((augmented s z i && !(common s z i).isEmpty) &&
   (augmented s z j && !(common s z j).isEmpty)))))))))

def fanOK (r : Row) (f : Fan) : Bool :=
  ((neighbors r.additions f.center).length == 6) &&
  ((allV fun i => augmented r.additions f.center i ==
    (List.finRange 6).any (fun k => f.atPos k == i)) &&
  ((allList (fun i => allList (fun j =>
    ((f.atPos i == f.atPos j) == (i == j)) &&
    (augmented r.additions (f.atPos i) (f.atPos j) == consecutive i j)) (List.finRange 6))
    (List.finRange 6)) &&
   allList (incidenceOK r.additions f) (List.finRange 3)))

def complete (r : Row) : Bool :=
  allV fun z => if (neighbors r.additions z).length == 6 then
    fans.any (fun f => (f.graph == r.graph) && (f.center == z))
  else true

def sound (r : Row) : Bool :=
  allList (fun f => if f.graph == r.graph then fanOK r f else true) fans

def incidences := fans.flatMap (fun f => [f.first, f.second, f.third])

def typeCount (a b : Nat) :=
  (incidences.filter (fun x => (x.leftSpan == a) && (x.rightSpan == b) && (x.oppSpan == 2))).length

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem complete_checked : allList complete targets = true := by decide +kernel

theorem sound_checked : allList sound targets = true := by decide +kernel

theorem bound_checked :
    allList (fun f => targets.any (fun r => r.graph == f.graph)) fans = true := by
  decide +kernel

theorem counts : fans.length = 115 ∧ (fans.map fun f => (f.graph,f.center)).Nodup ∧
    incidences.length = 345 ∧ typeCount 0 0 = 230 ∧ typeCount 0 1 = 68 ∧
    typeCount 1 0 = 26 ∧ typeCount 1 1 = 21 := by decide +kernel

end
end T17.Links

