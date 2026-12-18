import T17.ExteriorFit
import T17.Gap
import T17.Labels

/-! The 14 pair types of the stationary comparison.
The input indices have already been converted to the showcase order. -/

namespace T17.Exterior
noncomputable section
open Finset

structure Box where
  lo : ℤ
  hi : ℤ
  cen : ℤ
  old : ℤ
  charge : ℕ

def Box.lower (x : Box) : ℝ := x.lo / 1445000
def Box.upper (x : Box) : ℝ := x.hi / 1445000
def Box.center (x : Box) : ℝ := x.cen / 10^9
def Box.base (x : Box) : ℝ := x.old / 2^40
def Box.penalty (x : Box) : ℝ := x.charge / 2^52

def box (q : Fin 14) : Box :=
  match q.val with
  | 0 => ⟨-1082000,578000,256879067,282441521099,595374613828⟩
  | 1 => ⟨476850,1060630,641341574,705162517989,4291781893057⟩
  | 2 => ⟨-1130279,476850,-244970683,-269348114423,148230656536⟩
  | 3 => ⟨-1445000,50575,-609557599,-670215667900,5413215639⟩
  | 4 => ⟨476850,1060630,609557599,670215667900,2742545578812⟩
  | 5 => ⟨-1130279,476850,-177361971,-195011549440,139780213778⟩
  | 6 => ⟨-1445000,-332350,-792741782,-871628807133,252193066⟩
  | 7 => ⟨-1082000,476850,-136857796,-150476738054,124811222822⟩
  | 8 => ⟨476850,1060630,565758962,622058557237,2208777859026⟩
  | 9 => ⟨-1445000,-332350,-879978729,-967546844731,174043831⟩
  | 10 => ⟨-1082000,578000,309016994,339767778083,1011013058067⟩
  | 11 => ⟨-1082000,476850,0,0,183422554632⟩
  | 12 => ⟨-1445000,50575,-809016994,-889523591971,6913214372⟩
  | _ => ⟨-1445000,-332350,-1000000000,-1099511627776,146088509⟩

def orbit (i j : Fin 17) : Fin 14 :=
  ⟨CAP.slot 4 0xdacca1262112621bbadacc1126211262bbcadac2112621126bbccada6211262112bbaccad2621126211bb11262d87780599543211268d87750599436211278d87950594326211778d89950543126218778d59950431126205995d87783421126505998d87734621129505978d87342621199505778d83412621599508778d34bbbbb4444433333ddbbbbb3333344444dd (i.val*17+j.val) % 14, Nat.mod_lt _ (by decide)⟩

def boxes (Y : Config) : Prop :=
  ∀ i j, i ≠ j → gram Y i j ∈ Set.Icc (box (orbit i j)).lower (box (orbit i j)).upper

def centers (i j : Fin 17) : ℝ := if i = j then 1 else (box (orbit i j)).center

theorem orbit_comm : ∀ i j, orbit j i = orbit i j := by decide +kernel

end
end T17.Exterior

