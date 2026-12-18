import T17.AngleTree00
import T17.AngleTree01
import T17.AngleTree02
import T17.AngleTree03
import T17.AngleTree04
import T17.AngleTree05
import T17.AngleTree06
import T17.AngleTree07
import T17.AngleTree08
import T17.AngleTree09
import T17.AngleTree10
import T17.AngleTree11
import T17.AngleTree12
import T17.AngleTree13
import T17.AngleTree14
import T17.AngleTree15
import T17.AngleTree16
import T17.AngleTree17
import T17.AngleTree18
import T17.AngleTree19
import T17.AngleTree20
import T17.AngleTree21

namespace T17.Angle.Star

def fork0 : Plan := .sp 355 proposal2 proposal3

theorem join0 : fork0.ok ⟨330,380⟩ ⟨405,430⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨verify2, verify3⟩

def fork1 : Plan := .sq 405 proposal1 fork0

theorem join1 : fork1.ok ⟨330,380⟩ ⟨380,430⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨verify1, join0⟩

def fork2 : Plan := .sp 380 fork1 proposal4

theorem join2 : fork2.ok ⟨330,430⟩ ⟨380,430⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨join1, verify4⟩

def fork3 : Plan := .sq 380 proposal0 fork2

theorem join3 : fork3.ok ⟨330,430⟩ ⟨330,430⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨verify0, join2⟩

def fork4 : Plan := .sp 430 fork3 proposal5

theorem join4 : fork4.ok ⟨330,530⟩ ⟨330,430⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨join3, verify5⟩

def fork5 : Plan := .sp 355 proposal6 proposal7

theorem join5 : fork5.ok ⟨330,380⟩ ⟨430,455⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨verify6, verify7⟩

def fork6 : Plan := .sq 455 fork5 proposal8

theorem join6 : fork6.ok ⟨330,380⟩ ⟨430,480⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨join5, verify8⟩

def fork7 : Plan := .sp 405 proposal9 proposal10

theorem join7 : fork7.ok ⟨380,430⟩ ⟨430,455⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨verify9, verify10⟩

def fork8 : Plan := .sq 455 fork7 proposal11

theorem join8 : fork8.ok ⟨380,430⟩ ⟨430,480⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨join7, verify11⟩

def fork9 : Plan := .sp 380 fork6 fork8

theorem join9 : fork9.ok ⟨330,430⟩ ⟨430,480⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨join6, join8⟩

def fork10 : Plan := .sq 480 fork9 proposal12

theorem join10 : fork10.ok ⟨330,430⟩ ⟨430,530⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨join9, verify12⟩

def fork11 : Plan := .sq 455 proposal13 proposal14

theorem join11 : fork11.ok ⟨430,480⟩ ⟨430,480⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨verify13, verify14⟩

def fork12 : Plan := .sp 480 fork11 proposal15

theorem join12 : fork12.ok ⟨430,530⟩ ⟨430,480⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨join11, verify15⟩

def fork13 : Plan := .sq 480 fork12 proposal16

theorem join13 : fork13.ok ⟨430,530⟩ ⟨430,530⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨join12, verify16⟩

def fork14 : Plan := .sp 430 fork10 fork13

theorem join14 : fork14.ok ⟨330,530⟩ ⟨430,530⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨join10, join13⟩

def fork15 : Plan := .sq 430 fork4 fork14

theorem join15 : fork15.ok ⟨330,530⟩ ⟨330,530⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨join4, join14⟩

def fork16 : Plan := .sp 530 fork15 proposal17

theorem join16 : fork16.ok ⟨330,734⟩ ⟨330,530⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨join15, verify17⟩

def fork17 : Plan := .sq 630 proposal18 proposal19

theorem join17 : fork17.ok ⟨330,530⟩ ⟨530,734⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨verify18, verify19⟩

def fork18 : Plan := .sq 630 proposal20 proposal21

theorem join18 : fork18.ok ⟨530,734⟩ ⟨530,734⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨verify20, verify21⟩

def fork19 : Plan := .sp 530 fork17 fork18

theorem join19 : fork19.ok ⟨330,734⟩ ⟨530,734⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨join17, join18⟩

def fork20 : Plan := .sq 530 fork16 fork19

theorem join20 : fork20.ok ⟨330,734⟩ ⟨330,734⟩ = true :=
  Bool.and_eq_true_iff.mpr ⟨join16, join19⟩

theorem star_checked : ∃ d : Plan, d.ok base base = true := ⟨fork20, join20⟩
end T17.Angle.Star

#print axioms T17.Angle.Star.star_checked
