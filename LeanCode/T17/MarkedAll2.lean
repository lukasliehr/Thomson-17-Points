import T17.MarkedAllFinite
import T17.MarkedW2000
import T17.MarkedW2010
import T17.MarkedW2020
import T17.MarkedW2030
import T17.MarkedW2040
import T17.MarkedW2050
import T17.MarkedW2100
import T17.MarkedW2110
import T17.MarkedW2120
import T17.MarkedW2130
import T17.MarkedW2140
import T17.MarkedW2150
import T17.MarkedW2200
import T17.MarkedW2210
import T17.MarkedW2220
import T17.MarkedW2230
import T17.MarkedW2240
import T17.MarkedW2250
import T17.MarkedW2300
import T17.MarkedW2310
import T17.MarkedW2320
import T17.MarkedW2330
import T17.MarkedW2340
import T17.MarkedW2350

namespace T17.Anchors.MarkCode.Chart
open T17.Anchors.PlainProof
set_option maxHeartbeats 2000000

private theorem col2_0 (k : Band) (hk : okS 2 k) :
    ∀ e, (e = true → small 2 = false) → Passed 2 0 k e :=
  coverS2 (fun k => ∀ e, (e = true → small 2 = false) → Passed 2 0 k e)
      (fun e => match e with
        | false => fun _ => C2000.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2010.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2020.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2030.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2040.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2050.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      k hk

private theorem col2_1 (k : Band) (hk : okS 2 k) :
    ∀ e, (e = true → small 2 = false) → Passed 2 1 k e :=
  coverS2 (fun k => ∀ e, (e = true → small 2 = false) → Passed 2 1 k e)
      (fun e => match e with
        | false => fun _ => C2100.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2110.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2120.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2130.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2140.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2150.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      k hk

private theorem col2_2 (k : Band) (hk : okS 2 k) :
    ∀ e, (e = true → small 2 = false) → Passed 2 2 k e :=
  coverS2 (fun k => ∀ e, (e = true → small 2 = false) → Passed 2 2 k e)
      (fun e => match e with
        | false => fun _ => C2200.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2210.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2220.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2230.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2240.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2250.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      k hk

private theorem col2_3 (k : Band) (hk : okS 2 k) :
    ∀ e, (e = true → small 2 = false) → Passed 2 3 k e :=
  coverS2 (fun k => ∀ e, (e = true → small 2 = false) → Passed 2 3 k e)
      (fun e => match e with
        | false => fun _ => C2300.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2310.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2320.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2330.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2340.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      (fun e => match e with
        | false => fun _ => C2350.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 2 = true by decide))))
      k hk

theorem row2 (j k : Band) (hj : okR 2 j) (hk : okS 2 k) :
    ∀ e, (e = true → small 2 = false) → Passed 2 j k e :=
  coverR2 (fun j => ∀ e, (e = true → small 2 = false) → Passed 2 j k e)
    (col2_0 k hk)
    (col2_1 k hk)
    (col2_2 k hk)
    (col2_3 k hk)
    j hj

end T17.Anchors.MarkCode.Chart
