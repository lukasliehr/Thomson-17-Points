import T17.MarkedAllFinite
import T17.MarkedW5000
import T17.MarkedW5010
import T17.MarkedW5020
import T17.MarkedW5030
import T17.MarkedW5040
import T17.MarkedW5050
import T17.MarkedW5100
import T17.MarkedW5110
import T17.MarkedW5120
import T17.MarkedW5130
import T17.MarkedW5140
import T17.MarkedW5150
import T17.MarkedW5200
import T17.MarkedW5210
import T17.MarkedW5220
import T17.MarkedW5230
import T17.MarkedW5240
import T17.MarkedW5250
import T17.MarkedW5300
import T17.MarkedW5310
import T17.MarkedW5320
import T17.MarkedW5330
import T17.MarkedW5340
import T17.MarkedW5350

namespace T17.Anchors.MarkCode.Chart
open T17.Anchors.PlainProof
set_option maxHeartbeats 2000000

private theorem col5_0 (k : Band) (hk : okS 5 k) :
    ∀ e, (e = true → small 5 = false) → Passed 5 0 k e :=
  coverS5 (fun k => ∀ e, (e = true → small 5 = false) → Passed 5 0 k e)
      (fun e => match e with
        | false => fun _ => C5000.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5010.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5020.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5030.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5040.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5050.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      k hk

private theorem col5_1 (k : Band) (hk : okS 5 k) :
    ∀ e, (e = true → small 5 = false) → Passed 5 1 k e :=
  coverS5 (fun k => ∀ e, (e = true → small 5 = false) → Passed 5 1 k e)
      (fun e => match e with
        | false => fun _ => C5100.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5110.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5120.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5130.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5140.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5150.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      k hk

private theorem col5_2 (k : Band) (hk : okS 5 k) :
    ∀ e, (e = true → small 5 = false) → Passed 5 2 k e :=
  coverS5 (fun k => ∀ e, (e = true → small 5 = false) → Passed 5 2 k e)
      (fun e => match e with
        | false => fun _ => C5200.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5210.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5220.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5230.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5240.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5250.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      k hk

private theorem col5_3 (k : Band) (hk : okS 5 k) :
    ∀ e, (e = true → small 5 = false) → Passed 5 3 k e :=
  coverS5 (fun k => ∀ e, (e = true → small 5 = false) → Passed 5 3 k e)
      (fun e => match e with
        | false => fun _ => C5300.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5310.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5320.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5330.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5340.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      (fun e => match e with
        | false => fun _ => C5350.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 5 = true by decide))))
      k hk

theorem row5 (j k : Band) (hj : okR 5 j) (hk : okS 5 k) :
    ∀ e, (e = true → small 5 = false) → Passed 5 j k e :=
  coverR5 (fun j => ∀ e, (e = true → small 5 = false) → Passed 5 j k e)
    (col5_0 k hk)
    (col5_1 k hk)
    (col5_2 k hk)
    (col5_3 k hk)
    j hj

end T17.Anchors.MarkCode.Chart
