import T17.MarkedAllFinite
import T17.MarkedW7000
import T17.MarkedW7010
import T17.MarkedW7020
import T17.MarkedW7030
import T17.MarkedW7040
import T17.MarkedW7050
import T17.MarkedW7100
import T17.MarkedW7110
import T17.MarkedW7120
import T17.MarkedW7130
import T17.MarkedW7140
import T17.MarkedW7150
import T17.MarkedW7200
import T17.MarkedW7210
import T17.MarkedW7220
import T17.MarkedW7230
import T17.MarkedW7240
import T17.MarkedW7250
import T17.MarkedW7300
import T17.MarkedW7310
import T17.MarkedW7320
import T17.MarkedW7330
import T17.MarkedW7340
import T17.MarkedW7350

namespace T17.Anchors.MarkCode.Chart
open T17.Anchors.PlainProof
set_option maxHeartbeats 2000000

private theorem col7_0 (k : Band) (hk : okS 7 k) :
    ∀ e, (e = true → small 7 = false) → Passed 7 0 k e :=
  coverS7 (fun k => ∀ e, (e = true → small 7 = false) → Passed 7 0 k e)
      (fun e => match e with
        | false => fun _ => C7000.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7010.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7020.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7030.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7040.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7050.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      k hk

private theorem col7_1 (k : Band) (hk : okS 7 k) :
    ∀ e, (e = true → small 7 = false) → Passed 7 1 k e :=
  coverS7 (fun k => ∀ e, (e = true → small 7 = false) → Passed 7 1 k e)
      (fun e => match e with
        | false => fun _ => C7100.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7110.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7120.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7130.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7140.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7150.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      k hk

private theorem col7_2 (k : Band) (hk : okS 7 k) :
    ∀ e, (e = true → small 7 = false) → Passed 7 2 k e :=
  coverS7 (fun k => ∀ e, (e = true → small 7 = false) → Passed 7 2 k e)
      (fun e => match e with
        | false => fun _ => C7200.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7210.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7220.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7230.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7240.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7250.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      k hk

private theorem col7_3 (k : Band) (hk : okS 7 k) :
    ∀ e, (e = true → small 7 = false) → Passed 7 3 k e :=
  coverS7 (fun k => ∀ e, (e = true → small 7 = false) → Passed 7 3 k e)
      (fun e => match e with
        | false => fun _ => C7300.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7310.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7320.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7330.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7340.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      (fun e => match e with
        | false => fun _ => C7350.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 7 = true by decide))))
      k hk

theorem row7 (j k : Band) (hj : okR 7 j) (hk : okS 7 k) :
    ∀ e, (e = true → small 7 = false) → Passed 7 j k e :=
  coverR7 (fun j => ∀ e, (e = true → small 7 = false) → Passed 7 j k e)
    (col7_0 k hk)
    (col7_1 k hk)
    (col7_2 k hk)
    (col7_3 k hk)
    j hj

end T17.Anchors.MarkCode.Chart
