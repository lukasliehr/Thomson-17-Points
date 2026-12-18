import T17.MarkedAllFinite
import T17.MarkedW3000
import T17.MarkedW3010
import T17.MarkedW3020
import T17.MarkedW3030
import T17.MarkedW3040
import T17.MarkedW3050
import T17.MarkedW3100
import T17.MarkedW3110
import T17.MarkedW3120
import T17.MarkedW3130
import T17.MarkedW3140
import T17.MarkedW3150
import T17.MarkedW3200
import T17.MarkedW3210
import T17.MarkedW3220
import T17.MarkedW3230
import T17.MarkedW3240
import T17.MarkedW3250
import T17.MarkedW3300
import T17.MarkedW3310
import T17.MarkedW3320
import T17.MarkedW3330
import T17.MarkedW3340
import T17.MarkedW3350

namespace T17.Anchors.MarkCode.Chart
open T17.Anchors.PlainProof
set_option maxHeartbeats 2000000

private theorem col3_0 (k : Band) (hk : okS 3 k) :
    ∀ e, (e = true → small 3 = false) → Passed 3 0 k e :=
  coverS3 (fun k => ∀ e, (e = true → small 3 = false) → Passed 3 0 k e)
      (fun e => match e with
        | false => fun _ => C3000.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3010.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3020.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3030.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3040.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3050.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      k hk

private theorem col3_1 (k : Band) (hk : okS 3 k) :
    ∀ e, (e = true → small 3 = false) → Passed 3 1 k e :=
  coverS3 (fun k => ∀ e, (e = true → small 3 = false) → Passed 3 1 k e)
      (fun e => match e with
        | false => fun _ => C3100.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3110.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3120.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3130.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3140.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3150.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      k hk

private theorem col3_2 (k : Band) (hk : okS 3 k) :
    ∀ e, (e = true → small 3 = false) → Passed 3 2 k e :=
  coverS3 (fun k => ∀ e, (e = true → small 3 = false) → Passed 3 2 k e)
      (fun e => match e with
        | false => fun _ => C3200.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3210.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3220.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3230.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3240.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3250.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      k hk

private theorem col3_3 (k : Band) (hk : okS 3 k) :
    ∀ e, (e = true → small 3 = false) → Passed 3 3 k e :=
  coverS3 (fun k => ∀ e, (e = true → small 3 = false) → Passed 3 3 k e)
      (fun e => match e with
        | false => fun _ => C3300.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3310.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3320.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3330.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3340.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      (fun e => match e with
        | false => fun _ => C3350.passed
        | true => fun he => False.elim (Bool.false_ne_true ((he rfl).symm.trans (show small 3 = true by decide))))
      k hk

theorem row3 (j k : Band) (hj : okR 3 j) (hk : okS 3 k) :
    ∀ e, (e = true → small 3 = false) → Passed 3 j k e :=
  coverR3 (fun j => ∀ e, (e = true → small 3 = false) → Passed 3 j k e)
    (col3_0 k hk)
    (col3_1 k hk)
    (col3_2 k hk)
    (col3_3 k hk)
    j hj

end T17.Anchors.MarkCode.Chart
