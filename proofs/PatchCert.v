(** * Patch certification, toy example (Rocq version)

    Machine-checked companion to the demo at [certify.html]. It states the
    same model and theorems as [PatchCert.lean].

    The function [lookup] reads a 200-entry table using an index [num] taken
    from a file and forgets to check it. Five candidate patches all stop the
    known crash input. The theorems below state what each patch does on every
    input in the domain.

    Check with Rocq 9.0 (standard library only):

        rocq compile PatchCert.v

    This is a toy. The model is written by hand and is not extracted from
    C code. Certifying real patches is the research project, not this file. *)

From Stdlib Require Import NArith Lia List Bool.
Open Scope N_scope.

(** ** The two programs and the contract *)

(** What a call can do. The first two outcomes are memory-safety violations. *)
Inductive Out : Type :=
  | ReadPastTable      (* xref[num] is out of bounds *)
  | WritePastBuffer    (* seen[count] is out of bounds *)
  | ErrEmpty
  | ErrRange
  | Value (n : N).

Definition violates (o : Out) : bool :=
  match o with
  | ReadPastTable | WritePastBuffer => true
  | _ => false
  end.

Definition out_eqb (a b : Out) : bool :=
  match a, b with
  | ReadPastTable, ReadPastTable => true
  | WritePastBuffer, WritePastBuffer => true
  | ErrEmpty, ErrEmpty => true
  | ErrRange, ErrRange => true
  | Value x, Value y => x =? y
  | _, _ => false
  end.

(** The input domain: both inputs are bytes. *)
Definition D (num count : N) : Prop := num < 256 /\ count < 256.

(** The vulnerable function. *)
Definition original (num count : N) : Out :=
  if 200 <=? num then ReadPastTable
  else if count =? 0 then ErrEmpty
  else Value (num * 16 + count).

(** Patch A, off by one: [if (num > XREF_SIZE) return ERR_RANGE;] *)
Definition patchA (num count : N) : Out :=
  if 200 <? num then ErrRange else original num count.

(** Patch B, exact bound: [if (num >= XREF_SIZE) return ERR_RANGE;] *)
Definition patchB (num count : N) : Out :=
  if 200 <=? num then ErrRange else original num count.

(** Patch C, merged check: [if (num >= XREF_SIZE || count == 0) return ERR_RANGE;] *)
Definition patchC (num count : N) : Out :=
  if (200 <=? num) || (count =? 0) then ErrRange else original num count.

(** Patch D, adds a cache: the right check, then [seen[count] = 1;] with [seen[240]]. *)
Definition patchD (num count : N) : Out :=
  if 200 <=? num then ErrRange
  else if 240 <=? count then WritePastBuffer
  else original num count.

(** Patch E, reject all: [return ERR_RANGE;] *)
Definition patchE (num count : N) : Out := ErrRange.

(** ** Headline theorems *)

(** Removal. Under Patch B no input in the domain violates memory safety. *)
Theorem patchB_removes : forall num count, D num count ->
  violates (patchB num count) = false.
Proof.
  intros num count _. unfold patchB, original.
  destruct (200 <=? num); [reflexivity|].
  destruct (count =? 0); reflexivity.
Qed.

(** Preservation. On every input where the original was safe, Patch B
    returns exactly what the original returned. *)
Theorem patchB_preserves : forall num count, D num count ->
  violates (original num count) = false ->
  patchB num count = original num count.
Proof.
  intros num count _. unfold patchB, original.
  destruct (200 <=? num); [discriminate|]. reflexivity.
Qed.

(** Patch A is incomplete, and the inputs it leaves vulnerable are exactly
    those with [num = 200]. *)
Theorem patchA_remaining : forall num count, D num count ->
  (violates (patchA num count) = true <-> num = 200).
Proof.
  intros num count _. unfold patchA, original.
  destruct (200 <? num) eqn:H1; destruct (200 <=? num) eqn:H2; simpl.
  - apply N.ltb_lt in H1. split; [discriminate | lia].
  - apply N.ltb_lt in H1. apply N.leb_gt in H2. lia.
  - apply N.ltb_ge in H1. apply N.leb_le in H2. split; [lia | reflexivity].
  - apply N.leb_gt in H2. destruct (count =? 0); simpl; split; try discriminate; lia.
Qed.

(** The claim a faulty analysis would make about Patch A is false. *)
Theorem patchA_not_complete :
  ~ (forall num count, D num count -> violates (patchA num count) = false).
Proof.
  intro H. specialize (H 200 0). unfold D in H.
  assert (violates (patchA 200 0) = false) by (apply H; lia).
  vm_compute in H0. discriminate.
Qed.

(** ** Certified counts *)

(** The five classes PatchAnalyzer sorts inputs into. *)
Inductive Class : Type := Removed | Remaining | Introduced | Divergent | Equivalent.

Definition classify (p : N -> N -> Out) (num count : N) : Class :=
  let a := original num count in
  let b := p num count in
  if violates a then (if violates b then Remaining else Removed)
  else if violates b then Introduced
  else if out_eqb a b then Equivalent else Divergent.

(** Counts of removed, remaining, introduced, divergent and equivalent inputs. *)
Record Tally : Type := mkTally
  { removed : N; remaining : N; introduced : N; divergent : N; equivalent : N }.

Definition add (t : Tally) (c : Class) : Tally :=
  match c with
  | Removed => mkTally (removed t + 1) (remaining t) (introduced t) (divergent t) (equivalent t)
  | Remaining => mkTally (removed t) (remaining t + 1) (introduced t) (divergent t) (equivalent t)
  | Introduced => mkTally (removed t) (remaining t) (introduced t + 1) (divergent t) (equivalent t)
  | Divergent => mkTally (removed t) (remaining t) (introduced t) (divergent t + 1) (equivalent t)
  | Equivalent => mkTally (removed t) (remaining t) (introduced t) (divergent t) (equivalent t + 1)
  end.

(** The bytes 0 to 255. *)
Definition bytes : list N := map N.of_nat (seq 0 256).

(** Sorts every input in the domain into its class and counts each class. *)
Definition tally (p : N -> N -> Out) : Tally :=
  fold_left (fun t num =>
    fold_left (fun t count => add t (classify p num count)) bytes t)
    bytes (mkTally 0 0 0 0 0).

Theorem patchA_counts : tally patchA = mkTally 14080 256 0 0 51200.
Proof. vm_compute. reflexivity. Qed.
Theorem patchB_counts : tally patchB = mkTally 14336 0 0 0 51200.
Proof. vm_compute. reflexivity. Qed.
Theorem patchC_counts : tally patchC = mkTally 14336 0 0 200 51000.
Proof. vm_compute. reflexivity. Qed.
Theorem patchD_counts : tally patchD = mkTally 14336 0 3200 0 48000.
Proof. vm_compute. reflexivity. Qed.
Theorem patchE_counts : tally patchE = mkTally 14336 0 0 51200 0.
Proof. vm_compute. reflexivity. Qed.

(** ** Assumptions each result depends on *)

Print Assumptions patchB_removes.
Print Assumptions patchB_preserves.
Print Assumptions patchA_remaining.
Print Assumptions patchA_not_complete.
Print Assumptions patchA_counts.
Print Assumptions patchB_counts.
Print Assumptions patchC_counts.
Print Assumptions patchD_counts.
Print Assumptions patchE_counts.
