From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require RadixOperandCopy RadixOperandOwner RadixJointFinite.
Import ListNotations.
Set Implicit Arguments.

(** Exact costs for the two traversals, in the physical round semantics.
    Count [size] on rule templates, before plugging in the boundary.
    A wire contributes no agents. *)
Local Abbreviation C := RadixOperandCopy.C.
Local Abbreviation O := RadixOperandOwner.C.

Theorem copy_exact {A:Set} x (o:term RadixOperandCopy.symbol A) :
 let a := agents (@RadixOperandForest.drawing A x) in
 let n := 2*a-1 in
 path RadixOperandCopy.pos RadixOperandCopy.table
      (RadixOperandCopy.cloning (RadixOperandPorts.tree x) o) n n
      (RadixOperandCopy.outcome (RadixOperandPorts.tree x) o).
Proof.
 cbn zeta. rewrite <- (RadixOperandCopy.budget x (A:=A)), Nat.add_sub.
 apply RadixBackendWire.physical, RadixOperandCopy.copy.
Qed.

Theorem numbering_exact {A:Set} w i x (o:term RadixOperandOwner.symbol A) :
 let q := RadixOperandTokenSafe.nodes x in
 let n := (2*w+4)*q-1 in
 i+q <= 2^w ->
 path RadixOperandOwner.pos RadixOperandOwner.table
      (RadixOperandOwner.begin w i x o) n n
      (RadixOperandOwner.completed w i x o).
Proof.
 cbn zeta. rewrite <- (RadixOperandOwner.cost w x), Nat.add_sub.
 intro Fits. apply RadixBackendWire.physical, RadixOperandOwner.number_source, Fits.
Qed.

(** Include the payload in the copy traversal. Numbering has already
    handled the payload when it begins visiting children. *)
Definition emitted {S:Set} (r:option (graph@{Set Set Set Set} S nat)) :=
 match r with Some g => size g | None => 0 end.
Definition copy_start s d :=
 emitted (RadixOperandCopy.table
   (RadixOperandCopy.Keep (RadixOperandPorts.Syn s d)) (C RadixOperandCopy.Clone)).
Definition copy_return k :=
 emitted (RadixOperandCopy.table (C RadixOperandCopy.Pair) (C k)).
Definition owner_start s d :=
 emitted (RadixOperandOwner.table
   (O RadixOperandOwner.Digits) (O (RadixOperandOwner.Begin s d))).
Definition owner_return k :=
 emitted (RadixOperandOwner.table (O RadixOperandOwner.Done) (O k)).

(** The old table selected one frame per tag, arity and return index.
    The index ranges over the payload and children for copy, over just
    the children for numbering. Count the new rows on the actual finite
    command catalogs. BitBack belongs to the unchanged bit traversal. *)
Definition old_frames (payload:nat) :=
 length RadixBackendRecord.smalls *
 fold_right Nat.add 0 (map (fun d=>payload + RadixBackendSyntax.width d)
                              RadixJointFinite.degrees).
Definition copy_frames :=
 filter (fun k=>match k with RadixOperandCopy.BitBack _=>false
                | _=>0 <? copy_return k end) RadixJointFinite.copying.
Definition owner_frames :=
 filter (fun k=>0 <? owner_return k) RadixJointFinite.owner.

Theorem return_catalogs :
 old_frames 1 = 1920 /\ old_frames 0 = 1280 /\
 copy_frames = [RadixOperandCopy.CNext; RadixOperandCopy.CLast] /\
 owner_frames = [RadixOperandOwner.ONext; RadixOperandOwner.OLast].
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem template_sizes s d :
 let k:=RadixBackendSyntax.width d in
 copy_start s d = k+4 /\ owner_start s d = k+2 /\
 copy_return RadixOperandCopy.CNext = 1 /\ copy_return RadixOperandCopy.CLast = 1 /\
 owner_return RadixOperandOwner.ONext = 1 /\ owner_return RadixOperandOwner.OLast = 1.
Proof. destruct d; repeat split; reflexivity. Qed.

(** The previous copy loop emitted two agents to start, two for each
    intermediate return and three for the last. The numbering loop
    emitted two agents at each of its k+1 steps, including the leaf case.
    Only the allocation point changes. Child calls and bit steps are
    excluded on both sides. *)
Theorem total_emitted s d :
 let k:=RadixBackendSyntax.width d in
 copy_start s d + k * copy_return RadixOperandCopy.CNext +
   copy_return RadixOperandCopy.CLast = 2+2*k+3 /\
 owner_start s d + Nat.pred k * owner_return RadixOperandOwner.ONext +
   Nat.min 1 k * owner_return RadixOperandOwner.OLast = 2+2*k.
Proof. destruct d; split; reflexivity. Qed.

(** Extra agents allocated so far at a suspended node, after i returns.
    The equal number of interactions consumes the same number of pairs.
    This is a local bound, not an estimate of resident memory. *)
Theorem suspended_node s d i :
 let k:=RadixBackendSyntax.width d in
 (i<=k -> copy_start s d + i * copy_return RadixOperandCopy.CNext =
              2 + 2*i + (k+2-i) /\ k+2-i <= 6) /\
 (i<k -> owner_start s d + i * owner_return RadixOperandOwner.ONext =
              2 + 2*i + (k-i) /\ k-i <= 4).
Proof.
 cbn zeta. destruct (template_sizes s d) as [L [M [P [_ [Q _]]]]].
 rewrite L,M,P,Q. destruct d;cbn [RadixBackendSyntax.width];lia.
Qed.
Print Assumptions copy_exact.
Print Assumptions numbering_exact.
Print Assumptions return_catalogs.
Print Assumptions template_sizes.
Print Assumptions total_emitted.
Print Assumptions suspended_node.
