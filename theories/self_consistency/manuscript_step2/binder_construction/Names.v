(** Collect the six fresh syntax codes from scoped source fields. *)
From SubstitutionBinders Require Import Ops.
From BinderConstruction Require Geometry Harvest.
From SignedPacket Require Graft.
From PTSrk.SelfConsistency Require Import ArithmeticShiftTotality ArithmeticShiftEnvelopes ArithmeticContextSerialization
 ArithmeticNumericEnvelopes ArithmeticNaturalTotality ArithmeticSerializationBounds ArithmeticModelCarrier
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSourceModelWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Import ArithmeticClauseInvariant.ArithmeticClauseInvariant.
Local Abbreviation rn := rename_term.
Local Abbreviation ext := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation one := (Succ Zero).
Definition width Q:=Add (ArithmeticShiftEnvelopes.limit Q)
 (Add (ArithmeticNumericEnvelopes.head_limit (Succ(Succ Q))) (ArithmeticSerializationBounds.limit Q)).
Lemma width_ren Q f : rn f(width Q)=width(rn f Q).
Proof. unfold width;cbn [rename_term];rewrite ArithmeticShiftEnvelopes.limit_rename,
 ArithmeticNumericEnvelopes.head_limit_rename,ArithmeticSerializationBounds.limit_rename;reflexivity. Qed.
Lemma grow G Q : derives G(Le Q (width Q)).
Proof. eapply transitive;[apply ArithmeticShiftEnvelopes.carrier_bound|apply ArithmeticAdditionCancellation.extend_right]. Qed.
Definition requests (v:nat->term) := [Harvest.depth(Succ(Succ(v 0)));Harvest.shift Zero (v 5);Harvest.shift Zero (v 6);
 Harvest.shift one (v 13);Harvest.shift one (v 14);Harvest.shift one (v 15)].
Definition fill (v a:nat->term) i := match i with
 |3=>a 0|11=>a 1|12=>a 2|16=>a 3|17=>a 4|18=>a 5|_=>v i end.
Lemma depths_ren Q R v f : rename_formula f(Geometry.depths R Q v)=Geometry.depths (rn f R)(rn f Q)(acted f v).
Proof. unfold Geometry.depths,Geometry.all_rows,Geometry.roots;cbn[map fst snd formulas rename_formula];rewrite !fact_rename;reflexivity. Qed.
Theorem collect G Q R T v Z
 (md:derives G(model Q R (Succ Q))) (mid:derives G(model(width Q) T (Succ(width Q))))
 (src:derives G(Geometry.depths R Q v))
 (use:forall J f a,ext G J f -> derives J(Geometry.images (rn f T)(rn f(width Q))(fill(acted f v)a)) ->
   derives J(rename_formula f Z)) : derives G Z.
Proof.
 pose(ct:=ltac:(slot 2 src):derives G(fact R (Succ Q) Context[v 0;v 4])).
 assert(cd:derives G(fact T (Succ(width Q)) Code[v 4])).
 { eapply ArithmeticContextSerialization.context_code;[exact md|exact mid| |exact ct].
   eapply transitive;apply ArithmeticDigitBounds.extend_left. }
 assert(st:forall n k t, derives G(Le k n)->derives G(fact R (Succ Q) Scope[n;t])->
   derives G(Harvest.offer T (width Q)(Harvest.shift k t))).
 { intros n k t le sc. apply Harvest.shift_offer with n.
   eapply ArithmeticShiftTotality.shift_total;[exact md|exact mid|apply ArithmeticAdditionCancellation.extend_right|exact le|exact sc]. }
 eapply (Harvest.collect (requests v) G T (width Q) Z).
 - intros [|[|[|[|[|[|i]]]]]] r eq;cbn [requests nth_error] in eq;try (destruct i;discriminate);inversion eq;subst.
   + apply Harvest.depth_offer,ArithmeticNaturalTotality.natural_total;[exact mid|].
     eapply transitive;[apply ArithmeticNumericEnvelopes.head_monotone;do 2 apply ArithmeticSuccessorDeductions.successor_monotone;
       exact(Graft.field _ _ _ _ _ 0 ct)|].
     eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
   + eapply st;[apply zero|slot 3 src].
   + eapply st;[apply zero|slot 4 src].
   + eapply st;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|slot 7 src].
   + eapply st;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|slot 8 src].
   + eapply st;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|slot 9 src].
 - intros J f a mv hs. eapply (use J f a mv).
   pose proof(mv _ cd) as moved;rewrite fact_rename in moved.
   unfold Geometry.images,Geometry.all_rows,Geometry.names;cbn [map fst snd formulas fill].
   Ltac chosen hs i := exact(hs i _ eq_refl).
   do 7 (apply and_intro;[first[exact moved|chosen hs 0|chosen hs 1|chosen hs 2|chosen hs 3|chosen hs 4|chosen hs 5]|]).
   apply eq_reflexivity.
Qed.
Print Assumptions collect.
Definition levels:=ArithmeticTermTowerBounds.height(width(Var 0)).
Eval vm_compute in levels.
Lemma price G Q: derives G(Le(width Q)(ArithmeticTermTowerBounds.iterate levels Q)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound(width(Var 0)) G (fun _=>Q)Q(fun _=>reflexive G Q)) as h.
 unfold width in h;cbn [subst_term] in h;rewrite ArithmeticShiftEnvelopes.limit_subst,
 ArithmeticNumericEnvelopes.head_limit_subst,ArithmeticSerializationBounds.limit_subst in h;exact h.
Qed.
Print Assumptions price.
