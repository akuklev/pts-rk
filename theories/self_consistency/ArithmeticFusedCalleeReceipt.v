(** Keep the two witnesses of a physical substitution/readback inside the
    radius of that call, including when its checker has a larger carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFusedPaidReadReturn
 ArithmeticFusedPaidFiringRead ArithmeticProjectedRawInput ArithmeticNeutralClassifierReadback ArithmeticBoundedClauseSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticSourceModelWitnesses.
Module ArithmeticFusedCalleeReceipt.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation rn:=rename_term. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation pair M:=(ArithmeticNeutralClassifierReadback.pair(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)).
Local Abbreviation receipt M:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Opaque iterate.

Definition priced M w n a t u:=exists_block 2 w
 (ArithmeticNeutralClassifierReadback.pair(up 2(syntax_bound M))(up 2(syntax_table M))(up 2(normal_bound M))(up 2(normal_table M))(up 2 n)(up 2 a)(up 2 t)(up 2 u)(Var 1)(Var 0)).
Lemma priced_ren M w n a t u f:rename_formula f(priced M w n a t u)=priced(rename_parameters f M)(rn f w)(rn f n)(rn f a)(rn f t)(rn f u).
Proof. unfold priced;rewrite ArithmeticBoundedClauseSyntax.block_rename,ArithmeticNeutralClassifierReadback.pair_ren.
 rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma pack G M w n a t u z d (zb:derives G(Le z w))(db:derives G(Le d w))(rd:derives G(pair M n a t u z d)):derives G(priced M w n a t u).
Proof.
 eapply(ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>d|_=>z end)).
 - intros [|[|i]] lt0;first[exact db|exact zb|lia].
 - rewrite ArithmeticNeutralClassifierReadback.pair_sub.
   rewrite !ArithmeticLocalAssignments.assign_up;exact rd.
Qed.
Lemma open_pair G M w n a t u X (r:derives G(priced M w n a t u))
 (go:forall J f z d,mv G J f->derives J(Le z(rn f w))->derives J(Le d(rn f w))->
 derives J(pair(rename_parameters f M)(rn f n)(rn f a)(rn f t)(rn f u)z d)->derives J(rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact r];unfold raise.
 match goal with |-derives (?A::?B) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G w A);pose(p:=here B A)end.
 eapply(go _ _ (Var 1)(Var 0)m);[apply under,ArithmeticClauseAssignments.variable_bound;lia|apply under,ArithmeticClauseAssignments.variable_bound;lia|exact p].
Qed.
Lemma forget G M w n a t u (r:derives G(priced M w n a t u)):derives G(receipt M n a t u).
Proof.
 eapply(open_pair _ _ _ _ _ _ _ _ r);intros J f z d m zb db rd;rewrite ArithmeticNeutralClassifierReadback.receipt_ren.
 eapply ArithmeticNeutralClassifierReadback.close;[exact(and_left _ _ _ rd)|exact(and_right _ _ _ rd)].
Qed.

Lemma physical G M v n a t u (mm:derives G(conditions M))(sa:sc G n a)(st:sc G(Succ n)t)
 (nb:derives G(Le n v))(ab:derives G(Le a(iterate 650 v)))(tb:derives G(Le t v))(sb:derives G(Le(iterate 1264 v)(syntax_bound M))):
 ArithmeticFusedPaidFiringRead.use_pair G M n a t u(iterate 1100 v)(priced M(iterate 1100 v)n a t u).
Proof.
 intros J f z d m price rd;rewrite priced_ren,iterate_rename;rewrite iterate_rename in price.
 pose proof(m _ mm)as mm1;rewrite conditions_rename in mm1. pose(M1:=rename_parameters f M).
 pose proof(m _ ab)as small;cbn[rename_formula]in small;rewrite iterate_rename in small.
 pose proof(m _ sb)as room;cbn[rename_formula]in room;rewrite iterate_rename in room.
 pose(top:=increasing 650 J(rn f v)).
 pose(raw:=ArithmeticFusedPaidReadReturn.raw_at J (syntax_bound M1)(syntax_table M1)M1(iterate 650(rn f v))(rn f n)(rn f a)(rn f t)z
 (original_model _ _ mm1)mm1 (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m st)
 (transitive _ _ _ _ (m _ nb)top)small(transitive _ _ _ _ (m _ tb)top)
 ltac:(rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 1264);lia|exact room])(and_left _ _ _ rd)).
 apply(pack _ _ _ _ _ _ _ z d);[|exact price|exact rd];eapply transitive;[exact(and_left _ _ _ raw)|rewrite <-iterate_add;apply height_monotone;lia].
Qed.
End ArithmeticFusedCalleeReceipt.
Print Assumptions ArithmeticFusedCalleeReceipt.physical.
