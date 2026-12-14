(** A single insertion before a firing must use the observed argument.
    Construct the other three images from scope, then transport the
    dependent substitution and its counted path in the same checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticDomainSyntax
 ArithmeticBinaryConstructors ArithmeticOffsetShiftProgram ArithmeticOffsetShiftNodeView ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetOperations ArithmeticTypingOffsetWitnessView
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticWeakOffsetSetup ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax
 ArithmeticStandardOffsetCarrier ArithmeticStandardOffset ArithmeticStandardChainSyntax ArithmeticOffsetNormalBridge ArithmeticProjectedRawInput
 ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticDevelopedCallerInsertion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose. Local Abbreviation image:=ArithmeticTypingOffsetWitnessView.view.
Local Abbreviation offset:=ArithmeticOffsetShiftProgram.fact. Local Abbreviation pi:=(binary TPi).
Local Abbreviation cfg:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation sp:=ArithmeticTypingOffsetParameters.standards.
Local Abbreviation qr:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation amt:=ArithmeticTypingOffsetParameters.amount.
Local Abbreviation old q op xs:=(fact (ArithmeticTypingOffsetParameters.src_original q)(Succ(ArithmeticTypingOffsetParameters.src_bound q))op xs).
Local Abbreviation sc q n t:=(fact (ArithmeticTypingOffsetParameters.scope_table q)(Succ(ArithmeticTypingOffsetParameters.scope_bound q))Scope[n;t]).
Local Abbreviation out q op xs:=(fact (ArithmeticTypingOffsetParameters.out_original q)(Succ(ArithmeticTypingOffsetParameters.out_bound q))op xs).
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation path:=ArithmeticStandardOffsetSyntax.source.
Local Abbreviation newpath:=ArithmeticStandardOffsetSyntax.output.
Local Ltac lifted m h law := ea_transport m h law.

Definition open_image G W T d k t target (h:derives G(image W T d k t))
 (go:forall J f u,ext G J f->derives J(offset(rn f T)(Succ(rn f W))(rn f k)(rn f d)(rn f t)u)->derives J(rename_formula f target)):derives G target.
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 1 W);[|exact h].
 unfold ArithmeticQuantifierBlocks.raise;eapply(go _ (fun i=>1+i)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here].
Qed.

Definition product_images G W R T d k B s l b target
 (m:derives G(ArithmeticOffsetShiftProgram.model W R(Succ W)T(Succ W)))
 (cod:derives G(image W T d(Succ k)B))(total:derives G(image W T d k s))(prod:derives G(image W T d k(pi l b)))
 (go:forall J f h x y z,ext G J f->
 derives J(offset(rn f T)(Succ(rn f W))(Succ(rn f k))(rn f d)(rn f B)h)->
 derives J(offset(rn f T)(Succ(rn f W))(rn f k)(rn f d)(rn f s)x)->
 derives J(offset(rn f T)(Succ(rn f W))(rn f k)(rn f d)(pi(rn f l)(rn f b))(pi y z))->
 derives J(offset(rn f T)(Succ(rn f W))(rn f k)(rn f d)(rn f l)y)->
 derives J(offset(rn f T)(Succ(rn f W))(Succ(rn f k))(rn f d)(rn f b)z)->derives J(rename_formula f target)):derives G target.
Proof.
 eapply(open_image G W T d(Succ k)B target cod);intros J f h p ch.
 eapply(open_image J(rn f W)(rn f T)(rn f d)(rn f k)(rn f s)_ ltac:(lifted p total ArithmeticTypingOffsetWitnessView.view_rename));intros K g x q xx.
 pose(fg:=fun i=>g(f i));pose(pq:=join _ _ _ _ _ p q).
 eapply(open_image K(rn fg W)(rn fg T)(rn fg d)(rn fg k)(pi(rn fg l)(rn fg b))_).
 { pose proof(pq _ prod)as a;rewrite ArithmeticTypingOffsetWitnessView.view_rename,ArithmeticBinaryConstructors.binary_rename in a;exact a. }
 intros E v V r vv;pose(fgv:=fun i=>v(fg i));pose(all0:=join _ _ _ _ _ pq r).
 rewrite ArithmeticBinaryConstructors.binary_rename in vv;repeat rewrite rename_term_comp in vv.
 pose proof(all0 _ m)as om;rewrite ArithmeticOffsetShiftProgram.model_rename in om.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2(rn fgv W));[|exact(ArithmeticOffsetShiftNodeView.node_view E ArithmeticBinaryConstructors.PiNode _ _ _ _ _ _ _ _ V om vv)].
 unfold ArithmeticQuantifierBlocks.raise;match goal with |- derives (?A::?L) _=>pose(z:=fun i=>2+i);pose(u:=ArithmeticSourceModelWitnesses.under_block 2 E(rn fgv W)A);pose(parts:=here L A)end.
 repeat rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply(go _ _ (rn z(rn v(rn g h)))(rn z(rn v x))(Var 1)(Var 0)(join _ _ _ _ _ all0 u)).
 - pose proof((join _ _ _ _ _ q(join _ _ _ _ _ r u)) _ ch)as a;rewrite ArithmeticOffsetShiftProgram.fact_rename in a;cbn [rename_term] in a;repeat rewrite rename_term_comp in a;repeat rewrite rename_term_comp;exact a.
 - pose proof((join _ _ _ _ _ r u) _ xx)as a;rewrite ArithmeticOffsetShiftProgram.fact_rename in a;cbn [rename_term] in a;repeat rewrite rename_term_comp in a;repeat rewrite rename_term_comp;exact a.
 - pose proof(u _ vv)as a;rewrite ArithmeticOffsetShiftProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename in a;cbn [rename_term] in a;repeat rewrite rename_term_comp in a.
   eapply ArithmeticFactTransport.transport;[|exact a];repeat first[split|apply eq_reflexivity|exact tt|exact(and_left _ _ _ parts)].
 - pose proof(and_left _ _ _ (and_right _ _ _ parts))as a;match type of a with derives _ ?F=>match goal with |-derives _ ?H=>replace H with F;[exact a|unfold offset,ArithmeticClauseFormula.up;repeat rewrite rename_term_comp;reflexivity] end end.
 - pose proof(and_right _ _ _ (and_right _ _ _ parts))as a;match type of a with derives _ ?F=>match goal with |-derives _ ?H=>replace H with F;[exact a|unfold offset,ArithmeticClauseFormula.up;repeat rewrite rename_term_comp;reflexivity] end end.
Qed.

Definition inputs q n k arg cod s l b j arg':=And(cfg q)(And(Le k n)(And(sc q n arg)(And(sc q(Succ n)cod)
 (And(sc q n s)(And(sc q n(pi l b))(And(old q Substitute[Zero;arg;cod;s])(And(path(sp q)n s j(pi l b))(off q k(amt q)arg arg')))))))).
Lemma inputs_ren q n k arg cod s l b j arg' f:rename_formula f(inputs q n k arg cod s l b j arg')=
 inputs(qr f q)(rn f n)(rn f k)(rn f arg)(rn f cod)(rn f s)(rn f l)(rn f b)(rn f j)(rn f arg').
Proof. unfold inputs;cbn[rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,!fact_rename,ArithmeticStandardOffsetSyntax.source_rename,ArithmeticTypingOffsetOrigin.offset_rename;
 cbn [map rename_term];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition carried q n arg' cod' total' l' b' j:=And(out q Substitute[Zero;arg';cod';total'])
 (newpath(sp q)n(amt q)total' j(pi l' b')).
Theorem at_offset G q n k arg cod s l b j arg' target (data:derives G(inputs q n k arg cod s l b j arg'))
 (go:forall J f h x y z,ext G J f->derives J(carried(qr f q)(rn f n)(rn f arg')h x y z(rn f j))->
 derives J(off(qr f q)(Succ(rn f k))(rn f(amt q))(rn f cod)h)->
 derives J(off(qr f q)(rn f k)(rn f(amt q))(rn f s)x)->
 derives J(off(qr f q)(rn f k)(rn f(amt q))(pi(rn f l)(rn f b))(pi y z))->
 derives J(off(qr f q)(rn f k)(rn f(amt q))(rn f l)y)->
 derives J(off(qr f q)(Succ(rn f k))(rn f(amt q))(rn f b)z)->derives J(rename_formula f target)):derives G target.
Proof.
 pose(m:=and_left _ _ _ data);pose(hk:=and_left _ _ _ (and_right _ _ _ data)).
 eapply(product_images G(ArithmeticTypingOffsetParameters.offset_bound q)_(ArithmeticTypingOffsetParameters.offset_table q)(amt q)k cod s l b target (ArithmeticTypingOffsetOperations.offset_model G q m)).
 - eapply ArithmeticTypingOffsetWitnessView.project;eapply(ArithmeticTypingOffsetCarrier.scoped_offset G q(Succ n));[exact m|apply ArithmeticSuccessorDeductions.successor_monotone;exact hk|field data].
 - eapply ArithmeticTypingOffsetWitnessView.project;eapply(ArithmeticTypingOffsetCarrier.scoped_offset G q n);[exact m|exact hk|field data].
 - eapply ArithmeticTypingOffsetWitnessView.project;eapply(ArithmeticTypingOffsetCarrier.scoped_offset G q n);[exact m|exact hk|field data].
 - intros J f h x y z mv ch cx cy dl db. pose(Q:=qr f q);pose proof(mv _ data)as D;rewrite inputs_ren in D;pose(M:=and_left _ _ _ D).
   eapply(go J f h x y z mv);[|exact ch|exact cx|exact cy|exact dl|exact db];apply and_intro.
   + eapply(ArithmeticTypingOffsetOperations.application_substitution J Q(rn f n)(rn f k)(rn f arg)(rn f cod)(rn f s));try exact ch;try exact cx;field D.
   + eapply(ArithmeticStandardOffset.transport J(sp Q)(rn f n)(rn f k)(amt Q)(rn f s)(rn f j)(pi(rn f l)(rn f b)));
     [apply ArithmeticTypingOffsetSetup.standard_conditions;exact M|field D|apply ArithmeticTypingOffsetSetup.amount_capacity;exact M|
      eapply(ArithmeticTypingOffsetModels.scope_input_fact J Q Scope _ M);field D|field D|exact cx|exact cy].
Qed.
End ArithmeticDevelopedCallerInsertion.
Print Assumptions ArithmeticDevelopedCallerInsertion.at_offset.
