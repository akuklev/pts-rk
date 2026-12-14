(** An internal seven-field witness for the actual contractum of a selected
    call. The substitution and the stamp copy share its literal lambda body. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticStampCopyProgram
 ArithmeticOccurrenceRouteAlternatives ArithmeticDevelopedSelectedBeta ArithmeticFusedOccurrenceCopyInterface ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedSelectedContractum.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation copied:=ArithmeticStampCopyProgram.copied. Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Definition fields(q:fs) x b price i:=match i with 6=>x|7=>b|8=>price|_=>q i end.
Definition run(q:fs) f l n u a (s:fs):=
 And(Eq f(lam(s 2)(s 3)))(And(Eq l(bind(s 4)(q 8)(s 5)(s 6)))
 (And(seen q n(q 6)(q 7)(s 0)(s 1))
 (And(raw(q 2)(Succ(q 3))Substitute[Zero;s 0;s 3;u])(copied(q 4)(q 5)(s 1)Zero(s 3)(s 6)a)))).
Definition language:ArithmeticOccurrenceRouteAlternatives.language.
Proof.
 refine(ArithmeticOccurrenceRouteAlternatives.Cases(fun _=>7)(fun _=>run)_ _ _ _).
 - intros bit p q f l n u a s z eq env;unfold run,seen,ArithmeticLiftedPassProgram.fact;repeat rewrite eq;
   do 7(match goal with |-context[s ?i]=>rewrite(env i)by lia end);reflexivity.
 - intros;unfold run,seen,bind;cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticCallSyntax.pair_rename,
   ArithmeticLiftedPassProgram.fact_ren,ArithmeticCheckerFacts.fact_rename,ArithmeticStampCopyProgram.copied_rename;reflexivity.
 - intros;unfold run,seen,bind,ArithmeticLiftedPassProgram.fact,copied;cbn[subst_formula];rewrite ArithmeticContextInsertionSyntax.binary_subst,!ArithmeticCallSyntax.pair_subst,!ArithmeticCheckerFacts.fact_subst;reflexivity.
 - intros;unfold run,seen,ArithmeticLiftedPassProgram.fact,copied;repeat first[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_eq|apply bounded_and].
Defined.
Definition contractum q n f x l b u a i:=ArithmeticOccurrenceRouteAlternatives.branch language true(fields q x b i)f l n u a.
Lemma ren q n f x l b u a i z:rename_formula z(contractum q n f x l b u a i)=
 contractum(rr z q)(rn z n)(rn z f)(rn z x)(rn z l)(rn z b)(rn z u)(rn z a)(rn z i).
Proof. unfold contractum;rewrite ArithmeticOccurrenceRouteAlternatives.branch_ren;apply ArithmeticOccurrenceRouteAlternatives.branch_ext;intros [|[|[|[|[|[|[|[|[|j]]]]]]]]];reflexivity. Qed.
Local Ltac equal_fields:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Theorem at_call G p q d n f x l b k u a g h i j
 (model:derives G(ArithmeticRankedRedexCases.model_at p))(row:derives G(ArithmeticRankedRedexCases.entry p Zero d f l g h))
 (read:derives G(ArithmeticFusedOccurrenceCopyInterface.reading p d f l i j))(tab:derives G(ArithmeticLiftedPassConstructors.tables q))
 (edge:derives G(seen q n(app f x)(tag k l b)u a)):derives G(contractum q n f x l b u a i).
Proof.
 eapply(ArithmeticDevelopedSelectedBeta.fire G p q d n f x l b k u a g h i j _ model row read tab edge).
 intros K z s mv bd en ef ex el eb ek eu ea act fn stamp price rd;rewrite ren.
 pose(v:=fun j=>nth j[s 8;s 10;s 7;s 11;s 14;s 16;s 17]Zero).
 assert(bds:forall c,c<7->derives K(Le(v c)(rn z(q 0))))by(intros [|[|[|[|[|[|[|c]]]]]]] lt;try lia;apply bd;vm_compute;lia).
 assert(the_run:derives K(run(fields(rr z q)(rn z x)(rn z b)(rn z i))(rn z f)(rn z l)(rn z n)(rn z u)(rn z a)v)).
 { apply and_intro;[apply symmetry;exact fn|apply and_intro;[|apply and_intro;[|apply and_intro]]].
   - eapply transitivity;[apply symmetry;exact stamp|];unfold bind;apply ArithmeticCallCongruence.pair_equal;[apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact price]|apply eq_reflexivity].
   - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ act))];equal_fields.
   - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ act)))];equal_fields.
   - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ act)))];equal_fields. }
 pose(got:=ArithmeticOccurrenceRouteAlternatives.pack language K true(fields(rr z q)(rn z x)(rn z b)(rn z i))(rn z f)(rn z l)(rn z n)(rn z u)(rn z a)v bds the_run).
 eapply or_elim;[exact got|apply here|apply here].
Qed.
End ArithmeticDevelopedSelectedContractum.
Print Assumptions ArithmeticDevelopedSelectedContractum.at_call.
