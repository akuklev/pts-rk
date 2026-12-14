(** The two physical lookup clauses suffice for the literal universal. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticCallArguments ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptArithmeticTyping Require HeadFacts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row Q R op xs:=(fact R(Succ Q)op xs).
Local Abbreviation ext:=(binary GExtend).
From ManuscriptFaithfulDispatch Require Introduce Split.

Definition leaf G Q R H W P V K dn C A D E:=forall J f,mv G J f->forall p,
 derives J(Split.formed(rn f Q)(rn f R)(rn f H)(rn f dn)(rn f C)(rn f A)p)->
 Split.newest J(rn f Q)(rn f R)(rn f C)(rn f A)(p 0)(p 1)->
 derives J(Faithful.output(rn f W)(rn f P)(rn f V)(rn f K)(rn f D)(rn f E)Zero(p 4)(p 6)).
Definition step G Q R H W P V K dn C A D E:=forall J f,mv G J f->forall p k X,
 derives J(Split.formed(rn f Q)(rn f R)(rn f H)(rn f dn)(rn f C)(rn f A)p)->
 Split.predecessor J(rn f Q)(rn f R)(rn f C)(rn f A)(p 0)(p 1)k X->
 derives J(Faithful.output(rn f W)(rn f P)(rn f V)(rn f K)(rn f D)(rn f E)(Succ k)(p 4)(p 6)).

Theorem extend G Q R H W P V K dn C A D E (raw:derives G(model Q R(Succ Q)))
 (zero:leaf G Q R H W P V K dn C A D E)(succ:step G Q R H W P V K dn C A D E):
 derives G(Faithful.faithful Q R H W P V K dn(ext C A)D E).
Proof.
 apply Introduce.put;intros J f mf p _ offered.
 rewrite ArithmeticBinaryConstructors.binary_rename in offered.
 pose proof(mf _ raw)as src;rewrite model_rename in src.
 eapply(Split.input _ _ _ _ _ _ _ _ _ src offered).
 - intros I g mg b saved newest;rewrite Introduce.output_ren.
   repeat rewrite ArithmeticEquality.rename_term_comp in newest;
   repeat rewrite ArithmeticEquality.rename_term_comp in saved;repeat rewrite ArithmeticEquality.rename_term_comp.
   pose(eq:=fst(fst newest)).
   eapply Introduce.same_index;[exact(ArithmeticEquality.symmetry _ _ _ eq)|].
   eapply(zero I (fun i=>g(f i)) _ b saved newest).
   Unshelve. intros L proof;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply mg,mf,proof.
 - intros I g mg b k X saved prev;rewrite Introduce.output_ren.
   repeat rewrite ArithmeticEquality.rename_term_comp in prev;
   repeat rewrite ArithmeticEquality.rename_term_comp in saved;repeat rewrite ArithmeticEquality.rename_term_comp.
   pose(eq:=fst(fst(fst(fst(fst prev))))).
   eapply Introduce.same_index;[exact(ArithmeticEquality.symmetry _ _ _ eq)|].
   eapply(succ I (fun i=>g(f i)) _ b k X saved prev).
   Unshelve. intros L proof;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply mg,mf,proof.
Qed.
Print Assumptions extend.
