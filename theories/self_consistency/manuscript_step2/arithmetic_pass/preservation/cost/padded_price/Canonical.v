(** The entering digit also supplies the ticket parameter. The threshold
    depends only on the unpadded example and its original installation bills. *)
From Stdlib Require Import List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticNumeralDeductions ArithmeticStructuralCallBounds.
From ManuscriptWeakHead Require Import ScopedEvaluation.
From ManuscriptArithmeticTyping Require SixCode TypingProgram.
From ManuscriptHigherApplication Require Realized HigherApplication PhysicalPass BudgetShift.
From ManuscriptPassLabels Require Quotation.
From ManuscriptPassJoins Require CertificateJoin.
From ManuscriptPassCertificateCost Require Composition.
From ManuscriptHitPrice Require TraceAllowance.
From ManuscriptPaddedHit Require Site Padding Allocation.
From ManuscriptPaddedPrice Require Envelope.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G x y := (derives G(Le x y)).
Definition fixed := [Site.old;Site.clean;Site.T;Site.t;Site.s;Site.h;Site.op;Site.body;
 unary ERefl Site.t;numeral 32;SixCode.type_context empty;SixCode.grade_context empty;
 Realized.six_budget;HigherApplication.budget;PhysicalPass.budget PhysicalPass.stages;Site.raw_width].
Definition threshold := Padding.val (Quotation.sum fixed).
Lemma fixed_closed:BudgetShift.closed(Quotation.sum fixed).
Proof.
 apply BudgetShift.sum;unfold fixed;repeat apply Forall_cons;try apply Forall_nil.
 - apply BudgetShift.certificate.
 - apply BudgetShift.certificate.
 - apply BudgetShift.lit.
 - apply BudgetShift.lit.
 - apply BudgetShift.lit.
 - apply BudgetShift.lit.
 - apply BudgetShift.certificate.
 - apply BudgetShift.certificate.
 - apply BudgetShift.unary0,BudgetShift.lit.
 - apply BudgetShift.num.
 - apply BudgetShift.type_context.
 - apply BudgetShift.grade_context.
 - exact BudgetShift.six.
 - exact BudgetShift.labels.
 - exact BudgetShift.passes.
 - exact(BudgetShift.plus _ _ BudgetShift.raw (BudgetShift.num _)).
Qed.
Lemma paid G B i (h:threshold<=B):le G(nth i fixed Zero)(numeral B).
Proof. eapply transitive;[apply Quotation.inside|].
 pose proof(Padding.quote G(Quotation.sum fixed))as q;rewrite(Site.ground _ fixed_closed)in q.
 eapply left_equality;[apply symmetry;exact q|apply ArithmeticNumeralDeductions.order,h].
Qed.
Lemma address G w op xs (small:le G(numeral(opcode_number op))w)(end0:le G(atom GEmpty)w)
 (each:forall i,le G(nth i xs Zero)w)(arity:length xs<=7):
 le G(invoke op xs)(it 384 w).
Proof.
 apply (Envelope.cells G (it 336 w)).
 - eapply transitive;[exact small|apply ArithmeticTermTowerBounds.increasing].
 - assert(sub:le G(tuple_term xs)(codes xs)).
   { clear each arity;induction xs;[apply zero|apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|assumption]]. }
   eapply transitive;[exact sub|]. eapply transitive;[exact(Envelope.lists G w xs end0 each)|apply ArithmeticTermTowerBounds.height_monotone;lia].
Qed.
Lemma summed G xs w (each:forall i,le G(nth i xs Zero)w):le G(Quotation.sum xs)(it (2*length xs) w).
Proof.
 induction xs as [|x xs ih];[apply zero|].
 replace (2*length(x::xs))with(2+2*length xs) by(cbn [length];lia).
 rewrite ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.sum_bound.
 - eapply transitive;[exact(each 0)|apply ArithmeticTermTowerBounds.increasing].
 - apply ih;intro i;exact(each(S i)).
Qed.
Local Opaque Padding.depth Site.old_depth Padding.proof Padding.price Site.old Site.clean Site.t Site.T Site.h Site.s Site.op Site.body.
Theorem fits G B (above:threshold<=B):le G(Site.middle B)(TraceAllowance.middle(numeral B)).
Proof.
 pose(v:=numeral B);pose(k:=Site.old_depth B).
 pose(f:=fun i=>paid G B i above).
 pose(up:=fun j i=>transitive _ _ _ _ (f i)(ArithmeticTermTowerBounds.increasing j G v)).
 assert(num:forall i j,i<=32->le G(numeral i)(it j v)).
 { intros i j h;eapply transitive;[|exact(up j 9)];apply ArithmeticNumeralDeductions.order,h. }
 assert(d:le G(numeral k)(it 32 v)).
 { pose proof(Padding.quote G (TraceAllowance.allowance v Site.old))as q.
   change (TraceAllowance.allowance v Site.old) with (TraceAllowance.allowance (numeral B) Site.old) in q.
   rewrite(Site.allowance_closed B)in q; eapply left_equality;[exact q|].
   exact(Composition.width G v Site.old v (reflexive _ _)(f 0)). }
 pose(sp:=Envelope.spine_width G k Site.t (it 32 v)(num 18 32 ltac:(clear;lia))(up 32 8)d(num 8 32 ltac:(clear;lia))).
 pose(fee:=Envelope.signed_width G k Zero Site.t(it 32 v)d(zero _ _)(up 32 3)(up 32 9)(up 32 8)).
 assert(key:le G(Site.q B)(it 279 v)).
 { unfold Site.q,Padding.key,CertificateJoin.conversion_code,TypingProgram.node,unary.
   rewrite (ArithmeticTermTowerBounds.iterate_add 48 231 v : it 279 v = _).
   refine (Envelope.cells G (it 231 v) (atom CConversion) (codes [Site.T;Site.T;Site.clean;Padding.proof k Site.t]) (num 25 231 ltac:(clear;lia)) _).
   refine (Envelope.lists G (it 39 v)[Site.T;Site.T;Site.clean;Padding.proof k Site.t](num 26 39 ltac:(clear;lia)) _).
   intros [|[|[|[|i]]]];[exact(up 39 2)|exact(up 39 2)|exact(up 39 1)|exact sp|destruct i;apply zero]. }
 pose(tag:=num 26 279 ltac:(clear;lia)).
 pose(xs:=[Zero;SixCode.type_context empty;SixCode.grade_context empty;Site.q B;Site.s;Site.T;numeral 1]).
 assert(ty:le G(invoke Rule xs)(it 663 v)).
 { refine(address G(it 279 v) Rule xs (num 8 279 ltac:(clear;lia))tag _ ltac:(change (7<=7);lia)).
   intros [|[|[|[|[|[|[|i]]]]]]];[apply zero|exact(up 279 10)|exact(up 279 11)|exact key|exact(up 279 4)|exact(up 279 2)|exact(num 1 279 ltac:(clear;lia))|destruct i;apply zero]. }
 assert(lab:le G(CertificateJoin.label_address(Site.q B)Site.h)(it 663 v)).
 { refine(address G(it 279 v) Tree [Site.q B;Site.h](num 10 279 ltac:(clear;lia))tag _ ltac:(cbn;lia)).
   intros [|[|i]];[exact key|exact(up 279 5)|destruct i;apply zero]. }
 assert(all:forall i,le G(nth i (Site.bills B)Zero)(it 663 v)).
 { intros [|[|[|[|[|[|[|[|[|i]]]]]]]]];
   [exact(up 663 12)|exact(up 663 13)|exact(up 663 14)| |exact ty|exact lab|exact(up 663 6)|exact(up 663 7)| |destruct i;apply zero].
   - exact(transitive _ _ _ _ fee(ArithmeticTermTowerBounds.height_monotone 490 663 ltac:(clear;lia) G v)).
   - exact(transitive _ _ _ _ key(ArithmeticTermTowerBounds.height_monotone 279 663 ltac:(clear;lia) G v)). }
 exact(transitive _ _ _ _ (summed G (Site.bills B)(it 663 v)all)
   (ArithmeticTermTowerBounds.height_monotone 681 2080 ltac:(clear;lia) G v)).
Qed.
Print Assumptions fits.
Theorem allocated B (above:threshold<=B):
 derives [] (Allocation.allocated B (TraceAllowance.middle(numeral B))).
Proof. apply Allocation.at_board,fits,above. Qed.
Print Assumptions allocated.
