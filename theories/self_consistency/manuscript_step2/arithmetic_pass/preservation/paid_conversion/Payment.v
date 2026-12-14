(** Exported cost of the transformed child and the eight caller-provided
    data fields. The two erased fields are supplied by the Code deduction. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticPositiveClosureSyntax ArithmeticRelativeHornActions.
From ManuscriptArithmeticTyping Require Import TypingViews GradeInduction.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Conversion Growth.
From ManuscriptPassSignedWalk Require Install.
From ManuscriptSignedSubstitution Require Window.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require RoundLogic.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation rn:=rename_term. Local Abbreviation env:=RoundLogic.env.
Local Abbreviation act f e:=(RoundLogic.mapped(rn f)e).
(** D,E,subject,labels,grade,old child,new child,label width,label table
    occupy slots 24 through 32 respectively. *)
Definition old(e:env):=Conversion.cert(e 15)(e 16)(e 29)(e 23).
Definition base(e:env):=Window.leaves(e 0).
Definition data(e:env)i:=nth i[e 11;e 24;e 25;e 17;e 18;e 26;e 27;e 28]Zero.
Definition result(e:env):=Install.result(e 31)(e 32)(it 1536(e 0))(e 6)(e 11)(e 24)(e 25)(e 26)(e 27)(e 18)(e 28)
 (Add(base e)(old e)).
Record charges G(e:env):Type:=Charges {
 marks:derives G(CertificateLabels.model(e 31)(e 32)); mark_room:derives G(Le(it 1536(e 0))(e 31));
 source_size:derives G(Le(old e)(it 1280(e 0))); fields:forall i,derives G(Le(data e i)(base e));
 child_price:derives G(Storage.paid(Add(base e)(e 29))(e 30));
 child:derives G(CertificateLabels.paired(e 31)(e 32)(it 1536(e 0))(e 6)(e 11)(e 24)(e 25)(e 30)(e 26)(e 27)(e 17)(e 28))
}.
Lemma base_ren e f:rn f(base e)=base(act f e).
Proof. unfold base,Window.leaves,Workspace.price,Window.calls;rewrite !ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma old_ren e f:rn f(old e)=old(act f e).
Proof. unfold old;rewrite Install.cert_ren;reflexivity. Qed.
Lemma data_ren e i f:rn f(data e i)=data(act f e)i.
Proof. destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];first[reflexivity|destruct i;reflexivity]. Qed.
Lemma result_ren e f:rename_formula f(result e)=result(act f e).
Proof. unfold result;rewrite Install.result_ren;cbn[rename_term];rewrite base_ren,old_ren,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Definition move G J f e (mv:moves G J f)(p:charges G e):charges J(act f e).
Proof.
 destruct p as [l room o d q c];constructor.
 - pose proof(mv _ l)as v;unfold CertificateLabels.model in v;rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename in v;exact v.
 - pose proof(mv _ room)as v;cbn[rename_formula]in v;rewrite ArithmeticTermTowerBounds.iterate_rename in v;exact v.
 - pose proof(mv _ o)as v;cbn[rename_formula]in v;rewrite ArithmeticTermTowerBounds.iterate_rename,old_ren in v;exact v.
 - intro i;pose proof(mv _ (d i))as v;cbn[rename_formula]in v;rewrite data_ren,base_ren in v;exact v.
 - pose proof(mv _ q)as v;rewrite Growth.paid_ren in v;cbn[rename_term]in v;rewrite base_ren in v;exact v.
 - pose proof(mv _ c)as v;rewrite Install.pair_ren,ArithmeticTermTowerBounds.iterate_rename in v;exact v.
Qed.
Lemma with_erased G e x y (p:charges G e)(l:derives G(Le x(it 768(e 0))))(r:derives G(Le y(it 768(e 0)))):
 Conversion.data G(base e)[e 11;e 24;e 25;e 17;e 18;e 26;e 27;e 28;x;y].
Proof.
 assert(fit:derives G(Le(it 768(e 0))(base e))).
 { unfold base,Window.leaves,Workspace.price,Window.calls;rewrite <-ArithmeticTermTowerBounds.iterate_add;
   apply ArithmeticTermTowerBounds.height_monotone;lia. }
 intros [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]];first[exact(fields _ _ p 0)|exact(fields _ _ p 1)|exact(fields _ _ p 2)|
   exact(fields _ _ p 3)|exact(fields _ _ p 4)|exact(fields _ _ p 5)|exact(fields _ _ p 6)|exact(fields _ _ p 7)|
   exact(transitive _ _ _ _ l fit)|exact(transitive _ _ _ _ r fit)|destruct i;apply zero].
Qed.
Print Assumptions with_erased.
