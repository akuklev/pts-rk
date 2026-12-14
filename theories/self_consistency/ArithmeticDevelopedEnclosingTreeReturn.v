(** Pay the substitution in the actual enclosing binder for an
    application-free body of arbitrary depth and any sibling grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticBinaryConstructors ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticNormalizedProgram
 ArithmeticBinderSkeletonGrammar ArithmeticBinderSkeletonSyntax ArithmeticBinderSkeletonCertified ArithmeticFusedBinderClassifierRows
 ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticSourceModelWitnesses ArithmeticTypedSourceTransfer
 ArithmeticDevelopedEnclosingOperator ArithmeticDevelopedEnclosingPayment ArithmeticFusedCalleeReceipt ArithmeticCapturedBinderRows
 ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedReturnGradeInduction ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticTermTowerBounds ArithmeticFusedZeroSelection ArithmeticFusedZeroHead ArithmeticRankStampNodes ArithmeticFactTransport
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticCapturedLowerEntry ArithmeticTypedHeadCases ArithmeticCallBounds.
Module ArithmeticDevelopedEnclosingTreeReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure. Local Abbreviation width:=ArithmeticBinderSkeletonGrammar.width.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation ret:=ArithmeticDevelopedEnclosingPayment.returned. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation paid:=ArithmeticFusedCalleeReceipt.priced. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation bindt bit:=(binary(ArithmeticBinderSkeletonGrammar.binder_tag bit)).
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Local Opaque ArithmeticTermTowerBounds.iterate.

Local Lemma move_pure G L x y (eq:derives G(Eq x y))(p:derives G(pure L x)):derives G(pure L y).
Proof.
 pose proof(renaming _ _ S eq)as e;cbn[rename_formula]in e.
 pose proof(renaming _ _ S p)as q;rewrite ArithmeticBinderSkeletonCertified.pure_rename in q.
 apply all_intro,imp_intro,imp_intro.
 eapply ArithmeticBinderSkeletonSyntax.member_eq;[do 2 apply under;exact e|].
 eapply ArithmeticBinderSkeletonCertified.at_table;[do 2 apply under;exact q|apply under,here|apply here].
Qed.
Local Lemma ceiling G L (t:term)(le:derives G(Le t L)):derives G(Le t(width L)).
Proof. eapply transitive;[exact le|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound]. Qed.
Local Lemma ret_ren P N n D z T o a b i j g raw h y f:rename_formula f(ret P N n D z T o a b i j g raw h y)=
 ret(rename_parameters f P)(rename_parameters f N)(rn f n)(rn f D)(rn f z)(rn f T)(rr f o)
 (rn f a)(rn f b)(rn f i)(rn f j)(rn f g)(rn f raw)(rn f h)(rn f y).
Proof. unfold ret;cbn[rename_formula];rewrite ArithmeticCapturedLowerEntry.row_ren,ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.

(** The outer grant supplies the sibling's original normality and the prior
    return exposes the actual binder body. Its read ends at the raw result. *)
Theorem at_tree G X A R P Q N n D fn x z C T r o a0 b0 i0 j0 g0 raw0 h0 endpoint ann body Z
 (M:=obs X)(v:=sum[n;z;body])(mm:derives G(conditions M))(mp:derives G(conditions P))(mq:derives G(conditions Q))
 (ap:derives G(inc A P))(rp:derives G(inc R P))(sp:derives G(inc M P))(qp:derives G(inc Q P))
 (cost:derives G(ArithmeticFusedSymbolicLambdaReturn.price Q P))
 (sy:derives G(Le(it 306 v)(syntax_bound Q)))(au:derives G(Le(it 306 v)(normal_bound Q)))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret A R n D x C r a0 b0 i0 j0 g0 raw0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (tree:derives G(pure(normal_bound P)body))(ih:derives G(ArithmeticFusedReturnGradeInduction.prior P N(o 9)))
 (go:forall J f y h,mv G J f->derives J(Le y(rn f(normal_bound Q)))->
 derives J(paid(rename_parameters f Q)(rn f(normal_bound Q))(rn f n)(rn f z)(rn f body)y)->
 derives J(ret(rename_parameters f P)(rename_parameters f N)(rn f n)(rn f D)(rn f z)(rn f T)(rr f o)
 (rn f ann)(rn f body)(rn f(o 3))(rn f(o 5))(rn f(o 9))y h y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(binder:=ArithmeticDevelopedEnclosingOperator.at_binder G X A R P n D fn x z C T r o a0 b0 i0 j0 g0 raw0 h0 endpoint ann body
 mm mp ap rp sp inner outer prev head).
 pose(form:=and_right _ _ _ (and_right _ _ _ binder)).
 pose(bodytyping:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ form))).
 pose(body_nf:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ form))).
 pose(nz:=ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.AppNode n(app fn x)z mm(and_left _ _ _ (and_left _ _ _ outer))).
 eapply(ArithmeticFusedBinderClassifierRows.fixed G Q P M(normal_bound P)v n Zero z body Z mq mp mm nz body_nf
 (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 bodytyping)tree(zero _ _)).
 - unfold v;ArithmeticFusedZeroSelection.pick.
 - unfold v;ArithmeticFusedZeroSelection.pick.
 - unfold v;ArithmeticFusedZeroSelection.pick.
 - exact sy.
 - exact au.
 - intros J f y h more values.
   pose(Q1:=rename_parameters f Q);pose(rd:=and_right _ _ _ values).
   pose(by0:=ArithmeticSourceSubstitutionReadbackPrice.read_field J Q1(rn f n)y h y 3 rd).
   pose proof(more _ outer)as src;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in src.
   pose proof(more _ head)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
   eapply(go J f y h more by0).
   + eapply(ArithmeticFusedCalleeReceipt.pack J Q1(normal_bound Q1)(rn f n)(rn f z)(rn f body)y y h);
     [exact(ArithmeticSourceSubstitutionReadbackPrice.read_field J Q1(rn f n)y h y 1 rd)|
      exact(ArithmeticSourceSubstitutionReadbackPrice.read_field J Q1(rn f n)y h y 2 rd)|exact values].
   + exact(ArithmeticDevelopedEnclosingOperator.at_application J(ArithmeticSelectedStampWitness.ren f X)(rename_parameters f A)(rename_parameters f R)
      (rename_parameters f P)Q1(rename_parameters f N)(rn f n)(rn f D)(rn f fn)(rn f x)(rn f z)(rn f C)(rn f T)(rr f r)(rr f o)
      (rn f a0)(rn f b0)(rn f i0)(rn f j0)(rn f g0)(rn f raw0)(rn f h0)(rn f endpoint)(rn f ann)(rn f body)y h y
      ltac:(lift more mm conditions_rename)ltac:(lift more mp conditions_rename)ltac:(lift more mq conditions_rename)
      ltac:(lift more ap ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift more rp ArithmeticTypedSourceTransfer.includes_rename)
      ltac:(lift more sp ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift more qp ArithmeticTypedSourceTransfer.includes_rename)
      ltac:(lift more cost ArithmeticFusedSymbolicLambdaReturn.price_ren)ltac:(lift more inner ArithmeticOriginalApplicationOccurrences.origin_ren)src
      ltac:(lift more prev ret_ren)sh values ltac:(lift more ih ArithmeticFusedReturnGradeInduction.prior_ren)).
Qed.

(** A rejected binder has a strictly smaller rejected child. The callback
    retains the literal parent equation, the side and the child's normality. *)
Definition descend G P L n t Z:=forall J f (bit side:bool) a b,mv G J f->
 derives J(Eq(rn f t)(bindt bit a b))->
 derives J(Le(Succ(if side then b else a))(rn f t))->
 derives J(nf(rename_parameters f P)(if side then Succ(rn f n) else rn f n)(if side then b else a))->
 derives J(Not(pure(rn f L)(if side then b else a)))->derives J(rename_formula f Z).

Local Lemma at_node G P L n t bit a b (mp:derives G(conditions P))(lim:derives G(Le t L))
 (nt:derives G(nf P n t))(miss:derives G(Not(pure L t)))(eq:derives G(Eq t(bindt bit a b)))
:derives G(Or(And(Le(Succ a)t)(And(nf P n a)(Not(pure L a))))
              (And(Le(Succ b)t)(And(nf P(Succ n)b)(Not(pure L b))))).
Proof.
 assert(size:derives G(Le(bindt bit a b)(width L)))by(eapply left_equality;[exact eq|apply ceiling;exact lim]).
 assert(nn:derives G(nf P n(bindt bit a b)))by(eapply ArithmeticFactTransport.transport;[|exact nt];eqs).
 assert(ba:derives G(Le(Succ a)t))by(eapply right_equality;[apply symmetry;exact eq|apply ArithmeticBinaryConstructors.first_bound]).
 assert(bb:derives G(Le(Succ b)t))by(eapply right_equality;[apply symmetry;exact eq|apply ArithmeticBinaryConstructors.second_bound]).
 assert(na:derives G(nf P n a))by(destruct bit;[exact(ArithmeticFusedZeroHead.first G P ArithmeticBinaryConstructors.LamNode n a b mp nn)|
    exact(ArithmeticFusedZeroHead.first G P ArithmeticBinaryConstructors.PiNode n a b mp nn)]).
 assert(nb:derives G(nf P(Succ n)b))by(destruct bit;[exact(ArithmeticFusedZeroHead.second G P ArithmeticBinaryConstructors.LamNode n a b mp nn)|
    exact(ArithmeticFusedZeroHead.second G P ArithmeticBinaryConstructors.PiNode n a b mp nn)]).
 assert(choice:derives G(Or(Not(pure L a))(Not(pure L b)))).
 { eapply or_elim;[exact(classical G(pure L a))| |apply or_left,here].
   apply or_right,imp_intro;pose(J:=pure L b::pure L a::G).
   eapply imp_elim;[do 2 apply under;exact miss|].
   eapply move_pure;[apply symmetry;do 2 apply under;exact eq|].
   eapply(ArithmeticBinderSkeletonCertified.binder J L bit a b);[do 2 apply under;exact size|apply under,here|apply here]. }
 eapply or_elim;[exact choice|apply or_left|apply or_right];apply and_intro;[apply under;exact ba|apply and_intro;[apply under;exact na|apply here]|apply under;exact bb|apply and_intro;[apply under;exact nb|apply here]].
Qed.
(** Inspect a real typed, normal expression. A grammar failure either shows
    its application and the two normal operands, or selects a strictly smaller
    child in its product or lambda. Variable and sort leaves discharge here. *)
Theorem at_failure G P n D t T Z (L:=normal_bound P)(mp:derives G(conditions P))
 (typed:derives G(ty P n D t T))(nt:derives G(nf P n t))(miss:derives G(Not(pure L t)))
 (call0:forall J f a b,mv G J f->derives J(Eq(rn f t)(app a b))->
  derives J(ty(rename_parameters f P)(rn f n)(rn f D)(app a b)(rn f T))->
  derives J(nf(rename_parameters f P)(rn f n)a)->derives J(nf(rename_parameters f P)(rn f n)b)->
  derives J(rename_formula f Z))(child:descend G P L n t Z):derives G Z.
Proof.
 pose(bound:=ArithmeticRankStampNodes.visible G P n D t T 2 typed).
 eapply(ArithmeticTypedHeadCases.cases G P n D t T Z mp typed).
 - intros J f bit a more shape;apply false_elim.
   pose proof(more _ miss)as no;change(derives J(Not(rename_formula f(pure L t))))in no;rewrite ArithmeticBinderSkeletonCertified.pure_rename in no.
   eapply imp_elim;[exact no|].
   eapply move_pure;[apply symmetry;exact shape|].
   eapply(ArithmeticBinderSkeletonCertified.leaf J(rn f L)bit a).
   apply ceiling;eapply left_equality;[exact shape|exact(more _ bound)].
 - intros J f k a b more shape.
   pose(P1:=rename_parameters f P).
   pose(cfg:=ltac:(lift more mp conditions_rename):derives J(conditions P1)).
   pose(normal:=ltac:(lift more nt ArithmeticHereditaryNormalSyntax.normal_rename):derives J(nf P1(rn f n)(rn f t))).
   pose proof(more _ miss)as no;change(derives J(Not(rename_formula f(pure L t))))in no;rewrite ArithmeticBinderSkeletonCertified.pure_rename in no.
   assert(consume:forall bit:bool,derives J(Eq(rn f t)(bindt bit a b))->derives J(rename_formula f Z)).
   { intros bit old.
     pose(choice:=at_node J P1(rn f L)(rn f n)(rn f t)bit a b cfg(more _ bound)normal no old).
     eapply or_elim;[exact choice| |].
     + match goal with |-derives (?F::J) _=>pose(cl:=here J F);eapply(child (F::J) f bit false a b (fun H h=>under J F _(more H h)))end;
       [apply under;exact old|exact(and_left _ _ _ cl)|exact(and_left _ _ _ (and_right _ _ _ cl))|exact(and_right _ _ _ (and_right _ _ _ cl))].
     + match goal with |-derives (?F::J) _=>pose(cl:=here J F);eapply(child (F::J) f bit true a b (fun H h=>under J F _(more H h)))end;
       [apply under;exact old|exact(and_left _ _ _ cl)|exact(and_left _ _ _ (and_right _ _ _ cl))|exact(and_right _ _ _ (and_right _ _ _ cl))]. }
   destruct k;[exact(consume false shape)|exact(consume true shape)|].
   assert(wn:derives J(nf P1(rn f n)(app a b)))by(eapply ArithmeticFactTransport.transport;[|exact normal];eqs).
   eapply(call0 J f a b more shape).
   + pose proof(more _ typed)as ty0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in ty0.
     eapply ArithmeticFactTransport.transport;[|exact ty0];eqs.
   + exact(ArithmeticFusedZeroHead.first J P1 ArithmeticBinaryConstructors.AppNode(rn f n)a b cfg wn).
   + exact(ArithmeticFusedZeroHead.second J P1 ArithmeticBinaryConstructors.AppNode(rn f n)a b cfg wn).
Qed.
(** At the actual enclosing operator the grammar test can be performed
    internally. The residual cases retain its own binder context. *)
Theorem at_parent G X A R P Q N n D fn x z C T r o a0 b0 i0 j0 g0 raw0 h0 endpoint ann body Z
 (M:=obs X)(v:=sum[n;z;body])(mm:derives G(conditions M))(mp:derives G(conditions P))(mq:derives G(conditions Q))
 (ap:derives G(inc A P))(rp:derives G(inc R P))(sp:derives G(inc M P))(qp:derives G(inc Q P))
 (cost:derives G(ArithmeticFusedSymbolicLambdaReturn.price Q P))
 (sy:derives G(Le(it 306 v)(syntax_bound Q)))(au:derives G(Le(it 306 v)(normal_bound Q)))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret A R n D x C r a0 b0 i0 j0 g0 raw0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (ih:derives G(ArithmeticFusedReturnGradeInduction.prior P N(o 9)))
 (go:forall J f y h,mv G J f->derives J(Le y(rn f(normal_bound Q)))->
 derives J(paid(rename_parameters f Q)(rn f(normal_bound Q))(rn f n)(rn f z)(rn f body)y)->
 derives J(ret(rename_parameters f P)(rename_parameters f N)(rn f n)(rn f D)(rn f z)(rn f T)(rr f o)
 (rn f ann)(rn f body)(rn f(o 3))(rn f(o 5))(rn f(o 9))y h y)->derives J(rename_formula f Z))
 (call0:forall J f a b,mv G J f->derives J(Eq(rn f body)(app a b))->
  derives J(ty(rename_parameters f P)(Succ(rn f n))(rn f(binary GExtend D ann))(app a b)(rn f(o 1)))->
  derives J(nf(rename_parameters f P)(Succ(rn f n))a)->derives J(nf(rename_parameters f P)(Succ(rn f n))b)->
  derives J(rename_formula f Z))
 (child:descend G P(normal_bound P)(Succ n)body Z):derives G Z.
Proof.
 pose(p:=pure(normal_bound P)body).
 eapply or_elim;[exact(classical G p)| |].
 - pose(J:=p::G);eapply(at_tree J X A R P Q N n D fn x z C T r o a0 b0 i0 j0 g0 raw0 h0 endpoint ann body Z);
   first [apply here|apply under;assumption|intros L f y h more bound sub done0;exact(go L f y h (fun B d=>more B(under G p B d))bound sub done0)].
 - pose(J:=Not p::G).
   pose(binder:=ArithmeticDevelopedEnclosingOperator.at_binder G X A R P n D fn x z C T r o a0 b0 i0 j0 g0 raw0 h0 endpoint ann body
      mm mp ap rp sp inner outer prev head).
   pose(form:=and_right _ _ _ (and_right _ _ _ binder)).
   pose(result:=and_right _ _ _ (and_right _ _ _ form)).
   eapply(at_failure J P(Succ n)(binary GExtend D ann)body(o 1)Z (under _ _ _ mp)
      (under _ _ _ (and_left _ _ _ result))(under _ _ _ (and_right _ _ _ result))(here G(Not p))).
   + intros L f a b more eq0 tf na nb;exact(call0 L f a b (fun B d=>more B(under G(Not p)B d))eq0 tf na nb).
   + intros L f bit side a b more eq0 smaller norm missing.
     exact(child L f bit side a b(fun B d=>more B(under G(Not p)B d))eq0 smaller norm missing).
Qed.
End ArithmeticDevelopedEnclosingTreeReturn.
Print Assumptions ArithmeticDevelopedEnclosingTreeReturn.at_tree.
Print Assumptions ArithmeticDevelopedEnclosingTreeReturn.at_failure.
Print Assumptions ArithmeticDevelopedEnclosingTreeReturn.at_parent.
