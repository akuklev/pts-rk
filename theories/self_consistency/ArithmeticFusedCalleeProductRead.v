(** Price both components of a callee's product from its actual substitution
    and read. Bounds concern the observed terms and script, independently
    of the size of the table containing the callee. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticFusedCodomainComparison ArithmeticFusedCodomainIteration
 ArithmeticFusedCodomainProbeLift ArithmeticFusedSpineCodomainGrade ArithmeticFusedZeroSelection ArithmeticFusedSpineLowerDomain ArithmeticFusedLowerSortSubstitution
 ArithmeticCapturedBinderRows ArithmeticFusedSortGradeInduction ArithmeticTypedSourceProductTyping ArithmeticFusedCompactVariableOrigin ArithmeticTypedSourcePackets
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticWorkerBodyLabelledLambda ArithmeticHereditaryNormalSyntax ArithmeticMaximumFunctionality ArithmeticCallBounds
 ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticShiftPolynomial ArithmeticPairSquaring ArithmeticFactTransport ArithmeticNeutralClassifierReadback
 ArithmeticFusedRetainedPaidReturn ArithmeticFusedSpineDependentFormation ArithmeticParallelPassBounds ArithmeticCapturedBinderRead ArithmeticArgumentPruning
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticSuccessorDeductions ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedLowerSortReturn.
Module ArithmeticFusedCalleeProductRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation one:=(Succ Zero).
Local Abbreviation srt:=(unary TSort). Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation raw M op vs:=(fact(syntax_table M)(Succ(syntax_bound M))op vs).
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation prior:=ArithmeticFusedSortGradeInduction.prior.
Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius. Local Abbreviation cost:=ArithmeticFusedSpineCodomainGrade.cost.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation pair:=ArithmeticFusedCodomainProbeLift.pair. Local Opaque iterate.
Definition bounds G v (xs:list term):=forall i,derives G(Le(nth i xs Zero)v).
Local Ltac pickbound h:=first[exact(h 0)|exact(h 1)|exact(h 2)|exact(h 3)|exact(h 4)|exact(h 5)|exact(h 6)|exact(h 7)|exact(h 8)|exact(h 9)|exact(h 10)|exact(h 11)|exact(h 12)|exact(h 13)|exact(h 14)|exact(h 15)].
Lemma move_bounds G J f v xs (m:ArithmeticSourceModelWitnesses.extends G J f)(b:bounds G v xs):bounds J(rn f v)(map(rn f)xs).
Proof. intro i;change Zero with (rn f Zero);rewrite map_nth;exact(m _ (b i)). Qed.

(** Each read component has an independently observed sort. The product
    at the destination has yet to be typed. *)
Definition formed M n D U V ua ui c a:=And(num M ua ui)(And(num M c a)
 (And(nf M n U)(And(nf M(Succ n)V)(And(ty M n D U(srt ua))(ty M(Succ n)(xt D U)V(srt c)))))).
Lemma formed_ren M n D U V ua ui c a f:rename_formula f(formed M n D U V ua ui c a)=
 formed(rename_parameters f M)(rn f n)(rn f D)(rn f U)(rn f V)(rn f ua)(rn f ui)(rn f c)(rn f a).
Proof. unfold formed,num;cbn[rename_formula];rewrite !fact_rename,!ArithmeticHereditaryNormalSyntax.normal_rename,
 !ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma from_product G M n D U V j ua ui c a (parts:derives G(ArithmeticTypedSourceProductTyping.components M n D U V j ua ui c a)):
 derives G(formed M n D U V ua ui c a).
Proof. unfold formed;repeat first[field parts|apply and_intro]. Qed.

Lemma projected_using G M v n D y A aa av U V L H x r dh dr raised twice ua ui c a la li d b rank
 (mm:derives G(conditions M))(paid:derives G(funds v M))(small:bounds G v[n;D;y;A;U;V;L;H;x;r;dh;dr;ui;li;a;b])
 (ann:derives G(sorted M n D A aa av))(na:derives G(nf M n A))(arg:derives G(typed M n D y A))
 (before:derives G(formed M(Succ n)(xt D A)U V ua ui c a))(after:derives G(formed M n D L H la li d b))
 (sh:derives G(raw M Shift[Zero;y;raised]))(more:derives G(pair M raised twice))
 (left:derives G(row M n Zero y U x dh L))(right:derives G(row M(Succ n)one raised V r dr H))
 (ih:ArithmeticDevelopedLowerSortReturn.witness G M rank)(lower:derives G(Le(Succ av)rank)):derives G(And(Eq ui li)(Eq a b)).
Proof.
 pose(w:=iterate 128 v). pose(top:=increasing 128 G v).
 assert(room:derives G(Le(cost n D A U L)w)).
 { apply ArithmeticFusedSpineCodomainGrade.allocate;intros [|[|[|[|[|i]]]]];try (pickbound small);destruct i;apply zero. }
 pose(rawmod:=original_model _ _ mm).
 assert(shb:derives G(Le raised w)).
 { eapply transitive;[exact(ArithmeticShiftPolynomial.bound G _ _ y Zero raised rawmod sh)|].
   eapply transitive;[apply (product_bound _ _ _ v);pickbound small|apply(height_monotone 3 128);lia]. }
 assert(pay:forall k,k<=1024->derives G(And(Le(iterate k w)(syntax_bound M))(Le(iterate k w)(normal_bound M)))).
 { intros k hk;unfold w;rewrite <-iterate_add;apply and_intro;eapply transitive;[apply(height_monotone _ 3413);lia|field paid|apply(height_monotone _ 3413);lia|field paid]. }
 pose(basepay:=pay 1024 ltac:(lia)).
 assert(base:ArithmeticFusedCodomainIteration.basis G M w(Succ(Succ n))(xt(xt D A)U)(Succ n)(xt D L)one raised twice).
 { constructor;[exact mm|field basepay|field basepay| |field more|field more].
   intros [|[|[|[|[|[|[|[|[|p]]]]]]]]];try solve[exact shb|eapply transitive;[|exact room];unfold cost;ArithmeticFusedZeroSelection.pick];destruct p;apply zero. }
 pose(j:=Succ v).
 pose(du:=ArithmeticSuccessorDeductions.successor_monotone G ui v(small 12)).
 pose(dl:=ArithmeticSuccessorDeductions.successor_monotone G li v(small 13)).
 pose(jb:=transitive _ _ _ _ (ArithmeticExponentLaws.lower G v)(height_monotone 1 128 ltac:(lia)G v)).
 assert(cap:derives G(Le w(syntax_bound M)))by(eapply transitive;[apply(height_monotone 128 3413);lia|field paid]).
 assert(nu:derives G(ArithmeticTypedSourcePackets.nat_value M ua ui))by field before.
 pose(ub:=ArithmeticFusedSpineLowerDomain.numeral G M v ua ui mm cap nu(small 12)).
 assert(u0:derives G(typed M(Succ n)(xt D A)U(srt ua)))by(apply and_intro;field before).
 assert(l0:derives G(sorted M n D L la li))by(apply and_intro;field after).
 pose(recpt:=ArithmeticNeutralClassifierReadback.close _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ left)(and_right _ _ _ left)).
 pose(half:=pay 512 ltac:(lia)).
 apply and_intro.
 - eapply and_right;exact(ArithmeticDevelopedLowerSortReturn.compare G M w n D y A U L aa av ua ui la li rank mm
    (and_left _ _ _ half)(and_right _ _ _ half)(transitive _ _ _ _ (small 0)top)
    (transitive _ _ _ _ (small 1)top)(transitive _ _ _ _ (small 2)top)
    (transitive _ _ _ _ (small 3)top)ub ann na arg u0 nu recpt ltac:(field after) l0 ih lower).
 - eapply(ArithmeticFusedCodomainComparison.compare_using G M w n D y A U L x dh raised twice aa av ua ui la li a b j rank V r dr H c d base).
   + intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|p]]]]]]]]]]]]]];try solve[exact jb|eapply transitive;[|exact top];pickbound small].
     * eapply transitive;[|exact room];unfold cost;ArithmeticFusedZeroSelection.pick.
     * destruct p;apply zero.
   + exact ann.
   + exact na.
   + exact arg.
   + exact u0.
   + exact nu.
   + apply and_intro;field after.
   + field after.
   + exact sh.
   + exact left.
   + exact du.
   + exact dl.
   + exact ih.
   + exact lower.
   + apply and_intro;field before.
   + field before.
   + apply and_intro;field after.
   + field after.
   + exact right.
   + intros [|[|[|[|p]]]];try solve[eapply transitive;[pickbound small|exact top]];destruct p;apply zero.
Qed.
Lemma projected G M v n D y A aa av U V L H x r dh dr raised twice ua ui c a la li d b rank
 (mm:derives G(conditions M))(paid:derives G(funds v M))(small:bounds G v[n;D;y;A;U;V;L;H;x;r;dh;dr;ui;li;a;b])
 (ann:derives G(sorted M n D A aa av))(na:derives G(nf M n A))(arg:derives G(typed M n D y A))
 (before:derives G(formed M(Succ n)(xt D A)U V ua ui c a))(after:derives G(formed M n D L H la li d b))
 (sh:derives G(raw M Shift[Zero;y;raised]))(more:derives G(pair M raised twice))
 (left:derives G(row M n Zero y U x dh L))(right:derives G(row M(Succ n)one raised V r dr H))
 (ih:derives G(prior M rank))(lower:derives G(Le(Succ av)rank)):derives G(And(Eq ui li)(Eq a b)).
Proof. eapply(projected_using G M v n D y A aa av U V L H x r dh dr raised twice ua ui c a la li d b rank);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.

Lemma at_lift_using G M v n D y A aa av U V L H x r dh dr raised ua ui c a la li d b rank
 (mm:derives G(conditions M))(paid:derives G(funds v M))(small:bounds G v[n;D;y;A;U;V;L;H;x;r;dh;dr;ui;li;a;b])
 (ann:derives G(sorted M n D A aa av))(na:derives G(nf M n A))(arg:derives G(typed M n D y A))
 (before:derives G(formed M(Succ n)(xt D A)U V ua ui c a))(after:derives G(formed M n D L H la li d b))
 (sh:derives G(raw M Shift[Zero;y;raised]))
 (left:derives G(row M n Zero y U x dh L))(right:derives G(row M(Succ n)one raised V r dr H))
 (ih:ArithmeticDevelopedLowerSortReturn.witness G M rank)(lower:derives G(Le(Succ av)rank)):derives G(And(Eq ui li)(Eq a b)).
Proof.
 pose(top:=increasing 652 G v).
 pose(scope:=ArithmeticFusedRetainedPaidReturn.scope G M v n y mm(and_left _ _ _ paid)
 (transitive _ _ _ _ (small 0)top)(transitive _ _ _ _ (small 2)top)(and_right _ _ _ arg)).
 pose(cap:=transitive _ _ _ _ (height_monotone 384 3413 ltac:(lia)G v)(and_left _ _ _ paid)).
 pose(shifts:=ArithmeticFusedCodomainProbeLift.prepare G M v n y raised mm cap(small 0)(small 2)scope sh).
 eapply ex_elim;[exact shifts|].
 match goal with |-derives (?P::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G P);pose(extra:=and_right _ _ _ (here K P))end.
 pose proof(m _ before)as src;rewrite formed_ren,ArithmeticBinaryConstructors.binary_rename in src.
 eapply(projected_using _ (rename_parameters S M)(rn S v)(rn S n)(rn S D)(rn S y)(rn S A)(rn S aa)(rn S av)
 (rn S U)(rn S V)(rn S L)(rn S H)(rn S x)(rn S r)(rn S dh)(rn S dr)(rn S raised)(Var 0)
 (rn S ua)(rn S ui)(rn S c)(rn S a)(rn S la)(rn S li)(rn S d)(rn S b)(rn S rank)).
 all:first[lift m mm conditions_rename|lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren|
 exact(move_bounds _ _ _ _ _ m small)|lift m ann ArithmeticWorkerBodyLabelledLambda.sorted_rename|
 lift m na ArithmeticHereditaryNormalSyntax.normal_rename|lift m arg ArithmeticFusedCompactVariableOrigin.typed_ren|
 exact src|lift m after formed_ren|lift m sh fact_rename|exact extra|
 lift m left ArithmeticCapturedBinderRows.row_ren|lift m right ArithmeticCapturedBinderRows.row_ren|
 exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ m ih)|exact(m _ lower)].
Qed.
Lemma at_lift G M v n D y A aa av U V L H x r dh dr raised ua ui c a la li d b rank
 (mm:derives G(conditions M))(paid:derives G(funds v M))(small:bounds G v[n;D;y;A;U;V;L;H;x;r;dh;dr;ui;li;a;b])
 (ann:derives G(sorted M n D A aa av))(na:derives G(nf M n A))(arg:derives G(typed M n D y A))
 (before:derives G(formed M(Succ n)(xt D A)U V ua ui c a))(after:derives G(formed M n D L H la li d b))
 (sh:derives G(raw M Shift[Zero;y;raised]))
 (left:derives G(row M n Zero y U x dh L))(right:derives G(row M(Succ n)one raised V r dr H))
 (ih:derives G(prior M rank))(lower:derives G(Le(Succ av)rank)):derives G(And(Eq ui li)(Eq a b)).
Proof. eapply(at_lift_using G M v n D y A aa av U V L H x r dh dr raised ua ui c a la li d b rank);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.

Lemma children G t a b v (shape:derives G(Eq t(pi a b)))(size:derives G(Le t v)):
 derives G(And(Le a v)(Le b v)).
Proof.
 assert(bd:derives G(Le(pi a b)v))by(eapply left_equality;[exact shape|exact size]).
 apply and_intro;eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact bd|
 apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact bd].
Qed.

Theorem price_using G M v n D y A aa av U V L H x h ua ui c a la li d b rank
 (mm:derives G(conditions M))(paid:derives G(funds v M))(small:bounds G v[n;D;y;A;pi U V;pi L H;x;h;ui;li;a;b])
 (ann:derives G(sorted M n D A aa av))(na:derives G(nf M n A))(arg:derives G(typed M n D y A))
 (before:derives G(formed M(Succ n)(xt D A)U V ua ui c a))(after:derives G(formed M n D L H la li d b))
 (receipt:derives G(row M n Zero y(pi U V)x h(pi L H)))
 (ih:ArithmeticDevelopedLowerSortReturn.witness G M rank)(lower:derives G(Le(Succ av)rank)):derives G(And(Eq ui li)(Eq a b)).
Proof.
 eapply(ArithmeticCapturedBinderRows.project G M false n Zero y(pi U V)U V x h(pi L H)_ mm(eq_reflexivity _ _)receipt).
 intros J f raised u r dh dr l e m raw0 out script sh left right.
 rewrite ArithmeticBinaryConstructors.binary_rename in out.
 pose(dl:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ out).
 pose(db:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ out).
 pose proof(m _ (small 4))as orig. change(derives J(Le(rn f(pi U V))(rn f v)))in orig;rewrite ArithmeticBinaryConstructors.binary_rename in orig.
 pose proof(m _ (small 5))as norm. change(derives J(Le(rn f(pi L H))(rn f v)))in norm;rewrite ArithmeticBinaryConstructors.binary_rename in norm.
 pose(ob:=children J _ _ _ _ (eq_reflexivity _ _)orig). pose(nb:=children J _ _ _ _ (eq_reflexivity _ _)norm).
 pose(rb:=children J _ _ _ _ raw0(m _ (small 6))). pose(sb:=ArithmeticCapturedBinderRows.scripts J false _ _ _ script).
 pose(l0:=ArithmeticFusedSpineDependentFormation.named _ _ _ _ _ _ _ _ _ _ left dl).
 pose(r0:=ArithmeticFusedSpineDependentFormation.named _ _ _ _ _ _ _ _ _ _ right db).
 pose proof(m _ before)as src;rewrite formed_ren,ArithmeticBinaryConstructors.binary_rename in src.
 eapply(at_lift_using J(rename_parameters f M)(rn f v)(rn f n)(rn f D)(rn f y)(rn f A)(rn f aa)(rn f av)
 (rn f U)(rn f V)(rn f L)(rn f H)u r dh dr raised(rn f ua)(rn f ui)(rn f c)(rn f a)
 (rn f la)(rn f li)(rn f d)(rn f b)(rn f rank)).
 all:try first[lift m mm conditions_rename|lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren|
 lift m ann ArithmeticWorkerBodyLabelledLambda.sorted_rename|lift m na ArithmeticHereditaryNormalSyntax.normal_rename|
 lift m arg ArithmeticFusedCompactVariableOrigin.typed_ren|exact src|lift m after formed_ren|
 exact sh|exact l0|exact r0|exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ m ih)|exact(m _ lower)].
 intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]];
 first[exact(m _ (small 0))|exact(m _ (small 1))|exact(m _ (small 2))|exact(m _ (small 3))|
 field ob|field nb|field rb|exact(m _ (small 8))|exact(m _ (small 9))|exact(m _ (small 10))|exact(m _ (small 11))|
 solve[eapply transitive;[apply ArithmeticCallBounds.forget_successor;field sb|exact(m _ (small 7))]]|destruct i;apply zero].
Qed.
Theorem price G M v n D y A aa av U V L H x h ua ui c a la li d b rank
 (mm:derives G(conditions M))(paid:derives G(funds v M))(small:bounds G v[n;D;y;A;pi U V;pi L H;x;h;ui;li;a;b])
 (ann:derives G(sorted M n D A aa av))(na:derives G(nf M n A))(arg:derives G(typed M n D y A))
 (before:derives G(formed M(Succ n)(xt D A)U V ua ui c a))(after:derives G(formed M n D L H la li d b))
 (receipt:derives G(row M n Zero y(pi U V)x h(pi L H)))
 (ih:derives G(prior M rank))(lower:derives G(Le(Succ av)rank)):derives G(And(Eq ui li)(Eq a b)).
Proof. eapply(price_using G M v n D y A aa av U V L H x h ua ui c a la li d b rank);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.
End ArithmeticFusedCalleeProductRead.
Print Assumptions ArithmeticFusedCalleeProductRead.projected.
Print Assumptions ArithmeticFusedCalleeProductRead.price.
Print Assumptions ArithmeticFusedCalleeProductRead.price_using.
