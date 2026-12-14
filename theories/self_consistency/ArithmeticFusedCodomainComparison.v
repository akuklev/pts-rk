(** A bounded test that distinguishes the codomain grades even when both
    are hidden by the product maximum. The test count is a term of EA. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets
 ArithmeticCapturedBinderRows ArithmeticFusedCompactVariableOrigin ArithmeticWorkerBodyLabelledLambda ArithmeticFusedSortGradeInduction ArithmeticFusedLowerSortSubstitution
 ArithmeticFusedSpineLowerDomain ArithmeticFusedCodomainProduct ArithmeticFusedCodomainIteration ArithmeticFusedCodomainProbe ArithmeticGreedyWalkBudget
 ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypedEnvironmentSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedLowerSortReturn.
Module ArithmeticFusedCodomainComparison.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation raw M op vs:=(fact(syntax_table M)(Succ(syntax_bound M))op vs).
Local Abbreviation basis:=ArithmeticFusedCodomainIteration.basis. Local Abbreviation state:=ArithmeticFusedCodomainIteration.state.
Local Abbreviation res:=ArithmeticFusedCodomainIteration.result. Local Abbreviation prior:=ArithmeticFusedSortGradeInduction.prior.
Local Abbreviation one:=(Succ Zero). Local Abbreviation region:=ArithmeticGreedyWalkBudget.region.
Local Opaque iterate.
Local Ltac close_fields h:=eapply transitive;[field h|assumption].
Local Abbreviation local_basis G M v n D A U L raised twice:=
 (basis G M v(Succ(Succ n))(xt(xt D A)U)(Succ n)(xt D L)one raised twice).
Definition inputs n D y A U L x dh ui li a b j:=[n;D;y;A;U;L;x;dh;ui;li;a;b;j;xt D A].
Lemma final_using G M v n D y A U L x dh raised twice aa av ua ui la li a b j rank t B h z c d
 (base:local_basis G M v n D A U L raised twice)
 (small:forall p,derives G(Le(nth p(inputs n D y A U L x dh ui li a b j)Zero)v))
 (ann:derives G(sorted M n D A aa av))(na:derives G(nf M n A))(arg:derives G(typed M n D y A))
 (lu:derives G(typed M(Succ n)(xt D A)U(srt ua)))(un:derives G(num M ua ui))
 (ll:derives G(typed M n D L(srt la)))(ln0:derives G(num M la li))
 (sh:derives G(raw M Shift[Zero;y;raised]))(drow:derives G(row M n Zero y U x dh L))
 (du:derives G(Le(Succ ui)j))(dl:derives G(Le(Succ li)j))(ih:ArithmeticDevelopedLowerSortReturn.witness G M rank)(lower:derives G(Le(Succ av)rank))
 (data:derives G(state M v(Succ(Succ n))(xt(xt D A)U)(Succ n)(xt D L)one raised(Add a j)(Add b j)j t B h z c d)):
 derives G(Eq a b).
Proof.
 pose(w:=iterate 128 v). pose(W:=iterate 128 w). pose(mm:=ArithmeticFusedCodomainIteration.cfg base).
 pose(top:=increasing 128 G v). pose(next:=increasing 128 G w).
 pose(in0:=fun p=>transitive _ _ _ _ (transitive _ _ _ _ (small p)top)next).
 pose(cap:=transitive _ _ _ _ (ArithmeticFusedCodomainProbe.region_bound G v j(small 12))next).
 assert(pay:forall i,i<=512->derives G(And(Le(iterate i W)(syntax_bound M))(Le(iterate i W)(normal_bound M)))).
 {intros i fit;unfold W,w;rewrite <-!iterate_add;apply and_intro;eapply transitive;
  [apply(height_monotone _ 1024);lia|exact(ArithmeticFusedCodomainIteration.syntax_room base)|apply(height_monotone _ 1024);lia|exact(ArithmeticFusedCodomainIteration.normal_room base)]. }
 pose(s512:=pay 512 ltac:(lia)). pose(s384:=pay 384 ltac:(lia)). pose(s192:=pay 192 ltac:(lia)).
 assert(lim:derives G(Le(iterate 128 w)(syntax_bound M)))by(eapply transitive;[exact(increasing 512 G W)|field s512]).
 pose(aj:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticFusedCodomainIteration.grade_room G v a j(small 10)(small 12))).
 pose(bj:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticFusedCodomainIteration.grade_room G v b j(small 11)(small 12))).
 assert(cn:derives G(num M c(Add a j)))by field data. assert(dn:derives G(num M d(Add b j)))by field data.
 pose(cc:=ArithmeticFusedSpineLowerDomain.numeral G M w c(Add a j)mm lim cn aj).
 pose(dd:=ArithmeticFusedSpineLowerDomain.numeral G M w d(Add b j)mm lim dn bj).
 assert(src:derives G(typed M(Succ n)(xt D A)(pi U t)(srt c))).
 { eapply(ArithmeticFusedCodomainProduct.formation G M W(Succ n)(xt D A)U t ua ui c(Add a j)mm(and_left _ _ _ s384)(and_right _ _ _ s384)).
   - eapply transitive;[exact(ArithmeticFusedCodomainIteration.fixed base 2)|exact(transitive _ _ _ _ top next)].
   - exact(in0 13).
   - exact cc.
   - intros [|[|[|[|p]]]];[exact(in0 4)|close_fields data|exact(in0 8)|exact(transitive _ _ _ _ aj next)|destruct p;apply zero].
   - exact lu.
   - field data.
   - exact un.
   - exact cn.
   - eapply transitive;[exact du|apply ArithmeticDigitBounds.extend_left]. }
 assert(dst:derives G(typed M n D(pi L z)(srt d))).
 { eapply(ArithmeticFusedCodomainProduct.formation G M W n D L z la li d(Add b j)mm(and_left _ _ _ s384)(and_right _ _ _ s384)(in0 0)(in0 1)dd).
   - intros [|[|[|[|p]]]];[exact(in0 5)|close_fields data|exact(in0 9)|exact(transitive _ _ _ _ bj next)|destruct p;apply zero].
   - exact ll.
   - field data.
   - exact ln0.
   - exact dn.
   - eapply transitive;[exact dl|apply ArithmeticDigitBounds.extend_left]. }
 assert(cmp:derives G(And(Eq c d)(Eq(Add a j)(Add b j)))).
 { eapply(ArithmeticDevelopedLowerSortReturn.compare G M W n D y A(pi U t)(pi L z)aa av c(Add a j)d(Add b j)rank mm (and_left _ _ _ s512)(and_right _ _ _ s512)
   (in0 0)(in0 1)(in0 2)(in0 3)cc ann na arg src cn).
   - eapply(ArithmeticFusedCodomainProduct.receipt G M W n y raised U t x B dh h L z mm(and_left _ _ _ s192)(and_right _ _ _ s192));
     [|exact sh|exact drow|field data].
     intros [|[|[|[|[|[|[|[|[|[|p]]]]]]]]]];[exact(in0 0)|exact(in0 2)|exact(in0 4)|close_fields data|exact(in0 6)|close_fields data|exact(in0 7)|close_fields data|exact(in0 5)|close_fields data|destruct p;apply zero].
   - exact(and_right _ _ _ dst).
   - apply and_intro;[exact(and_left _ _ _ dst)|exact dn].
   - exact ih.
   - exact lower. }
 exact(ArithmeticAdditionCancellation.cancel_right G a b j(and_right _ _ _ cmp)).
Qed.
Lemma final G M v n D y A U L x dh raised twice aa av ua ui la li a b j rank t B h z c d
 (base:local_basis G M v n D A U L raised twice)
 (small:forall p,derives G(Le(nth p(inputs n D y A U L x dh ui li a b j)Zero)v))
 (ann:derives G(sorted M n D A aa av))(na:derives G(nf M n A))(arg:derives G(typed M n D y A))
 (lu:derives G(typed M(Succ n)(xt D A)U(srt ua)))(un:derives G(num M ua ui))
 (ll:derives G(typed M n D L(srt la)))(ln0:derives G(num M la li))
 (sh:derives G(raw M Shift[Zero;y;raised]))(drow:derives G(row M n Zero y U x dh L))
 (du:derives G(Le(Succ ui)j))(dl:derives G(Le(Succ li)j))(ih:derives G(prior M rank))(lower:derives G(Le(Succ av)rank))
 (data:derives G(state M v(Succ(Succ n))(xt(xt D A)U)(Succ n)(xt D L)one raised(Add a j)(Add b j)j t B h z c d)):
 derives G(Eq a b).
Proof. eapply(final_using G M v n D y A U L x dh raised twice aa av ua ui la li a b j rank t B h z c d);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.
Theorem compare_using G M v n D y A U L x dh raised twice aa av ua ui la li a b j rank V R dr H c d
 (base:local_basis G M v n D A U L raised twice)
 (small:forall p,derives G(Le(nth p(inputs n D y A U L x dh ui li a b j)Zero)v))
 (ann:derives G(sorted M n D A aa av))(na:derives G(nf M n A))(arg:derives G(typed M n D y A))
 (lu:derives G(typed M(Succ n)(xt D A)U(srt ua)))(un:derives G(num M ua ui))
 (ll:derives G(typed M n D L(srt la)))(ln0:derives G(num M la li))
 (sh:derives G(raw M Shift[Zero;y;raised]))(drow:derives G(row M n Zero y U x dh L))
 (du:derives G(Le(Succ ui)j))(dl:derives G(Le(Succ li)j))(ih:ArithmeticDevelopedLowerSortReturn.witness G M rank)(lower:derives G(Le(Succ av)rank))
 (before:derives G(typed M(Succ(Succ n))(xt(xt D A)U)V(srt c)))(cn:derives G(num M c a))
 (after:derives G(typed M(Succ n)(xt D L)H(srt d)))(dn:derives G(num M d b))
 (rr:derives G(row M(Succ n)one raised V R dr H))(sz:forall p,derives G(Le(nth p[V;R;dr;H]Zero)v)):
 derives G(Eq a b).
Proof.
 pose(zero0:=fun p=>ArithmeticGreedyWalkBudget.member G v Zero _ (sz p)).
 assert(start:derives G(res M v(Succ(Succ n))(xt(xt D A)U)(Succ n)(xt D L)one raised a b Zero)).
 { eapply(ArithmeticFusedCodomainIteration.pack _ _ _ _ _ _ _ _ _ _ _ _ V R dr H c d).
   repeat first[exact before|exact cn|exact after|exact dn|exact rr|exact(zero0 0)|exact(zero0 1)|exact(zero0 2)|exact(zero0 3)|apply and_intro]. }
 pose(probe:=ArithmeticFusedCodomainIteration.run _ _ _ _ _ _ _ _ _ _ a b j base(small 10)(small 11)(small 12)start).
 eapply(ArithmeticFusedCodomainIteration.unpack _ _ _ _ _ _ _ _ _ _ _ _ _ probe);intros J f t raw1 h z ca cb move data.
 pose(later:=ArithmeticFusedCodomainIteration.later _ _ _ _ _ _ _ _ _ _ _ _ move base).
 repeat rewrite ArithmeticBinaryConstructors.binary_rename in data,later.
 pose proof(move _ lu)as lu0;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in lu0.
 pose proof(move _ ll)as ll0;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticArgumentPruning.unary_rename in ll0.
 eapply(final_using J (rename_parameters f M)(rn f v)(rn f n)(rn f D)(rn f y)(rn f A)(rn f U)(rn f L)(rn f x)(rn f dh)(rn f raised)(rn f twice)
  (rn f aa)(rn f av)(rn f ua)(rn f ui)(rn f la)(rn f li)(rn f a)(rn f b)(rn f j)(rn f rank)t raw1 h z ca cb later).
 - intro p;pose proof(move _ (small p))as s;destruct p as [|[|[|[|[|[|[|[|[|[|[|[|[|[|p]]]]]]]]]]]]]];
   try exact s;try (cbn[inputs nth rename_formula]in s;rewrite ArithmeticBinaryConstructors.binary_rename in s;exact s);destruct p;apply zero.
 - lift move ann ArithmeticWorkerBodyLabelledLambda.sorted_rename.
 - lift move na ArithmeticHereditaryNormalSyntax.normal_rename.
 - lift move arg ArithmeticFusedCompactVariableOrigin.typed_ren.
 - exact lu0.
 - lift move un ArithmeticFusedCodomainIteration.num_ren.
 - exact ll0.
 - lift move ln0 ArithmeticFusedCodomainIteration.num_ren.
 - lift move sh fact_rename.
 - lift move drow ArithmeticCapturedBinderRows.row_ren.
 - exact(move _ du).
 - exact(move _ dl).
 - exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ move ih).
 - exact(move _ lower).
 - exact data.
Qed.
Theorem compare G M v n D y A U L x dh raised twice aa av ua ui la li a b j rank V R dr H c d
 (base:local_basis G M v n D A U L raised twice)
 (small:forall p,derives G(Le(nth p(inputs n D y A U L x dh ui li a b j)Zero)v))
 (ann:derives G(sorted M n D A aa av))(na:derives G(nf M n A))(arg:derives G(typed M n D y A))
 (lu:derives G(typed M(Succ n)(xt D A)U(srt ua)))(un:derives G(num M ua ui))
 (ll:derives G(typed M n D L(srt la)))(ln0:derives G(num M la li))
 (sh:derives G(raw M Shift[Zero;y;raised]))(drow:derives G(row M n Zero y U x dh L))
 (du:derives G(Le(Succ ui)j))(dl:derives G(Le(Succ li)j))(ih:derives G(prior M rank))(lower:derives G(Le(Succ av)rank))
 (before:derives G(typed M(Succ(Succ n))(xt(xt D A)U)V(srt c)))(cn:derives G(num M c a))
 (after:derives G(typed M(Succ n)(xt D L)H(srt d)))(dn:derives G(num M d b))
 (rr:derives G(row M(Succ n)one raised V R dr H))(sz:forall p,derives G(Le(nth p[V;R;dr;H]Zero)v)):
 derives G(Eq a b).
Proof. eapply(compare_using G M v n D y A U L x dh raised twice aa av ua ui la li a b j rank V R dr H c d);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.

End ArithmeticFusedCodomainComparison.
Print Assumptions ArithmeticFusedCodomainComparison.compare.
