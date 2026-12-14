(** Locate a literal typing application under conversions by induction on
    its original proof code, preserving the selected tagger outputs. *)
From ManuscriptSourceSix Require Export ApplicationHeadPacket.
From ManuscriptArithmeticElaboration Require Import LeafOccurrence.
From ManuscriptArithmeticDecoration Require Import TagInduction TagInductionRules TagInductionChildren TagPackets SubjectTags Storage.
From PTSrk.SelfConsistency Require Import ArithmeticHornProofs ArithmeticHornInstanceSyntax ArithmeticCallCongruence ArithmeticBinaryConstructors ArithmeticCallArguments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation ap:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation tr W R c j:=(fact R(Succ W)Tree[c;j]).
Local Abbreviation kids W R cs js:=(fact R(Succ W)Children[cs;codes js]).
Local Abbreviation tag W H c x h:=(SubjectTags.row(ceiling W)H c x h).
Local Abbreviation key k xs:=(pair_term(nc(SubjectTags.number k))(codes xs)).
Definition goal (e:nat->term)c j:=Imp(tag(e 0)(e 2)c(e 7)(e 8))
 (Imp(observed(e 0)j(e 3)(e 4)(ap(e 5)(e 6)))(ApplicationHeadPacket.head e)).
Definition template:=goal(fun i=>Var(2+i))(Var 1)(Var 0).
Lemma value e c j:result template e c j=goal e c j.
Proof. unfold result,template,goal,SubjectTags.row;cbn[subst_formula];rewrite observed_sub,ApplicationHeadPacket.head_sub,fact_subst;reflexivity. Qed.
Lemma small:bounded template.
Proof. unfold template,goal;apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply bounded_ex;constructor|apply ApplicationHeadPacket.small]]. Qed.
Lemma retag G W H c v x h (eq:derives G(Eq c v))(P:derives G(tag W H c x h)):derives G(tag W H v x h).
Proof. eapply ArithmeticCallArguments.three_equal;[exact eq|apply eq_reflexivity|apply eq_reflexivity|exact P]. Qed.
Lemma direct G W R H c cs d C f u A B T x h
 (m:derives G(model W R(Succ W)))(given_tag:derives G(tag W H c x h))
 (rt:derives G(Eq(pair_term(tj d C(ap f u)T)(pair_term(key application_case[d;C;A;B;f;u])cs))c))
 (src:derives G(tr W R c(tj d C(ap f u)T)))(ls:derives G(kids W R cs[tj d C f(pi A B);tj d C u A])):
 derives G(ApplicationHeadPacket.head(ApplicationHeadPacket.env W R H d C f u x h)).
Proof.
 eapply(TagInductionChildren.open_list 2 G W R cs [tj d C f(pi A B);tj d C u A]);[reflexivity|exact m|exact ls|].
 intros J z mv ps size list_eq trees;destruct ps as [|p [|q [|extra rest]]];try discriminate.
 rewrite ApplicationHeadPacket.head_ren. pose(C0:=ApplicationChildren.code(rn z d)(rn z C)(rn z f)(rn z u)(rn z A)(rn z B)(rn z T)p q).
 pose(K0:=key application_case[rn z d;rn z C;rn z A;rn z B;rn z f;rn z u]).
 assert(root:derives J(Eq C0(rn z c))).
 { eapply transitivity;[|exact(mv _ rt)]. apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact list_eq]. }
 pose proof(mv _ src)as s;pose proof(mv _ ls)as l;pose proof(mv _ given_tag)as t.
 rewrite fact_rename in s,l;cbn[map]in s,l;rewrite ArithmeticTypedSourceApplicationRules.codes_rename in l;cbn[map]in l.
 unfold SubjectTags.row in t;rewrite fact_rename in t;cbn[map]in t.
 pose(source:=two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ root)(eq_reflexivity _ _)s).
 pose(children:=two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ list_eq)(eq_reflexivity _ _)l).
 pose(tagged:=retag J(rn z W)(rn z H)(rn z c)C0(rn z x)(rn z h)(symmetry _ _ _ root)t).
 pose(one:=trees 0 ltac:(cbn;lia));pose(two:=trees 1 ltac:(cbn;lia)).
 pose(op_type:=SelectionBounds.classifier_room _ _ _ _ _ _ _ _ one).
 pose(result_type:=SelectionBounds.classifier_room _ _ _ _ _ _ _ _ source).
 pose(bp:=OriginalPackets.within _ _ _ _ _ 0 one);pose(bq:=OriginalPackets.within _ _ _ _ _ 0 two).
 apply(ApplicationHeadPacket.store _ _ (rn z A)(rn z B)(rn z T)p q).
 - exact(and_intro _ _ _ children(and_intro _ _ _ source tagged)).
 - intros [|[|[|[|[|i]]]]] hi;try lia;cbn[SignedRows.regs nth].
   3:exact result_type. 3:exact bp. 3:exact bq.
   all: eapply transitive;[|exact op_type];eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
   + apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound.
   + apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
Qed.
Lemma converted G e c cs d D t A B level (m:certificate G e)(tags:derives G(SubjectTags.model(ceiling(e 0))(e 2)))
 (hd:derives G(Eq d(e 3)))(hD:derives G(Eq D(e 4)))(ht:derives G(Eq t(ap(e 5)(e 6))))
 (rt:derives G(Eq(pair_term(tj d D t B)(pair_term(key conversion_case[d;D;t;A;B;level])cs))c))
 (src:derives G(tr(e 0)(e 1)c(tj d D t B)))(ls:derives G(kids(e 0)(e 1)cs[tj d D t A;ej d D A B(unary TSort level)]))
 (selected:derives G(tag(e 0)(e 2)c(e 7)(e 8)))(past:derives G(ArithmeticInductionSyntax.before(property template e)c)):
 derives G(ApplicationHeadPacket.head e).
Proof.
 eapply(LeafOccurrence.open_node G(e 0)(e 1)c cs conversion_case _ [d;D;t;A;B;level]
 [tj d D t A;ej d D A B(unary TSort level)] _ eq_refl eq_refl m rt src ls).
 intros J f mv ps regs same bound strict got;rewrite ApplicationHeadPacket.head_ren.
 pose proof(mv _ tags)as M;rewrite TagInductionRules.model_ren in M.
 pose proof(mv _ selected)as P;unfold SubjectTags.row in P;rewrite fact_rename in P;cbn[map]in P.
 pose(parent:=retag _ _ _ _ _ _ _ (symmetry _ _ _ same)P).
 pose(child:=TaggerSplit.conversion_child _ _ _ _ _ _ M parent).
 pose proof(mv _ past)as hist;rewrite ArithmeticInductionSyntax.before_rename,property_rename in hist.
 pose(slot:=got 0 ltac:(cbn;lia)).
 pose proof(prior _ template (acted f e)(rn f c)(nth 0 ps Zero) _ hist(strict 0 ltac:(cbn;lia))slot)as ih;rewrite value in ih.
 eapply imp_elim;[exact(imp_elim _ _ _ ih child)|].
 eapply LeafOccurrence.intro_obs;[exact slot|exact(mv _ hd)|exact(mv _ hD)|exact(mv _ ht)].
Qed.
Local Ltac start h :=
 intros G e c cs tables raw rt tree kids0 _ guards past _;rewrite value;unfold goal;apply imp_intro;
 eapply LeafOccurrence.opening;intros J f full T h;rewrite ApplicationHeadPacket.head_ren;
 assert(mf:extends G J f)by(intros F wp;exact(full _ (under _ _ _ wp))).
Local Ltac reject_j := let h:=fresh "match0" in start h;apply false_elim;
 first[eapply(ArithmeticTreeDeductions.unary_distinct _ GEmpty CVar);[discriminate|exact h]|
 eapply(ArithmeticTreeDeductions.unary_distinct _ ERefl CVar);[discriminate|exact h]].
Local Ltac fields h := destruct (ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ h) as [hd [hD [ht _]]].
Local Ltac source_tables tables raw mf kids0 tree full G e c :=
 unfold assumptions in tables;rewrite TagPackets.ambient_exact in tables;
 pose proof(mf _ tables)as tg;rewrite TagInductionRules.model_ren in tg;
 unfold certificate in raw;pose proof(mf _ raw)as mm;rewrite model_rename in mm;
 pose proof(mf _ kids0)as items;rewrite fact_rename in items;pose proof(mf _ tree)as src;
 unfold source in src;rewrite fact_rename in src;
 pose proof(full _ (here G (tag(e 0)(e 2)c(e 7)(e 8))))as sel;
 unfold SubjectTags.row in sel;rewrite fact_rename in sel;cbn[map]in sel.
Lemma cases:rule_cases_with_prior template TagPackets.ambient.
Proof.
 unfold rule_cases_with_prior;cbn[ArithmeticCheckerRules.rules cases_with_prior all_layouts fst snd].
 repeat split;try exact tt.
 1,2:reject_j.
 - start seen;fields seen. apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ TSort TApp);[discriminate|exact ht].
 - start seen;fields seen. apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ TVar TApp);[discriminate|exact ht].
 - start seen;fields seen. apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ TPi TApp);[discriminate|exact ht].
 - start seen;fields seen. apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ TLam TApp);[discriminate|exact ht].
 - start seen;fields seen;source_tables tables raw mf kids0 tree full G e c.
   pose(F:=ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ ht).
   pose(U:=ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ ht).
   eapply (move_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hD F U).
   exact(direct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mm sel(mf _ rt)src items).
 - start seen;fields seen;source_tables tables raw mf kids0 tree full G e c.
   pose proof(mf _ past)as hist;rewrite ArithmeticInductionSyntax.before_rename,property_rename in hist.
   eapply(converted J(acted f e));[exact mm|exact tg|exact hd|exact hD|exact ht|exact(mf _ rt)|exact src|exact items|exact sel|exact hist].
 - reject_j.
 - reject_j.
 - reject_j.
 - reject_j.
 - reject_j.
 - reject_j.
 - reject_j.
 - reject_j.
Qed.
Theorem from_tree G W R H c d C f u T x h
 (raw:derives G(model W R(Succ W)))(tags:derives G(SubjectTags.model(ceiling W)H))
 (tree:derives G(tr W R c(tj d C(ap f u)T)))(selection:derives G(tag W H c x h)):
 derives G(ApplicationHeadPacket.head(ApplicationHeadPacket.env W R H d C f u x h)).
Proof.
 pose(e:=ApplicationHeadPacket.env W R H d C f u x h).
 assert(tables:assumptions G TagPackets.ambient e)by(unfold assumptions;rewrite TagPackets.ambient_exact;exact tags).
 pose proof(tree_with_prior _ template _ e c _ small cases tables raw tree)as inv;rewrite value in inv.
 eapply imp_elim;[exact(imp_elim _ _ _ inv selection)|eapply LeafOccurrence.intro_obs;[exact tree|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity]].
Qed.
Print Assumptions direct.
Print Assumptions converted.
Print Assumptions from_tree.
