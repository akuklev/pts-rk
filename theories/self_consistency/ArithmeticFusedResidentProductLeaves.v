(** Retype an observed product with a variable or sort domain and sort
    codomain at a physical beta return, using its source Maximum row. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceLeafPackets ArithmeticTypedSourcePackets
 ArithmeticFusedResidentProductBody ArithmeticFusedResidentOperandReads ArithmeticFusedPathDeclarationSquarePrice ArithmeticTermTowerBounds
 ArithmeticFusedCompactVariableOrigin ArithmeticTypedSourceProductTyping ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders
 ArithmeticFusedCalleeProductRead ArithmeticFusedCalleeReadNormal ArithmeticCallBounds ArithmeticPairDeductions ArithmeticMaximumFunctionality
 ArithmeticBetaProductTyping ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticNormalizedFacts
 ArithmeticFusedRetainedCalleeFormation ArithmeticFusedResidentSortReturn ArithmeticNeutralClassifierReadback ArithmeticTreeDeductions ArithmeticTypedSortRule
 ArithmeticTypingContext ArithmeticFusedOperandBranches ArithmeticRankedLookupInterfaces ArithmeticFusedResidentBoundVariable ArithmeticSourceModelWitnesses.
Module ArithmeticFusedResidentProductLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar).
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation fund:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation comp:=ArithmeticTypedSourceProductTyping.components. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields. Local Abbreviation reads:=ArithmeticFusedResidentOperandReads.readings.
Local Abbreviation cert:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation receipt M:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac size1 m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
Local Opaque iterate.

Definition leaf(variable:bool):=unary(if variable then TVar else TSort).
Lemma leaf_ren variable a g:rn g(leaf variable a)=leaf variable(rn g a).
Proof. apply ArithmeticArgumentPruning.unary_rename. Qed.

Definition admissible G M (codvar:bool) name:Type:=if codvar then derives G(Not(num M name(Succ Zero))) else unit.
Lemma admissible_later G M flag name J g (m:ArithmeticSourceModelWitnesses.extends G J g)(ok:admissible G M flag name):
 admissible J(rename_parameters g M)flag(rn g name).
Proof. destruct flag;cbn[admissible]in *;[pose proof(m _ ok)as h;change (derives J(Not(rename_formula g(num M name(Succ Zero))))) in h;unfold num in h;rewrite fact_rename in h;exact h|exact tt]. Qed.

Lemma domain G variable M v n D ann ar U x d L name a
 (mm:derives G(conditions M))(paid:derives G(fund v M))(nn:derives G(Le n(iterate 1200 v)))(dd:derives G(Le D(iterate 1200 v)))
 (valid:derives G(wf M n D))(arg:reads G M v n D ar ann)(asc:derives G(Le(srt a)(iterate 1200 v)))
 (source:derives G(ty M(Succ n)(xt D ann)U(srt a)))(left:derives G(row M n Zero ar U x d L))(sl:derives G(Eq U(leaf variable name)))
 (ds:derives G(Le d(iterate 2352 v)))(ys:derives G(Le L(iterate 652 v))):derives G(typed M n D L(srt a)).
Proof.
 pose(pay:=ArithmeticFusedResidentProductBody.fee G M v 1200 paid ltac:(lia)).
 pose(ll:=transitive _ _ _ _ ys(height_monotone 652 1200 ltac:(lia)G v)).
 destruct variable.
  - apply and_intro.
    + eapply(ArithmeticFusedResidentOperandReads.variable G M v n D ar ann U name a x d L mm pay nn dd asc valid);[exact source|exact left|exact sl|
      exact ds|exact ys|exact arg].
    + eapply(ArithmeticFusedCalleeReadNormal.from_read G M M(iterate 1200 v)n x d L mm mm);[| |exact nn|exact ll|exact(and_right _ _ _ left)];
      rewrite <-iterate_add;eapply transitive with(t:=iterate 3413 v);first[apply height_monotone;lia|field paid].
  - eapply(ArithmeticFusedResidentProductBody.sort_at G M(iterate 1200 v)(Succ n)(xt D ann)n D Zero ar U name a x d L mm pay nn dd ll valid);[exact source|exact left|exact sl].
Qed.

Lemma components G variable codvar M v n D ar ann U V c ci x h y p name sort
 (mm:derives G(conditions M))(paid:derives G(fund v M))(nn:derives G(Le n(iterate 1200 v)))(dd:derives G(Le D(iterate 1200 v)))
 (valid:derives G(wf M n D))(arg:reads G M v n D ar ann)(number:derives G(num M c ci))(small:derives G(Le ci v))
 (cc:derives G(Le c v))(sb:derives G(Le h(iterate 2352 v)))(yb:derives G(Le y(iterate 652 v)))
 (obs:derives G(fields M false n Zero ar U V x h y p))(sl:derives G(Eq U(leaf variable name)))(sr:derives G(Eq V(leaf codvar sort)))
 a ai b bi (parts:derives G(comp M(Succ n)(xt D ann)U V ci a ai b bi))(safe:admissible G M codvar sort):derives G(ty M n D y(srt c)).
Proof.
 pose(res:=and_right _ _ _ obs). pose(endpoint:=and_left _ _ _ res).
 pose(children:=ArithmeticFusedCalleeProductRead.children _ _ _ _ _ endpoint yb).
 pose(left:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ res)))).
 pose(right:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ res)))).
 pose(times:=ArithmeticCapturedBinderRows.scripts G false h(p 3)(p 4)(and_left _ _ _ (and_right _ _ _ res))).
 pose(bound:=height_monotone 652 1200 ltac:(lia)G v). pose(ll:=transitive _ _ _ _ (and_left _ _ _ children)bound).
 pose(pay:=ArithmeticFusedResidentProductBody.fee G M v 1200 paid ltac:(lia)).
 pose(max0:=ArithmeticMaximumFunctionality.maximum_view G _ _ _ (Succ ai)bi ci(original_model _ _ mm)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ parts)))).
 pose(asc:=ArithmeticFusedResidentProductBody.grade G M v a ai mm paid(and_left _ _ _ parts)
 (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (and_left _ _ _ max0))small)).
 pose(dom:=domain G variable M v n D ann ar U(p 1)(p 3)(p 5)name a mm paid nn dd valid arg asc ltac:(field parts)left sl
 (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (and_left _ _ _ times))sb)(and_left _ _ _ children)).
 pose(ext:=ArithmeticFusedResidentProductBody.extend G M v n D(p 5)a ai mm paid nn dd ll dom(and_left _ _ _ parts)).
 pose(sn:=and_left _ _ _ (and_right _ _ _ ext)). pose(db:=and_right _ _ _ (and_right _ _ _ ext)).
 pose(hb:=transitive _ _ _ _ (and_right _ _ _ children)(height_monotone 652 1456 ltac:(lia)G v)).
 assert(cod:derives G(typed M(Succ n)(xt D(p 5))(p 6)(srt b))).
 {destruct codvar.
  - pose(bsc:=ArithmeticFusedResidentProductBody.grade G M v b bi mm paid(and_left _ _ _ (and_right _ _ _ parts))
    (transitive _ _ _ _ (and_left _ _ _ (and_right _ _ _ max0))small)).
    apply and_intro.
    + exact(ArithmeticFusedResidentBoundVariable.unselected G M v n D ann ar U(p 1)(p 3)(p 5)(p 0)V(p 2)(p 4)(p 6)sort b mm paid nn dd ll
      (and_right _ _ _ dom)valid(and_left _ _ _ ext)sn db(transitive _ _ _ _ bsc(height_monotone 1200 1456 ltac:(lia)G v))hb ltac:(field parts)sr safe left right).
    + eapply(ArithmeticFusedCalleeReadNormal.from_read G M M(iterate 1456 v)(Succ n)(p 2)(p 4)(p 6)mm mm);[| |exact sn|exact hb|exact(and_right _ _ _ right)];
      rewrite <-iterate_add;eapply transitive with(t:=iterate 3413 v);first[apply height_monotone;lia|field paid].
  - exact(ArithmeticFusedResidentProductBody.sort_at G M(iterate 1456 v)(Succ(Succ n))(xt(xt D ann)U)(Succ n)(xt D(p 5))(Succ Zero)(p 0)V sort b(p 2)(p 4)(p 6)
    mm(ArithmeticFusedResidentProductBody.fee G M v 1456 paid ltac:(lia))sn db hb(and_left _ _ _ ext)ltac:(field parts)right sr). }
 pose(assembled:=ArithmeticFusedResidentProductBody.assemble G M v n D U V(p 5)(p 6)ann a ai b bi c ci mm paid nn dd
 (transitive _ _ _ _ (left_equality _ _ _ _ endpoint yb)bound)(transitive _ _ _ _ cc(increasing 1200 G v))parts number dom cod).
 pose(out:=symmetry _ _ _ endpoint);eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ assembled)];eqs.
Qed.

Lemma at_rows G variable codvar M v n D ar ann U V c ci x h y name sort
 (mm:derives G(conditions M))(paid:derives G(fund v M))(nn:derives G(Le n(iterate 1200 v)))(dd:derives G(Le D(iterate 1200 v)))
 (valid:derives G(wf M n D))(arg:reads G M v n D ar ann)(number:derives G(num M c ci))(cc:derives G(Le c v))
 (sb:derives G(Le h(iterate 2352 v)))(yb:derives G(Le y(iterate 652 v)))(op:derives G(row M n Zero ar(pi U V)x h y))
 (sl:derives G(Eq U(leaf variable name)))(sr:derives G(Eq V(leaf codvar sort))) a ai b bi
 (parts:derives G(comp M(Succ n)(xt D ann)U V ci a ai b bi))(safe:admissible G M codvar sort):derives G(ty M n D y(srt c)).
Proof.
 pose(small:=transitive _ _ _ _ (ArithmeticTypedSortRule.numeral_value G _ _ c ci(original_model _ _ mm)number)cc).
 eapply(ArithmeticCapturedPairedBinders.one G M false n Zero ar(pi U V)U V x h y _ mm(eq_reflexivity _ _)op).
 intros J g p m obs;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 pose proof(m _ sl)as l;cbn[rename_formula]in l;rewrite leaf_ren in l.
 pose proof(m _ sr)as r;cbn[rename_formula]in r;rewrite leaf_ren in r.
 pose proof(m _ parts)as src;rewrite ArithmeticTypedSourceProductTyping.components_rename,ArithmeticBinaryConstructors.binary_rename in src.
 exact(components J variable codvar(rename_parameters g M)(rn g v)(rn g n)(rn g D)(rn g ar)(rn g ann)(rn g U)(rn g V)(rn g c)(rn g ci)(rn g x)(rn g h)(rn g y)p(rn g name)(rn g sort)
 ltac:(lift m mm conditions_rename)ltac:(lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren)ltac:(size1 m nn)ltac:(size1 m dd)
 ltac:(unfold wf in valid;lift m valid ArithmeticNormalizedFacts.fact_rename)(ArithmeticFusedResidentOperandReads.later _ _ _ _ _ _ _ _ _ m arg)
 ltac:(unfold num in number;lift m number fact_rename)(m _ small)(m _ cc)ltac:(size1 m sb)ltac:(size1 m yb)obs l r(rn g a)(rn g ai)(rn g b)(rn g bi)src(admissible_later _ _ _ _ _ _ m safe)).
Qed.
Definition family variable codvar name sort:=pi(leaf variable name)(leaf codvar sort).
Lemma family_ren variable codvar name sort g:rn g(family variable codvar name sort)=family variable codvar(rn g name)(rn g sort).
Proof. unfold family;rewrite ArithmeticBinaryConstructors.binary_rename,!leaf_ren;reflexivity. Qed.

Lemma at_grade G variable codvar M v n D ar ann c ci x h y name sort (t:=family variable codvar name sort)
 (mm:derives G(conditions M))(paid:derives G(fund v M))(nn:derives G(Le n(iterate 1200 v)))(dd:derives G(Le D(iterate 1200 v)))
 (valid:derives G(wf M n D))(arg:reads G M v n D ar ann)(number:derives G(num M c ci))(cc:derives G(Le c v))
 (sb:derives G(Le h(iterate 2352 v)))(yb:derives G(Le y(iterate 652 v)))(op:derives G(row M n Zero ar t x h y))
 (source:derives G(typed M(Succ n)(xt D ann)t(srt c)))(safe:admissible G M codvar sort):derives G(ty M n D y(srt c)).
Proof.
 eapply(ArithmeticBetaProductTyping.at_sort G M(Succ n)(xt D ann)(leaf variable name)(leaf codvar sort)(srt c)c ci _ mm
 (and_right _ _ _ source)(and_left _ _ _ source)(eq_reflexivity _ _)number).
 intros J g a ai b bi m parts;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 rewrite ArithmeticBinaryConstructors.binary_rename,!leaf_ren in parts.
 pose proof(m _ op)as rd;unfold t in rd;rewrite ArithmeticCapturedBinderRows.row_ren,family_ren in rd.
 exact(at_rows J variable codvar(rename_parameters g M)(rn g v)(rn g n)(rn g D)(rn g ar)(rn g ann)(leaf variable(rn g name))(leaf codvar(rn g sort))(rn g c)(rn g ci)
 (rn g x)(rn g h)(rn g y)(rn g name)(rn g sort)ltac:(lift m mm conditions_rename)ltac:(lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren)
 ltac:(size1 m nn)ltac:(size1 m dd)ltac:(unfold wf in valid;lift m valid ArithmeticNormalizedFacts.fact_rename)
 (ArithmeticFusedResidentOperandReads.later _ _ _ _ _ _ _ _ _ m arg)ltac:(unfold num in number;lift m number fact_rename)(m _ cc)
 ltac:(size1 m sb)ltac:(size1 m yb)rd(eq_reflexivity _ _)(eq_reflexivity _ _)a ai b bi parts(admissible_later _ _ _ _ _ _ m safe)).
Qed.

Theorem at_family G variable codvar M v n D ar ann t B ca av cb bv c x h y name sort
 (mm:derives G(conditions M))(paid:derives G(fund v M))(nn:derives G(Le n(iterate 1200 v)))(dd:derives G(Le D(iterate 1200 v)))
 (arg:reads G M v n D ar ann)(cc:derives G(Le c v))(sb:derives G(Le h(iterate 2352 v)))(yb:derives G(Le y(iterate 652 v)))
 (op:derives G(row M n Zero ar t x h y))(shape:derives G(Eq t(family variable codvar name sort)))
 (cal:derives G(cert M n D ann t B ca av cb bv))(cls:derives G(receipt M n ar B(srt c)))(safe:admissible G M codvar sort):derives G(ty M n D y(srt c)).
Proof.
 pose(tag:=ArithmeticFusedResidentProductBody.original G M n D ar ann t B ca av cb bv c _ _ mm cal cls shape).
 pose(old:=and_right _ _ _ (and_right _ _ _ cal)).
 assert(formed:derives G(typed M(Succ n)(xt D ann)(family variable codvar name sort)(srt c))).
 {apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ old)| |exact(and_right _ _ _ old)];eqs. }
 pose(valid:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mm)
 (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ cal))))).
 pose(rd:=ArithmeticFusedOperandBranches.change_row _ _ _ _ _ _ _ _ _ _ shape op).
 eapply(ArithmeticBetaProductTyping.sort G M(Succ n)(xt D ann)(leaf variable name)(leaf codvar sort)(srt c)_ mm(and_left _ _ _ formed)).
 intros J g s i m eq0 number;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 rewrite ArithmeticArgumentPruning.unary_rename in eq0.
 pose(code:=symmetry _ _ _ (ArithmeticTreeDeductions.unary_injective _ _ _ _ eq0)).
 assert(num0:derives J(num(rename_parameters g M)(rn g c)i))by(eapply ArithmeticFactTransport.transport;[|exact number];eqs).
 pose proof(m _ rd)as read0;rewrite ArithmeticCapturedBinderRows.row_ren,family_ren in read0.
 pose proof(m _ formed)as src;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename,family_ren,ArithmeticArgumentPruning.unary_rename in src.
 exact(at_grade J variable codvar(rename_parameters g M)(rn g v)(rn g n)(rn g D)(rn g ar)(rn g ann)(rn g c)i(rn g x)(rn g h)(rn g y)(rn g name)(rn g sort)
 ltac:(lift m mm conditions_rename)ltac:(lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren)ltac:(size1 m nn)ltac:(size1 m dd)
 ltac:(lift m valid ArithmeticNormalizedFacts.fact_rename)(ArithmeticFusedResidentOperandReads.later _ _ _ _ _ _ _ _ _ m arg)num0(m _ cc)
 ltac:(size1 m sb)ltac:(size1 m yb)read0 src(admissible_later _ _ _ _ _ _ m safe)).
Qed.
Definition body variable:=family variable false.
Lemma body_ren variable name sort g:rn g(body variable name sort)=body variable(rn g name)(rn g sort).
Proof. apply family_ren. Qed.

Theorem at_return G variable M v n D ar ann t B ca av cb bv c x h y name sort
 (mm:derives G(conditions M))(paid:derives G(fund v M))(nn:derives G(Le n(iterate 1200 v)))(dd:derives G(Le D(iterate 1200 v)))
 (arg:reads G M v n D ar ann)(cc:derives G(Le c v))(sb:derives G(Le h(iterate 2352 v)))(yb:derives G(Le y(iterate 652 v)))
 (op:derives G(row M n Zero ar t x h y))(shape:derives G(Eq t(body variable name sort)))
 (cal:derives G(cert M n D ann t B ca av cb bv))(cls:derives G(receipt M n ar B(srt c))):derives G(ty M n D y(srt c)).
Proof. exact(at_family G variable false M v n D ar ann t B ca av cb bv c x h y name sort mm paid nn dd arg cc sb yb op shape cal cls tt). Qed.
End ArithmeticFusedResidentProductLeaves.
Print Assumptions ArithmeticFusedResidentProductLeaves.at_return.
Print Assumptions ArithmeticFusedResidentProductLeaves.at_family.
