(** Install registered grade queries on the edges of the ranked sweep.
    A recursive application can then use both actual child responses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticOffsetSubstitutionSetup ArithmeticSelectedStampWitness ArithmeticRankedOccurrenceInduction
 ArithmeticFusedSelectedQueryPolicy ArithmeticLiftedPassInvariant ArithmeticUniformSweepWitness ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance
 ArithmeticUniformSweepActions ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDevelopedPhysicalSourceQueries ArithmeticDigitSubstitution
 ArithmeticSubstitutionComposition ArithmeticFormulaSubstitution ArithmeticRankedRedexProgram.
Module ArithmeticDevelopedPhysicalQueryMotive.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Module Import H:=ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation Omap:=ArithmeticOffsetSubstitutionSetup.map_parameters. Local Abbreviation Oren:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation Osub:=ArithmeticOffsetSubstitutionSetup.subst_parameters.
Local Abbreviation Xmap:=ArithmeticSelectedStampWitness.map_settings. Local Abbreviation Xren:=ArithmeticSelectedStampWitness.ren. Local Abbreviation Xsub:=ArithmeticSelectedStampWitness.sub.
Local Abbreviation resp:=ArithmeticDevelopedPhysicalSourceQueries.response. Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env.
Local Abbreviation tail:=ArithmeticLiftedPassInvariant.tail. Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test.
Local Abbreviation edge:=ArithmeticUniformSweepWitness.edge. Local Abbreviation origin:=ArithmeticUniformSweepWitness.origin.
Local Abbreviation enabled:=ArithmeticUniformSweepSite.allowed. Local Abbreviation site:=ArithmeticUniformSweepSite.site.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation one:=(Succ Zero).
Local Abbreviation pair:=ArithmeticUniformSweepWitness.payload.
Lemma Xext X (f g:term->term)(eq:forall t,f t=g t):Xmap f X=Xmap g X.
Proof. destruct X;unfold Xmap;cbn;f_equal;first[apply map_parameters_ext|apply ArithmeticTypingOffsetParameters.map_parameters_ext|apply eq];exact eq. Qed.
Lemma Xcomp X (f g:term->term):Xmap g(Xmap f X)=Xmap(fun t=>g(f t))X.
Proof. destruct X;unfold Xmap;cbn;rewrite map_parameters_compose,ArithmeticTypingOffsetParameters.map_parameters_compose;reflexivity. Qed.
Definition address depth (a:fs) (i:nat):=match i with 0=>Succ depth|S j=>a(S j)end.
Definition request X Z P w K Y addr D n k arg (p:fs) depth t l y b:=
 let e:=env p in Imp(Eq depth(st e n))(resp(Xsub e X)(st e Z)(Osub e P)(sub e w)
 (subst_parameters e K)(subst_parameters e Y)(address depth(sub e addr))(st e D)p depth(st e k)(st e arg)t l y b).
Lemma request_ext X Z P w K Y addr D n k arg p q depth t l y b (pq:forall i,p i=q i):
 request X Z P w K Y addr D n k arg p depth t l y b=request X Z P w K Y addr D n k arg q depth t l y b.
Proof.
 assert(eq:forall i,env p i=env q i)by(intro i;apply pq).
 assert(terms:forall t,st(env p)t=st(env q)t)by(intro u;apply subst_term_ext;exact eq).
 unfold request,Xsub,Osub,subst_parameters;rewrite (Xext X _ _ terms),(ArithmeticOffsetSubstitutionSetup.map_parameters_ext P _ _ terms),
 (map_parameters_ext K _ _ terms),(map_parameters_ext Y _ _ terms),!terms.
 f_equal;apply ArithmeticDevelopedPhysicalSourceQueries.response_ext;first[intro i;apply terms|intros [|i];[reflexivity|apply terms]|exact pq].
Qed.
Local Ltac compose_maps:=
 unfold Xren,Xsub,Oren,Osub,rename_parameters,subst_parameters;rewrite Xcomp,ArithmeticOffsetSubstitutionSetup.map_parameters_compose,!map_parameters_compose.
Lemma request_ren X Z P w K Y addr D n k arg p depth t l y b f:
 rename_formula f(request X Z P w K Y addr D n k arg p depth t l y b)=
 request X Z P w K Y addr D n k arg(ren f p)(rn f depth)(rn f t)(rn f l)(rn f y)(rn f b).
Proof.
 unfold request;cbn[rename_formula];rewrite ArithmeticDevelopedPhysicalSourceQueries.response_ren;compose_maps.
 pose(eq:=fun t=>ArithmeticDigitSubstitution.rename_subst_term t f(env p)).
 rewrite(Xext X _ _ eq),(ArithmeticOffsetSubstitutionSetup.map_parameters_ext P _ _ eq),(map_parameters_ext K _ _ eq),(map_parameters_ext Y _ _ eq),!ArithmeticDigitSubstitution.rename_subst_term.
 f_equal;apply ArithmeticDevelopedPhysicalSourceQueries.response_ext;first[intro i;apply eq|intros [|i];[reflexivity|apply eq]|reflexivity].
Qed.
Lemma request_sub X Z P w K Y addr D n k arg p depth t l y b f:
 subst_formula f(request X Z P w K Y addr D n k arg p depth t l y b)=
 request X Z P w K Y addr D n k arg(sub f p)(st f depth)(st f t)(st f l)(st f y)(st f b).
Proof.
 unfold request;cbn[subst_formula];rewrite ArithmeticDevelopedPhysicalSourceQueries.response_sub;compose_maps.
 pose(eq:=fun t=>ArithmeticSubstitutionComposition.term_comp t f(env p)).
 rewrite(Xext X _ _ eq),(ArithmeticOffsetSubstitutionSetup.map_parameters_ext P _ _ eq),(map_parameters_ext K _ _ eq),(map_parameters_ext Y _ _ eq),!ArithmeticSubstitutionComposition.term_comp.
 f_equal;apply ArithmeticDevelopedPhysicalSourceQueries.response_ext;first[intro i;apply eq|intros [|i];[reflexivity|apply eq]|reflexivity].
Qed.
Definition action A X Z P w K Y addr D n k arg(p:fs)d depth t l g h:=And(test A p d depth t l g h)
 (Imp(Eq d one)(request X Z P w K Y addr D n k arg(tail 3 p)depth(p 0)(p 1)t l)).
Definition monitor A X Z P w K Y addr D n k arg:=ArithmeticRankedOccurrenceInduction.Motive(action A X Z P w K Y addr D n k arg)
 (fun p d m t l g h=>ltac:(unfold action,request;repeat first[apply ArithmeticRankedOccurrenceInduction.test_bounded|apply ArithmeticDevelopedPhysicalSourceQueries.response_bounded|apply bounded_and|apply bounded_imp|apply bounded_eq]))
 (fun p q d m t l g h eq=>ltac:(unfold action;rewrite(ArithmeticRankedOccurrenceInduction.test_ext A p q _ _ _ _ _ _ eq),(eq 0),(eq 1);
 f_equal;f_equal;apply request_ext;intro i;apply eq))
 (fun p d m t l g h f=>ltac:(unfold action;cbn[rename_formula];rewrite ArithmeticRankedOccurrenceInduction.test_rename,request_ren;reflexivity))
 (fun p d m t l g h f=>ltac:(unfold action;cbn[subst_formula];rewrite ArithmeticRankedOccurrenceInduction.test_subst,request_sub;reflexivity)).
Lemma read_edge G A X Z P w K Y addr D n k arg p depth t l g h y b flag
 (v:derives G(edge(monitor A X Z P w K Y addr D n k arg)p depth t l g h y b flag)):
 derives G(request X Z P w K Y addr D n k arg p depth t l y b).
Proof. exact(imp_elim _ _ _ (and_right _ _ _ v)(eq_reflexivity _ _)). Qed.
Lemma install_edge G A X Z P w K Y addr D n k arg p depth t l g h y b flag
 (base:derives G(edge A p depth t l g h y b flag))(value:derives G(request X Z P w K Y addr D n k arg p depth t l y b)):
 derives G(edge(monitor A X Z P w K Y addr D n k arg)p depth t l g h y b flag).
Proof. apply and_intro;[exact base|apply imp_intro,under;exact value]. Qed.
Lemma enter G A X Z P w K Y addr D n k arg p m t l g h (base:derives G(origin A p m t l g h)):
 derives G(origin(monitor A X Z P w K Y addr D n k arg)p m t l g h).
Proof. apply and_intro;[exact base|apply imp_intro;eapply ArithmeticLiftedPassInvariant.impossible;apply here]. Qed.
Lemma permit G A X Z P w K Y addr D n k arg p q (base:derives G(enabled A p q)):
 derives G(enabled(monitor A X Z P w K Y addr D n k arg)p q).
Proof. apply and_intro;[exact base|apply imp_intro;eapply ArithmeticLiftedPassInvariant.next_impossible;apply symmetry,here]. Qed.
Definition base_site G A X Z P w K Y addr D n k arg p q d kind s y
 (view:site G(monitor A X Z P w K Y addr D n k arg)p q d kind s y):site G A p q d kind s y.
Proof. destruct view as [U B C T E P0 O N V];constructor;[exact U|exact(and_left _ _ _ B)|exact C|exact T|exact E|exact P0|exact(and_left _ _ _ O)|exact N|exact V]. Defined.
Lemma base_child G A X Z P w K Y addr D n k arg p d m t l g h y b flag
 (v:derives G(pair(monitor A X Z P w K Y addr D n k arg)p d m t l g h y b flag)):
 derives G(pair A p d m t l g h y b flag).
Proof.
 apply and_intro;[exact(and_left _ _ _ v)|apply and_intro;[exact(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ v)))|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ v)))] ].
Qed.
Theorem base_call G A X Z P w K Y addr D n k arg p d kind s r
 (kids:derives G(call(monitor A X Z P w K Y addr D n k arg)p d kind s r)):derives G(call A p d kind s r).
Proof. apply and_intro;eapply base_child;[exact(and_left _ _ _ kids)|exact(and_right _ _ _ kids)]. Qed.
Lemma evaluated G X Z P w K Y addr D n k arg p f depth t l y b
 (vars:forall i,env p i=Var(f i))(hit:derives G(Eq depth(rn f n)))
 (result:derives G(request X Z P w K Y addr D n k arg p depth t l y b)):
 derives G(resp(Xren f X)(rn f Z)(Oren f P)(ren f w)(rename_parameters f K)(rename_parameters f Y)(address depth(ren f addr))(rn f D)p depth(rn f k)(rn f arg)t l y b).
Proof.
 assert(terms:forall u,st(env p)u=rn f u)by(intro u;rewrite(subst_term_ext u _ _ vars);apply ArithmeticSubstitutionComposition.term_variables).
 unfold request,Xsub,Osub,subst_parameters in result;rewrite (Xext X _ _ terms),(ArithmeticOffsetSubstitutionSetup.map_parameters_ext P _ _ terms),(map_parameters_ext K _ _ terms),(map_parameters_ext Y _ _ terms),!terms in result.
 pose(got:=imp_elim _ _ _ result hit).
 erewrite(ArithmeticDevelopedPhysicalSourceQueries.response_ext _ _ _ _ (ren f w) _ _ _ (address depth(ren f addr)) _ _ p)in got;
 [exact got|intro i;apply terms|intros [|i];[reflexivity|apply terms]|reflexivity].
Qed.
End ArithmeticDevelopedPhysicalQueryMotive.
Print Assumptions ArithmeticDevelopedPhysicalQueryMotive.base_call.
