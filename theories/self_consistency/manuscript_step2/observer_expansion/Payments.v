(** Build a proof list for every demanded token of an arbitrary coded domain.
    The selected variable can pay any entry using its literal CVar witness. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export Domain BankBounds.
From PTSrk.SelfConsistency Require Import ArithmeticPrefixRules ArithmeticInductionSyntax ArithmeticStrongInduction
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticCallBounds ArithmeticDiscreteOrder
 ArithmeticPairDeductions ArithmeticFactTransport ArithmeticClauseFormula.
From PTSrk.FiniteObservations Require Import ArgumentSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation empty := (atom GEmpty).
Local Abbreviation cv := (atom CVar).
Definition serve z xs q := Imp(mem z xs q)(obs z q cv).
Definition payable z xs := BAll (bound z)(serve (act S z)(sh xs)(Var 0)).
Definition payload z xs ds:=And(budget(bound z)xs ds)(BankSyntax.args z xs ds).
Definition filled z xs := BEx (BankSyntax.limit(bound z))(payload (act S z)(sh xs)(Var 0)).
Definition task z xs:=Imp(Le xs (bound z))(Imp(dom z xs)(Imp(payable z xs)(filled z xs))).
Definition prop z:=task (act S z)(Var 0).
Ltac parts := unfold task,filled,payable,payload,serve,mem,obs,observes,dom,BankSyntax.args,BEx,BAll.
Lemma bud_ren B i x f:rename_formula f(budget B i x)=budget(rn f B)(rn f i)(rn f x). Proof. reflexivity. Qed.
Lemma bud_sub B i x s:subst_formula s(budget B i x)=budget(subst_term s B)(subst_term s i)(subst_term s x). Proof. reflexivity. Qed.
Lemma lim_ren B f:rn f(BankSyntax.limit B)=BankSyntax.limit(rn f B). Proof. reflexivity. Qed.
Lemma lim_sub B s:subst_term s(BankSyntax.limit B)=BankSyntax.limit(subst_term s B). Proof. reflexivity. Qed.
Lemma task_ren z xs f:rename_formula f(task z xs)=task(act f z)(rn f xs).
Proof. parts;cbn [rename_formula];rewrite !fact_rename;cbn [map rename_term];unfold act,bound;rewrite ?bud_ren,?lim_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma task_inst z xs:inst xs(prop z)=task z xs.
Proof. unfold prop,inst;parts;cbn [subst_formula];rewrite !fact_subst;cbn [map subst_term];unfold bound,act.
 rewrite ?bud_sub,?lim_sub;repeat rewrite ArithmeticDigitSubstitution.lift_shift;rewrite ?lim_sub;repeat rewrite instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren z f:rename_formula (lift_rename f)(prop z)=prop(act f z).
Proof. unfold prop;rewrite task_ren;parts;unfold act,bound;rewrite ?bud_ren,?lim_ren;repeat rewrite ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma filled_ren z xs f:rename_formula f(filled z xs)=filled(act f z)(rn f xs).
Proof. unfold filled,payload,BankSyntax.args,BEx;cbn [rename_formula];rewrite fact_rename;cbn [map rename_term];unfold act,bound;rewrite ?bud_ren,?lim_ren;repeat rewrite ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma payable_ren z xs f:rename_formula f(payable z xs)=payable(act f z)(rn f xs).
Proof. unfold payable,serve,mem,obs,observes,BAll;cbn [rename_formula];rewrite !fact_rename;cbn [map rename_term];unfold act;repeat rewrite ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma serve_inst z xs q:inst q (serve (act S z)(sh xs)(Var 0))=serve z xs q.
Proof. unfold serve,mem,obs,observes,inst;cbn [subst_formula];rewrite !fact_subst;cbn [map subst_term];unfold act;repeat rewrite instantiate_shift_term;reflexivity. Qed.
Lemma use_pay G z xs q (p:derives G(payable z xs))(qfit:derives G(Le q(bound z)))(hit:derives G(mem z xs q)):
 derives G(obs z q cv).
Proof. pose proof(all_elim _ _ q p) as h;unfold inst in h;cbn [subst_formula subst_term] in h;rewrite instantiate_shift_term in h.
 fold (inst q (serve (act S z)(sh xs)(Var 0))) in h;rewrite serve_inst in h;exact(imp_elim _ _ _ (imp_elim _ _ _ h qfit) hit). Qed.
Lemma make_pay G z xs (use:forall J f q,extends G J f->derives J(Le q(bound(act f z)))->
 derives J(mem(act f z)(rn f xs)q)->derives J(obs(act f z)q cv)):derives G(payable z xs).
Proof. apply all_intro,imp_intro,imp_intro. match goal with |-derives (?H::?I::?C) _=>
 apply (use _ S (Var 0) (fun F p=>under _ _ _ (under _ _ _ (renaming G F S p))));[apply under,here|apply here] end. Qed.
Lemma enter G z xs ds (le:derives G(Le ds(BankSyntax.limit(bound z))))(result:derives G(payload z xs ds)):derives G(filled z xs).
Proof. apply (ex_intro _ _ ds);unfold filled,BEx,inst,payload,BankSyntax.args;cbn [subst_formula];rewrite fact_subst;cbn [map subst_term];unfold act,bound;rewrite ?bud_sub,?lim_sub;repeat rewrite instantiate_shift_term.
 apply and_intro;[exact le|exact result]. Qed.
Ltac valid_field n d:=lazymatch n with 0=>exact(and_left _ _ _ d)|S ?i=>let h:=constr:(and_right _ _ _ d) in valid_field i h end.
Lemma inherits G z q xs (setup:derives G(valid z))(qf:derives G(Le q(bound z)))(xf:derives G(Le xs(bound z)))
 (whole:derives G(payable z (pair_term q xs))):derives G(payable z xs).
Proof. apply make_pay;intros J f y mv yf hm. pose proof (mv _ whole) as all;rewrite payable_ren,ArithmeticCallSyntax.ArithmeticCallSyntax.pair_rename in all.
 pose proof(mv _ setup) as g;rewrite valid_ren in g.
 eapply use_pay;[exact all|exact yf|eapply Rows.tail_member;[valid_field 0 g|valid_field 1 g| |exact hm]].
 cbn [fits];repeat split;first[apply raw_fit;first[exact(mv _ qf)|exact(mv _ xf)|exact yf]|exact tt]. Qed.
Lemma cons_step G z q xs (setup:derives G(valid z))(fit:derives G(Le(pair_term q xs)(bound z)))
 (pay:derives G(payable z(pair_term q xs)))(prior:derives G(filled z xs)):derives G(filled z(pair_term q xs)).
Proof.
 eapply ex_elim;[exact prior|]. unfold shift_formula;rewrite filled_ren,ArithmeticCallSyntax.ArithmeticCallSyntax.pair_rename.
 match goal with |-derives (?H::?C) _=>pose (mv:=under_binder G H);pose (old:=and_right _ _ _ (here C H));pose (dsfit:=and_left _ _ _ (here C H)) end.
 pose proof(mv _ setup) as g;rewrite valid_ren in g. pose proof(mv _ pay) as p;rewrite payable_ren,ArithmeticCallSyntax.ArithmeticCallSyntax.pair_rename in p.
 pose proof(mv _ fit) as f;cbn [rename_formula] in f;rewrite ArithmeticCallSyntax.ArithmeticCallSyntax.pair_rename in f.
 match goal with |-derives ?J _=>pose(sx:=ArithmeticPairDeductions.right_bound J (sh q)(sh xs));pose(hx:=ArithmeticPairDeductions.left_bound J (sh q)(sh xs)) end.
 pose(xsfit:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ sx f)).
 pose(qfit:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ hx f)).
 pose(qcap:=raw_fit _ _ _ qfit). pose(xcap:=raw_fit _ _ _ xsfit).
 pose(z':=act S z). pose(next:=pair_step _ (bound z') (sh xs) _ _ (constant _ _ _ CVar)(and_left _ _ _ old)).
 pose(newcap:=lift _ _ _ _ _ sx next).
 eapply (enter _ _ _ _ (fits_limit _ _ _ _ (successor_right _ _ _ f) newcap));apply and_intro;[exact newcap|].
 match goal with |-derives ?J _=>assert (obsq:derives J (obs z' (sh q) cv)) end.
 { eapply use_pay;[exact p|exact qfit|eapply Rows.head_member;[valid_field 0 g|valid_field 1 g|cbn [fits];repeat split;assumption]]. }
 eapply Rows.cons_args;[valid_field 0 g|valid_field 1 g| |exact obsq|exact(and_right _ _ _ old)].
 cbn [fits];repeat split;first[exact qcap|exact xcap|exact dsfit|apply raw_fit;first[valid_field 2 g|valid_field 3 g|
 exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ g))))]|eapply fits_limit;[apply reflexive|apply constant]|exact tt].
Qed.
Lemma task_cast G z x y (eq:derives G(Eq x y))(p:derives G(task z x)):derives G(task z y).
Proof. rewrite <-task_inst. eapply eq_subst;[exact eq|rewrite task_inst;exact p]. Qed.
Lemma nil_task G z (setup:derives G(valid z)):derives G(task z empty).
Proof.
 apply imp_intro,imp_intro,imp_intro.
 match goal with |-derives ?J _=>pose(b:=constant J (bound z) empty GEmpty) end.
 eapply (enter _ _ _ empty);[eapply fits_limit;[apply successor_right;do 2 apply under;apply here|exact b]|].
 apply and_intro;[exact b|]. eapply Rows.nil_args;[do 3 apply under;valid_field 0 setup|do 3 apply under;valid_field 1 setup|].
 cbn[fits];repeat split;first[do 3 apply under;apply raw_fit;first[valid_field 2 setup|valid_field 3 setup|
 exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ setup))))]|exact tt].
Qed.
Lemma pair_task G z q xs (setup:derives G(valid z))(rec:derives G(task z xs))(tail:derives G(dom z xs)):
 derives G(task z (pair_term q xs)).
Proof.
 apply imp_intro,imp_intro,imp_intro.
 match goal with |-derives (payable _ _ :: ?J) _=>pose(pay:=here J (payable z (pair_term q xs))) end.
 match type of pay with derives ?J _=>assert (fit:derives J(Le(pair_term q xs)(bound z))) by (do 2 apply under;apply here);
 assert(md:derives J(valid z)) by (do 3 apply under;exact setup) end.
 pose(qfit:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticPairDeductions.left_bound _ _ _) fit)).
 pose(xfit:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticPairDeductions.right_bound _ _ _) fit)).
 eapply cons_step;[exact md|exact fit|exact pay|].
 eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[do 3 apply under;exact rec|exact xfit]|do 3 apply under;exact tail]|exact(inherits _ _ _ _ md qfit xfit pay)].
Qed.
Lemma step G z xs (setup:derives G(valid z))(past0:derives G(before(prop z)xs)):derives G(task z xs).
Proof.
 apply imp_intro,imp_intro,imp_intro.
 match goal with |-derives (?P::?D::?F::?C) _=>
 pose(ok:=under (D::F::C) P D (here (F::C) D));pose(p:=here (D::F::C) P);
 assert(fit:derives (P::D::F::C) F) by (do 2 apply under;apply here);
 assert(h:derives (P::D::F::C)(valid z)) by (do 3 apply under;exact setup);
 assert(hist:derives (P::D::F::C)(before(prop z)xs)) by (do 3 apply under;exact past0) end.
 eapply (split_domain _ _ _ _ _ _ _ (and_left _ _ _ h) ok).
 - intros J f mv eq. rewrite filled_ren. pose proof(mv _ h) as md;rewrite BankSyntax.valid_ren in md.
   pose proof(task_cast _ _ _ _ eq (nil_task _ _ md)) as T.
   eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[exact T|exact(mv _ fit)]|pose proof(mv _ ok) as t;unfold dom in t;rewrite fact_rename in t;exact t]|pose proof(mv _ p) as t;rewrite payable_ren in t;exact t].
 - intros J f q tail mv eq _ dom0. rewrite filled_ren.
   pose proof(mv _ h) as md;rewrite BankSyntax.valid_ren in md.
   pose proof(mv _ hist) as ih;rewrite before_rename,prop_ren in ih.
   pose proof(ArithmeticPrefixRules.use_row _ _ _ tail ih (right_equality _ _ _ _ eq (ArithmeticPairDeductions.right_bound _ _ _))) as smaller.
   rewrite task_inst in smaller. pose proof(task_cast _ _ _ _ eq (pair_task _ _ _ _ md smaller dom0)) as T.
   eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[exact T|exact(mv _ fit)]|pose proof(mv _ ok) as t;unfold dom in t;rewrite fact_rename in t;exact t]|pose proof(mv _ p) as t;rewrite payable_ren in t;exact t].
Qed.
Theorem construct G z xs (setup:derives G(valid z)) (fit:derives G(Le xs(bound z)))(formed:derives G(dom z xs))
 (admitted_tokens:derives G(payable z xs)):derives G(filled z xs).
Proof.
 assert (all:derives G(All(prop z))).
 { apply ArithmeticStrongInduction.course_of_values.
   - unfold prop;parts;unfold budget,ArithmeticPairEnvelope.ArithmeticPairEnvelope.envelope;repeat first[apply fact_bounded|apply bounded_le|apply bounded_imp|apply bounded_and|apply bounded_ex|apply bounded_all].
   - pose proof(renaming _ _ S setup) as md;rewrite BankSyntax.valid_ren in md.
     apply all_intro,imp_intro,step;[apply under;exact md|].
     unfold past,insert;rewrite prop_ren;apply here. }
 pose proof(all_elim _ _ xs all) as result;rewrite task_inst in result.
 exact(imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ result fit) formed) admitted_tokens).
Qed.
Print Assumptions construct.
