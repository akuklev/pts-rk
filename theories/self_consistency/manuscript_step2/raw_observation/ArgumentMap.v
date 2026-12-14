(** Map all physical argument witnesses of one application along a change
    of operand. The selected domain and its order are preserved. Induction
    runs in EA on the old list of witness codes. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Import BankBounds.
From ManuscriptRawObservation Require ArgumentCases.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticClauseFormula
 ArithmeticBoundedBlockSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticStrongInduction
 ArithmeticPairEnvelope ArithmeticPairDeductions ArithmeticDigitSubstitution ArithmeticBoundedDigits ArithmeticDiscreteOrder ArithmeticFactTransport ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticFormulaActions ArithmeticArgumentPruning ArithmeticCallSyntax.
From PTSrk.FiniteObservations Require Import ArgumentSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation nilcode:=(atom GEmpty).
Definition raw z op xs:=fact (z 9)(Succ(z 8)) op xs.
Definition old_tree z q d:=raw z Tree[z 3;z 4;z 10;q;d].
Definition old_args z xs ds:=raw z Children[z 3;z 4;z 10;xs;ds].
Definition offer z q:=BEx (bound z)(obs (act S z)(sh q)(Var 0)).
Definition converts z:=ArithmeticBoundedQuantifierBlocks.alls 2 (bound z)
 (Imp(And(token (act(fun i=>2+i)z)(Var 1))(old_tree (act(fun i=>2+i)z)(Var 1)(Var 0)))(offer(act(fun i=>2+i)z)(Var 1))).
Definition setup z:=And(valid z)(And (ObservationProgram.model (z 8)(z 6)(z 7)(z 9))(And(Le (z 8)(bound z))(converts z))).
Definition payload z xs ds new:=And (budget(bound z)ds new)(BankSyntax.args z xs new).
Definition result z xs ds:=BEx (limit(bound z))(payload (act S z)(sh xs)(sh ds)(Var 0)).
Definition task z ds:=BAll (bound z)(Imp(And(dom (act S z)(Var 0))(old_args (act S z)(Var 0)(sh ds)))(result (act S z)(Var 0)(sh ds))).
Definition prop z:=task (act S z)(Var 0).
Local Ltac expand := unfold old_tree,old_args,raw,offer,result,payload,BankSyntax.args,obs,observes,BAll,BEx.
Local Ltac act_ren := cbn [rename_formula];rewrite !fact_rename;cbn [map rn];unfold act,bound;
 repeat rewrite ArithmeticFormulaActions.rename_shift;reflexivity.
Local Ltac act_sub := cbn [subst_formula];rewrite !fact_subst;cbn [map st];unfold act,sub,bound;
 repeat rewrite ArithmeticDigitSubstitution.lift_shift;repeat rewrite instantiate_shift_term;reflexivity.
Lemma offer_ren z q f:rename_formula f(offer z q)=offer(act f z)(rn f q).
Proof. expand;act_ren. Qed.
Lemma offer_sub z q s:subst_formula s(offer z q)=offer(sub s z)(st s q).
Proof. expand;act_sub. Qed.
Lemma old_ren z xs ds f:rename_formula f(old_args z xs ds)=old_args(act f z)(rn f xs)(rn f ds).
Proof. unfold old_args,raw;act_ren. Qed.
Lemma bud_ren B i x f:rename_formula f(budget B i x)=budget(rn f B)(rn f i)(rn f x). Proof. reflexivity. Qed.
Lemma bud_sub B i x f:subst_formula f(budget B i x)=budget(st f B)(st f i)(st f x). Proof. reflexivity. Qed.
Lemma limit_ren B f:rn f(limit B)=limit(rn f B). Proof. reflexivity. Qed.
Lemma limit_sub B f:st f(limit B)=limit(st f B). Proof. reflexivity. Qed.
Lemma res_ren z xs ds f:rename_formula f(result z xs ds)=result(act f z)(rn f xs)(rn f ds).
Proof. expand;cbn [rename_formula];rewrite fact_rename;cbn [map rn];unfold act,bound;rewrite bud_ren;repeat rewrite ArithmeticFormulaActions.rename_shift;rewrite limit_ren;reflexivity. Qed.
Lemma res_sub z xs ds s:subst_formula s(result z xs ds)=result(sub s z)(st s xs)(st s ds).
Proof. expand;cbn [subst_formula];rewrite fact_subst;cbn [map st];unfold sub,act,bound;rewrite bud_sub;repeat rewrite ArithmeticDigitSubstitution.lift_shift;rewrite limit_sub;reflexivity. Qed.
Lemma converts_ren z f:rename_formula f(converts z)=converts(act f z).
Proof. unfold converts;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn [rename_formula];rewrite offer_ren;
 unfold token,old_tree,raw;rewrite !fact_rename;cbn [map rn];unfold act,bound;unfold offer,obs,observes,act,bound;rewrite !rename_term_comp;reflexivity. Qed.
Lemma setup_ren z f:rename_formula f(setup z)=setup(act f z).
Proof. unfold setup;cbn [rename_formula];rewrite BankSyntax.valid_ren,ArgumentSelection.model_rename,converts_ren;reflexivity. Qed.
Lemma task_sub z ds s:subst_formula s(task z ds)=task(sub s z)(st s ds).
Proof. unfold task,BAll;cbn [subst_formula];rewrite res_sub;unfold dom,old_args,raw;rewrite !fact_subst;cbn [map st];unfold result,payload,BankSyntax.args,act,sub,bound;
 repeat rewrite ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma task_ren z ds f:rename_formula f(task z ds)=task(act f z)(rn f ds).
Proof. unfold task,BAll;cbn [rename_formula];rewrite res_ren,old_ren;unfold dom;rewrite fact_rename;cbn [map rn];unfold result,payload,BankSyntax.args,dom,old_args,raw,act,bound;
 repeat rewrite ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma at_term z ds:inst ds(prop z)=task z ds.
Proof. unfold inst,prop;rewrite task_sub;unfold task,result,payload,BankSyntax.args,dom,old_args,raw,sub,act,bound;repeat rewrite instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren z f:rename_formula(lift_rename f)(prop z)=prop(act f z).
Proof. unfold prop;rewrite task_ren;unfold task,result,payload,BankSyntax.args,dom,old_args,raw,act,bound;repeat rewrite ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma get_offer G z q d (P:derives G(converts z)) (Q:derives G(token z q)) (O:derives G(old_tree z q d)) (B:derives G(Le (z 8)(bound z))):
 derives G(offer z q).
Proof.
 pose (a:=fun i=>nth i [d;q] Zero).
 assert (fit:forall i,i<2->derives G(Le (a i)(bound z))).
 { intros [|[|i]] l;try lia;eapply transitive;[apply ArithmeticDiscreteOrder.reflects|exact B|apply ArithmeticDiscreteOrder.reflects|exact B];
   [exact(field_bound _ _ _ _ _ 4 O)|exact(field_bound _ _ _ _ _ 3 O)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 2 _ _ _ a fit P) as H;cbn [subst_formula] in H;rewrite offer_sub in H;
 unfold token,old_tree,raw in H;rewrite !fact_subst in H;cbn [map st] in H.
 unfold offer,obs,observes,sub,act,bound in H;repeat rewrite BankSyntax.insert2 in H.
 exact (imp_elim _ _ _ H (and_intro _ _ _ Q O)).
Qed.
Lemma give G z xs ds new (cap:derives G(Le new (limit(bound z)))) (paid:derives G(budget(bound z)ds new))
 (P:derives G(BankSyntax.args z xs new)):derives G(result z xs ds).
Proof.
 apply(ex_intro _ _ new);unfold inst,payload,BankSyntax.args;cbn [subst_formula];rewrite fact_subst,bud_sub;cbn [map st replace_zero];
 unfold act,bound;rewrite !instantiate_shift_term. exact (and_intro _ _ _ cap (and_intro _ _ _ paid P)).
Qed.
Lemma consume G z xs ds (T:derives G(task z ds)) (F:derives G(dom z xs)) (B:derives G(Le xs(bound z))) (O:derives G(old_args z xs ds)):
 derives G(result z xs ds).
Proof.
 pose proof (all_elim _ _ xs T) as P;unfold inst in P;cbn [subst_formula] in P;rewrite res_sub in P.
 unfold dom,old_args,raw in P;rewrite !fact_subst in P;cbn [map st replace_zero] in P.
 unfold result,payload,BankSyntax.args,sub,act,bound in P;repeat rewrite instantiate_shift_term in P.
 exact (imp_elim _ _ _ (imp_elim _ _ _ P B) (and_intro _ _ _ F O)).
Qed.
Lemma open_offer G z q Z (P:derives G(offer z q))
 (use:forall J f h,extends G J f->derives J(Le h(bound(act f z)))->derives J(obs (act f z)(rn f q)h)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact P|]. eapply (use _ S (Var 0));[apply under_binder|eapply and_left;apply here|eapply and_right;apply here]. Qed.
Lemma open_result G z xs ds Z (P:derives G(result z xs ds))
 (use:forall J f h,extends G J f -> derives J(Le h(limit(bound(act f z)))) -> derives J(budget(bound(act f z))(rn f ds)h) ->
  derives J(BankSyntax.args(act f z)(rn f xs)h) -> derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact P|]. eapply (use _ S (Var 0));[apply under_binder|eapply and_left;apply here|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here]. Qed.
Local Ltac field_of n h:=lazymatch n with 0=>exact(and_left _ _ _ h)|S ?i=>let t:=constr:(and_right _ _ _ h) in field_of i t end.
Lemma cons_node G z q xs d ds h k (model:derives G(valid z))
 (qfit:derives G(Le q(bound z)))(xfit:derives G(Le xs(bound z)))(size:derives G(Le(pair_term d ds)(bound z)))
 (hfit:derives G(Le h(bound z)))(head:derives G(obs z q h))(tailfit:derives G(Le k(limit(bound z))))
 (old:derives G(budget(bound z)ds k))(tail:derives G(BankSyntax.args z xs k)):
 derives G(result z (pair_term q xs)(pair_term d ds)).
Proof.
 pose proof (pair_step G (bound z) ds h k (small_input G (bound z) ds h hfit) old) as merged.
 pose proof (lift G (bound z) _ _ _ (ArithmeticPairDeductions.right_bound G d ds) merged) as paid.
 eapply give;[eapply fits_limit;[apply successor_right,size|exact paid]|exact paid|].
 eapply Rows.cons_args;[field_of 0 model|field_of 1 model| |exact head|exact tail].
 cbn [fits];repeat split;first [exact tailfit|apply raw_fit;first [exact hfit|exact qfit|exact xfit|field_of 2 model|field_of 3 model|
 exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ model))))]|exact tt].
Qed.
Lemma cons_row G z q xs d ds (model:derives G(valid z))
 (qfit:derives G(Le q(bound z)))(xfit:derives G(Le xs(bound z)))(size:derives G(Le(pair_term d ds)(bound z)))
 (head:derives G(offer z q)) (tail:derives G(result z xs ds)):derives G(result z (pair_term q xs)(pair_term d ds)).
Proof.
 eapply open_offer;[exact head|]. intros J f h mv hf hi;rewrite res_ren,!ArithmeticCallSyntax.pair_rename.
 pose proof(mv _ tail) as ts;rewrite res_ren in ts.
 eapply open_result;[exact ts|]. intros K g k m2 kf paid last;rewrite res_ren,!ArithmeticCallSyntax.pair_rename.
 pose proof (m2 _ (mv _ model)) as m;rewrite !BankSyntax.valid_ren in m.
 pose proof (m2 _ (mv _ size)) as sz;cbn [rename_formula] in sz;rewrite !ArithmeticCallSyntax.pair_rename in sz.
 pose proof (m2 _ hi) as first;unfold obs,observes in first;rewrite fact_rename in first.
 eapply cons_node;[exact m|exact(m2 _ (mv _ qfit))|exact(m2 _ (mv _ xfit))|exact sz|exact(m2 _ hf)|exact first|exact kf|exact paid|exact last].
Qed.
Lemma cast_result G z xs ys ds es (x:derives G(Eq xs ys))(d:derives G(Eq ds es))(r:derives G(result z xs ds)):
 derives G(result z ys es).
Proof.
 pose proof(eq_subst G xs ys (result(act S z)(Var 0)(sh ds))) as X.
 pose proof(eq_subst G ds es (result(act S z)(sh ys)(Var 0))) as D.
 unfold inst in X,D;rewrite !res_sub in X,D;unfold result,payload,BankSyntax.args,act,sub,bound in X,D;
 repeat rewrite instantiate_shift_term in X,D;exact (D d (X x r)).
Qed.
Lemma nil_row G z (m:derives G(valid z))(small:derives G(Le nilcode(bound z))):
 derives G(result z nilcode nilcode).
Proof.
 eapply give;[apply raw_fit;exact small|apply constant|].
 eapply Rows.nil_args;[field_of 0 m|field_of 1 m|].
 cbn [fits];repeat split;first [apply raw_fit;first [field_of 2 m|field_of 3 m|
 exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ m))))]|exact tt].
Qed.
Local Ltac old_fit n o width:=eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ n o)|exact width].
Lemma step G z xs ds (S0:derives G(setup z)) (I:derives G(ArithmeticInductionSyntax.before(prop z)ds))
 (Form:derives G(dom z xs)) (O:derives G(old_args z xs ds)): derives G(result z xs ds).
Proof.
 pose proof(and_right _ _ _ S0) as P.
 pose proof(and_left _ _ _ (and_right _ _ _ P)) as width.
 assert (size:derives G(Le ds (bound z))) by old_fit 4 O width.
 eapply ArgumentCases.split_args;[exact(and_left _ _ _ P)|exact O| |].
 - intros J f mv x d;rewrite res_ren. eapply cast_result;[exact x|exact d|].
   pose proof(mv _ S0) as s;rewrite setup_ren in s.
   apply nil_row;[exact(and_left _ _ _ s)|eapply left_equality;[apply symmetry;exact d|exact(mv _ size)]].
 - intros J f q tail d more mv x p hd tl;rewrite res_ren.
   pose proof(mv _ S0) as s;rewrite setup_ren in s.
   pose proof(and_right _ _ _ (and_right _ _ _ s)) as caps.
   pose proof(and_left _ _ _ caps) as w.
   pose proof(mv _ I) as i;rewrite ArithmeticInductionSyntax.before_rename,prop_ren in i.
   pose proof(ArithmeticPrefixRules.use_row J _ _ more i (right_equality _ _ _ _ p (ArithmeticPairDeductions.right_bound _ d more))) as rec.
   rewrite at_term in rec.
   pose proof(mv _ Form) as formed;unfold dom in formed;rewrite fact_rename in formed.
   assert (whole:derives J(dom (act f z)(pair_term q tail))).
   { eapply (ArithmeticFactTransport.transport _ _ _ _ [rn f xs]);[split;[apply symmetry;exact x|exact tt]|exact formed]. }
   pose proof(ArgumentCases.domain_parts _ _ _ _ _ _ _ (and_left _ _ _ (and_left _ _ _ s)) whole) as types.
   eapply cast_result;[exact x|exact p|]. apply cons_row.
   + exact(and_left _ _ _ s).
   + old_fit 3 hd w.
   + old_fit 3 tl w.
   + eapply left_equality;[apply symmetry;exact p|exact(mv _ size)].
   + eapply get_offer;[exact(and_right _ _ _ caps)|exact(and_left _ _ _ types)|exact hd|exact w].
   + eapply consume;[exact rec|exact(and_right _ _ _ types)|old_fit 3 tl w|exact tl].
Qed.
Lemma bounded_prop z:bounded(prop z).
Proof. unfold prop,task,result,payload,dom,old_args,raw,BankSyntax.args,budget,ArithmeticPairEnvelope.envelope.
 repeat first[apply fact_bounded|apply bounded_imp|apply bounded_all|apply bounded_ex|apply bounded_and|apply bounded_le]. Qed.
Lemma advance G z ds (M:derives G(setup z))(I:derives G(ArithmeticInductionSyntax.before(prop z)ds)):derives G(task z ds).
Proof.
 pose proof(renaming _ _ S M) as m;rewrite setup_ren in m.
 pose proof(renaming _ _ S I) as i;rewrite ArithmeticInductionSyntax.before_rename,prop_ren in i.
 apply all_intro,imp_intro,imp_intro;eapply step;[do 2 apply under;exact m|do 2 apply under;exact i|eapply and_left;apply here|eapply and_right;apply here].
Qed.
Lemma all_arguments G z (M:derives G(setup z)):derives G(All(prop z)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply bounded_prop|].
 pose proof(renaming _ _ S M) as m;rewrite setup_ren in m.
 apply all_intro,imp_intro;eapply advance;[apply under;exact m|].
 unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite prop_ren;apply here.
Qed.
Theorem map_arguments G z xs ds (S0:derives G(setup z))(formed:derives G(dom z xs))(O:derives G(old_args z xs ds)):derives G(result z xs ds).
Proof.
 pose proof(all_elim _ _ ds (all_arguments _ _ S0)) as A;rewrite at_term in A.
 apply consume;[exact A|exact formed|old_fit 3 O (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ S0)))|exact O].
Qed.
Print Assumptions map_arguments.
