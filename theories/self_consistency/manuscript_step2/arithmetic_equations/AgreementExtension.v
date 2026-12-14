(** Equation readback in a larger least table. A new clause may inspect
    equation rows, provided its own head has a different opcode. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCheckerMeaning ArithmeticHornProofs
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticPositiveClosureSyntax.
From ManuscriptArithmeticEquations Require Import EquationProgram AgreementSemantics AgreementReflection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticHornProofs.ArithmeticHornProofs.
Definition protected op := op=Context \/ op=Tree.
Definition separate x := forall op args,protected op -> call op args<>x.
Definition respects x := forall op args,protected op -> call op args=x -> meaning op args.
Lemma known_child op xs : protected op -> respects (call op xs) -> correct (call op xs).
Proof. intros P H;apply correct_call;apply H;[exact P|reflexivity]. Qed.
Lemma internal_children k w :
 Forall (fun t=>respects (term_value w t)->correct (term_value w t))
   (recursive (EquationProgram.clause k)).
Proof.
 destruct k;repeat match goal with p:parent|-_=>destruct p end;
 cbn [EquationProgram.clause recursive recursive_count body premises make request child syntax
  length List.app map firstn fst snd];
 repeat first [apply Forall_nil | apply Forall_cons;[unfold request;cbn [fst snd];rewrite invoke_value;apply known_child;unfold protected;auto|]].
Qed.
Lemma collect A (P Q:A->Prop) ts : Forall (fun t=>P t->Q t) ts -> Forall P ts -> Forall Q ts.
Proof. intros H;induction H;intro K;[constructor|].
 apply Forall_cons_iff in K as [F K];constructor;auto. Qed.

Definition extension_model extra V R m H:=ArithmeticPositiveClosureSyntax.least
 (operator (extra++EquationProgram.program) (shift_term V) (shift_term R) (shift_term m)) H (Succ V).
Theorem reflect_extension v extra V W R m H
 (heads:forall r,In r extra->forall w,separate (term_value w (head (body r))))
 (original:holds v (ArithmeticCheckerFacts.model W R m))
 (model:holds v (extension_model extra V R m H))
 op n c s t (protected_op:protected op) :
 hit (term_value v H) (S (term_value v V)) (call op [n;c;s;t]) -> meaning op [n;c;s;t].
Proof.
 intro B.
 assert (NN:~~meaning op [n;c;s;t]).
 { intro deny.
   refine (invariant_nn v _ _ _ (fun x=>~~respects x) model _ _ B
     (fun Good=>Good (fun proof=>deny (proof _ _ protected_op eq_refl)))).
   intros X prior i _ E.
   change (holds v (ArithmeticRelativeHornActions.program_at (extra++EquationProgram.program)
       V R m (numeral X) (Succ V) (numeral i))) in E.
   destruct (relative_witness _ _ _ _ _ _ _ _ E) as [r [w [I [Q [C Ext]]]]].
   rewrite numeral_value in Q,C;rewrite <-Q;apply in_app_iff in I as [extra_rule|eq_rule].
   - intros bad;apply bad;intros q xs P Eq;exfalso;exact (heads r extra_rule w q xs P Eq).
   - apply in_map_iff in eq_rule as [k [<- _]]. intro bad.
     apply (finite_conjunction _ (fun t=>respects (term_value w t)) (recursive (EquationProgram.clause k)));
       [eapply Forall_impl;[|exact C];auto|]. intro children.
     apply (finite_conjunction _ (fun t=>ArithmeticCheckerMeaning.correct (term_value w t)) (external (EquationProgram.clause k))).
     + eapply Forall_impl;[|exact Ext];intros t' bit;eapply original_correct_nn;[exact original|exact bit].
     + intro syntax_rows. pose proof (instruction_valid k w (collect _ _ _ _ (internal_children k w) children) syntax_rows) as valid.
       apply bad;intros q xs _ Eq;exact (valid q xs Eq). }
 destruct protected_op as [-> | ->].
 - apply step_image_iff;destruct (step_image n c s t) eqn:E;[reflexivity|].
   exfalso;apply NN;intro P;apply step_image_iff in P;congruence.
 - apply equality_image_iff;destruct (equality_image n c s t) eqn:E;[reflexivity|].
   exfalso;apply NN;intro P;apply equality_image_iff in P;congruence.
Qed.
Print Assumptions reflect_extension.
