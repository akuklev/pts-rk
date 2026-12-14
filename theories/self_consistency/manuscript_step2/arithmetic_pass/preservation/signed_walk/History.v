(** Simultaneous bounded induction on the original signed and contextual keys.
    Each recursive call may change the cutoff, offset and actual replacement
    while keeping the same thirteen original substitution parameters. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax
  ArithmeticDigitSubstitution ArithmeticCallBounds.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassSignedWalk Require Import Frame OffsetOperand.
From ManuscriptPassSignedCut Require PaidStep.
From AgreementIntegration Require AgreementApplicationBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax.ArithmeticRawSubstitutionSyntax.
Local Abbreviation st:=subst_term.
Definition ticket_sub op V H b key n x y f : subst_formula f (PaidStep.ticket op V H b key n x y)=
 PaidStep.ticket op (st f V) (st f H) (st f b) (st f key) (st f n) (st f x) (st f y).
Proof.
 unfold PaidStep.ticket,BEx,PaidStep.funds,PaidStep.cap;cbn [subst_formula];rewrite AgreementApplicationBudget.funded_sub,fact_subst.
 cbn [map subst_term lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift,AgreementApplicationBudget.capacity_sub;reflexivity.
Qed.
Definition task e signed key n k d u s t x y:=Imp (input e signed n key s t) (Imp (live e n k d u)
 (Imp (substitutions e k u s t x y) (answer e signed n key x y))).
Definition schema signed:=task (fun i=>Var (9+i)) signed (Var 8) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (Var 7).
Lemma matrix signed e key a : instance 8 schema signed e key a=task e signed key (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7).
Proof. unfold instance,schema,task,input,live,substitutions,answer;cbn [subst_formula];
 rewrite fact_subst,OffsetOperand.state_sub,!output_subst,ticket_sub;reflexivity. Qed.
Lemma small signed:bounded (schema signed).
Proof. unfold schema,task,live,OffsetOperand.state,answer,PaidStep.ticket,substitutions,scoped,renamed,output.
 repeat first [apply bounded_imp|apply bounded_ex|apply bounded_and|apply fact_bounded|constructor]. Qed.
Definition history:=past (both 8 schema).
Definition locals n k d u s t x y i:=nth i [n;k;d;u;s;t;x;y] Zero.
Lemma fits G e signed key n k d u s t x y (fixed:derives G (services e))
 (r:derives G (input e signed n key s t)) (l:derives G (live e n k d u)) (p:derives G (substitutions e k u s t x y)):
 forall i,i<8 -> derives G (Le (locals n k d u s t x y i) (e 0)).
Proof.
 pose (a:=and_left _ _ _ p). pose (b:=and_right _ _ _ p). pose (grow:=Frame.bound _ _ fixed).
 pose (sw:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _
   (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ fixed)))))))).
 pose (dn:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (Workspace.field _ _ _ _ _ 0 r)) sw).
 intros [|[|[|[|[|[|[|[|i]]]]]]]] less;cbn [locals nth];first [exact dn|exact (transitive _ _ _ _ (and_left _ _ _ l) dn)|
   exact (transitive _ _ _ _ (and_left _ _ _ (and_right _ _ _ l)) dn)|exact (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 a) grow)|
   exact (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 a) grow)|exact (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 b) grow)|
   exact (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 a) grow)|exact (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 b) grow)|lia].
Qed.
Definition smaller G e root:=forall signed key n k d u s t x y,derives G (Le (Succ key) root)->
 derives G (input e signed n key s t)->derives G (live e n k d u)->derives G (substitutions e k u s t x y)->
 derives G (answer e signed n key x y).
Lemma prior G e root (fixed:derives G (services e)) (p:derives G (history e root)) : smaller G e root.
Proof. intros signed key n k d u s t x y lt r l subs.
 pose proof (BoundedWalk.child G 8 schema signed e root key (locals n k d u s t x y) p lt
   (fits _ _ _ _ _ _ _ _ _ _ _ _ fixed r l subs)) as ih;rewrite matrix in ih.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ ih r) l) subs).
Qed.
Lemma key_at G e signed n a b x y (eq:derives G (Eq a b)) (v:derives G (answer e signed n a x y)):
 derives G (answer e signed n b x y).
Proof.
 pose (hole:=PaidStep.ticket (if signed then Tree else Context) (shift_term (e 7)) (shift_term (e 8)) (shift_term(e 0))
   (Var 0) (shift_term n) (shift_term x) (shift_term y)).
 assert (plug:forall t,inst t hole=answer e signed n t x y).
 { intro t;unfold inst,hole;rewrite ticket_sub,!ArithmeticEquality.ArithmeticEquality.instantiate_shift_term;reflexivity. }
 rewrite <-(plug b);eapply eq_subst;[exact eq|rewrite plug;exact v].
Qed.
Print Assumptions prior.
