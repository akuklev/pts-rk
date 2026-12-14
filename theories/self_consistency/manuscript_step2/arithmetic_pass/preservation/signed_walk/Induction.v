(** Substitution through any physical signed equation or contextual step,
    by one bounded EA induction on its written certificate. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport ArithmeticRawSubstitutionSyntax ArithmeticRawSubstitutionSetup.
From ManuscriptProbeDepth Require Import DepthView.
From ManuscriptPassSignedWalk Require Import Frame History Clauses.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptPassSignedCut Require PaidStep.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticTyping Require TypingViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition group (b:bool) := if b then DepthView.Signed else DepthView.Step.
Lemma is_equation b i (h:In i (groups (group b))) :
  match i with Equation r => is_signed r=b | _=>False end.
Proof. destruct b;cbn [group groups In map] in h;repeat destruct h as [<-|h];try contradiction;reflexivity. Qed.
Lemma origin_row G e signed n key s t a b c (ke:derives G (Eq a key)) (se:derives G (Eq b s))
 (te:derives G (Eq c t)) (v:derives G (input e signed n key s t)):derives G (input e signed n a b c).
Proof. eapply ArithmeticFactTransport.transport;[|exact v].
 exact (eq_reflexivity _ _,(symmetry _ _ _ ke,(symmetry _ _ _ se,(symmetry _ _ _ te,tt)))). Qed.
Lemma adapt G e k u s t a b x y (se:derives G (Eq a s)) (te:derives G (Eq b t)) (sub:derives G (substitutions e k u s t x y)):
 derives G (substitutions e k u a b x y).
Proof.
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ sub)].
   exact (eq_reflexivity _ _,(eq_reflexivity _ _,(symmetry _ _ _ se,(eq_reflexivity _ _,tt)))).
 - eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ sub)].
   exact (eq_reflexivity _ _,(eq_reflexivity _ _,(symmetry _ _ _ te,(eq_reflexivity _ _,tt)))).
Qed.
Definition beta_case := forall G e n k d z A b u t x y, derives G (services e) ->
 derives G (Frame.input e false n (SignedRows.contraction A b u) (SignedRows.redex A b u) t) ->
 derives G (fact (e 4) (Succ(e 3)) Substitute [Zero;u;b;t]) ->
 derives G (live e n k d z) -> derives G (substitutions e k z (SignedRows.redex A b u) t x y) ->
 derives G (answer e false n (SignedRows.contraction A b u) x y).
Section Walk.
Variable beta:beta_case.
Lemma advance G e key signed (m:derives G (subst_formula e (services Var))) (p:derives G (history e key)) :
 derives G (BoundedWalk.instance 8 History.schema signed e key Var).
Proof.
 rewrite services_sub in m;rewrite History.matrix;unfold task;apply imp_intro,imp_intro,imp_intro.
 match goal with |-derives (?A::?B::?D::G) _=>
   pose (row:=under _ A _ (under _ B _ (here G D)));pose (l:=under _ A _ (here (D::G) B));pose (subs:=here (B::D::G) A);set (ctx:=A::B::D::G);
   pose (fixed:=under _ A _ (under _ B _ (under _ D _ m)));pose (hist:=under _ A _ (under _ B _ (under _ D _ p))) end.
 assert (old:derives ctx (fact (e 2) (Succ(e 1)) (DepthView.opcode_of (group signed))
   [Succ(Var 0);key;Var 4;Var 5])) by (destruct signed;exact row).
 pose (o:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ fixed)))).
 eapply (DepthView.inspect _ (e 1) (e 4) (Succ(e 3)) (e 2) (group signed) _ _ o old).
 intros i inc J f mv fields_fit F C O guard;pose proof (is_equation _ _ inc) as ok;destruct i as [| | | | |r];try contradiction.
 pose proof (mv _ fixed) as fr;rewrite services_ren in fr.
 pose proof (mv _ hist) as past;unfold history in past;rewrite BoundedWalk.past_ren in past.
 pose proof (mv _ row) as old';unfold input in old';rewrite fact_rename in old'.
 pose proof (mv _ l) as current;rewrite live_ren in current. pose proof (mv _ subs) as sub;rewrite subs_ren in sub.
 pose proof (F 0) as nd;pose proof (F 1) as ky;pose proof (F 2) as s;pose proof (F 3) as t.
 change (derives J (Eq (field r Var 0) (Succ(rn f (Var 0))))) in nd;rewrite Clauses.depth in nd.
 change (derives J (Eq (field r Var 1) (rn f key))) in ky.
 change (derives J (Eq (field r Var 2) (rn f (Var 4)))) in s.
 change (derives J (Eq (field r Var 3) (rn f (Var 5)))) in t.
 rewrite answer_ren. subst signed.
 pose (e':=RoundLogic.mapped (rn f) e).
 apply (History.key_at _ e' _ _ _ _ _ _ ky).
 exact (Clauses.run J e' r Var _ _ _ _ _ _ _ (fun A b u t => beta J e' _ _ _ _ A b u t _ _ fr) fr past nd ky
   (origin_row _ e' (is_signed r) _ _ _ _ _ _ _ ky s t old') current (adapt _ e' _ _ _ _ _ _ _ _ s t sub) C O).
Qed.

Theorem with_beta G e signed key n k d u s t x y (fixed:derives G (services e))
 (row:derives G (input e signed n key s t)) (l:derives G (live e n k d u)) (cuts:derives G (substitutions e k u s t x y)):
 derives G (answer e signed n key x y).
Proof.
 pose proof (BoundedWalk.all 8 History.schema (services Var) History.small advance G e ltac:(rewrite services_sub;exact fixed)) as all.
 pose proof (all_elim _ _ key all) as layer;rewrite BoundedWalk.prop_inst in layer.
 pose proof (BoundedWalk.read _ _ _ signed _ _ _ layer (History.fits _ _ _ _ _ _ _ _ _ _ _ _ fixed row l cuts)) as out.
 rewrite History.matrix in out;exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ out row) l) cuts).
Qed.
End Walk.
Print Assumptions with_beta.
