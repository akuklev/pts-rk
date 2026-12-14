(** Follow a variable operand down an object-coded binder path, synthesizing
    its new binary numeral, its lookup, and the substituted body at each step. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticIndexBump ArithmeticSubstitutionNodeView ArithmeticSubstitutionVariableValues ArithmeticBinaryConstructors
 ArithmeticDigitCertificates ArithmeticArgumentPruning ArithmeticDigitUniqueness ArithmeticPairDeductions ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticClauseFormula ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticDigitSubstitution ArithmeticDomainDeductions.
From PTSrk.FiniteObservations Require Import ObservationProgram ArgumentSelection VariableCut LookupSpine.
From ObserverSubstitution Require Import VariableWitness PathSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder.
Local Abbreviation rn:=rename_term.
Local Abbreviation varcode:=(unary TVar).
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation cv:=(atom CVar).
Local Abbreviation sh:=shift_term.
Definition settings P := And (model (raw P) (original P) (Succ (raw P)))
 (And (ObservationProgram.model (radius P) (original P) (Succ (raw P)) (observer P))
 (And (Le (limit (raw P)) (radius P)) (And (Le (label P) (raw P)) (Le (demand P) (raw P))))).
Lemma settings_ren P f : rename_formula f (settings P)=settings (act (rn f) P).
Proof. unfold settings;cbn [rename_formula];rewrite model_rename,ArgumentSelection.model_rename,limit_rename;reflexivity. Qed.
Ltac part H := first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in part t].
Ltac carry m h :=
  let z:=fresh in pose proof (m _ h) as z;
  rewrite ?settings_ren,?state_ren,?edge_data_ren,?at_ren,?live_ren,?edge_ren,?fact_rename in z;
  cbn [rename_term rename_formula map] in z;
  rewrite ?ArithmeticBinaryConstructors.binary_rename,?ArithmeticArgumentPruning.unary_rename in z;exact z.

Definition binder G W R i v A b y goal (M:derives G (model W R (Succ W)))
 (row:derives G (fact R (Succ W) Substitute [i;v;lam A b;y]))
 (use:forall J f z u,extension G J f -> derives J (fact (rn f R) (Succ (rn f W)) Shift [Zero;rn f v;u]) ->
   derives J (fact (rn f R) (Succ (rn f W)) Substitute [Succ (rn f i);u;rn f b;z]) ->
   derives J (rename_formula f goal)) : derives G goal.
Proof.
  pose proof (ArithmeticSubstitutionNodeView.node_view _ ArithmeticBinaryConstructors.LamNode _ _ _ _ _ _ _ M row) as D.
  unfold ArithmeticSubstitutionNodeView.result in D;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact D].
  eapply (use _ _ (Var 1) (Var 0));[apply enter|eapply and_left,and_right,here|eapply and_right,and_right,and_right,here].
Defined.

Definition after_shift G P i b E xs c j u z (S0:derives G (settings P))
 (N:derives G (fact (original P) (Succ (raw P)) Natural [c;j]))
 (Sh:derives G (fact (original P) (Succ (raw P)) Shift [Zero;varcode c;u]))
 (Sub:derives G (fact (original P) (Succ (raw P)) Substitute [Succ i;u;b;z]))
 (Look:derives G (fact (observer P) (Succ (radius P)) Lookup [E;j;demand P]))
 (Index:derives G (Eq j (Add (base_index P) i)))
 (Route:derives G (at_digit P (Succ i) b (cell E xs))) (fit:derives G (Le (cell E xs) (raw P))) :
 derives G (live P (Succ i)).
Proof.
  eapply shift_view;[part S0|exact N|exact Sh|].
  intros J f code index mv Eq N' bump;rewrite live_ren.
  pose (P':=act (rn f) P).
  assert (setup':derives J (settings P')) by (carry mv S0).
  pose (L:=ArithmeticIndexBump.above_value J Zero (rn f j) index (zero J _) bump).
  assert (F:derives J (Le (cell (rn f E) (rn f xs)) (raw P'))) by (carry mv fit).
  assert (num:derives J (Le (Succ (rn f j)) (raw P'))).
  { eapply left_equality;[exact L|apply reflects;exact (field_bound _ _ _ Natural [code;index] 1 N')]. }
  pose (K:=LookupSpine.push_old J (radius P') (original P') (Succ (raw P')) (observer P')
     (rn f E) (rn f xs) (rn f j) (demand P') ltac:(part setup') ltac:(carry mv Look)
     (lookup_price J (raw P') (radius P') (cell (rn f E) (rn f xs)) (Succ (rn f j)) (demand P') ltac:(part setup') F num ltac:(part setup'))).
  apply (save J P' (Succ (rn f i)) (rn f b) (cell (rn f E) (rn f xs)) code index (rn f z) F).
  apply and_intro;[carry mv Route|apply and_intro;[exact N'|apply and_intro]].
  - eapply (ArithmeticFactTransport.transport _ _ _ _ [Succ (rn f i);rn f u;rn f b;rn f z]);[|carry mv Sub].
    repeat split;first [exact Eq|apply eq_reflexivity|exact tt].
  - apply and_intro.
    2: { eapply ArithmeticEquality.transitivity;[exact L|]. eapply ArithmeticEquality.transitivity;[apply successor;carry mv Index|apply symmetry,arithmetic,addition_successor]. }
    eapply (ArithmeticFactTransport.transport _ _ _ _ [cell (rn f E) (rn f xs);Succ (rn f j);demand P']);[|exact K].
    repeat split;first [apply symmetry;exact L|apply eq_reflexivity|exact tt].
Defined.

Lemma digit_agreement G P i t E s F (A:derives G (at_digit P i t E)) (B:derives G (at_digit P i s F)) :
  derives G (Eq t s) * derives G (Eq E F).
Proof. pose (D:=ArithmeticDigitUniqueness.unique G (ledger P) (width P) i _ _ (ArithmeticDigitCertificates.forget_bounds _ _ _ _ _ A) (ArithmeticDigitCertificates.forget_bounds _ _ _ _ _ B)).
  split;[eapply ArithmeticPairDeductions.first|eapply ArithmeticPairDeductions.second];exact D. Defined.

Definition at_edge G P i t F c j y A b E xs (C:derives G (settings P))
 (old:derives G (state P i t F c j y)) (edge0:derives G (edge_data P i A b E xs)) :
  derives G (live P (Succ i)).
Proof.
  destruct (digit_agreement G P i t F (lam A b) E (and_left _ _ _ old) (and_left _ _ _ edge0)) as [shape env].
  assert (s:derives G (fact (original P) (Succ (raw P)) Substitute [i;varcode c;lam A b;y])).
  { eapply (ArithmeticFactTransport.transport _ _ _ _ [i;varcode c;t;y]);[|part old].
    repeat split;first [exact shape|apply eq_reflexivity|exact tt]. }
  assert (l:derives G (fact (observer P) (Succ (radius P)) Lookup [E;j;demand P])).
  { eapply (ArithmeticFactTransport.transport _ _ _ _ [F;j;demand P]);[|part old].
    repeat split;first [exact env|apply eq_reflexivity|exact tt]. }
  pose (n:=and_left _ _ _ (and_right _ _ _ old)).
  pose (idx:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ old)))).
  pose (d:=and_left _ _ _ (and_right _ _ _ edge0)).
  pose (fit:=and_right _ _ _ (and_right _ _ _ edge0)).
  eapply binder;[part C|exact s|].
  intros J f z u mv sh0 sb;rewrite live_ren;rewrite ArithmeticArgumentPruning.unary_rename in sh0.
  eapply (after_shift J (act (rn f) P) (rn f i) (rn f b) (rn f E) (rn f xs) (rn f c) (rn f j) u z);
    [carry mv C|carry mv n|exact sh0|exact sb|carry mv l|carry mv idx|carry mv d|carry mv fit].
Defined.

Definition step G P i (C:derives G (settings P)) (old:derives G (live P i)) (D:derives G (edge P i)):
  derives G (live P (Succ i)).
Proof.
  eapply use_live;[exact old|];intros J f t F c j y mv os;rewrite live_ren.
  pose (P':=act (rn f) P).
  assert (C':derives J (settings P')) by (carry mv C).
  assert (D':derives J (edge P' (rn f i))) by (carry mv D).
  eapply use_edge;[exact D'|];intros K g A b E xs move ed;rewrite live_ren.
  eapply (at_edge K (act (rn g) P') (rn g (rn f i)) (rn g t) (rn g F) (rn g c) (rn g j) (rn g y) A b E xs);
    [carry move C'|carry move os|exact ed].
Defined.

Definition invariant P n:=Imp (Le (Var 0) (sh n)) (live (act sh P) (Var 0)).
Lemma setup_inst P t : act (subst_term (replace_zero t)) (act sh P)=P.
Proof. destruct P;unfold act;cbn [PathSyntax.raw PathSyntax.original PathSyntax.radius PathSyntax.observer PathSyntax.label PathSyntax.demand PathSyntax.ledger PathSyntax.width PathSyntax.base_index];now rewrite !instantiate_shift_term. Qed.
Lemma setup_next P : act (subst_term next_subst) (act sh P)=act sh P.
Proof. destruct P;unfold act;cbn [PathSyntax.raw PathSyntax.original PathSyntax.radius PathSyntax.observer PathSyntax.label PathSyntax.demand PathSyntax.ledger PathSyntax.width PathSyntax.base_index];now rewrite !ArithmeticOrderDeductions.next_shift. Qed.
Theorem walk G P n (C:derives G (settings P)) (Z:derives G (live P Zero)) (H:derives G (history P n)) :
  derives G (live P n).
Proof.
  pose proof (ArithmeticDomainDeductions.fresh_all G _ H) as edges.
  assert (D:derives G (All (invariant P n))).
  { apply induct.
    - apply bounded_imp;[constructor|apply live_bounded].
    - unfold invariant,inst;cbn [subst_formula];rewrite live_sub,setup_inst;apply imp_intro,under,Z.
    - pose proof (renaming _ _ S C) as ready;rewrite settings_ren in ready.
      apply all_intro,imp_intro;unfold invariant;cbn [subst_formula];rewrite live_sub,setup_next.
      cbn [subst_term next_subst];rewrite ArithmeticOrderDeductions.next_shift.
      apply imp_intro;match goal with |- derives ?J _ =>
        assert (small:derives J (Le (Var 0) (sh n)))
          by (eapply transitive;[apply successor_right,reflexive|apply here]) end.
      apply step;[do 2 apply under;exact ready|eapply imp_elim;[apply under,here|exact small]|].
      eapply imp_elim;[eapply imp_elim;[do 2 apply under;exact edges|exact small]|apply here]. }
  pose proof (all_elim _ _ n D) as K;unfold inst,invariant in K;cbn [subst_formula] in K;
    rewrite live_sub,setup_inst in K;cbn [subst_term replace_zero] in K;rewrite instantiate_shift_term in K.
  exact (imp_elim _ _ _ K (reflexive _ _)).
Defined.
Print Assumptions walk.
