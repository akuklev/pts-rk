(** From the lookup in the unshortened context and the substitution of
    its preceding declaration, construct the new lookup classifier.
    The three output rows share one physical classifier code. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticCheckerProgram
  ArithmeticCheckerFacts ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticShiftTotality
  ArithmeticSubstitutionTransportCarrier ArithmeticSubstitutionLower ArithmeticSubstitutionScope ArithmeticSourceModelWitnesses
  ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticBinaryConstructors ArithmeticQuantifierBlocks ArithmeticContextInsertionSyntax ArithmeticTermTowerBounds.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require VariableContext.
From ManuscriptPassLookup Require Import BinderLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation old b r := (model b r (Succ b)).
Local Abbreviation row b r := (fact r (Succ b)).
Local Abbreviation ext := (binary GExtend).
Local Abbreviation rn := rename_term.
Local Abbreviation sh := shift_term.
Definition map_terms (f : term -> term) (a : nat -> term) i := f (a i).

(** The models occupy registers 0..7. The next seven hold n, k, u, its
    shifted image, t, its substituted value, and the old lookup result.
    Registers 15..17 hold the source telescope/declaration/index; 18..20
    hold their destination counterparts. *)
Definition source_guard (head : bool) a :=
 if head then row (a 4) (a 5) Lookup [ext (a 15) (a 12);Zero;a 14]
 else And (row (a 4) (a 5) Lookup [a 15;a 17;a 12])
          (row (a 4) (a 5) Lookup [ext (a 15) (a 16);Succ (a 17);a 14]).
Definition setup head a :=
 And (old (a 0) (a 1)) (And (old (a 2) (a 3)) (And (old (a 4) (a 5)) (And (old (a 6) (a 7))
 (And (Le (ArithmeticScopeCarrier.scope_limit (a 0)) (a 2))
 (And (Le (ArithmeticShiftEnvelopes.limit (a 2)) (a 4))
 (And (Le (ArithmeticSubstitutionTransportCarrier.limit (a 4)) (a 6))
 (And (Le (Workspace.price (a 4)) (a 6)) (And (Le (a 9) (a 8))
 (And (row (a 0) (a 1) Scope [Succ (a 8);a 12]) (And (row (a 2) (a 3) Scope [a 8;a 10])
 (And (row (a 0) (a 1) Substitute [a 9;a 10;a 12;a 13])
 (And (row (a 4) (a 5) Shift [Zero;a 10;a 11])
 (And (source_guard head a) (base_guard head (a 4) (a 5) (a 18) (a 19) (a 20) (a 13))))))))))))))).
Definition fields head a y :=
 And (row (a 4) (a 5) Shift [Zero;a 13;y])
 (And (row (a 6) (a 7) Substitute [Succ (a 9);a 11;a 14;y])
 (row (a 6) (a 7) Lookup [ext (a 18) (declaration head (a 19) (a 13));position head (a 20);y])).
Definition result head a := BEx (a 4) (fields head (map_terms sh a) (Var 0)).

Local Lemma price_ren b f : rn f (Workspace.price b) = Workspace.price (rn f b).
Proof. unfold Workspace.price; apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Local Opaque model fact binary ArithmeticScopeCarrier.scope_limit ArithmeticShiftEnvelopes.limit
  ArithmeticSubstitutionTransportCarrier.limit Workspace.price.

Lemma setup_ren head a f :
 rename_formula f (setup head a) = setup head (map_terms (rn f) a).
Proof.
 destruct head; unfold setup,source_guard,base_guard,map_terms; cbn [rename_formula rename_term];
 rewrite !model_rename, !fact_rename, ArithmeticScopeCarrier.scope_limit_rename,
   ArithmeticShiftEnvelopes.limit_rename, ArithmeticSubstitutionTransportCarrier.limit_rename, price_ren;
 cbn [map rename_term]; rewrite !ArithmeticBinaryConstructors.binary_rename; reflexivity.
Qed.
Lemma fields_ren head a y f :
 rename_formula f (fields head a y) = fields head (map_terms (rn f) a) (rn f y).
Proof. destruct head; unfold fields,declaration,position,map_terms; cbn [rename_formula];
 rewrite !fact_rename; cbn [map rename_term]; rewrite ArithmeticBinaryConstructors.binary_rename; reflexivity. Qed.
Lemma fields_sub head a y f :
 subst_formula f (fields head a y) = fields head (map_terms (subst_term f) a) (subst_term f y).
Proof. destruct head; unfold fields,declaration,position,map_terms; cbn [subst_formula];
 rewrite !fact_subst; cbn [map subst_term]; rewrite ArithmeticContextInsertionSyntax.binary_subst; reflexivity. Qed.
Lemma fields_ext head a b y (E : forall i, a i = b i) : fields head a y = fields head b y.
Proof. unfold fields; rewrite !E; reflexivity. Qed.
Lemma pack G head a y (F : derives G (fields head a y)) : derives G (result head a).
Proof.
 unfold result; apply (ex_intro _ _ y).
 unfold inst; cbn [subst_formula]; rewrite fields_sub, instantiate_shift_term.
 apply and_intro; [exact (Workspace.field _ _ _ _ _ 2 (and_left _ _ _ F))|].
 erewrite fields_ext with (b:=a); [exact F|].
 intro i; unfold map_terms; apply instantiate_shift_term.
Qed.
Local Ltac unpack P :=
 unfold setup in P;
 do 14 (let field := fresh "field" in let rest := fresh "rest" in
   pose proof (and_left _ _ _ P) as field;
   pose proof (and_right _ _ _ P) as rest;
   clear P; rename rest into P).

Lemma finish G head a y (P : derives G (setup head a))
 (Y : derives G (row (a 4) (a 5) Shift [Zero;a 13;y])) : derives G (fields head a y).
Proof.
 unpack P.
 assert (m : derives G (old (a 4) (a 5))) by assumption.
 assert (src : derives G (source_guard head a)) by assumption.
 assert (s : derives G (row (a 4) (a 5) Shift [Zero;a 12;a 14])).
 { destruct head; unfold source_guard in src.
   - exact (VariableContext.head_type _ _ _ _ _ _ m src).
   - exact (previous_shift _ _ _ _ _ _ _ _ m (and_left _ _ _ src) (and_right _ _ _ src)). }
 apply and_intro; [exact Y|apply and_intro].
 - eapply (ArithmeticSubstitutionLower.substitute_transport G (a 0) (a 1) (a 2) (a 3)
     (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) Zero (a 10) (a 11) (a 12) (a 13) y (a 14));
     first [exact Y|exact s|apply zero|assumption].
 - apply (store_lookup G head (a 4) (a 5) (a 6) (a 7) (a 18) (a 19) (a 20) (a 13) y);
     assumption.
Qed.

Theorem construct G head a (P : derives G (setup head a)) : derives G (result head a).
Proof.
 pose proof P as inputs; unpack inputs.
 assert (scoped : derives G (row (a 2) (a 3) Scope [a 8;a 13])).
 { eapply (ArithmeticSubstitutionScope.scope_substitute G (a 0) (a 2) (a 1) (a 3)
     (a 8) (a 9) (a 10) (a 12) (a 13)); assumption. }
 pose proof (ArithmeticShiftTotality.shift_total G (a 2) (a 3) (a 4) (a 5) (a 8) Zero (a 13)
   ltac:(assumption) ltac:(assumption) ltac:(assumption) (zero _ _) scoped) as shifted.
 eapply ex_elim; [exact shifted|].
 match goal with |- derives (?A::?C) _ =>
   pose proof (ArithmeticSourceModelWitnesses.under_binder G A _ P) as setup';
   pose proof (and_right _ _ _ (and_right _ _ _ (here C A))) as y
 end.
 unfold shift_formula in setup'; rewrite setup_ren in setup'.
 unfold shift_formula,result,BEx; cbn [rename_formula rename_term]; rewrite fields_ren.
 assert (lift : forall i, rn (lift_rename Datatypes.S) (sh (a i)) = sh (rn Datatypes.S (a i)))
   by (intro i; apply ArithmeticFormulaActions.rename_shift).
 erewrite fields_ext with (b:=map_terms sh (map_terms (rn Datatypes.S) a)).
 - rewrite (lift 4).
   apply (pack _ head (map_terms (rn Datatypes.S) a) (Var 0)).
   exact (finish _ _ _ _ setup' y).
 - intro i; apply lift.
Qed.
Definition sentence head := ArithmeticQuantifierBlocks.alls 21 (Imp (setup head Var) (result head Var)).
Theorem uniform head : derives [] (sentence head).
Proof. do 21 apply all_intro; apply imp_intro,construct,here. Qed.
Print Assumptions construct.
Print Assumptions uniform.
