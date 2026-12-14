(** A typed variable selected at cutoff zero has the same index in the
    physical and typing tables. In a typed lambda this identifies the
    codomain as the weakening of the domain. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticModelCarrier ArithmeticNaturalFunctionality
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTypingInversion ArithmeticNormalizedProgram
 ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticFactTransport
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSelectedVariableClassifier
 ArithmeticFusedOccurrenceCopyChoice ArithmeticOccurrenceRouteAlternatives ArithmeticBinaryConstructors ArithmeticDevelopedCertifiedShift
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkView ArithmeticSelectedStampWitness.
Module ArithmeticDevelopedSelectedVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation var := (unary TVar).
Local Abbreviation rn := rename_term.
Local Abbreviation xt := (binary GExtend).
Local Abbreviation ty := ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation raw Q op xs := (fact (syntax_table Q) (Succ (syntax_bound Q)) op xs).
Local Abbreviation picked := ArithmeticFusedOccurrenceCopyChoice.picked.
Local Ltac eqs := repeat first [split | exact tt | apply eq_reflexivity | assumption | apply symmetry; assumption].
Lemma cross G W R B T a i j (low:derives G(model W R(Succ W)))(high:derives G(model B T(Succ B)))
 (src:derives G(fact R(Succ W)Natural[a;i]))(dst:derives G(fact T(Succ B)Natural[a;j])):derives G(Eq i j).
Proof.
 eapply or_elim;[exact(ArithmeticDiscreteOrder.compare G W B)| |].
 - eapply ArithmeticNaturalFunctionality.natural_unique;[apply under;exact high| |apply under;exact dst].
   eapply ArithmeticModelCarrier.original_fact;[apply here|apply under;exact low|apply under;exact high|apply under;exact src].
 - eapply ArithmeticNaturalFunctionality.natural_unique;[apply under;exact low|apply under;exact src|].
   eapply ArithmeticModelCarrier.original_fact;[apply ArithmeticCallBounds.forget_successor,here|apply under;exact high|apply under;exact low|apply under;exact dst].
Qed.
Lemma typed_index G Q W S n D a U i (ok:derives G(conditions Q))(machine:derives G(model W S(Succ W)))
 (num:derives G(fact S(Succ W)Natural[a;i]))(typed:derives G(ty Q n D(var a)U)):derives G(raw Q Natural[a;i]).
Proof.
 pose(V:=normal_bound Q);pose(R:=syntax_table Q);pose(d:=Succ(syntax_bound Q));pose(tab:=normal_table Q).
 eapply ArithmeticRelativeHornCases.run;[|exact(ArithmeticTypingInversion.typing_invert G TVar V R d tab(Succ V)n D a U(normal_model _ _ ok)typed)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise;rewrite fact_rename.
 match goal with |-derives ?J _=>let rule:=constr:(ArithmeticNormalizedProgram.typing_variable)in let xs:=constr:([n;D;var a;U])in
 let op:=constr:(ArithmeticNormalizedProgram.Typing)in let code:=constr:(ArithmeticNormalizedProgram.query op xs)in
 pose proof(ArithmeticRelativeHornArguments.argument J rule R d tab(Succ V)(ArithmeticNormalizedProgram.slot op)[Var 0;Var 1;var(Var 2);Var 4]xs 2 eq_refl(here _ _))as subj;
 pose proof(ArithmeticRelativeHornArguments.external_premise J rule R d tab(Succ V)code 0 Natural[Var 2;Var 3]ltac:(cbn;lia)eq_refl(here _ _))as witness end.
 cbn[nth]in subj;unfold ArithmeticClauseFormula.up in subj;rewrite ArithmeticArgumentPruning.unary_rename in subj.
 pose(f:=fun k=>5+k);pose(same:=ArithmeticTreeDeductions.unary_injective _ _ _ _ subj).
 match goal with |-derives (?H::?B) _=>pose(J:=H::B);pose(more:=ArithmeticSourceModelWitnesses.under_block 5 G V H)end.
 assert(local:derives J(fact(rn f R)(rn f d)Natural[rn f a;Var 3])).
 { eapply ArithmeticFactTransport.transport;[|exact witness];repeat first[split|apply eq_reflexivity|exact same|exact tt]. }
 pose(idx:=cross J(rn f W)(rn f S)(rn f(syntax_bound Q))(rn f R)(rn f a)(rn f i)(Var 3)
  ltac:(lift more machine model_rename)ltac:(lift more (original_model G Q ok) model_rename)ltac:(lift more num fact_rename)local).
 eapply ArithmeticFactTransport.transport;[|exact local];repeat first[split|apply eq_reflexivity|apply symmetry;exact idx|exact tt].
Qed.

Lemma variable G q K n D A t C (mq:derives G(model(q 0)(q 1)(Succ(q 0))))(mk:derives G(conditions K))
 (choice:derives G(picked q Zero t))(body:derives G(ty K(Succ n)(xt D A)t C)):derives G(raw K Shift[Zero;A;C]).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyChoice.language G true q Zero t Zero Zero Zero);[exact choice|].
 intros J f a more _ data;rewrite ArithmeticCheckerFacts.fact_rename.
 pose(K0:=rename_parameters f K);assert(cfg:derives J(conditions K0))by(lift more mk conditions_rename).
 pose proof(more _ body)as typed;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in typed.
 pose(eq0:=and_left _ _ _ data).
 assert(vt:derives J(ty K0(Succ(rn f n))(xt(rn f D)(rn f A))(var(a 0))(rn f C)))by(eapply ArithmeticFactTransport.transport;[|exact typed];eqs).
 pose(num:=typed_index J K0(rn f(q 0))(rn f(q 1))(Succ(rn f n))(xt(rn f D)(rn f A))(a 0)(rn f C)Zero cfg
  ltac:(lift more mq ArithmeticCheckerFacts.model_rename)(and_right _ _ _ data)vt).
 exact(ArithmeticSelectedVariableClassifier.variable_shift J K0(rn f n)(rn f D)(rn f A)(a 0)(rn f C)cfg num vt).
Qed.

(** Project just the body typing from the original lambda rule. Its
    premise uses the domain of the product in the conclusion. *)
Lemma lambda_body G K n D ann t A B (ok : derives G (conditions K))
  (typed : derives G (ty K n D (binary TLam ann t) (binary TPi A B))) :
  derives G (ty K (Succ n) (xt D A) t B).
Proof.
  pose (V := normal_bound K). pose (R := syntax_table K).
  pose (m := Succ (syntax_bound K)). pose (T := normal_table K).
  pose (rule := ArithmeticNormalizedProgram.typing_lambda).
  pose (typ := ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing).
  pose (args := [n;D;binary TLam ann t;binary TPi A B]).
  eapply ArithmeticRelativeHornCases.run; [|exact (ArithmeticTypingInversion.typing_invert G TLam V R m T (Succ V)
    n D _ (binary TPi A B) (normal_model _ _ ok) typed)].
  split; [|exact tt]. unfold ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise.
  rewrite ArithmeticTypedEnvironmentSyntax.typing_rename, ArithmeticBinaryConstructors.binary_rename.
  match goal with |- derives ?J _ =>
    pose (field := ArithmeticRelativeHornArguments.argument J rule R m T (Succ V) typ
      [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TPi (Var 4) (Var 5)] args);
    pose proof (field 0 eq_refl (here _ _)) as depth; pose proof (field 1 eq_refl (here _ _)) as ctx;
    pose proof (field 2 eq_refl (here _ _)) as subj; pose proof (field 3 eq_refl (here _ _)) as cls;
    pose proof (ArithmeticRelativeHornArguments.recursive_premise J rule R m T (Succ V)
      (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing args) 5 typ
      [Succ (Var 0);xt (Var 1) (Var 4);Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as body
  end.
  unfold args in depth,ctx,subj,cls. cbn [nth] in depth,ctx,subj,cls.
  unfold ArithmeticClauseFormula.up in subj,cls; rewrite ArithmeticBinaryConstructors.binary_rename in subj,cls.
  eapply ArithmeticFactTransport.transport; [|exact body].
  split; [apply successor; exact depth|split; [apply ArithmeticBinaryConstructors.binary_equal;
    [exact ctx|eapply ArithmeticBinaryConstructors.binary_first; exact cls]|]].
  split; [eapply ArithmeticBinaryConstructors.binary_second; exact subj|split;
    [eapply ArithmeticBinaryConstructors.binary_second; exact cls|exact tt]].
Qed.

Theorem at_lambda G q K n D ann t A B (machine : derives G (model (q 0) (q 1) (Succ (q 0))))
  (ok : derives G (conditions K)) (choice : derives G (picked q Zero t))
  (typed : derives G (ty K n D (binary TLam ann t) (binary TPi A B))) :
  derives G (ArithmeticDevelopedCertifiedShift.witnessed Zero A B).
Proof.
  eapply ArithmeticDevelopedCertifiedShift.record; [exact (original_model _ _ ok)|].
  exact (variable G q K n D A t B machine ok choice (lambda_body G K n D ann t A B ok typed)).
Qed.

(** Every signed constructor carries its original subject typing. *)
Theorem typing_at_mark G X Z n E t T l
  (chart : derives G (ArithmeticFusedSelectedTypedMarkTable.model X Z))
  (marked : derives G (ArithmeticFusedSelectedTypedMark.row X Z n E t T l)) :
  derives G (ty (ArithmeticSelectedStampWitness.obs X) n E t T).
Proof.
  eapply (ArithmeticFusedSelectedTypedMarkView.invert G X Z n E t T l _ chart marked).
  intros J f kind s more depth ctx subj classifier mark header children.
  rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
  assert (node : derives J (ty (ArithmeticSelectedStampWitness.obs (ArithmeticSelectedStampWitness.ren f X))
    (s 17) (s 18) (ArithmeticFusedSelectedTypedMark.term0 kind s) (s 2))).
  { destruct kind as [leaf|[]|].
    - exact header.
    - exact (and_left _ _ _ (and_left _ _ _ header)).
    - exact (and_left _ _ _ header).
    - exact (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ header))). }
  eapply ArithmeticFactTransport.transport; [|exact node]. eqs.
Qed.
End ArithmeticDevelopedSelectedVariable.
Print Assumptions ArithmeticDevelopedSelectedVariable.lambda_body.
Print Assumptions ArithmeticDevelopedSelectedVariable.at_lambda.
Print Assumptions ArithmeticDevelopedSelectedVariable.typing_at_mark.
