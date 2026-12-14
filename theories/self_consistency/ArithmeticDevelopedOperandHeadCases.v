(** A lambda returned by the right sweep comes from an original lambda
    or application operand. The original operator already occupies the
    selected variable, so the right operand cannot be that variable. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticOriginalApplicationOccurrences
 ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead ArithmeticDevelopedVariableOperand
 ArithmeticOccurrenceRouteAlternatives ArithmeticSelectedStampWitness ArithmeticHereditaryNormalSetup ArithmeticLiftedPassConstructors ArithmeticLiftedPassCases
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticArgumentPruning.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedRootOperand ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedQuerySource
 ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticFusedOccurrenceCopyTree ArithmeticOffsetSubstitutionSetup.
Module ArithmeticDevelopedOperandHeadCases.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.TransportLift.
Local Abbreviation lam:=(binary TLam). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation pick:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation tabs:=ArithmeticLiftedPassConstructors.tables.
Lemma separate G X box n D fn x T o k (cfg:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(src:derives G(orig X n D fn x T o))
 (models:derives G(cm box))(operator:derives G(pick box k fn)):derives G(Not(pick box k x)).
Proof.
 pose(diff:=ArithmeticDevelopedVariableOperand.distinct G X n D fn x T o cfg src). apply imp_intro.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyChoice.language _ true box k x Zero Zero Zero Bot);[apply here|].
 intros J h v more fit entry;pose(m:=fun F(a:derives G F)=>more _ (under _ _ _ a)).
 pose(name0:=ArithmeticDevelopedVariableOperand.named J(rr h box)(rn h k)(rn h fn)(v 0)
 ltac:(lift m models ArithmeticOccurrenceCopyDescent.models_ren)ltac:(lift m operator ArithmeticFusedOccurrenceCopyChoice.picked_ren)(and_right _ _ _ entry)).
 eapply imp_elim;[exact(m _ diff)|]. eapply transitivity;[exact name0|apply symmetry;exact(and_left _ _ _ entry)].
Qed.
Lemma sweep G p n t l u a A B (model0:derives G(tabs p))(edge:derives G(seen p n t l u a))(output:derives G(Eq u(lam A B))):
 derives G(Or(shape true t)(shape false t)).
Proof.
 assert(row:derives G(seen p n t l(lam A B)a))by(eapply ArithmeticFactTransport.transport;[|exact edge];repeat first[split|apply eq_reflexivity|exact output|exact tt]).
 eapply(ArithmeticLiftedPassCases.invert G p n t l(lam A B)a _ model0 row);intros J h m k v en et el eu ea fields.
 cbn[rename_formula];rewrite !ArithmeticFusedOccurrenceCopyHead.shape_ren.
 rewrite ArithmeticBinaryConstructors.binary_rename in eu.
 destruct k as [[]|[]|q|];
 first[solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact eu];discriminate]|
 solve[apply or_left;eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply symmetry;exact et]|
 solve[apply or_right;eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply symmetry;exact et]].
Qed.
Lemma copy_head G bit box k y mark x l raw a (model0:derives G(cm box))(copied:derives G(cp box k y mark x l raw a))
 (other:derives G(Not(pick box k x)))(head:derives G(shape bit raw)):derives G(shape bit x).
Proof.
 pose(cases:=ArithmeticFusedOccurrenceCopyChoice.both_shapes G bit box k y mark x l raw a model0 copied head).
 eapply or_elim;[exact cases|apply here|apply false_elim;eapply imp_elim;[apply under;exact other|eapply and_left;apply here]].
Qed.
Theorem at_operand G X box n D fn x T o k y mark raw label p m u a A B
 (cfg:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(src:derives G(orig X n D fn x T o))(model0:derives G(cm box))
 (op:derives G(pick box k fn))(cp0:derives G(cp box k y mark x(o 12)raw label))(mp:derives G(tabs p))
 (edge:derives G(seen p m raw label u a))(fired:derives G(Eq u(lam A B))):derives G(Or(shape true x)(shape false x)).
Proof.
 pose(other:=separate G X box n D fn x T o k cfg src model0 op).
 eapply or_elim;[exact(sweep G p m raw label u a A B mp edge fired)|apply or_left|apply or_right].
 all: eapply copy_head;[apply under;exact model0|apply under;exact cp0|apply under;exact other|apply here].
Qed.
(** At a registered root-depth leaf the sweep acts on the original
    lexical copy. Returning a lambda identifies a source lambda or the
    actual selected substitution, including the raw term and its mark. *)
Definition leaf_origin box k x t raw label m:=Or(shape true t)(And(pick box k t)(And(Eq raw x)(Eq label m))).
Lemma through_copy G p k x m t l raw b q n y a A B
 (machine:derives G(cm p))(op:derives G(cp p k x m t l raw b))(nonapp:derives G(Not(shape false t)))
 (table:derives G(tabs q))(edge:derives G(seen q n raw b y a))(result:derives G(Eq y(lam A B))):
 derives G(leaf_origin p k x t raw b m).
Proof.
 unfold leaf_origin;eapply or_elim;[exact(sweep G q n raw b y a A B table edge result)| |].
 - pose(v:=ArithmeticFusedOccurrenceCopyChoice.both_shapes _ true p k x m t l raw b(under _ _ _ machine)(under _ _ _ op)(here _ _)).
   eapply or_elim;[exact v|apply or_left,here|apply or_right;apply and_intro;[eapply and_left;apply here|do 2 eapply and_right;apply here]].
 - pose(v:=ArithmeticFusedOccurrenceCopyChoice.both_shapes _ false p k x m t l raw b(under _ _ _ machine)(under _ _ _ op)(here _ _)).
   eapply or_elim;[exact v|apply false_elim;eapply imp_elim;[do 2 apply under;exact nonapp|apply here]|].
   apply or_right,and_intro;[eapply and_left;apply here|do 2 eapply and_right;apply here].
Qed.
Theorem at_root G X Z P w (s:nat->term) t T l initial original g h p n raw b q y a A B
 (fund:derives G(ArithmeticOffsetSubstitutionSetup.conditions P))(root:derives G(Eq n(w 3)))
 (machine:derives G(cm(ArithmeticFusedSelectedQuerySource.box w)))
 (reg:derives G(ArithmeticFusedSelectedIndexedQuery.contents X Z P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)t l initial original T g h))
 (start:ArithmeticDevelopedOffsetInduction.bounds G p(s 4)initial original)(stop:ArithmeticDevelopedOffsetInduction.bounds G p n raw b)
 (past:derives G(ArithmeticDevelopedOffsetPrefix.path p(ArithmeticFusedOccurrenceCopyTree.key(s 4)initial original)(ArithmeticFusedOccurrenceCopyTree.key n raw b)))
 (nonapp:derives G(Not(shape false t)))(table:derives G(tabs q))(edge:derives G(seen q n raw b y a))(result:derives G(Eq y(lam A B))):
 derives G(leaf_origin(ArithmeticFusedSelectedQuerySource.box w)(w 4)(w 5)t raw b(w 6)).
Proof.
 pose(source:=ArithmeticDevelopedRootOperand.at_entry G X Z P w p s t T l initial original g h n raw b fund root reg start stop past).
 pose(move:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ source))).
 exact(through_copy G _ (w 4)(w 5)(w 6)t l raw b q n y a A B machine move nonapp table edge result).
Qed.
End ArithmeticDevelopedOperandHeadCases.
Print Assumptions ArithmeticDevelopedOperandHeadCases.at_operand.
Print Assumptions ArithmeticDevelopedOperandHeadCases.at_root.
