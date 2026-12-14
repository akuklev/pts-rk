(** Carry the counted read of any chosen component through every offset
    of the real classifier prefix. Each step constructs the image of the
    previous normal endpoint in the same finite tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticCheckerFacts ArithmeticDevelopedComponentRead ArithmeticDevelopedComponentReadStep ArithmeticDevelopedClassifierOffsets
 ArithmeticDevelopedClassifierInduction ArithmeticDevelopedClassifierNormalPath ArithmeticDevelopedComponentNormal ArithmeticDevelopedPrefixState ArithmeticDevelopedPrefixAdvance
 ArithmeticFusedSymbolicVectorCode ArithmeticSourceModelWitnesses ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOperations ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetOrigin ArithmeticCountedModelCarrier ArithmeticOffsetShiftProgram ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedComponentReadTravel.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation qr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation os:=ArithmeticTypingOffsetParameters.offset_bound. Local Abbreviation ot:=ArithmeticTypingOffsetParameters.offset_table. Local Abbreviation amt:=ArithmeticTypingOffsetParameters.amount.
Local Abbreviation om:=ArithmeticOffsetShiftProgram.model. Local Abbreviation off:=ArithmeticOffsetShiftProgram.fact. Local Abbreviation model:=ArithmeticCheckerFacts.model.
Local Abbreviation reach:=ArithmeticDevelopedComponentRead.reach. Local Abbreviation extra:=ArithmeticDevelopedComponentReadStep.extra. Local Abbreviation bank:=ArithmeticDevelopedPrefixState.bank.
Local Abbreviation slot:=ArithmeticDevelopedClassifierNormalPath.slot. Local Abbreviation dep:=ArithmeticDevelopedClassifierNormalPath.depth.
Local Abbreviation next:=ArithmeticDevelopedClassifierInduction.next. Local Abbreviation offsets:=ArithmeticDevelopedClassifierOffsets.offsets.
Local Abbreviation code:=(ArithmeticFusedSymbolicVectorCode.code 6). Local Abbreviation path:=ArithmeticDevelopedClassifierOffsets.path.
Definition budget q W w:=And(Le W(os q))(And(Le W(amt q))(Le(Succ W)w)).
Lemma budget_ren q W w f:rename_formula f(budget q W w)=budget(qr f q)(rn f W)(rn f w).
Proof. reflexivity. Qed.
Definition cast G q w j N H V T n m t(e:derives G(Eq n m))(r:derives G(reach q w N H V T n t j)):derives G(reach q w N H V T m t j).
Proof.
 pose(h:=eq_subst G n m(reach(qr S q)(shift_term w)(shift_term N)(shift_term H)(shift_term V)(shift_term T)(Var 0)(shift_term t)(shift_term j))e).
 unfold inst in h;rewrite !ArithmeticDevelopedComponentRead.reach_sub,!ArithmeticTypingOffsetParameters.parameters_inst,!instantiate_shift_term in h;exact(h r).
Qed.
Theorem at_mark G c W R O q w j N H V T X D K s(mr:derives G(model W R(Succ W)))(mo:derives G(om W R(Succ W)O(Succ W)))
 (m:derives G(bank q w j N H V T X D K))(fund:derives G(extra q w))(money:derives G(budget q W w))
 (fit:forall i,i<14->derives G(Le(s i)W))(edge:derives G(offsets W O s))
 (prior:derives G(reach q w N H V T(dep c(s 0))(s(slot c))j)):derives G(reach q w N H V T(dep c(next s 0))(next s(slot c))j).
Proof.
 pose(n:=s 0);pose(k:=s 12);pose(d:=s 13);pose(t:=s(slot c));pose(v:=next s(slot c)).
 assert(physical:derives G(off O(Succ W)(dep c k)d t v))by(destruct c;unfold t,v,k,d,next,slot,dep;field edge).
 pose(mq:=and_left _ _ _ m). pose(moved:=ArithmeticCountedModelCarrier.offset G W R O _ _ _ (dep c k)d t v(and_left _ _ _ money)mr
 (ArithmeticTypingOffsetOperations.offset_original G q mq)mo(ArithmeticTypingOffsetOperations.offset_model G q mq)physical).
 assert(cut:derives G(Le(dep c k)(dep c n)))by(destruct c;cbn[dep];first[field edge|apply ArithmeticSuccessorDeductions.successor_monotone;field edge]).
 pose(e:=ArithmeticDevelopedClassifierNormalPath.increment c G n(s 6)d ltac:(field edge)).
 assert(bd:derives G(Le(dep c(s 6))(Succ W)))by(destruct c;cbn[dep];first[apply ArithmeticSuccessorDeductions.successor_monotone;apply fit;lia|eapply successor_right;apply fit;lia]).
 assert(bv:derives G(Le v W))by(unfold v,next;destruct c;cbn[slot];apply fit;lia).
 pose(depth:=and_right _ _ _ (and_right _ _ _ money)).
 eapply(cast G q w j N H V T(Add(dep c n)d)(dep c(s 6))v(symmetry _ _ _ e)).
 eapply(ArithmeticDevelopedComponentReadStep.at_edge G q w j N H V T X D K(dep c n)(dep c k)d t v m fund cut);
 [eapply transitive;[apply(fit 13);lia|field money]|exact(transitive _ _ _ _ (left_equality _ _ _ _ e bd)depth)|
 eapply transitive;[eapply successor_right;exact bv|exact depth]|exact prior|exact moved].
Qed.
Theorem along G c W R O q w j N H V T X D K start stop(mr:derives G(model W R(Succ W)))(mo:derives G(om W R(Succ W)O(Succ W)))
 (m:derives G(bank q w j N H V T X D K))(fund:derives G(extra q w))(money:derives G(budget q W w))(route:derives G(path W O(code start)(code stop)))
 (initial:derives G(reach q w N H V T(dep c(start 0))(start(slot c))j)):
 derives G(reach q w N H V T(dep c(stop 0))(stop(slot c))j).
Proof.
 rewrite <-ArithmeticDevelopedComponentRead.eval0;eapply(ArithmeticDevelopedClassifierInduction.travel G W O start stop(ArithmeticDevelopedComponentRead.template c q w N H V T j)Var);
 [apply ArithmeticDevelopedComponentRead.small|exact route|rewrite ArithmeticDevelopedComponentRead.eval0;exact initial|].
 intros J f s more fit ed prior;rewrite ArithmeticDevelopedComponentRead.eval in prior|-*.
 eapply(at_mark J c(rn f W)(rn f R)(rn f O)(qr f q)(rn f w)(rn f j)(rn f N)(rn f H)(rn f V)(rn f T)(rn f X)(rn f D)(rn f K)s);
 [lift more mr ArithmeticCheckerFacts.model_rename|lift more mo ArithmeticOffsetShiftProgram.model_rename|lift more m ArithmeticDevelopedPrefixAdvance.bank_ren|
 lift more fund ArithmeticDevelopedComponentReadStep.extra_ren|lift more money budget_ren|exact fit|exact ed|exact prior].
Qed.
End ArithmeticDevelopedComponentReadTravel.
Print Assumptions ArithmeticDevelopedComponentReadTravel.along.
