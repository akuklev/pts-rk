(** Normality of any one of the five terms is preserved in a single
    fixed checker along the caller's entire synchronized history. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticNormalizedProgram
 ArithmeticDevelopedClassifierOffsets ArithmeticDevelopedClassifierInduction ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicVectorCode ArithmeticFusedPhysicalBinder
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetOperations ArithmeticCountedModelCarrier
 ArithmeticStructuralCallBounds ArithmeticCallSyntax ArithmeticRawNormalRecoverySyntax ArithmeticScopePolynomialRecovery ArithmeticOffsetShiftProgram
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedClassifierNormalPath.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation qr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation os:=ArithmeticTypingOffsetParameters.offset_bound. Local Abbreviation amt:=ArithmeticTypingOffsetParameters.amount.
Local Abbreviation low:=ArithmeticTypingOffsetParameters.src_bound. Local Abbreviation aux:=ArithmeticTypingOffsetParameters.src_aux.
Local Abbreviation cfg:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation om:=ArithmeticOffsetShiftProgram.model.
Local Abbreviation off:=ArithmeticOffsetShiftProgram.fact. Local Abbreviation offsets:=ArithmeticDevelopedClassifierOffsets.offsets.
Local Abbreviation code:=(ArithmeticFusedSymbolicVectorCode.code 6). Local Abbreviation value:=(ArithmeticFusedSymbolicVectorClock.value 6).
Local Abbreviation next:=ArithmeticDevelopedClassifierInduction.next. Local Abbreviation path:=ArithmeticDevelopedClassifierOffsets.path.
Inductive component:=Argument|Codomain|Applied|Domain|Body.
Definition slot c:=match c with Argument=>1|Codomain=>2|Applied=>3|Domain=>4|Body=>5 end.
Definition depth c n:=match c with Codomain|Body=>Succ n|_=>n end.
Definition normal R W n t:=fact R(Succ W)(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal)[n;t].
Definition at_point c R W(s:nat->term):=normal R W(depth c(s 0))(s(slot c)).
Definition params (R W:term)(i:nat):=match i with 0=>R|_=>W end.
Definition template c:=at_point c(Var 6)(Var 7)Var.
Definition cost W:=invoke Scope[Succ W;W].
Definition room q W:=And(Le W(os q))(And(Le W(amt q))(And(Le(ArithmeticScopePolynomialRecovery.capacity(cost W))(low q))(Le(ArithmeticRawNormalRecoverySyntax.limit(cost W))(low q)))).
Lemma cost_ren W f:rn f(cost W)=cost(rn f W).
Proof. unfold cost;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma room_ren q W f:rename_formula f(room q W)=room(qr f q)(rn f W).
Proof. unfold room;cbn[rename_formula];rewrite ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticRawNormalRecoverySyntax.limit_rename,!cost_ren;reflexivity. Qed.
Lemma entry c R W s:value(template c)(params R W)s=at_point c R W s.
Proof. destruct c;unfold value,template,at_point,normal;rewrite fact_subst;reflexivity. Qed.
Lemma entry_ren c R W f s:value(template c)(rr f(params R W))s=at_point c(rn f R)(rn f W)s.
Proof. rewrite <-entry;apply ArithmeticFusedSymbolicVectorClock.value_ext;[intros [|i];reflexivity|reflexivity]. Qed.
Lemma increment c G n m d(e:derives G(Eq m(Add n d))):derives G(Eq(depth c m)(Add(depth c n)d)).
Proof. destruct c;cbn[depth];try exact e. all:eapply transitivity;[apply successor;exact e|apply symmetry,ArithmeticSuccessorDeductions.left_successor]. Qed.
Lemma step G c W R O q s (mr:derives G(model W R(Succ W)))(mo:derives G(om W R(Succ W)O(Succ W)))(mq:derives G(cfg q))(paid:derives G(room q W))
 (fit:forall i,i<14->derives G(Le(s i)W))(edge:derives G(offsets W O s))(prior:derives G(at_point c(aux q)(low q)s)):
 derives G(at_point c(aux q)(low q)(next s)).
Proof.
 pose(n:=s 0);pose(k:=s 12);pose(d:=s 13);pose(t:=s(slot c));pose(v:=next s(slot c)).
 assert(physical:derives G(off O(Succ W)(depth c k)d t v))by(destruct c;unfold t,v,k,d,next,slot,depth;field edge).
 pose(moved:=ArithmeticCountedModelCarrier.offset G W R O _ _ _ (depth c k)d t v(and_left _ _ _ paid)mr
 (ArithmeticTypingOffsetOperations.offset_original G q mq)mo(ArithmeticTypingOffsetOperations.offset_model G q mq)physical).
 assert(cut:derives G(Le(depth c k)(depth c n)))by(destruct c;cbn[depth];first[field edge|apply ArithmeticSuccessorDeductions.successor_monotone;field edge]).
 assert(e:derives G(Eq(depth c(s 6))(Add(depth c n)d)))by(apply increment;field edge).
 assert(bd:derives G(Le(depth c(s 6))(Succ W)))by(destruct c;cbn[depth];first[apply ArithmeticSuccessorDeductions.successor_monotone;apply fit;lia|eapply successor_right;apply fit;lia]).
 assert(bv:derives G(Le v W))by(unfold v,next;destruct c;cbn[slot];apply fit;lia).
 assert(head:derives G(Le(invoke Scope[Add(depth c n)d;v])(cost W))).
 { pose(sz:=left_equality _ _ _ _ e bd);unfold cost,invoke;cbn[tuple_term];repeat first[exact sz|exact bv|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 pose(res:=ArithmeticFusedPhysicalBinder.recover G q(depth c n)(depth c k)d t v(cost W)mq cut (transitive _ _ _ _ (fit 13 ltac:(lia))(and_left _ _ _ (and_right _ _ _ paid)))prior moved head
 (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ paid)))(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ paid)))).
 unfold at_point,normal;eapply ArithmeticFactTransport.transport;[|exact res];repeat first[split|exact tt|apply eq_reflexivity|exact e|apply symmetry;exact e].
Qed.
Theorem along G c W R O q start stop(mr:derives G(model W R(Succ W)))(mo:derives G(om W R(Succ W)O(Succ W)))(mq:derives G(cfg q))(paid:derives G(room q W))
 (route:derives G(path W O(code start)(code stop)))(initial:derives G(at_point c(aux q)(low q)start)):derives G(at_point c(aux q)(low q)stop).
Proof.
 rewrite <-entry;eapply(ArithmeticDevelopedClassifierInduction.travel G W O start stop(template c)(params(aux q)(low q)));
 [apply fact_bounded|exact route|rewrite entry;exact initial|].
 intros J f s more fit ed prior;rewrite entry_ren in prior|-*.
 eapply(step J c(rn f W)(rn f R)(rn f O)(qr f q)s);
 [pose proof(more _ mr)as v;rewrite model_rename in v;exact v|pose proof(more _ mo)as v;rewrite ArithmeticOffsetShiftProgram.model_rename in v;exact v|
 pose proof(more _ mq)as v;rewrite ArithmeticTypingOffsetSetup.conditions_rename in v;exact v|pose proof(more _ paid)as v;rewrite room_ren in v;exact v|exact fit|exact ed|exact prior].
Qed.
End ArithmeticDevelopedClassifierNormalPath.
Print Assumptions ArithmeticDevelopedClassifierNormalPath.along.
