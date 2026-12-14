(** A bounded predicate travelling along a physical offset prefix may
    depend on fixed external table codes. Pack those parameters in the
    spare index of the existing offset induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticDevelopedObservedNode ArithmeticCheckerProgram ArithmeticCallBounds ArithmeticFusedSymbolicVectorCode ArithmeticFusedSymbolicVectorClock ArithmeticRankedOccurrenceInduction
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix
 ArithmeticDevelopedQueryPath ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedParametricOffsets.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation code:=ArithmeticFusedSymbolicVectorCode.code. Local Abbreviation fields:=ArithmeticFusedSymbolicVectorCode.fields.
Local Abbreviation stored:=ArithmeticFusedSymbolicVectorCode.test. Local Abbreviation value:=ArithmeticFusedSymbolicVectorClock.value.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation shift:=ArithmeticDevelopedQueryPath.shift.
Definition vertex n t l (i:nat):=match i with O=>n|1=>t|2=>l|_=>Zero end.
Definition entry k A z n t l:=value k A(vertex n t l)z.
Definition test k A (_:nat->term)(_ n t l packed _:term):=stored k packed A(vertex n t l)packed.
Definition motive (k:nat) A (b:bounded A):ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine(ArithmeticRankedOccurrenceInduction.Motive(test k A)_ _ _ _).
 - intros;apply ArithmeticFusedSymbolicVectorCode.bounded_test;exact b.
 - reflexivity.
 - intros;unfold test;rewrite ArithmeticFusedSymbolicVectorCode.test_ren;apply ArithmeticFusedSymbolicVectorCode.test_ext;intros [|[|[|i]]];reflexivity.
 - intros;unfold test;rewrite ArithmeticFusedSymbolicVectorCode.test_sub;apply ArithmeticFusedSymbolicVectorCode.test_ext;intros [|[|[|i]]];reflexivity.
Defined.
Lemma pack G k A z n t l (x:derives G(entry k A z n t l)):derives G(stored k(code k z)A(vertex n t l)(code k z)).
Proof.
 apply ArithmeticFusedSymbolicVectorCode.pack;[|exact x];intros i h.
 rewrite <-(ArithmeticFusedSymbolicVectorCode.fields_nth k z i h);apply ArithmeticCallBounds.field.
Qed.
Definition advance G k A z p:=forall J f s,ext G J f->ArithmeticDevelopedQueryPath.room J(ren f p)s->derives J(shift(ren f p)s)->
 derives J(entry k A(ren f z)(s 0)(s 1)(s 2))->derives J(entry k A(ren f z)(s 3)(s 4)(s 2)).
Theorem along G k A z p n t l m u a (b:bounded A)(start:bounds G p n t l)(stop:bounds G p m u a)
 (history:derives G(ArithmeticDevelopedOffsetPrefix.path p(key n t l)(key m u a)))
 (seed:derives G(entry k A z n t l))(step:advance G k A z p):derives G(entry k A z m u a).
Proof.
 apply ArithmeticFusedSymbolicVectorCode.unpack with (B:=code k z).
 eapply(ArithmeticDevelopedOffsetInduction.along G(motive k A b)p(code k z)Zero n t l m u a start stop history).
 - apply pack;exact seed.
 - intros J f move K g s more room edge old.
   change (derives K(stored k(rn g(rn f(code k z)))A(vertex(s 3)(s 4)(s 2))(rn g(rn f(code k z))))).
   change (derives K(stored k(rn g(rn f(code k z)))A(vertex(s 0)(s 1)(s 2))(rn g(rn f(code k z)))))in old.
   rewrite rename_term_comp,ArithmeticFusedSymbolicVectorCode.code_ren in old|-*.
   apply pack;eapply(step K(fun i=>g(f i))s(ArithmeticSourceStageSelection.compose _ _ _ _ _ move more)).
   + intros i h;pose proof(room i h)as v;unfold ArithmeticUniformStampObservers.rank_size,ren in v|-*;repeat rewrite rename_term_comp in v;exact v.
   + unfold shift in edge|-*.
     let p0:=constr:(ren (fun i=>g(f i))p)in let p1:=constr:(ren g(ren f p))in
     assert(ep:forall i,p0 i=p1 i)by(intro i;symmetry;apply rename_term_comp);
     rewrite(ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ext p0 p1 _ _ _ _ ep),(ArithmeticDevelopedObservedNode.now_ext p0 p1 _ _ _ ep);exact edge.
   + eapply ArithmeticFusedSymbolicVectorCode.unpack;exact old.
Qed.
End ArithmeticDevelopedParametricOffsets.
Print Assumptions ArithmeticDevelopedParametricOffsets.along.
