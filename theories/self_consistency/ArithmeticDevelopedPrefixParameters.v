(** Physical prefix formulas read the rank inputs and rank table in the
    first five observer fields. The enclosing fold carries them unchanged. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticUniformStampObservers
 ArithmeticRankedOccurrenceInduction ArithmeticDevelopedQueryPath ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction
 ArithmeticDevelopedPrefixDemand ArithmeticFusedSelectedQueryPolicy ArithmeticDevelopedFiringSpineContractum ArithmeticDevelopedFiringBudget
 ArithmeticFusedOccurrenceCopyTree ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedPrefixParameters.
Import ArithmeticEquality.ArithmeticEquality ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation prefix:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation wire:=ArithmeticFusedSelectedQueryPolicy.wire. Local Abbreviation obs:=ArithmeticDevelopedPrefixDemand.observer.
Definition five(p:fs)(k:nat):=match k with 0|1|2|3|4=>p k|_=>Zero end.
Definition agree(p q:fs):=forall h,h<5->p h=q h.
Lemma path_eq p q x y(E:agree p q):prefix p x y=prefix q x y.
Proof. change(prefix(five p)x y=prefix(five q)x y);apply ArithmeticDevelopedOffsetPrefix.path_ext;intros [|[|[|[|[|h]]]]];try reflexivity;apply E;lia. Qed.
Lemma bounds_eq G p q n t l(E:agree p q):bounds G p n t l=bounds G q n t l.
Proof. unfold bounds,rank;rewrite(E 0),(E 1),(E 2)by lia;reflexivity. Qed.
Definition settings (e p pass:fs) initial final k:=match k with
 |10=>p 0|11=>p 1|12=>p 2|13=>p 3|14=>p 4|15=>p 5|16=>p 6|17=>p 7|18=>p 8|19=>p 9|20=>p 10
 |31=>initial|_=>ArithmeticDevelopedFiringSpineContractum.settings e pass final k end.
Lemma same_inputs e p q n m:agree(obs(wire(settings e p q n m)))p.
Proof. intros [|[|[|[|[|h]]]]] small;try reflexivity;lia. Qed.
Lemma after_ren e p q n m g z h v (eq:forall k,z k=rn g(wire(settings e p q n m)k)):
 agree(obs(ren v(ren h z)))(ren(fun k=>v(h(g k)))p).
Proof. intros i small;unfold obs,ren;rewrite eq,!rename_term_comp.
 change(rn(fun k=>v(h(g k)))(obs(wire(settings e p q n m))i)=rn(fun k=>v(h(g k)))(p i));rewrite(same_inputs e p q n m i small);reflexivity. Qed.
End ArithmeticDevelopedPrefixParameters.
