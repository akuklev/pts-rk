(** Each move of the bounded classifier stores the same five physical
    offset rows in the history of its six coordinates. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetSetup ArithmeticOffsetSubstitutionCarrier ArithmeticDevelopedClassifierOffsets ArithmeticDevelopedClassifierHistory
 ArithmeticDevelopedPrefixState ArithmeticDevelopedPrefixAdvance ArithmeticDevelopedCallerInsertion ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedClassifierHistoryStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation qr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation os:=ArithmeticTypingOffsetParameters.offset_bound.
Local Abbreviation ot:=ArithmeticTypingOffsetParameters.offset_table. Local Abbreviation amt:=ArithmeticTypingOffsetParameters.amount.
Local Abbreviation cfg:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation low:=ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation raw:=ArithmeticTypingOffsetParameters.src_original. Local Abbreviation path:=ArithmeticDevelopedClassifierOffsets.path.
Local Abbreviation vertex:=ArithmeticDevelopedClassifierOffsets.vertex. Local Abbreviation state:=ArithmeticDevelopedPrefixState.state.
Local Abbreviation tab:=ArithmeticDevelopedClassifierHistory.tables. Local Abbreviation res:=ArithmeticDevelopedClassifierHistory.witness.
Local Abbreviation obs q w N H V T j root n t:=(res(tab q w N H V T j root)n t).
Local Abbreviation bank:=ArithmeticDevelopedPrefixState.bank. Local Abbreviation slots:=ArithmeticDevelopedPrefixAdvance.slots.
Lemma obs_ren q w N H V T j root n arg f:rename_formula f(obs q w N H V T j root n arg)=
 obs(qr f q)(rn f w)(rn f N)(rn f H)(rn f V)(rn f T)(rn f j)(rn f root)(rn f n)(rn f arg).
Proof. rewrite ArithmeticDevelopedClassifierHistory.witness_ren;apply ArithmeticDevelopedClassifierHistory.witness_ext;intros;apply ArithmeticDevelopedClassifierHistory.tables_ren. Qed.
Definition scope_bound G q n a (m:derives G(cfg q))(sc:derives G(fact(raw q)(Succ(low q))Scope[n;a])):derives G(Le n(os q)).
Proof. eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound G(raw q)(Succ(low q))Scope[n;a]0 sc)|].
 eapply transitive;[exact(ArithmeticTypingOffsetModels.source_input_bound _ _ m)|exact(ArithmeticOffsetSubstitutionCarrier.source_to_offset _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ m))]. Qed.
Definition offset_bound G q k d a b (r:derives G(off q k d a b))i:derives G(Le(nth i[k;d;a;b]Zero)(os q)).
Proof. apply ArithmeticDiscreteOrder.reflects;exact(field_bound G(ot q)(Succ(os q))Shift[k;d;a;b]i r). Qed.
Lemma append G q root n k a c t l b v h x y z (cut:derives G(Le k n))
 (dn:derives G(Le n(os q)))(dm:derives G(Le(Add n(amt q))(os q)))
 (pa:derives G(off q k(amt q)a v))(pc:derives G(off q(Succ k)(amt q)c h))(pt:derives G(off q k(amt q)t x))
 (pl:derives G(off q k(amt q)l y))(pb:derives G(off q(Succ k)(amt q)b z))
 (prior:derives G(path(os q)(ot q)root(vertex n a c t l b))):
 derives G(path(os q)(ot q)root(vertex(Add n(amt q))v h x y z)).
Proof.
 pose(s:=fun i=>nth i[n;a;c;t;l;b;Add n(amt q);v;h;x;y;z;k;amt q]Zero).
 eapply(ArithmeticDevelopedClassifierOffsets.extend G(os q)(ot q)root s);[|repeat first[exact cut|exact pa|exact pc|exact pt|exact pl|exact pb|apply eq_reflexivity|apply and_intro]|exact prior].
 intros i index;do 14(destruct i as [|i];[cbn[s nth];first[exact dn|exact dm|exact(offset_bound _ _ _ _ _ _ pa 0)|exact(offset_bound _ _ _ _ _ _ pa 1)|
 match goal with H:derives _ (off _ _ _ ?a ?b)|-derives _ (Le ?a _)=>exact(offset_bound _ _ _ _ _ _ H 2) end|
 match goal with H:derives _ (off _ _ _ ?a ?b)|-derives _ (Le ?b _)=>exact(offset_bound _ _ _ _ _ _ H 3) end]|]);lia.
Qed.
Theorem at_edge G q w j N H V T X D K root n k arg v
 (m:derives G(bank q w j N H V T X D K))(cut:derives G(Le k n))(depth:derives G(Le(Succ(Add n(amt q)))w))(bv:derives G(Le v w))
 (old:derives G(obs q w N H V T j root n arg))(physical:derives G(off q k(amt q)arg v)):derives G(obs q w N H V T j root(Add n(amt q))v).
Proof.
 eapply(ArithmeticDevelopedClassifierHistory.open_witness G _ n arg _ old);intros J f s move pt;rewrite obs_ren.
 pose(Q:=qr f q). pose proof(move _ m)as money;rewrite ArithmeticDevelopedPrefixAdvance.bank_ren in money.
 assert(ze:forall i,i<13->ren f(tab q w N H V T j root)i=tab Q(rn f w)(rn f N)(rn f H)(rn f V)(rn f T)(rn f j)(rn f root)i)by(intros;apply ArithmeticDevelopedClassifierHistory.tables_ren).
 rewrite(ArithmeticDevelopedClassifierHistory.point_ext _ _ _ _ s s ze (fun _ _=>eq_refl)),ArithmeticDevelopedClassifierHistory.as_state in pt.
 pose(before:=and_left _ _ _ pt);pose(past:=and_right _ _ _ pt).
 pose proof(move _ physical)as pa;rewrite ArithmeticTypingOffsetOrigin.offset_rename in pa.
 pose(input:=ArithmeticDevelopedPrefixState.inputs J Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ money)(move _ cut)before pa).
 eapply(ArithmeticDevelopedCallerInsertion.at_offset J Q(rn f n)(rn f k)(rn f arg)(s 0)(s 1)(s 2)(s 3)(rn f j)(rn f v)_ input).
 intros B g h x y z more _ ch cx cy dl db;rewrite obs_ren. pose(R:=qr g Q).
 pose proof(more _ money)as budget;rewrite ArithmeticDevelopedPrefixAdvance.bank_ren in budget.
 pose proof(more _ before)as was;rewrite ArithmeticDevelopedPrefixAdvance.state_ren in was.
 pose proof(more _ pa)as pv;rewrite ArithmeticTypingOffsetOrigin.offset_rename in pv.
 pose(after:=ArithmeticDevelopedPrefixState.at_offsets B R _ _ _ _ _ _ _ _
 (rn g(rn f n))(rn g(rn f k))(rn g(rn f arg))_ _ _ _(rn g(rn f j))(rn g(rn f v))h x y z
 budget(more _ (move _ cut))(more _ (move _ depth))(more _ (move _ bv))was pv ch cx cy).
 eapply(ArithmeticDevelopedClassifierHistory.pack B _ _ _ (slots h x y z)).
 - intros [|[|[|[|i]]]] ix;first[exact(offset_bound _ _ _ _ _ _ ch 3)|exact(offset_bound _ _ _ _ _ _ cx 3)|exact(offset_bound _ _ _ _ _ _ dl 3)|exact(offset_bound _ _ _ _ _ _ db 3)|lia].
 - rewrite ArithmeticDevelopedClassifierHistory.as_state;apply and_intro;[exact after|].
   pose proof(more _ past)as prior;rewrite ArithmeticDevelopedClassifierOffsets.path_ren,ArithmeticDevelopedClassifierOffsets.vertex_ren in prior.
   eapply(append B R _ _ _ _ _ _ _ _ _ _ _ _ _ (more _ (move _ cut)));
   [exact(scope_bound _ _ _ _ (and_left _ _ _ budget)(and_left _ _ _ was))|exact(scope_bound _ _ _ _ (and_left _ _ _ budget)(and_left _ _ _ after))|
    exact pv|exact ch|exact cx|exact dl|exact db|exact prior].
Qed.
End ArithmeticDevelopedClassifierHistoryStep.
Print Assumptions ArithmeticDevelopedClassifierHistoryStep.at_edge.
