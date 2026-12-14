(** Allocate all three private tables and deliver a paid written proof in
    the caller's specified six model. Each input raw row can have its own table. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptSignedSubstitution Require Import Inputs Bank.
From ManuscriptErasureLifting Require Donor.
From ManuscriptConversionSigned Require Ticket Funding.
From ManuscriptPassCertificateCost Require Double Physical.
From ManuscriptPricedLift Require Profile.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticEquality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation rn:=rename_term.
Definition slots (V H:term) (i:nat):=if Nat.eqb i 10 then V else H.
Definition result V H b n x y r h:=Ticket.packet(slots V H)b n x y r h.
Lemma result_ren V H b n x y r h f:rename_formula f(result V H b n x y r h)=
 result(rn f V)(rn f H)b(rn f n)(rn f x)(rn f y)(rn f r)(rn f h).
Proof. unfold result;rewrite Ticket.ren;reflexivity. Qed.

Theorem at_receiver (small:Funding.economic) G b v O H W0 R0 W R V K Wz Rz Wl Rl Wr Rr n k z d s t x y r h
 (raw0:derives G(raw W0 R0))(six0:derives G(TypingProgram.model O R0(Succ W0)H))
 (raw1:derives G(raw W R))(six1:derives G(TypingProgram.model V R(Succ W)K))
 (ow:derives G(Le O v))(rw:derives G(Le W0 v))(operand:derives G(Le z v))
 (raw_room:derives G(Le(it 1280 v)W))(six_room:derives G(Le(it 1536 v)V))
 (input:derives G(raw Wz Rz))(left_model:derives G(raw Wl Rl))(right_model:derives G(raw Wr Rr))
 (kn:derives G(Le k n))(scope:derives G(sc Wz Rz n z))(old:derives G(fact H(Succ O)(opcode_of b)[Succ n;d;s;t]))
 (left:derives G(fact Rl(Succ Wl)Substitute[k;z;s;x]))(right:derives G(fact Rr(Succ Wr)Substitute[k;z;t;y]))
 (rep_price:derives G(Le z(Double.ceiling r)))(key_price:derives G(Le d(Double.ceiling h))):
 derives G(result V K b n x y r h).
Proof.
 eapply(Bank.with_bank G v O H W0 R0 W R V K z _ raw0 six0 raw1 six1 ow rw operand raw_room six_room);intros J f m P S D bank.
 rewrite result_ren.
 pose(w:=rn f v). pose(e:=params w(rn f O)(rn f H)(rn f W0)(rn f R0)P S(rn f W)(rn f R)(rn f V)(rn f K)(it 1536 w)D(rn f z)Zero).
 change(derives J(setup e))in bank.
 assert(rows:derives J(And(active e(rn f n)(rn f k)(rn f z))
   (And(cut e(rn f k)(rn f z)(rn f s)(rn f x))(cut e(rn f k)(rn f z)(rn f t)(rn f y))))).
 { eapply(Inputs.prepare J e b(rn f Wz)(rn f Rz)(rn f Wl)(rn f Rl)(rn f Wr)(rn f Rr)
 (rn f n)(rn f k)(rn f z)(rn f d)(rn f s)(rn f t)(rn f x)(rn f y)bank).
 - pose proof(m _ old)as moved;rewrite fact_rename in moved;exact moved.
 - pose proof(m _ input)as moved;unfold raw in moved;rewrite model_rename in moved;exact moved.
 - pose proof(m _ left_model)as moved;unfold raw in moved;rewrite model_rename in moved;exact moved.
 - pose proof(m _ right_model)as moved;unfold raw in moved;rewrite model_rename in moved;exact moved.
 - exact(m _ kn).
 - pose proof(m _ scope)as moved;unfold sc in moved;rewrite fact_rename in moved;exact moved.
 - apply reflexive.
 - pose proof(m _ left)as moved;rewrite fact_rename in moved;exact moved.
 - pose proof(m _ right)as moved;rewrite fact_rename in moved;exact moved.

 }
 pose proof(m _ old)as signed;rewrite fact_rename in signed.
 exact(Funding.select small J e b (rn f n)(rn f k)(rn f z)(rn f d)(rn f s)(rn f t)(rn f x)(rn f y)(rn f r)(rn f h)
  bank signed(and_left _ _ _ rows)(and_left _ _ _(and_right _ _ _ rows))(and_right _ _ _(and_right _ _ _ rows))(m _ rep_price)(m _ key_price)).
Qed.
Print Assumptions at_receiver.

Definition seed O W z:=Add(Add O W)z.
Definition width O W z:=it 1536(seed O W z).
Definition consume G b W O n z x y r h Z:=forall J f,TypingViews.moves G J f->
 forall R K key,let U:=rn f(width O W z)in derives J(raw U R)->derives J(TypingProgram.model U R(Succ U)K)->
 derives J(Le key(Profile.limit(rn f r)(rn f h)))->derives J(fact K(Succ U)(opcode_of b)[rn f n;key;rn f x;rn f y])->
 derives J(rename_formula f Z).

Theorem allocated (small:Funding.economic) G b W R O H n k z d s t x y r h Z
 (M:derives G(raw W R))(S:derives G(TypingProgram.model O R(Succ W)H))(kn:derives G(Le k n))
 (scope:derives G(sc W R n z))(old:derives G(fact H(Succ O)(opcode_of b)[Succ n;d;s;t]))
 (left:derives G(fact R(Succ W)Substitute[k;z;s;x]))(right:derives G(fact R(Succ W)Substitute[k;z;t;y]))
 (rep_price:derives G(Le z(Double.ceiling r)))(key_price:derives G(Le d(Double.ceiling h)))
 (use:consume G b W O n z x y r h Z):derives G Z.
Proof.
 pose(v:=seed O W z). pose(U:=width O W z).
 eapply(Donor.aux G U);intros J f mv P K raw1 six1.
 pose proof(mv _ M)as raw0;unfold raw in raw0;rewrite model_rename in raw0.
 pose proof(mv _ S)as six0;rewrite TypingViews.model_ren in six0.
 pose proof(mv _ scope)as op;unfold sc in op;rewrite fact_rename in op.
 pose proof(mv _ old)as edge;pose proof(mv _ left)as l;pose proof(mv _ right)as rr;rewrite fact_rename in edge,l,rr.
 assert(ow:derives J(Le(rn f O)(rn f v)))by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticAdditionCancellation.extend_right]).
 assert(rw:derives J(Le(rn f W)(rn f v)))by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right]).
 assert(zw:derives J(Le(rn f z)(rn f v)))by apply ArithmeticDigitBounds.extend_left.
 assert(cap:derives J(Le(it 1536(rn f v))(rn f U))).
 { unfold U,width,v;rewrite ArithmeticTermTowerBounds.iterate_rename;apply reflexive. }
 pose(out:=at_receiver small J b(rn f v)(rn f O)(rn f H)(rn f W)(rn f R)(rn f U)P(rn f U)K
   (rn f W)(rn f R)(rn f W)(rn f R)(rn f W)(rn f R)(rn f n)(rn f k)(rn f z)(rn f d)(rn f s)(rn f t)(rn f x)(rn f y)(rn f r)(rn f h)
   raw0 six0 raw1 six1 ow rw zw (transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 1280 1536 ltac:(lia) J (rn f v))cap)cap
   raw0 raw0 raw0(mv _ kn)op edge l rr(mv _ rep_price)(mv _ key_price)).
 eapply(Ticket.read _ _ _ _ _ _ _ _ _ out);intros I g move q cost row.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(move _ raw1)as raw2;rewrite model_rename in raw2.
 pose proof(move _ six1)as six2;rewrite TypingViews.model_ren in six2.
 change(derives I(raw(rn g(rn f U))(rn g P)))in raw2.
 change(derives I(TypingProgram.model(rn g(rn f U))(rn g P)(Succ(rn g(rn f U)))(rn g K)))in six2.
 change(derives I(fact(rn g K)(Succ(rn g(rn f U)))(opcode_of b)[rn g(rn f n);q;rn g(rn f x);rn g(rn f y)]))in row.
 rewrite (ArithmeticEquality.rename_term_comp U g f) in raw2,six2,row.
 rewrite (ArithmeticEquality.rename_term_comp r g f),(ArithmeticEquality.rename_term_comp h g f) in cost.
 rewrite (ArithmeticEquality.rename_term_comp n g f),(ArithmeticEquality.rename_term_comp x g f),
    (ArithmeticEquality.rename_term_comp y g f)in row.
 exact(use I (fun i=>g(f i))(ArithmeticSourceStageSelection.compose _ _ _ _ _ mv move)(rn g P)(rn g K)q raw2 six2 cost row).
Qed.
Print Assumptions allocated.
