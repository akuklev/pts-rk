From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixScatterNextGeometry.
From PTSrk.ExplicitPTS.research Require RadixScatterNextSeams RadixScatterNextSeamPorts RadixScatterNextLinearTrace.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
(** The coordinate reader visits the stride and the cut position only.
    Save one column for each return. Phase, previous stride and the two
    carries are enough to advance to the next column. *)
Inductive cmd:Set:=
 |StepBit(tag prior mid last mask:bool)
 |Position(tag prior mid last mask w:bool)
 |Retain(w p x y e:bool)|End1|Ready.
Definition step tag s := StepBit tag (prior_step s) (mid_carry s) (end_carry s).
Definition Read tag s := step tag s true.
Inductive symbol:Set:=Sort(s:RadixPorts.symbol)|Cmd(c:cmd).
Definition positive s:=match s with Sort a=>RadixPorts.positive a|Cmd Ready=>true|_=>false end.
Definition arity s:=match s with Sort a=>RadixPorts.aux a|Cmd Ready=>5|Cmd(Retain _ _ _ _ _)|Cmd End1=>1
 | _=>2 end.
Definition v:=@var symbol nat.
Definition bus {A:Set} c(ws:list(term symbol A)):=node(Cmd c)ws.
Definition z {A:Set}:term symbol A:=node(Sort RadixPorts.EndKey)[].
Definition bit {A:Set} b(t:term symbol A):=node(Sort(RadixPorts.Digit b))[t].
(** Reuse the coordinate specification with the position itself in
    the identifier field. This gives the unchanged position alongside
    the left endpoint, midpoint and right endpoint. *)
Definition fields := [Step;Id;Pos0;End0;RadixScatterNextGeometry.End1].
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |Sort a,Sort b=>option_map(place Sort)(RadixPorts.table a b)
 |Sort(RadixPorts.Digit w),Cmd(StepBit k a c d m)=>
   if m || negb w then Some(equation(v 1)(bus(Position k a c d m w)[v 0;v 2])) else None
 |Sort(RadixPorts.Digit p0),Cmd(Position k a c d m w)=>
   let x:=p0 && negb(k && m) in
   let y:=RadixRankBits.digit x w c in
   let e:=RadixRankBits.digit x a d in
   Some(equation(v 1)(bus(StepBit k w (RadixRankBits.carry x w c)
      (RadixRankBits.carry x a d)(m && negb w))[v 0;bus(Retain w p0 x y e)[v 2]]))
 |Sort RadixPorts.EndKey,Cmd(StepBit _ _ _ _ false)=>Some(equation(v 0)(bus End1[v 1]))
 |Sort RadixPorts.EndKey,Cmd End1=>Some(equation(bus Ready(repeat z 5))(v 0))
 |Cmd Ready,Cmd(Retain w p0 x y e)=>Some(equation(bus Ready
    [bit w(v 0);bit p0(v 1);bit x(v 2);bit y(v 3);bit e(v 4)])(v 5))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>positive p && negb(positive n) && conserved(free_names g)(seq 0(arity p+arity n)) && bound_ok g && graph_arity arity g && (size g<=?6)end.
Lemma all_rules p n:checked p n=true.
Proof. destruct p as[p|p],n as[n|n];destruct p,n;try reflexivity;
 repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 6.
Proof. intros p n rhs T;pose proof(all_rules p n)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Definition word {A:Set} bs:=rename Sort(@RadixPorts.bits A bs).
Local Abbreviation line:=(RadixScatterNextLinearTrace.line positive table).
Fixpoint aligned (expect:bool) (ms ws:list bool) :=
 match ms,ws with
 | [],[] => negb expect
 | m::ms,w::ws =>
     Bool.eqb m expect && (m || negb w) && aligned (m && negb w) ms ws
 | _,_ => false
 end.

Lemma after_stride n : aligned false (repeat false n) (digits n 0) = true.
Proof. induction n; [reflexivity|exact IHn]. Qed.

Lemma before_stride q n : aligned true (repeat true (S q) ++ repeat false n)
                       (digits (S q + n) (2^q)) = true.
Proof.
 induction q.
 - exact (after_stride n).
 - change (aligned true (true :: repeat true (S q) ++ repeat false n)
        (Nat.odd (2 * 2^q) :: digits (S q + n) (Nat.div2 (2 * 2^q))) = true).
   rewrite Nat.div2_double, Nat.odd_mul; exact IHq.
Qed.

Theorem mask_stride k f : 0 < k <= f ->
  aligned true (RadixScatterNextSeams.mask k f) (digits f (2^(k-1))) = true.
Proof.
 intros K; destruct k as [|q]; [lia|].
 unfold RadixScatterNextSeams.mask; replace (S q - 1) with q by lia.
 pose proof (before_stride q (f - S q)) as E.
 now replace (S q + (f - S q)) with f in E by lia.
Qed.

Definition begin_at {A:Set} tag s expect ws ps (o:term symbol A) :=
  equation (word ws) (bus (step tag s expect) [word ps;o]).
Definition start {A:Set} tag s ws ps (o:term symbol A) :=
  begin_at tag s true ws ps o.
Definition stop {A:Set} (values:reg->bytes)(o:term symbol A):=equation(bus Ready(map(fun r=>word(values r))fields))o.
Lemma scan {A:Set} ms:forall ws ps bs tag s expect(o:term symbol A),
 aligned expect ms ws=true -> length ps=length ms->length bs=length ms->
 line(begin_at tag s expect ws ps o)(3*length ms+2)(stop(output tag s(zipper ms ws ps bs ps))o).
Proof. induction ms as[|m ms IH];intros[|w ws][|p ps][|b bs]tag s expect o W P B;try discriminate.
 - destruct expect;[discriminate|]. do 2(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);constructor.
 - cbn [length]in P,B;injection P as P;injection B as B.
   cbn [aligned] in W; rewrite !andb_true_iff in W; destruct W as [[E F] W].
   apply Bool.eqb_prop in E; subst expect.
   set(x:=Column m w p b p);cbn [length];replace(3*S(length ms)+2)with(S(S((3*length ms+2)+1)))by lia.
   eapply RadixScatterNextLinearTrace.fire; [cbn [begin_at word bus rename RadixPorts.bits encounter positive table step]; rewrite F;reflexivity|].
   eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
   eapply RadixScatterNextLinearTrace.join;[apply (IH ws ps bs tag(advance tag s x)(m && negb w)
    (bus(Retain w p (base tag x) (get tag s x End0) (get tag s x RadixScatterNextGeometry.End1))[o]));assumption|].
   apply RadixScatterNextLinearTrace.once;reflexivity.
Qed.

Theorem coordinates {A:Set} tag f k p b(o:term symbol A):0<k<=f->p<2^f->b<2^f->(tag=true->b=p/2^k)->
 line(start tag initial(digits f(2^(k-1)))(digits f p)o)(3*f+2)
 (stop(expected tag f k p b p)o).
Proof. intros K P B G;assert(L:length(RadixScatterNextSeams.mask k f)=f)by(apply RadixScatterNextSeamPorts.mask_width;lia).
 pose proof(@scan A(RadixScatterNextSeams.mask k f)(digits f(2^(k-1)))(digits f p)(digits f b)tag initial true o (mask_stride K)
 ltac:(now rewrite L,digits_length)ltac:(now rewrite L,digits_length))as R.
 rewrite L in R;unfold stop in *;fold(dataset f k p b p)in R.
 replace(map(fun r=>@word A(expected tag f k p b p r))fields)with(map(fun r=>@word A(output tag initial(dataset f k p b p)r))fields)by(apply map_ext;intro r;now rewrite RadixScatterNextGeometry.coordinates by assumption);exact R. Qed.
Print Assumptions mask_stride.
Print Assumptions signature.
Print Assumptions coordinates.
