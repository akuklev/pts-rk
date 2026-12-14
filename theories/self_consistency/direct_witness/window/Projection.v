(** The observer accepts a public, possibly cyclic list of primitive rules.
    Its search and chosen row do not take a proof of the root. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Matrix Ladder Replay Observer Rule Sequent Ports
 Proposition Sheet GroundTerms Fold Specialize Use Order Frontier Small Controls.
Import Core CommonCodes Structural ListNotations.
Definition code (names:list sequent) ws := Small.classifier(scan(length names)ws).
Section Diagram.
Variable em:forall P:Prop,P \/ ~P.
Variables (names:list sequent)(ws:list wire)(laws:writable names ws)
  (f:E.pformula)(address:sentence(label names 0)=negative f)(live:0<length names).
Definition specialize p w : built ε(Arrow(code names ws)
 (truth(eval(Use.window em names ws laws f p w)zero_env(negative f)))).
Proof.
 pose(L:=Use.window em names ws laws f p w).
 pose proof(Use.acquired _ _ _ _ _ (Use.agreement em names ws laws f p w))as paid.
 pose(b:=Specialize.bits L names).
 assert(len:length b=length names)by apply map_length.
 destruct(Small.instantiate b ws ltac:(lia) (Specialize.bills L names ws paid))as [z hz].
 exists z;unfold code;rewrite len in hz;unfold b in hz;rewrite refers,address in hz;exact hz.
Defined.
Definition attack p w (accepts:Observation.accepts f p w=true) : built ε(Arrow(code names ws)Bottom).
Proof. destruct(specialize p w)as [z hz];exists z;unfold Use.window in hz;
 rewrite (rejects _ _ _ _ _ (Use.agreement em names ws laws f p w) accepts) in hz;exact hz. Defined.
End Diagram.
Theorem closed_form {q}(tree:sheet q) : code(labels tree)(layout tree 0)=Small.classifier true.
Proof. unfold code;now rewrite closed_sheet. Qed.
Definition open_refuter em := attack em Controls.names Controls.rules Controls.permitted Controls.F Controls.address
 ltac:(change(0<1);lia) Observation.identity_code _ (proj2_sig Observation.identity_trace).
Theorem cyclic em : Typed ε (proj1_sig(open_refuter em))(Arrow(Small.classifier false)Bottom).
Proof. exact(proj2_sig(open_refuter em)). Qed.
Print Assumptions specialize.
Print Assumptions attack.
Print Assumptions closed_form.
Print Assumptions cyclic.
