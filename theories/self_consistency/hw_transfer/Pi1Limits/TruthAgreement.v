(** The relations needed to name a bounded matrix and its subformulas
    have bounded definitions in the original EA model. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Theories Syntax EARelationalSemantics HFiniteMarginSemantics.
From Pi1Comparison Require Padding.
From Pi1Limits Require TruthTable.
Import ListNotations.
Module T:=TruthTable.
Unset Implicit Arguments.

Fixpoint slots t:=match t with Var i=>S i|Fn0 _=>0|Fn1 _ a=>slots a|Fn2 _ a b=>Nat.max(slots a)(slots b) end.
Fixpoint width p:=match p with
 | Eq a b|Rel2 _ a b=>Nat.max(slots a)(slots b)|Rel1 _ a=>slots a
 | Rel3 _ a b c=>Nat.max(Nat.max(slots a)(slots b))(slots c)
 | Imp a b=>Nat.max(width a)(width b)|Not a|All a=>width a end.
Lemma term_scope t:forall L,slots t<=L -> scoped_term L t=true.
Proof. induction t;intros L fit;cbn in *;try reflexivity;
 [apply Nat.ltb_lt;lia|apply IHt;lia|apply andb_true_iff;split;[apply IHt1|apply IHt2];lia]. Qed.
Lemma formula_scope p:forall L,width p<=L->scoped L p=true.
Proof.
 induction p;intros L fit;cbn [scoped width] in *;repeat rewrite andb_true_iff;
 repeat split;first[apply term_scope;lia|apply IHp;lia|apply IHp1;lia|apply IHp2;lia].
Qed.
Lemma node_width p a:In a(T.entries p)->width a<=width p.
Proof.
 induction p;cbn [T.entries In];intro mem;try solve[destruct mem as [<-|[]];lia].
 - destruct mem as [<-|h];[lia|apply in_app_iff in h as [l|r];cbn [width];[specialize(IHp1 l)|specialize(IHp2 r)];lia].
 - destruct mem as [<-|h];[lia|apply IHp,h].
 - destruct mem as [<-|h];[lia|apply IHp,h].
Qed.
Lemma node_bounded p (bd:bounded p):forall a,In a(T.entries p)->bounded a.
Proof.
 induction bd;intros a' mem;cbn [T.entries In] in mem;
 try solve[destruct mem as [<-|[]];constructor].
 - destruct mem as [<-|h];[constructor;assumption|auto].
 - destruct mem as [<-|h];[constructor;assumption|apply in_app_iff in h;intuition].
 - destruct mem as [<-|[<-|[<-|h]]];auto using B_All,B_Imp,B_Rel2.
Qed.
Section Interpretation.
Variable M:ea_rel_structure.
Variable hm:er_model M.
Definition ground p v:= er_formula_denote M v p.
Lemma reading p v:T.meaning ground p v <->er_formula_denote M v p.
Proof.
 revert v;induction p;intro v;try reflexivity.
 - cbn;now rewrite IHp1,IHp2.
 - cbn;now rewrite IHp.
 - cbn;split;intros h x;apply IHp,h.
Qed.
Theorem full p v: T.system (width p) ground p v <->er_formula_denote M v p.
Proof.
 rewrite <-reading;apply(T.full (er_default M)).
 intros a node s t same;rewrite !reading;apply (Padding.same_slots M hm (width p));
 [apply formula_scope,node_width,node|exact same].
Qed.
End Interpretation.
Print Assumptions node_bounded.
Print Assumptions full.
