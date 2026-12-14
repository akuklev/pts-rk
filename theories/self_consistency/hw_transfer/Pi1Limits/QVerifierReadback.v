(** Read an actual nonstandard beta table as chronological Hilbert clauses.
    The local rule registers are existentially chosen below the fourth input.
    All accesses below use the ambient model's successor, product and
    Euclidean remainder graphs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas HSetSemantics
 EARelationalSemantics EARelationalModelLaws EARelationalRecurrences EARelationalValueHelpers
 EANativeCodingSyntax EANativeQuotient.
From Pi1Limits Require Import QVerifierRules QVerifierMatrix QVerifierTransfer.
Import ListNotations.
Unset Implicit Arguments.

Definition beta M c d i f:=exists si product modulus,
 er_successor M i si /\ er_multiplication M si d product /\
 er_successor M product modulus /\ ean_remainder M c modulus f.
Definition previous M c d i f:=exists j,er_order M j i /\ ~er_order M i j /\ beta M c d j f.
Definition legal M rules (prior:er_carrier M->Prop) value:=
 exists r env,In r rules /\
   (forall g,In g (tests r) -> er_formula_denote M env (guard g)) /\
   (forall p,In p (premises r) -> exists f,er_term_denote M env (code p) f /\ prior f) /\
   er_term_denote M env (code (head r)) value.
Fixpoint enter M (xs:list(er_carrier M)) rho :=
 match xs with []=>rho | x::rest=>enter M rest (er_extend M x rho) end.
Lemma tail_slot M xs rho i : enter M xs rho (length xs+i) = rho i.
Proof. revert rho i;induction xs;intros rho i;[reflexivity|].
 cbn [enter length]. replace(S(length xs)+i) with (length xs+S i) by lia.
 rewrite IHxs;reflexivity. Qed.

Section Read.
Context (M:ea_rel_structure) (classic:h_classical) (hm:er_model M).
Let A:=er_model_algebra M hm.

Lemma row_read rho tc td ti tf c d i f
 (hc:er_term_denote M rho tc c)(hd:er_term_denote M rho td d)
 (hi:er_term_denote M rho ti i)(hf:er_term_denote M rho tf f):
 er_formula_denote M rho (row tc td ti tf) <-> beta M c d i f.
Proof.
 destruct(er_unary_total M A 0 i) as [si hs].
 destruct(er_binary_total M A 1 si d) as [p hp].
 destruct(er_unary_total M A 0 p) as [m hm'].
 pose proof(er_fn1_eval M rho 0 _ p m
  (er_fn2_eval M rho 1 _ _ si d p (er_fn1_eval M rho 0 _ i si hi hs) hd hp) hm') as modulus.
 unfold row;split.
 - intro seen;exists si,p,m;repeat split;try assumption;
   apply(proj1(ean_remainder_denote M classic A rho tc _ tf c m f hc modulus hf)seen).
 - intros (si' & p' & m' & s' & p_ok & m_ok & remainder).
   pose proof(er_fn1_eval M rho 0 _ p' m'
     (er_fn2_eval M rho 1 _ _ si' d p' (er_fn1_eval M rho 0 _ i si' hi s') hd p_ok) m_ok) as den.
   exact(proj2(ean_remainder_denote M classic A rho tc _ tf c m' f hc den hf) remainder).
Qed.

Lemma prior_read rho tc td ti tf c d i f
 (hc:er_term_denote M rho tc c)(hd:er_term_denote M rho td d)
 (hi:er_term_denote M rho ti i)(hf:er_term_denote M rho tf f):
 er_formula_denote M rho (earlier tc td ti tf) <-> previous M c d i f.
Proof.
 unfold earlier,previous;rewrite(enc_bounded_exists_denote M classic A rho ti _ i hi).
 assert (step:forall j, er_formula_denote M (er_extend M j rho)
   (And (Not(le (ren_term S ti)(Var 0))) (row (ren_term S tc) (ren_term S td) (Var 0) (ren_term S tf)))
   <-> ~er_order M i j /\ beta M c d j f).
 { intro j. rewrite(er_and_denote M classic).
   change ((~er_formula_denote M (er_extend M j rho)(le (ren_term S ti)(Var 0))) /\
     er_formula_denote M (er_extend M j rho)(row (ren_term S tc)(ren_term S td)(Var 0)(ren_term S tf))
     <-> ~er_order M i j /\ beta M c d j f).
   rewrite(er_le_values M A _ _ _ i j (proj2(enc_term_lift M rho ti j i) hi)(er_var_eval M A _ 0)).
   apply and_iff_compat_l;apply row_read;[apply(proj2(enc_term_lift M rho tc j c)),hc|
     apply(proj2(enc_term_lift M rho td j d)),hd|apply er_var_eval,A|apply(proj2(enc_term_lift M rho tf j f)),hf]. }
 split;intros [j [bound rest]];exists j;split;[exact bound|apply(proj1(step j)),rest|
   exact bound|apply(proj2(step j)),rest].
Qed.

Lemma witnesses k depth body rho : er_formula_denote M rho (bind k depth body) <->
 exists xs,length xs=k /\ Forall (fun x=>er_order M x (rho(depth+4))) xs /\
 er_formula_denote M (enter M xs rho) body.
Proof.
 revert depth rho;induction k;intros depth rho.
 - split;[intro seen;exists [];auto|intros [[|x rest] [len [_ seen]]];[exact seen|discriminate]].
 - cbn [bind]. rewrite(enc_bounded_exists_denote M classic A rho _ _ (rho(depth+4))(er_var_eval M A _ _)).
   split.
   + intros [x [fit yes]]. destruct(proj1(IHk _ _)yes) as [xs [len [fits body_ok]]].
     exists(x::xs);split;[cbn;lia|]. split;[constructor;assumption|exact body_ok].
   + intros [[|x xs] [len [fits ok]]];[discriminate|]. inversion fits;subst.
     exists x;split;[assumption|]. apply(proj2(IHk _ _));exists xs;split;[cbn in len;lia|];auto.
Qed.

Lemma many fs rho: er_formula_denote M rho (every fs) <-> forall f,In f fs -> er_formula_denote M rho f.
Proof.
 induction fs as [|p fs IH];[split;[intros _ f []|intros _;destruct(er_zero_total M A) as [z hz];
 exists z,z;repeat split;try assumption;apply er_eq_refl,A]|].
 change (er_formula_denote M rho (And p (every fs)) <-> forall f,In f (p::fs) -> er_formula_denote M rho f).
 rewrite(er_and_denote M classic),IH;split;[intros [a rest] f [<-|inside];auto|].
 intros all;split;[apply all;left;reflexivity|intros f inside;apply all;right;exact inside].
Qed.

Theorem line_read rules rho (ok:er_formula_denote M rho (options rules)) :
 exists r xs f,In r rules /\ length xs=slots r /\
 Forall (fun x=>er_order M x (rho 4)) xs /\
 let env:=enter M xs rho in
 beta M (rho 1)(rho 2)(rho 0) f /\
 er_term_denote M env (code (head r)) f /\
 (forall g,In g (tests r) -> er_formula_denote M env (guard g)) /\
 (forall p,In p (premises r) ->
    exists v,er_term_denote M env (code p) v /\ previous M (rho 1)(rho 2)(rho 0) v).
Proof.
 destruct(proj1(any_rule M classic hm rules rho)ok) as [r [member call]].
 apply (proj1(witnesses (slots r) 0 _ rho)) in call as [xs [arity [fits body]]].
 set(env:=enter M xs rho) in *.
 destruct(proj1(er_and_denote M classic env _ _)body) as [record args].
 pose proof(proj1(many _ env) args) as arguments.
 assert (slot:forall j,er_term_denote M env (Var (slots r+j)) (rho j)).
 { intro j;rewrite <-arity. unfold env. replace (rho j) with (enter M xs rho (length xs+j)) by apply tail_slot.
   apply er_var_eval,A. }
 pose proof(slot 0) as i;pose proof(slot 1) as c;pose proof(slot 2) as d.
 replace(slots r+0) with (slots r) in i by lia.
 replace(slots r+1) with (S(slots r)) in c by lia.
 replace(slots r+2) with (S(S(slots r))) in d by lia.
 destruct(er_term_total M A env (code(head r))) as [f val].
 exists r,xs,f;split;[exact member|]. split;[exact arity|]. split;[exact fits|].
 split;[exact(proj1(row_read _ _ _ _ _ _ _ _ _ c d i val)record)|]. split;[exact val|].
 split.
 - intros g hg;apply arguments,in_or_app;left;apply in_map,hg.
 - intros p hp;destruct(er_term_total M A env (code p)) as [u uv]. exists u;split;[exact uv|].
   apply(proj1(prior_read env _ _ _ _ _ _ _ _ c d i uv)),arguments,in_or_app.
   right;apply in_map_iff;exists p;auto.
Qed.
End Read.
Print Assumptions row_read.
Print Assumptions line_read.
