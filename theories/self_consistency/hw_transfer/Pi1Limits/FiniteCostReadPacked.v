(** Elimination of the stored bounded columns. Both runs use the period
    and payload read from the input existential. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Setoid.
From Hw Require Import EAProofSyntaxAtoms EAAckermannInterpretation.
From ModelTruth Require Table.
From FiniteReflection Require Inference Reading.
From Pi1Limits Require Export FiniteCostReadEA.
From Pi1Limits Require FiniteCostReadEmit.
From Pi1Limits Require FiniteCostRows FiniteCostDiagram FiniteCostEA FiniteCostPackDenial.
Import ListNotations.
Open Scope pack_scope.
Unset Implicit Arguments.

Section Packed.
Context {M:ea_rel_structure}(classic:h_classical)(hm:er_model M).
Let A:=er_model_algebra M hm.

Lemma read_cell slots p rho word i (iv:eval(id p)i)(small:er_order M word(rho 2%nat))
 (has:er_formula_denote M rho(cell slots p)):
 physical_entry (M:=M)(rho 1%nat)(rho 0%nat)i word <->
 er_formula_denote M (fun j=>er_extend M word rho(place j))(FiniteCostRows.test slots p).
Proof.
 unfold cell in has;pose proof(proj1(enc_bounded_forall_denote M A rho _ _ _ (er_var_eval M A rho 2))has word small)as row.
 clear has;rename row into has;set(r:=er_extend M word rho)in *.
 apply(proj1(er_iff_denote M classic r _ _))in has;rewrite er_formula_denote_ren in has by exact A.
 rewrite <-has;unfold physical_entry;set(s:=enc_values M [rho 1%nat;rho 0%nat;i;word]).
 rewrite <-(sound classic hm _ (fun j=>lit(s j))s ltac:(intro;apply er_eq_refl,A)).
 rewrite <-(sound classic hm _ (fun j=>lit(r j))r ltac:(intro;apply er_eq_refl,A)).
 unfold query,at_address;cbn [formula_of holds interpret ren_term];rewrite ren_number.
 unfold mul,add,succ;cbn [interpret];split;intros [q [fit hit]];exists q;split;try exact fit.
 - rewrite !number_term;unfold id in iv;setoid_rewrite (literal_value hm _ _ iv);exact hit.
 - rewrite !number_term in hit;unfold id in iv;setoid_rewrite(literal_value hm _ _ iv)in hit;exact hit.
Qed.

Lemma read_columns s xs rho p (seen:In p xs)(tbl:er_formula_denote M rho(columns s xs)):
 er_formula_denote M rho(cell s p).
Proof.
 induction xs as [|a rest ih];[contradiction|].
 destruct(proj1(er_and_denote M classic _ _ _)tbl)as [hd tl].
 destruct seen as [<-|inside];[exact hd|exact(ih inside tl)].
Qed.

Definition inputs rho width n D c L:=
 er_extend M L(er_extend M c(er_extend M D(er_extend M n(er_extend M width rho)))).
Lemma selected_table rho width n D c L per data (z:eah_carrier M D) s xs
 (radix:er_exponent M width D)(hz:er_zero M(eah_value M D z))(lang:Forall(fun p=>formula_wf TH p=true)xs)
 (col:er_formula_denote M(er_extend M data(er_extend M per(inputs rho width n D c L)))(columns s xs)):
 represented c D n z s xs width L per data.
Proof.
 intros word fit;destruct(FiniteCostRows.valuation M classic hm D width z s word radix hz)as [tau vt].
 exists tau;split;[exact vt|intros p seen i iv].
 set(r:=er_extend M data(er_extend M per(inputs rho width n D c L)))in *.
 change (physical_entry (M:=M)(r 1%nat)(r 0%nat)i word <-> er_formula_denote (eah_structure M c D n D D z)tau p).
 rewrite(read_cell s p r word i iv fit(read_columns s xs r p seen col)).
 destruct vt as [digits tail];unfold FiniteCostRows.test.
 apply(FiniteCostRows.decode M classic hm c D n width z s
   (Var 1)(Var 2)(Var 3)(Var 0)(Var 4)(fun _=>zero)p _ tau word);
   try (apply er_var_eval,A);try assumption. now apply (proj1(Forall_forall _ _)lang).
Qed.
Lemma read_header g p rho width n D c L
 (wf:formula_wf TH p=true)
 (stored:er_formula_denote M(inputs rho width n D c L)(FiniteCostPackDenial.body g p)):
 exists z:eah_carrier M D,er_zero M(eah_value M D z) /\
 ean_field M c D(eah_value M D z)D /\ ent_tower_trace M c D n D /\
 er_exponent M width D /\ eval(words(slots_of g p)(lit D))L /\
 ~er_formula_denote(eah_structure M c D n D D z)(fun _=>z)p.
Proof.
 set(r:=inputs rho width n D c L)in *;set(s:=slots_of g p).
 unfold FiniteCostPackDenial.body in stored;rewrite !(er_and_denote M classic)in stored.
 destruct stored as [eqL [eqD [raw _]]].
 pose proof(proj2(er_equal_term_evaluations M A r _ _ eqD D)(er_var_eval M A r 2))as pow.
 destruct pow as [w [ew pw]].
 assert(radix:er_exponent M width D).
 { apply(proj1(er_unary_proper M A 1 w width D D (er_eq_sym M A width w ew)(er_eq_refl M A D))),pw. }
 destruct(er_zero_total M A)as [z hz].
 assert(pos:~er_order M D z).
 { intro le;apply(succ_not classic hm 0).
   pose proof(exp_positive classic hm(lit width))as h.
   assert(ex:eval(power(lit width))D)by(exists width;split;[apply er_eq_refl,A|exact radix]).
   setoid_rewrite(literal_value hm _ _ ex)in h.
   eapply(trans classic hm);[exact h|exists D,z;split;[apply er_eq_refl,A|auto]]. }
 pose(zeroD:=exist (fun u=>~er_order M D u) z pos).
 exists zeroD;split;[exact hz|].
 assert(len:eval(words s(lit D))L).
 { pose proof(proj1(er_equal_term_evaluations M A r _ _ eqL L)(er_var_eval M A r 0))as actual.
   assert(e:interpret(fun j=>lit(r j))(FiniteCostPackDenial.word_term s(Var 2))=words s(lit D)).
   { induction s as [|i ih];[reflexivity|cbn;now rewrite ih]. }
   rewrite <-e;apply(proj2(interpretation hm (fun j=>lit(r j)) r ltac:(intro;apply er_eq_refl,A) _ _)),actual. }
 rewrite er_formula_denote_ren in raw by exact A;set(v:=fun i=>r(S i))in raw.
 unfold FiniteCostEA.matrix in raw;rewrite !(er_and_denote M classic)in raw;destruct raw as [trace [head [_ bad]]].
 split;[exact(proj1(ean_field_denote M classic A v _ _ Hw.Theories.zero _ c D z D
   (er_var_eval M A v 0)(er_var_eval M A v 1)hz(er_var_eval M A v 1))head)|].
 split;[exact(proj1(ent_tower_trace_denote M classic A v _ _ _ _ c D n D
   (er_var_eval M A v 0)(er_var_eval M A v 1)(er_var_eval M A v 2)(er_var_eval M A v 1))trace)|].
 split;[exact radix|split;[exact len|]].
 assert(read:er_formula_denote M v(FiniteCostEA.read p) <->
   er_formula_denote (eah_structure M c D n D D zeroD)(fun _=>zeroD)p).
 { apply(eai_formula_denote M classic hm c D n D D zeroD p wf);try(apply er_var_eval,A);intro;exact hz. }
 intro yes;apply bad,(proj2 read),yes.
Qed.
Theorem at_columns g p rho width n D c L per data (auth:Inference.genuine g)(wf:formula_wf TH p=true)
 (stored:er_formula_denote M(inputs rho width n D c L)(FiniteCostPackDenial.body g p))
 (col:er_formula_denote M(er_extend M data(er_extend M per(inputs rho width n D c L)))
      (columns(slots_of g p)(FiniteCostDiagram.vocabulary g p))):
 exists top bits,er_successor M top D /\ signed(lit top)(lit per)(lit data)g p /\
    FiniteCostReadEmit.shared bits(lit top)(lit per)(lit data)g p.
Proof.
 destruct(read_header g p rho width n D c L wf stored)as [z [hz [head [trace [radix [len fail]]]]]].
 assert(lang:Forall(fun a=>formula_wf TH a=true)(FiniteCostDiagram.vocabulary g p)).
 { apply Forall_app;split;[apply guard_language,auth|apply atom_language,wf]. }
 pose proof(selected_table _ _ _ _ _ _ _ _ z _ _ radix hz lang col)as rows.
 destruct(at_table classic hm g p c D n z width L per data hz head trace radix len rows auth fail)
   as [top [base hit]].
 destruct(FiniteCostReadEmit.produce classic hm _ _ _ _ _ hit)as [bits paid].
 exists top,bits;auto.
Qed.

Lemma take rho b p (has:er_formula_denote M rho(bounded_exists b p)):
 exists x,lit x<=interpret(fun i=>lit(rho i))b /\ er_formula_denote M(er_extend M x rho)p.
Proof.
 destruct(er_term_total M A rho b)as [v bv].
 destruct(proj1(enc_bounded_exists_denote M classic A rho b p v bv)has)as [x [fit yes]].
 exists x;split;[|exact yes];exists x,v;split;[apply er_eq_refl,A|split;[|exact fit]].
 apply(proj2(interpretation hm (fun i=>lit(rho i)) rho ltac:(intro;apply er_eq_refl,A) _ _)bv).
Qed.

Theorem from_body g p rho width n D c L (auth:Inference.genuine g)(wf:formula_wf TH p=true)
 (stored:er_formula_denote M(inputs rho width n D c L)(FiniteCostPackDenial.body g p)):
 let B:=address(number(FiniteCostDiagram.highest(FiniteCostDiagram.vocabulary g p)))(lit L) in
 exists per data top bits,lit per<=period_bound B /\ lit data<=payload_bound B /\ er_successor M top D /\
 signed(lit top)(lit per)(lit data)g p /\ FiniteCostReadEmit.shared bits(lit top)(lit per)(lit data)g p.
Proof.
 intro B;pose proof stored as h;unfold FiniteCostPackDenial.body in h;rewrite !(er_and_denote M classic)in h.
 destruct h as [_ [_ [_ table]]];unfold FiniteCostPackDiagram.matrix in table.
 destruct(take _ _ _ table)as [per [pc ht]];destruct(take _ _ _ ht)as [data [dc inside]].
 apply(proj1(er_and_denote M classic _ _ _))in inside.
 destruct(at_columns g p rho width n D c L per data auth wf stored (proj2 inside))as [top [bits hit]].
 exists per,data,top,bits;split;[|split;[|exact hit]].
 - unfold period_fee,max_address,at_address in pc;cbn [interpret exp2 mul add]in pc;rewrite !number_term in pc;exact pc.
 - unfold payload_fee,period_fee,max_address,at_address,t_factor in dc;cbn [interpret exp2 mul add succ]in dc;rewrite !number_term in dc;exact dc.
Qed.
End Packed.

Theorem discharge (classic:h_classical) g p (auth:Inference.genuine g)(wf:formula_wf TH p=true):
 Provable TEA(Imp(FiniteCostPackDenial.denial g p)(FiniteCostReadMatrix.denial g p)).
Proof.
 apply(@ea_model_semantic_completeness classic).
 - change(formula_wf TEA(FiniteCostPackDenial.denial g p) && formula_wf TEA(FiniteCostReadMatrix.denial g p)=true)%bool.
   rewrite (proj1(FiniteCostPackDenial.formed g p));apply FiniteCostReadEA.formed.
 - change(closed(FiniteCostPackDenial.denial g p) && closed(FiniteCostReadMatrix.denial g p)=true)%bool.
   rewrite (proj2(FiniteCostPackDenial.formed g p));apply FiniteCostReadEA.formed.
 - intros M hm rho h;unfold FiniteCostPackDenial.denial in h.
   do 5 (apply(proj1(er_ex_denote M classic _ _))in h;destruct h as [? h]).
   match type of h with er_formula_denote _ (er_extend _ ?L(er_extend _ ?c(er_extend _ ?D(er_extend _ ?n(er_extend _ ?w _))))) _ =>
     destruct(from_body classic hm g p rho w n D c L auth wf h)as (per & data & top & bits & pc & dc & base & hit & shared)
   end.
   exact(reject hm classic top per data g p rho hit).
Qed.
Print Assumptions selected_table.
Print Assumptions at_columns.
Print Assumptions from_body.
Print Assumptions discharge.
