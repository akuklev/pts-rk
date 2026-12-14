From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories HSetoidSemantics.
From Uniform Require Import Language GroundLogic.
From ModelData Require HierarchySeed.
From ModelPacking Require Reflection.
From TableHierarchy Require Check Language.
From LogicalReplay Require Import Finite Assignment Meaning Logical.

Section Open.
Variable b:bank.
Variable checked:Validation.holds b Q.validator.
Let graph_ok := Finite.from_checked b checked.
Definition open p f env := Q.expand(L.interpret p f env).
Theorem axiom_at tag p (logic:user tag=false)(accept:axiom_formula THFinite tag=Some p)
 v f env rho (physical:physical b v)(names:assigned b v f env rho) :
 proves v (open p f env).
Proof.
 apply(proj1(Reflection.ground _ (HierarchySeed.bounded_query _) _)).
 apply(proj2(Meaning.formula b graph_ok p (@accepted_axiom_language _ _ _ accept) _ _ _ _ physical names)).
 exact(Logical.valid b tag p logic accept rho).
Qed.

Theorem substitution p sigma (lang:formula_wf THFinite p=true)
 (terms:forall i,term_wf THFinite(sigma i)=true)
 v f env rho u g ids (phys:physical b v)(alt:physical b u)
 (vars:assigned b v f env rho)
 (images:assigned b u g ids (fun i=>hs_term_denote (model b) rho (sigma i))) :
 Validation.holds v(open(H.subst sigma p) f env) <-> Validation.holds u(open p g ids).
Proof.
 rewrite (Meaning.formula b graph_ok _ (@formula_wf_subst _ _ _ terms lang) _ _ _ _ phys vars),
   (Meaning.formula b graph_ok _ lang _ _ _ _ alt images).
 apply hs_formula_denote_subst.
Qed.
Definition indexed (rho:hs_valuation(model b)) i := val(rho i).
Definition registers i := if i <? 20 then b i else i-20.
Lemma layout rho : assigned b registers (S(b 0))(indexed rho)rho.
Proof. intro i;unfold indexed;split;[apply Nat.lt_succ_r;exact (proj2_sig(rho i))|].
 unfold registers,reg;rewrite (proj2(Nat.ltb_ge (20+val(rho i)) 20) ltac:(lia));lia.
Qed.
Corollary at_assignment tag p (logic:user tag=false)(accept:axiom_formula THFinite tag=Some p) rho :
 proves registers (open p (S(b 0))(indexed rho)).
Proof. apply(axiom_at tag _ logic accept _ _ _ rho);[intros i fit;unfold registers;rewrite(proj2(Nat.ltb_lt i 20) ltac:(lia));reflexivity|apply layout]. Qed.
End Open.
Print Assumptions axiom_at.
Print Assumptions substitution.
Print Assumptions at_assignment.
