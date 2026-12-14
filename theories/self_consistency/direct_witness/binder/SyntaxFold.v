(** A positive structural view at the actual source-code index. It can be
    produced for an arbitrary scoped term, including an untypable one. *)
From Stdlib Require Import Lists.List NArith.NArith.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Retained.
From DirectBinder Require Import Shape Cursor Fields.
Import CommonCodes Core Structural ListNotations.
Local Abbreviation v := NVar.
Local Abbreviation C := Run.C.
Local Abbreviation pred := (NApp (v 10)).
Definition tag t := NClosed (Fields.encode (Atom t)).
Definition un t x := Run.nodeN (tag t) x.
Definition bin t x y := un t (Run.nodeN x y).
Definition unary_case t := NPi 0 C (pred (un t (v 0))).
Definition binary_case t := npis [(0,C);(1,C)] (nArrow (pred (v 0))
 (nArrow (pred (v 1)) (pred (bin t (v 0) (v 1))))).
Inductive digit := zero | one | even | odd.
Definition number_code {n} k (rest:Term nat n) := match k with
 | zero=>lift_closed (Fields.encode (Atom NZero)) | one=>lift_closed (Fields.encode (Atom POne))
 | even=>Run.combine (lift_closed (Fields.encode (Atom PEven))) rest
 | odd=>Run.combine (lift_closed (Fields.encode (Atom POdd))) rest end.
Definition numberN k rest := match k with
 | zero=>tag NZero | one=>tag POne | even=>Run.nodeN (tag PEven) rest | odd=>Run.nodeN (tag POdd) rest end.
Definition variable_case k := NPi 0 C (pred (un TVar (numberN k (v 0)))).
Definition cases := [(10,nArrow C (NSort 4));(11,unary_case TSort);(12,variable_case zero);(16,variable_case one);(17,variable_case even);(18,variable_case odd);
 (13,binary_case TPi);(14,binary_case TLam);(15,binary_case TApp)].
Definition family := close (NLam 20 C (npis cases (pred (v 20)))) eq_refl.
Definition E {n} (x:Term nat n) := app (lift_closed family) x.
Definition namedE x := NApp (NClosed family) x.
Definition args := map v [10;11;12;16;17;18;13;14;15].
Definition sort_term := close (nlams ((20,C)::cases) (NApp (v 11) (v 20))) eq_refl.
Definition var_term k := close (nlams ((20,C)::cases)
 (NApp (v (match k with zero=>12|one=>16|even=>17|odd=>18 end)) (v 20))) (ltac:(destruct k;reflexivity)).
Inductive kind := product | lambda | apply_node.
Definition opcode k := match k with product=>TPi | lambda=>TLam | apply_node=>TApp end.
Definition branch k := close (nlams ([(20,C);(21,C);(22,namedE (v 20));(23,namedE (v 21))]++cases)
 (napps (v (match k with product=>13 | lambda=>14 | apply_node=>15 end))
 [v 20;v 21;napps (v 22) args;napps (v 23) args])) (ltac:(destruct k;reflexivity)).
Definition unary {n} t (x:Term nat n) := Run.combine (lift_closed (Fields.encode (Atom t))) x.
Definition binary {n} k (x y:Term nat n) := unary (opcode k) (Run.combine x y).
Definition intro {n} k (x y ex ey:Term nat n) := app (app (app (app (lift_closed (branch k)) x) y) ex) ey.
Lemma sorted : Typed ε family (Arrow Run.cell (𝓤 6)).
Proof. Retained.check_term. Qed.
Lemma sort_typed : Typed ε sort_term (Π Run.cell (E (unary TSort V0))).
Proof. Retained.check_term. Qed.
Lemma var_typed k : Typed ε (var_term k) (Π Run.cell (E (unary TVar (number_code k V0)))).
Proof. destruct k; Retained.check_term. Qed.
Definition branch_type k := Π Run.cell (Π Run.cell_at
 (Arrow (E (var (fsucc fzero))) (Arrow (E V0) (E (binary k (var (fsucc fzero)) V0))))).
Lemma branch_typed k : Typed ε (branch k) (branch_type k).
Proof. destruct k; Retained.check_term. Qed.
Lemma introduced k x y gx gy : Typed ε x Run.cell -> Typed ε y Run.cell ->
 Typed ε gx (E x) -> Typed ε gy (E y) -> Typed ε (intro k x y gx gy) (E (binary k x y)).
Proof.
 intros X Y HX HY. pose proof (tApp (branch_typed k) X) as P.
 unfold branch_type,E,binary,unary,Run.combine in P. structural_substitution_in P.
 pose proof (tApp P Y) as Q. structural_substitution_in Q. unfold intro; rewrite lift_closed_zero.
 destruct k. all: eapply arrow_application; [eapply arrow_application; [exact Q|exact HX]|exact HY].
Qed.
Definition literal {n} (t:Term nat n) := Fields.encode (encode_term t).
Definition numeral r := Fields.encode (encode_nat r).
Definition pieces i := match N.of_nat i with
 | N0=>(zero,Run.empty) | Npos xH=>(one,Run.empty)
 | Npos (xO p)=>(even,Fields.encode (encode_positive p))
 | Npos (xI p)=>(odd,Fields.encode (encode_positive p)) end.
Definition var_proof i := let '(k,x):=pieces i in app (var_term k) x.
Lemma variable_typed i : Typed ε (var_proof i) (E (unary TVar (numeral i))).
Proof.
 unfold var_proof,pieces,numeral,encode_nat. destruct (N.of_nat i) as [|[p|p|]].
 all: cbn [encode_positive]; first
 [pose proof (tApp (var_typed zero) (Run.quote_typed Machine.tip)) as H;
  unfold E,unary,Run.combine,number_code in H; structural_substitution_in H; exact H
 |pose proof (tApp (var_typed one) (Run.quote_typed Machine.tip)) as H;
  unfold E,unary,Run.combine,number_code in H; structural_substitution_in H; exact H
 |pose proof (tApp (var_typed even) (Run.quote_typed (raw (encode_positive p)))) as H;
  unfold E,unary,number_code,Run.combine in H; structural_substitution_in H; exact H
 |pose proof (tApp (var_typed odd) (Run.quote_typed (raw (encode_positive p)))) as H;
  unfold E,unary,number_code,Run.combine in H; structural_substitution_in H; exact H].
Qed.
Fixpoint generate {n} (t:Term nat n) := match t with
 | 𝓤 r=>app sort_term (numeral r)
 | var i=>var_proof (fin_number i)
 | Π a b=>intro product (literal a) (literal b) (generate a) (generate b)
 | lam a b=>intro lambda (literal a) (literal b) (generate a) (generate b)
 | app a b=>intro apply_node (literal a) (literal b) (generate a) (generate b) end.
Theorem generated {n} (t:Term nat n) : Typed ε (generate t) (E (literal t)).
Proof.
 induction t as [n r|n a A b B|n i|n a A b B|n a A b B]; cbn [generate].
 - pose proof (tApp sort_typed (Run.quote_typed (raw (encode_nat r)))) as H.
   unfold E,unary,Run.combine in H; structural_substitution_in H; exact H.
 - exact (introduced product _ _ _ _ (Run.quote_typed _) (Run.quote_typed _) A B).
 - apply variable_typed.
 - exact (introduced lambda _ _ _ _ (Run.quote_typed _) (Run.quote_typed _) A B).
 - exact (introduced apply_node _ _ _ _ (Run.quote_typed _) (Run.quote_typed _) A B).
Qed.
Print Assumptions sorted.
Print Assumptions generated.
