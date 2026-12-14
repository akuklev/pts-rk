(** Count the literal target without first constructing all of its copies
    of the tower-domain formula. Variables count as one node at every index. *)
From Stdlib Require Import NArith Lia.
From DirectWindow Require Import Window Ground Matrix.
Import E.
Local Open Scope N_scope.
Fixpoint term_nodes (t:term):N := match t with
 | Var _ | Zero=>1 | Succ t|Exp t=>1+term_nodes t
 | Add x y| Mul x y=>1+term_nodes x+term_nodes y end.
Fixpoint nodes (a:formula):N := match a with
 | Eq s t|Le s t=>1+term_nodes s+term_nodes t | Bot=>1
 | Imp x y| And x y|Or x y=>1+nodes x+nodes y
 | All x|Ex x=>1+nodes x end.
Fixpoint binders (a:formula):N := match a with
 | Imp x y| And x y|Or x y=>binders x+binders y
 | All x|Ex x=>1+binders x | _=>0 end.
Lemma term_rename t : forall f, term_nodes(rename_term f t)=term_nodes t.
Proof. induction t;intro f;cbn [rename_term term_nodes];rewrite ?IHt,?IHt1,?IHt2;reflexivity. Qed.
Lemma formula_rename a : forall f,nodes(rename_formula f a)=nodes a.
Proof. induction a;intro f;cbn [rename_formula nodes];rewrite ?term_rename,?IHa,?IHa1,?IHa2;reflexivity. Qed.
Theorem cost a : nodes(S.relativize D.domain a)=nodes a+223*binders a.
Proof.
 assert(fee:nodes(S.domain_at D.domain 0)=222).
 { unfold S.domain_at;rewrite formula_rename;vm_compute;reflexivity. }
 induction a;cbn [S.relativize nodes binders];lia.
Qed.
Print Assumptions cost.
Fixpoint predicate_binders (f:pformula):N := match f with
 | PAll _ b|PEx _ b=>1+predicate_binders b
 | PImp b c|PAnd b c|POr b c=>predicate_binders b+predicate_binders c
 | _=>0 end.
Lemma embed_binders f : binders(embed f)=predicate_binders f.
Proof. induction f;cbn [binders embed predicate_binders BAll BEx];try solve [destruct p;reflexivity];rewrite ?IHf,?IHf1,?IHf2;reflexivity. Qed.
Fixpoint predicate_nodes (f:pformula):N := match f with
 | Atom a=>nodes(embed_atom a) | PBot=>1
 | PImp b c|PAnd b c|POr b c=>1+predicate_nodes b+predicate_nodes c
 | PAll _ b|PEx _ b=>5+predicate_nodes b end.
Lemma embed_nodes f : nodes(embed f)=predicate_nodes f.
Proof. induction f;cbn [embed nodes predicate_nodes BAll BEx term_nodes shift_term rename_term];lia. Qed.
Theorem full f : nodes(negative f) = 4+predicate_nodes f+223*(2+predicate_binders f).
Proof. unfold negative;rewrite cost;cbn [nodes binders Not];rewrite embed_binders,embed_nodes;lia. Qed.
Print Assumptions full.
