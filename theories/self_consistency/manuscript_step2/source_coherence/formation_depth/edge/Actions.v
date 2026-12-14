(** Substitution on the shared node templates, without expanding the
    polynomial pairing at each use of a child certificate. *)
From Stdlib Require Import List.
From ManuscriptFormationEdge Require Import ProductEdge.
From ManuscriptArithmeticTyping Require TypingRows.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticTypedVariable ArithmeticContextInsertionSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Notation codes_sub:=TypingRows.codes_sub.
Lemma key_sub v r xs:subst_term v(key r xs)=key r(map(subst_term v)xs).
Proof. unfold key;rewrite ArithmeticCallSyntax.pair_subst,codes_sub;rewrite TypingRows.nat_sub;reflexivity. Qed.
Lemma node_sub v j r args ps:subst_term v(node j r args ps)=
 node(subst_term v j)r(map(subst_term v)args)(map(subst_term v)ps).
Proof. unfold node;rewrite !ArithmeticCallSyntax.pair_subst,key_sub,codes_sub;reflexivity. Qed.
Local Opaque invoke codes nc unary binary pair_term node key.
Local Ltac simp:=
 repeat first[rewrite ArithmeticCallSyntax.invoke_subst | rewrite node_sub | rewrite key_sub |rewrite codes_sub
 | rewrite ArithmeticTypedVariable.unary_subst|rewrite ArithmeticContextInsertionSyntax.binary_subst|
 rewrite ArithmeticCallSyntax.pair_subst|progress cbn [map subst_term]].
Lemma dom_sub v:subst_term v(dom Var)=dom v.
Proof. unfold dom,ej;simp;reflexivity. Qed.
Local Opaque dom.
Lemma body_sub v:subst_term v(body Var)=body v.
Proof. unfold body,tj;simp;reflexivity. Qed.
Local Opaque body.
Lemma same_sub v:subst_term v(same Var)=same v.
Proof. unfold same,ej;simp;reflexivity. Qed.
Local Opaque same.
Lemma forward_sub v:subst_term v(forward Var)=forward v.
Proof. unfold forward,ej;simp;reflexivity. Qed.
Local Opaque forward.
Lemma back_sub v:subst_term v(back Var)=back v.
Proof. unfold back,ej;simp;reflexivity. Qed.
Local Opaque back.
Lemma refl_args_sub v:map(subst_term v)(refl_args Var)=refl_args v.
Proof. unfold refl_args;simp;reflexivity. Qed.
Local Opaque refl_args.
Lemma prod_args_sub v:map(subst_term v)(prod_args Var)=prod_args v.
Proof. unfold prod_args;simp;reflexivity. Qed.
Local Opaque prod_args.
Lemma sym_args_sub v:map(subst_term v)(sym_args Var)=sym_args v.
Proof. unfold sym_args;simp;reflexivity. Qed.
Local Opaque sym_args.
Lemma reflexive_code_sub v:subst_term v(reflexive_code Var)=reflexive_code v.
Proof. unfold reflexive_code;rewrite node_sub,same_sub,refl_args_sub;reflexivity. Qed.
Local Opaque reflexive_code.
Lemma product_code_sub v:subst_term v(product_code Var)=product_code v.
Proof. unfold product_code;rewrite node_sub,forward_sub,prod_args_sub;cbn[map];rewrite reflexive_code_sub;reflexivity. Qed.
Local Opaque product_code.
Lemma proof_sub v:subst_term v(proof Var)=proof v.
Proof. unfold proof;rewrite node_sub,back_sub,sym_args_sub;cbn[map];rewrite product_code_sub;reflexivity. Qed.
Local Opaque proof.
Local Ltac fields:=repeat first[rewrite proof_sub|rewrite product_code_sub|rewrite reflexive_code_sub|rewrite sym_args_sub|rewrite prod_args_sub|rewrite refl_args_sub|rewrite back_sub|rewrite forward_sub|rewrite same_sub|rewrite body_sub|rewrite dom_sub|rewrite codes_sub|rewrite key_sub|rewrite ArithmeticCallSyntax.invoke_subst|
 rewrite ArithmeticContextInsertionSyntax.binary_subst|rewrite ArithmeticTypedVariable.unary_subst|progress cbn[map subst_term]].
Lemma regs_sub l v:subst_term v(codes(values l Var))=codes(values l v).
Proof. destruct l;cbv beta iota zeta delta [values tree_fields cons_fields];fields;reflexivity. Qed.
Lemma out_sub l v:subst_term v(request(out l Var))=request(out l v).
Proof. destruct l;cbv beta iota zeta delta [out request fst snd cons_result];fields;reflexivity. Qed.
