(** A change of lambda body is observed in the caller's extended environment.
    The old arrow token supplies formation of the result token at that child. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Import BankBounds TokenFlow.
From ManuscriptRawObservation Require ArgumentMap ApplicationFrame.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticClauseFormula ArithmeticFormulaActions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation lam:=(binary TLam).
Definition inside (z:nat->term) xs i:=if Nat.eqb i 4 then cell(z 4)xs else z i.
Definition request z xs t d:=Imp (And(token z t)(ArgumentMap.old_tree (inside z xs)t d))
 (ArgumentMap.offer (inside z xs)t).
Definition moves z:=ArithmeticBoundedQuantifierBlocks.alls 3 (bound z)(request(act(fun i=>3+i)z)(Var 2)(Var 1)(Var 0)).
Local Ltac open_request:=unfold request,token,ArgumentMap.old_tree,ArgumentMap.raw,ArgumentMap.offer,obs,observes,inside,bound,act,sub;
 cbn [Nat.eqb].
Lemma request_ren z xs t d f:rename_formula f(request z xs t d)=request(act f z)(rn f xs)(rn f t)(rn f d).
Proof.
 unfold request;cbn[rename_formula];rewrite ArgumentMap.offer_ren;unfold token,ArgumentMap.old_tree,ArgumentMap.raw;rewrite !fact_rename;
 cbn[map rn];open_request;rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity.
Qed.
Lemma request_sub z xs t d s:subst_formula s(request z xs t d)=request(sub s z)(subst_term s xs)(subst_term s t)(subst_term s d).
Proof.
 unfold request;cbn[subst_formula];rewrite ArgumentMap.offer_sub;unfold token,ArgumentMap.old_tree,ArgumentMap.raw;rewrite !fact_subst;
 cbn[map subst_term];open_request;reflexivity.
Qed.
Lemma moves_ren z f:rename_formula f(moves z)=moves(act f z).
Proof. unfold moves;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,request_ren;open_request;rewrite !rename_term_comp;reflexivity. Qed.
Lemma read G z xs t d (M:derives G(moves z))(xf:derives G(Le xs(bound z)))(tf:derives G(Le t(bound z)))(df:derives G(Le d(bound z)))
 (Q:derives G(token z t))(O:derives G(ArgumentMap.old_tree(inside z xs)t d)):derives G(ArgumentMap.offer(inside z xs)t).
Proof.
 pose(a:=fun i=>nth i [d;t;xs] Zero).
 assert(F:forall i,i<3->derives G(Le(a i)(bound z))) by (intros [|[|[|i]]] l;try lia;assumption).
 pose proof(ArithmeticUniversalBlocks.assigned 3 _ _ _ a F M) as h;rewrite request_sub in h.
 assert (cancel:forall y,subst_term(ArithmeticLocalAssignments.assign 3 a)(rn(fun i=>3+i)y)=y) by (intro;apply ArithmeticLocalAssignments.assign_up).
 open_request;unfold request,ArgumentMap.offer,ArgumentMap.old_tree,ArgumentMap.raw,token,obs,observes,inside,act,sub,bound in h;cbn [Nat.eqb] in h.
 repeat rewrite cancel in h;exact(imp_elim _ _ _ h (and_intro _ _ _ Q O)).
Qed.
Lemma parts G V R m H a E A b q d Z (mod0:derives G(ObservationProgram.model V R m H))
 (o:derives G(observes V H a E(lam A b)q d))
 (use:forall J f xs t p,extends G J f -> derives J(Eq(pair_term xs t)(rn f q)) ->
   derives J(observes(rn f V)(rn f H)(rn f a)(cell(rn f E)xs)(rn f b)t p) ->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ObservationProgram.inversion;[exact mod0|exact o|]. cbn[heads branches];repeat split;unfold branch.
 all:try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|ObservationCases.read_field 2];discriminate].
 eapply (use _ (fun i=>7+i) (Var 4)(Var 5)(Var 6));[apply Rows.under_block|ObservationCases.read_field 3|].
 eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;cell(Var 1)(Var 4);Var 3;Var 5;Var 6]);[|eapply
  (recursive_premise _ lam_rule R m H (Succ V)(invoke Tree[a;E;lam A b;q;d]) 0 Tree [Var 0;cell(Var 1)(Var 4);Var 3;Var 5;Var 6]);[cbn;lia|reflexivity|apply here]].
 repeat split;first [ObservationCases.read_field 0|apply ArithmeticBinaryConstructors.binary_equal;[ObservationCases.read_field 1|apply eq_reflexivity]|
 eapply ArithmeticBinaryConstructors.binary_second;ObservationCases.read_field 2|apply eq_reflexivity|exact tt].
Qed.
Lemma join G z A xs t d q (M:derives G(valid z))(edge:derives G(Eq(pair_term xs t)q))
 (fields:fits G (limit(bound z))[z 3;z 4;A;z 5;xs;t;d])
 (body:derives G(observes(z 1)(z 2)(z 3)(cell(z 4)xs)(z 5)t d)):
 derives G(ApplicationFrame.produced z (lam A(z 5))q).
Proof.
 apply (ex_intro _ _ (unary CAbstraction d));unfold inst,observes;cbn [subst_formula];rewrite fact_subst;
 cbn [map subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro.
 - unfold ApplicationFrame.price,unary;apply ArithmeticStructuralCallBounds.pair_monotone.
   + eapply fits_limit with(i:=Zero);[apply zero|apply constant].
   + eapply transitive;[exact(field_at _ _ _ 6 fields)|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
 - eapply (ArithmeticFactTransport.transport _ _ _ _ [z 3;z 4;lam A(z 5);pair_term xs t;unary CAbstraction d]);
   [repeat split;first [exact edge|apply eq_reflexivity|exact tt]|].
   eapply Rows.abstraction;[exact(and_left _ _ _ M)|exact(and_left _ _ _ (and_right _ _ _ M))|exact fields|exact body].
Qed.
Theorem body G z A q d (V:derives G(valid z))(old:derives G(ObservationProgram.model(z 8)(z 6)(z 7)(z 9)))
 (w:derives G(Le(z 8)(bound z)))(I:derives G(moves z))(Q:derives G(token z q))
 (o:derives G(observes(z 8)(z 9)(z 3)(z 4)(lam A(z 10))q d)):derives G(ApplicationFrame.produced z (lam A(z 5))q).
Proof.
 assert (aq:derives G(Le A(bound z))).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|].
   eapply transitive;[exact(within _ _ _ _ _ 2 o)|exact w]. }
 assert (qf:derives G(Le q(bound z))) by (eapply transitive;[exact(within _ _ _ _ _ 3 o)|exact w]).
 eapply parts;[exact old|exact o|]. intros J f xs t p mv eq tree.
 rewrite ApplicationFrame.produced_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(mv _ V) as v;rewrite valid_ren in v. pose proof(mv _ Q) as formed;unfold token in formed;rewrite fact_rename in formed.
 pose proof(mv _ I) as moves0;rewrite moves_ren in moves0.
 pose proof(TokenFlow.lambda _ _ _ _ _ _ _ _ (and_left _ _ _ v) formed eq) as types.
 assert (xf:derives J(Le xs(bound(act f z)))).
 { eapply transitive;[|exact(mv _ qf)];eapply right_equality;[exact eq|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound]. }
 assert (tf:derives J(Le t(bound(act f z)))) by (eapply transitive;[exact(within _ _ _ _ _ 3 tree)|exact(mv _ w)]).
 assert (pf:derives J(Le p(bound(act f z)))) by (eapply transitive;[exact(within _ _ _ _ _ 4 tree)|exact(mv _ w)]).
 pose proof(read J (act f z) xs t p moves0 xf tf pf (and_right _ _ _ types) tree) as mapped.
 eapply ArgumentMap.open_offer;[exact mapped|]. intros L g h move hf hd.
 rewrite ApplicationFrame.produced_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(move _ eq) as edge;cbn[rename_formula] in edge;rewrite ArithmeticCallSyntax.pair_rename in edge.
 pose proof(move _ v) as model;rewrite valid_ren in model.
 eapply (join L (act g (act f z)) (rn g (rn f A)) (rn g xs)(rn g t) h);[exact model|exact edge| |].
 - cbn [fits];repeat split;first [exact tt|apply raw_fit;first
 [exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ model)))|
  exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ model))))|
  exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ model))))|
  exact(move _ (mv _ aq))|exact(move _ xf)|exact(move _ tf)|exact hf]].
 - unfold obs,inside,act in hd;cbn [Nat.eqb] in hd;rewrite ArithmeticBinaryConstructors.binary_rename in hd;exact hd.
Qed.
Print Assumptions body.
