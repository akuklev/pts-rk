(** Literal original rules for both lambda endpoints and for comparison of
    their classifiers. z is the thirteen-register source assignment. *)
From SubstitutionBinders Require Import Ops.
From SourceInduction Require Export LambdaRule.
From BinderConstruction Require LambdaSite Geometry.
From SignedPacket Require Graft.
From RetainedCut Require Seed.
From PTSrk.SelfConsistency Require Import ArithmeticContextConstructors ArithmeticScopeConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.
Local Abbreviation rr R Q := (fact R (Succ Q)).
Local Abbreviation U := (unary TSort).
Local Abbreviation pi := (binary TPi).
Local Abbreviation ext := (binary GExtend).
Local Abbreviation lam := (binary TLam).
Local Opaque Seed.pad fact.

Definition ordinary Q R (z:nat->term) := Geometry.all_rows R Q
 [(Natural,[z 0;z 2]);(Context,[z 2;z 1]);(Scope,[z 2;z 4]);(Scope,[z 2;z 5]);(Scope,[Succ(z 2);z 6]);
 (Scope,[Succ(z 2);z 7]);(Scope,[Succ(z 2);z 8]);(Natural,[z 9;z 11]);(Natural,[z 10;z 12]);(Natural,[z 3;Succ(z 2)])].
Lemma ordinary_ren Q R z f:rename_formula f (ordinary Q R z)=ordinary (rename_term f Q)(rename_term f R)(action f z).
Proof. unfold ordinary,Geometry.all_rows;cbn [fst snd map formulas rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma literal G Q R z (h:derives G(ordinary Q R z)):derives G(LambdaSite.guards R Q z).
Proof. unfold LambdaSite.guards,values;cbn [ArithmeticCheckerRules.rule_lambda_equality make ArithmeticHornProofs.premises map formulas].
 rewrite !ArithmeticCallSyntax.invoke_subst,!predicate_inst;exact h. Qed.
Inductive step := left_lam | right_lam | classify | reverse_domain | same_family | compare_pi | cast_lam.
Definition subject p (z:nat->term) m := match p with
 |left_lam=>tj(z 0)(z 1)(lam(z 4)(z 7))(pi(z 4)(z 6))
 |right_lam=>tj(z 0)(z 1)(lam(z 5)(z 8))(pi(z 5)(z 6))
 |classify=>tj(z 0)(z 1)(pi(z 4)(z 6))(U m)
 |reverse_domain=>ej(z 0)(z 1)(z 5)(z 4)(U(z 9))
 |same_family=>ej(z 3)(ext(z 1)(z 5))(z 6)(z 6)(U(z 10))
 |compare_pi=>ej(z 0)(z 1)(pi(z 5)(z 6))(pi(z 4)(z 6))(U m)
 |cast_lam=>tj(z 0)(z 1)(lam(z 5)(z 8))(pi(z 4)(z 6)) end.
Definition premises13 p (z:nat->term) m := match p with
 |left_lam=>[tj(z 0)(z 1)(z 4)(U(z 9));tj(z 3)(ext(z 1)(z 4))(z 6)(U(z 10));tj(z 3)(ext(z 1)(z 4))(z 7)(z 6)]
 |right_lam=>[tj(z 0)(z 1)(z 5)(U(z 9));tj(z 3)(ext(z 1)(z 5))(z 6)(U(z 10));tj(z 3)(ext(z 1)(z 5))(z 8)(z 6)]
 |classify=>[tj(z 0)(z 1)(z 4)(U(z 9));tj(z 3)(ext(z 1)(z 4))(z 6)(U(z 10))]
 |reverse_domain=>[ej(z 0)(z 1)(z 4)(z 5)(U(z 9))]
 |same_family=>[tj(z 3)(ext(z 1)(z 5))(z 6)(U(z 10))]
 |compare_pi=>[subject reverse_domain z m;subject same_family z m]
 |cast_lam=>[subject right_lam z m;subject compare_pi z m] end.
Definition key p (z:nat->term) m := match p with
 |left_lam=>pair_term(nc 5)(codes[z 0;z 1;z 4;z 6;z 7;z 9;z 10])
 |right_lam=>pair_term(nc 5)(codes[z 0;z 1;z 5;z 6;z 8;z 9;z 10])
 |classify=>pair_term(nc 4)(codes[z 0;z 1;z 4;z 6;z 9;z 10])
 |reverse_domain=>pair_term(nc 9)(codes[z 0;z 1;z 4;z 5;U(z 9)])
 |same_family=>pair_term(nc 8)(codes[z 3;ext(z 1)(z 5);z 6;U(z 10)])
 |compare_pi=>pair_term(nc 12)(codes[z 0;z 1;z 5;z 4;z 6;z 6;z 9;z 10])
 |cast_lam=>pair_term(nc 7)(codes[z 0;z 1;lam(z 5)(z 8);pi(z 5)(z 6);pi(z 4)(z 6);m]) end.
Definition clause p Q R z m := rr R Q Rule[key p z m;subject p z m;codes(premises13 p z m)].
Lemma clause_ren p Q R z m f : rename_formula f(clause p Q R z m)=
 clause p (rename_term f Q)(rename_term f R)(action f z)(rename_term f m).
Proof. destruct p;unfold clause;rewrite fact_rename;reflexivity. Qed.
Definition added Q R (z:nat->term) := Geometry.all_rows R Q
 [(Context,[Succ(z 2);ext(z 1)(z 5)]);(Scope,[z 2;U(z 9)]);(Scope,[Succ(z 2);U(z 10)]);
 (Scope,[z 2;lam(z 5)(z 8)]);(Scope,[z 2;pi(z 5)(z 6)]);(Scope,[z 2;pi(z 4)(z 6)])].
Lemma scopes G Q R S z (sm:derives G(model Q R(Succ Q)))(mid:derives G(model(Seed.pad Q) S(Succ(Seed.pad Q))))
 (gd:derives G(ordinary Q R z)):derives G(added (Seed.pad Q) S z).
Proof.
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs (Graft.width G Q) sm mid).
 unfold ordinary,Geometry.all_rows in gd;cbn [map fst snd formulas] in gd.
 Geometry.expose gd.
 Ltac bound_field := multimatch goal with h:derives _ (fact _ _ _ _) |- _ =>
   first[exact(Graft.field _ _ _ _ _ 0 h)|exact(Graft.field _ _ _ _ _ 1 h)] end.
 Ltac pay G Q xs expr := Geometry.charge G Q expr xs;intros [|[|[|i]]];cbn [SubstRules.assign nth];first[bound_field|destruct i;apply zero].
 unfold added,Geometry.all_rows;cbn [map fst snd formulas].
 apply and_intro;[eapply ArithmeticContextConstructors.extension;[exact mid|apply copy;assumption|apply copy;assumption|
 pay G Q [z 2;z 1;z 5] (invoke Context[Succ(Var 0);ext(Var 1)(Var 2)])]|].
 apply and_intro;[eapply (Seed.leaf _ _ _ _ _ (z 11));[exact mid|apply copy;assumption|bound_field|bound_field]|].
 apply and_intro;[eapply (Seed.leaf _ _ _ _ _ (z 12));[exact mid|apply copy;assumption|bound_field|bound_field]|].
 Ltac node G Q mid copy kind xs expr := eapply (ArithmeticScopeConstructors.node _ kind);[exact mid|apply copy;assumption|apply copy;assumption|pay G Q xs expr].
 apply and_intro;[node G Q mid copy ArithmeticBinaryConstructors.LamNode [z 2;z 5;z 8] (invoke Scope[Var 0;lam(Var 1)(Var 2)])|].
 apply and_intro;[node G Q mid copy ArithmeticBinaryConstructors.PiNode [z 2;z 5;z 6] (invoke Scope[Var 0;pi(Var 1)(Var 2)])|].
 apply and_intro;[node G Q mid copy ArithmeticBinaryConstructors.PiNode [z 2;z 4;z 6] (invoke Scope[Var 0;pi(Var 1)(Var 2)])|apply eq_reflexivity].
Qed.
Lemma rules G Q R T S z m mv p (sm:derives G(model Q R(Succ Q)))
 (mid:derives G(model(Seed.pad Q) T(Succ(Seed.pad Q))))
 (dest:derives G (model (Seed.pad (Seed.pad Q)) S (Succ (Seed.pad (Seed.pad Q)))))
 (gd:derives G(ordinary Q R z)) (rank:derives G(rr R Q Natural[m;mv]))
 (mx:derives G(rr R Q Maximum[Succ(z 11);z 12;mv])):
 derives G(clause p (Seed.pad(Seed.pad Q)) S z m).
Proof.
 pose(cp:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs (Graft.width G Q) sm mid).
 pose proof (Geometry.promote _ _ _ _ _ _ (Graft.width G Q) sm mid gd) as base.
 pose proof (scopes _ _ _ _ _ sm mid gd) as extra.
 pose proof (cp _ _ rank) as number. pose proof (cp _ _ mx) as maximum0.
 cbn [Geometry.all_rows map fst snd formulas] in base.
 unfold added,Geometry.all_rows in extra;cbn [map fst snd formulas] in extra.
 Geometry.expose base;Geometry.expose extra.
 Ltac literal_node G Q R T S mid dest tag cl xs :=
   let i:=fresh "register" in
   eapply (Graft.rule_row G (Seed.pad Q) T S cl (65+tag) (SubstRules.assign xs));
   [apply nth_error_In with tag;reflexivity|reflexivity|reflexivity|exact mid|exact dest|
    intro i;let rec fields ys:=lazymatch ys with nil=>destruct i;apply zero | _::?tail=>destruct i as [|i];[unfold SubstRules.assign;cbn [nth];first [apply zero|
      lazymatch goal with |-derives _ (Le ?value _) =>
       multimatch goal with h:derives _ (fact _ _ _ ?args) |- _ =>
        first [lazymatch args with value::_=>exact(Graft.field _ _ _ _ _ 0 h) end|
               lazymatch args with _::value::_=>exact(Graft.field _ _ _ _ _ 1 h) end|
               lazymatch args with _::_::value::_=>exact(Graft.field _ _ _ _ _ 2 h) end] end end]|fields tail] end in fields xs|apply eq_reflexivity|idtac].
 Ltac guards_at G T Q fs := change (derives G (values (predicate T (Succ (Seed.pad Q))) fs));
   cbn [values formulas map];rewrite !predicate_inst;repeat (apply and_intro;[assumption|]);apply eq_reflexivity.
 destruct p;unfold clause;cbn [key subject premises13].
 - literal_node G Q R T S mid dest 5 ArithmeticCheckerRules.rule_lambda
     [z 0;z 1;z 2;z 3;z 4;z 6;z 7;z 9;z 10;z 11;z 12].
   guards_at G T Q [invoke Natural[z 0;z 2];invoke Context[z 2;z 1];invoke Scope[z 2;z 4];invoke Scope[Succ(z 2);z 6];invoke Scope[Succ(z 2);z 7];invoke Natural[z 9;z 11];invoke Natural[z 10;z 12];invoke Natural[z 3;Succ(z 2)]].
 - literal_node G Q R T S mid dest 5 ArithmeticCheckerRules.rule_lambda
     [z 0;z 1;z 2;z 3;z 5;z 6;z 8;z 9;z 10;z 11;z 12].
   guards_at G T Q [invoke Natural[z 0;z 2];invoke Context[z 2;z 1];invoke Scope[z 2;z 5];invoke Scope[Succ(z 2);z 6];invoke Scope[Succ(z 2);z 8];invoke Natural[z 9;z 11];invoke Natural[z 10;z 12];invoke Natural[z 3;Succ(z 2)]].
 - literal_node G Q R T S mid dest 4 ArithmeticCheckerRules.rule_product
     [z 0;z 1;z 2;z 3;z 4;z 6;z 9;z 10;z 11;z 12;mv;m].
   guards_at G T Q [invoke Natural[z 0;z 2];invoke Context[z 2;z 1];invoke Scope[z 2;z 4];invoke Scope[Succ(z 2);z 6];invoke Natural[z 9;z 11];invoke Natural[z 10;z 12];invoke Natural[z 3;Succ(z 2)];invoke Maximum[Succ(z 11);z 12;mv];invoke Natural[m;mv]].
 - literal_node G Q R T S mid dest 9 ArithmeticCheckerRules.rule_symmetry
     [z 0;z 1;z 2;Zero;z 4;z 5;U(z 9)].
   guards_at G T Q [invoke Natural[z 0;z 2];invoke Context[z 2;z 1];invoke Scope[z 2;z 4];invoke Scope[z 2;z 5];invoke Scope[z 2;U(z 9)]].
 - literal_node G Q R T S mid dest 8 ArithmeticCheckerRules.rule_reflexivity
     [z 3;ext(z 1)(z 5);Succ(z 2);Zero;z 6;U(z 10)].
   guards_at G T Q [invoke Natural[z 3;Succ(z 2)];invoke Context[Succ(z 2);ext(z 1)(z 5)];invoke Scope[Succ(z 2);z 6];invoke Scope[Succ(z 2);U(z 10)]].
 - literal_node G Q R T S mid dest 12 ArithmeticCheckerRules.rule_product_equality
     [z 0;z 1;z 2;z 3;z 5;z 4;z 6;z 6;z 9;z 10;z 11;z 12;mv;m].
   guards_at G T Q [invoke Natural[z 0;z 2];invoke Context[z 2;z 1];invoke Scope[z 2;z 5];invoke Scope[z 2;z 4];invoke Scope[Succ(z 2);z 6];invoke Scope[Succ(z 2);z 6];invoke Natural[z 9;z 11];invoke Natural[z 10;z 12];invoke Natural[z 3;Succ(z 2)];invoke Maximum[Succ(z 11);z 12;mv];invoke Natural[m;mv]].
 - literal_node G Q R T S mid dest 7 ArithmeticCheckerRules.rule_conversion
     [z 0;z 1;z 2;Zero;lam(z 5)(z 8);pi(z 5)(z 6);pi(z 4)(z 6);m;mv].
   guards_at G T Q [invoke Natural[z 0;z 2];invoke Context[z 2;z 1];invoke Scope[z 2;lam(z 5)(z 8)];invoke Scope[z 2;pi(z 5)(z 6)];invoke Scope[z 2;pi(z 4)(z 6)];invoke Natural[m;mv]].
Qed.
Print Assumptions rules.
