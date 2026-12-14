(** Expand the literal context, lookup and scope guards from ordinary
    input scopes, numeric rows and named original shifts. *)
From SubstitutionBinders Require Import Ops.
From CutReplay Require PriceValue.
From RetainedCut Require Seed.
From SignedPacket Require Graft.
From BinderConstruction Require SourceTree PhysicalCut ChangedBinder.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticLookupConstructors ArithmeticScopeConstructors
 ArithmeticShiftScope ArithmeticContextConstructors ArithmeticPolynomialTermEnvelope ArithmeticScopeCarrier ArithmeticCallCongruence
 ArithmeticSubstitutionComposition ArithmeticDomainSyntax ArithmeticGroundHornSyntax ArithmeticFiniteSetActions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rel S W := (fact S (Succ W)).
Local Abbreviation dom := (binary GExtend).
Local Abbreviation U := (unary TSort).
Local Abbreviation rn := rename_term.
Local Abbreviation one := (Succ Zero).
Local Opaque Seed.pad.
Definition all_rows R Q (ls:list(opcode * list term)) := formulas(map(fun p=>rel R Q (fst p)(snd p))ls).
Definition roots (v:nat->term) := [(Natural,[v 1;v 0]);(Natural,[v 2;Succ(v 0)]);(Context,[v 0;v 4]);
 (Scope,[v 0;v 5]);(Scope,[v 0;v 6]);(Natural,[v 7;v 8]);(Natural,[v 9;v 10]);
 (Scope,[Succ(v 0);v 13]);(Scope,[Succ(v 0);v 14]);(Scope,[Succ(v 0);v 15])].
Definition names (v:nat->term) := [(Natural,[v 3;Succ(Succ(v 0))]);(Code,[v 4]);
 (Shift,[Zero;v 5;v 11]);(Shift,[Zero;v 6;v 12]);(Shift,[one;v 13;v 16]);
 (Shift,[one;v 14;v 17]);(Shift,[one;v 15;v 18])].
Definition depths R Q v := all_rows R Q (roots v).
Definition images R Q v := all_rows R Q (names v).
Definition extra (v:nat->term) := firstn 6 (PhysicalCut.sites (SourceTree.cut_slots v)) ++
 [(Scope,[Succ(Succ(v 0));v 16]);(Scope,[Succ(Succ(v 0));v 17]);(Scope,[Succ(Succ(v 0));v 18])].
Definition prepared R Q v := And (SourceTree.rows v R Q) (all_rows R Q (extra v)).
Lemma promote G R Q S W ls (le:derives G(Le Q W)) (md:derives G(model Q R (Succ Q)))
 (big:derives G(model W S (Succ W))) : derives G(all_rows R Q ls)->derives G(all_rows S W ls).
Proof. induction ls as [|[op xs] tail ih];intros h;cbn[all_rows map fst snd formulas] in *;[exact h|].
 apply and_intro;[eapply ArithmeticModelCarrier.original_fact;[exact le|exact md|exact big|eapply and_left;exact h]|].
 apply ih;eapply and_right;exact h. Qed.

Ltac charge G Q expr vals :=
 eapply (Seed.charge G Q expr (SubstRules.assign vals) _ eq_refl ltac:(rewrite PriceValue.replay_value;vm_compute;lia)).
Lemma prepare G Q R S v (md:derives G(model Q R (Succ Q)))
 (big:derives G(model(Seed.pad Q) S (Succ(Seed.pad Q)))) (src:derives G(depths R Q v))
 (ops:derives G(images R Q v)) : derives G(prepared S (Seed.pad Q) v).
Proof.
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G Q (Seed.pad Q) R S op xs (Graft.width _ _) md big).
 Ltac expose h := lazymatch type of h with
 | derives _ (And _ _) => let l:=fresh "field" in let r:=fresh "rest" in
   pose proof(and_left _ _ _ h) as l;pose proof(and_right _ _ _ h) as r;expose r
 | _=>idtac end.
 pose proof src as basic;unfold depths,all_rows,roots in basic;cbn [map fst snd formulas] in basic;expose basic.
 pose proof ops as shifted;unfold images,all_rows,names in shifted;cbn [map fst snd formulas] in shifted;expose shifted.
 Ltac bounds := first[apply zero|multimatch goal with h:derives _ (fact _ _ _ _) |- _ =>
   first[exact(Graft.field _ _ _ _ _ 0 h)|exact(Graft.field _ _ _ _ _ 1 h)|exact(Graft.field _ _ _ _ _ 2 h)] end].
 Ltac slots4 := intros [|[|[|[|j]]]];cbn [SubstRules.assign nth];first[bounds|destruct j;apply zero].
 Ltac req G Q expr vals := charge G Q expr vals;slots4.
 Ltac lifted copy := apply copy;assumption.
 pose(P:=Seed.pad Q).
 assert(sc:forall n k t x, derives G(rel R Q Scope[n;t])->derives G(rel R Q Shift[k;t;x])->
      derives G(rel S P Scope[Succ n;x])).
 { intros n k t x h sh. eapply ArithmeticShiftScope.scope_shift;[exact big|exact(copy _ _ h)|exact(copy _ _ sh)|].
   charge G Q (invoke Scope[Succ(Var 0);Var 1]) [n;x].
   intros [|[|i]];cbn [SubstRules.assign nth];first[exact(Graft.field _ _ _ _ _ 0 h)|exact(Graft.field _ _ _ _ _ 2 sh)|destruct i;apply zero]. }
 assert(cxA:derives G(rel S P Context[Succ(v 0);dom(v 4)(v 5)])).
 { eapply ArithmeticContextConstructors.extension;[exact big|lifted copy|lifted copy|].
   req G Q (invoke Context[Succ(Var 0);dom(Var 1)(Var 2)]) [v 0;v 4;v 5]. }
 assert(cxN:derives G(rel S P Context[Succ(v 0);dom(v 4)(v 6)])).
 { eapply ArithmeticContextConstructors.extension;[exact big|lifted copy|lifted copy|].
   req G Q (invoke Context[Succ(Var 0);dom(Var 1)(Var 2)]) [v 0;v 4;v 6]. }
 assert(sx:derives G(rel S P Scope[Succ(v 0);v 11])) by (eapply (sc _ Zero (v 5));assumption).
 assert(cxX:derives G(rel S P Context[Succ(Succ(v 0));dom(dom(v 4)(v 6))(v 11)])).
 { eapply ArithmeticContextConstructors.extension;[exact big|exact cxN|exact sx|].
   req G Q (invoke Context[Succ(Succ(Var 0));dom(dom(Var 1)(Var 2))(Var 3)]) [v 0;v 4;v 6;v 11]. }
 assert(look:derives G(rel S P Lookup[dom(v 4)(v 6);Zero;v 12])).
 { eapply ArithmeticLookupConstructors.zero;[exact big|lifted copy|lifted copy|].
   req G Q (invoke Lookup[dom(Var 0)(Var 1);Zero;Var 2]) [v 4;v 6;v 12]. }
 pose(z:=Seed.zero_row G Q S big).
 assert(nv:derives G(rel S P Scope[Succ(v 0);ChangedBinder.newest])).
 { eapply (ArithmeticScopeConstructors.leaf _ true);[exact big|exact z|apply ArithmeticSuccessorDeductions.successor_monotone,zero|].
   req G Q (invoke Scope[Succ(Var 0);ChangedBinder.newest]) [v 0]. }
 assert(dep:derives G(rel S P Natural[v 3;Succ(Add(v 0)one)])).
 { eapply two_equal;[apply eq_reflexivity|apply ArithmeticEquality.successor,ArithmeticEquality.symmetry;
   eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply ArithmeticEquality.successor,arithmetic,addition_zero]|lifted copy]. }
 assert(sy:derives G(rel S P Scope[Succ(v 0);v 12])) by (eapply (sc _ Zero (v 6));assumption).
 assert(st:derives G(rel S P Scope[Succ(Succ(v 0));v 16])) by (eapply (sc _ one (v 13));assumption).
 assert(su:derives G(rel S P Scope[Succ(Succ(v 0));v 17])) by (eapply (sc _ one (v 14));assumption).
 assert(sb:derives G(rel S P Scope[Succ(Succ(v 0));v 18])) by (eapply (sc _ one (v 15));assumption).
 assert(sg:derives G(rel S P Scope[Succ(v 0);U(v 9)])).
 { eapply (Seed.leaf G Q S (Succ(v 0)) (v 9)(v 10));[exact big|lifted copy|bounds|bounds]. }
 unfold prepared,SourceTree.rows,SourceTree.syntax_rows,extra,PhysicalCut.sites,SourceTree.cut_slots,all_rows.
 cbn [firstn app map fst snd formulas SubstRules.assign nth].
 repeat first[assumption|exact z|apply Seed.leaf;[exact big|lifted copy|bounds|bounds]|
   solve[eapply sc;eassumption]|solve[lifted copy]|apply and_intro|apply eq_reflexivity].
Qed.

Print Assumptions prepare.
