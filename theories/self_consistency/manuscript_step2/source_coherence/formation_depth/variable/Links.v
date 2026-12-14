From Stdlib Require Import Arith.PeanoNat.
From ManuscriptVariableFormation Require Origin Board Physical.
From ManuscriptFundedWeakLookup Require Import Funds.
From ManuscriptPassPreservation Require VariableContext.
From PTSrk.SelfConsistency Require Import ArithmeticContextSuccessorView ArithmeticFusedLookupIndex ArithmeticNaturalFunctionality
 ArithmeticTypedSourceContextStep ArithmeticTypedSourceContextOrigin ArithmeticFusedSymbolicVectorEquality ArithmeticAdditionOrder ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=(binary GExtend). Local Abbreviation U:=(unary TSort).
Local Abbreviation old p:=(fact(p 1)(Succ(p 0))).
Module VC:=ArithmeticFusedSymbolicVectorClock.ArithmeticFusedSymbolicVectorClock.
Definition template:=Origin.has(tailvars 5)(Var 0)(Var 1)(Var 2)(Var 3)(Var 4).
Lemma exact_value p a:VC.value 5 template p a=Origin.has p(a 0)(a 1)(a 2)(a 3)(a 4).
Proof. unfold VC.value,template;rewrite Origin.has_sub;reflexivity. Qed.
Definition retarget G p b m C n D i X (len:derives G(Eq m n))(ctx:derives G(Eq C D))
 (h:derives G(Origin.has p b m C i X)):derives G(Origin.has p b n D i X).
Proof. pose(a:=fun j=>nth j[b;m;C;i;X]Zero);pose(v:=fun j=>nth j[b;n;D;i;X]Zero).
 change(derives G(Origin.has p(v 0)(v 1)(v 2)(v 3)(v 4)));rewrite <-exact_value.
 eapply(ArithmeticFusedSymbolicVectorEquality.transport _ 5 template p a);
 [intros [|[|[|[|[|j]]]]] small;try lia;first[exact len|exact ctx|apply eq_reflexivity]|rewrite exact_value;exact h]. Qed.
Lemma newest G p b d D A x g n gv X (ready:derives G(Board.ready p))(strict:derives G(Le(Succ x)b))
 (num:derives G(old p Natural[d;n]))(gr:derives G(old p Natural[g;gv]))
 (formation:derives G(old p Tree[x;tj d D A(U g)]))(context:derives G(old p Context[Succ n;ext D A]))
 (looked:derives G(old p Lookup[ext D A;Zero;X])):derives G(Origin.has p b(Succ n)(ext D A)Zero X).
Proof.
 pose(src:=Board.src _ _ ready);pose(children:=ArithmeticContextSuccessorView.children _ _ _ _ _ _ src context).
 pose(ctx:=and_left _ _ _ children);pose(sc:=and_right _ _ _ children).
 pose(cap:=transitive _ _ _ _(ArithmeticFusedLookupIndex.bound _ _ _ _ _ _ _ src context looked)(Workspace.field _ _ _ _ _ 0 context)).
 pose(shift:=VariableContext.head_type _ _ _ _ _ _ src looked).
 eapply(Origin.put _ _ (fun j=>nth j[x;d;D;A;g;n;gv]Zero)).
 unfold Origin.data;cbn [ArithmeticClauseInvariant.formulas];repeat (apply and_intro;[first[exact strict|exact num|exact ctx|exact sc|exact gr|exact formation]|]).
 apply and_intro;[eapply ArithmeticEquality.symmetry,ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply ArithmeticEquality.successor,arithmetic,addition_zero]|].
 apply and_intro;[apply(Board.extend G p ready n D D n A Zero ctx ctx sc (Board.identity G p ready D) cap)|].
 apply and_intro;[exact(Board.next G p ready n A Zero A X sc cap (Board.zero G p ready n A sc)shift)|apply eq_reflexivity].
Qed.
Lemma older G p b prev n D A i X Y (ready:derives G(Board.ready p))(smaller:derives G(Le prev b))
 (h:derives G(Origin.has p prev n D i X))(ctx:derives G(old p Context[n;D]))(sc:derives G(old p Scope[n;A]))
 (cap:derives G(Le(Succ(Succ i))(p 0)))(sh:derives G(old p Shift[Zero;X;Y])):
 derives G(Origin.has p b(Succ n)(ext D A)(Succ i)Y).
Proof.
 eapply(Origin.read _ _ _ _ _ _ _ _ h);intros J f mf v r;rewrite Origin.has_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(mf _ ready)as fund;rewrite Board.ready_ren in fund.
 pose proof(mf _ ctx)as oldctx;pose proof(mf _ sc)as scope;pose proof(mf _ sh)as shift;rewrite fact_rename in oldctx,scope,shift.
 apply(Origin.put _ _ v);unfold Origin.data;cbn [ArithmeticClauseInvariant.formulas];apply and_intro.
 - eapply transitive;[Origin.field r 0|exact(mf _ smaller)].
 - do 5 (apply and_intro;[first[Origin.field r 1|Origin.field r 2|Origin.field r 3|Origin.field r 4|Origin.field r 5]|]).
   apply and_intro;[eapply ArithmeticEquality.transitivity;[apply ArithmeticEquality.successor;Origin.field r 6|apply ArithmeticEquality.symmetry,arithmetic,addition_successor]|].
   apply and_intro;[eapply Board.extend;[exact fund|Origin.field r 2|exact oldctx|exact scope|Origin.field r 7|exact(mf _ cap)]|].
   apply and_intro;[eapply Board.next;[exact fund|Origin.field r 3|exact(mf _ cap)|Origin.field r 8|exact shift]|apply eq_reflexivity].
Qed.
