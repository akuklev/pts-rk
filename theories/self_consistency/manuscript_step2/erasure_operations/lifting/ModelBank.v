(** Bounded collection of the scope, offset, adjacency, and Code models.
    The offset graph and six-rule table each refer to the immediately
    preceding original model. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticFiniteChoiceConstruction ArithmeticInductionSyntax ArithmeticOriginalModelExistence
 ArithmeticFiniteSetActions ArithmeticOffsetShiftProgram ArithmeticEquality ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureLifting Require Export Schedule.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition price V:=ArithmeticFiniteSetActions.capacity(Succ V).
Inductive service:=original|offset|six.
Definition kind i:=match i with 2=>offset|5=>six|_=>original end.
Definition height i:=match i with 0=>256|1|2=>320|3=>384|_=>640 end.
Definition size z i:=ArithmeticTermTowerBounds.iterate(height i)z.
Definition row s V R H:=match s with original=>model V H(Succ V)
 |offset=>ArithmeticOffsetShiftProgram.model V R(Succ V)H(Succ V)
 |six=>TypingProgram.model V R(Succ V)H end.
Lemma row_ren s V R H f:rename_formula f(row s V R H)=row s(rn f V)(rn f R)(rn f H).
Proof. destruct s;cbn[row];[rewrite model_rename|rewrite ArithmeticOffsetShiftProgram.model_rename|rewrite model_ren];reflexivity. Qed.
Definition open_one s G V R F (go:forall J f,moves G J f->forall H,derives J(Le H(price(rn f V)))->
 derives J(row s(rn f V)(rn f R)H)->derives J(rename_formula f F)):derives G F.
Proof.
 assert(E:derives G(BEx(price V)(row s(shift_term V)(shift_term R)(Var 0)))).
 { destruct s;[exact(ArithmeticOriginalModelExistence.exists_model G V(Succ V))|
 exact(ArithmeticOffsetShiftProgram.exists_model G V R(Succ V)(Succ V))|exact(TypingProgram.build G V R(Succ V))]. }
 eapply ex_elim;[exact E|];apply(go _ S(ArithmeticSourceModelWitnesses.under_binder G _)(Var 0));[eapply and_left,here|eapply and_right,here].
Qed.
Definition chosen n G z (a:env):=forall i,i<n->
 (derives G(Le(a i)(price(size z i)))*derives G(row(kind i)(size z i)(a(Nat.pred i))(a i)))%type.
Lemma collect n G z F (use:forall J f,moves G J f->forall a,chosen n J(rn f z)a->derives J(rename_formula f F)):derives G F.
Proof.
 revert G z F use;induction n as [|n IH];intros G z F use.
 - assert(idm:moves G G(fun i=>i))by(intros A H;rewrite ArithmeticInductionSyntax.rename_identity;exact H).
   eapply ArithmeticFiniteChoiceConstruction.same_formula;[apply(use G _ idm(fun _=>Zero))|apply ArithmeticInductionSyntax.rename_identity].
   intros j hj;lia.
 - eapply(IH G z F);intros J f m a prev.
   eapply(open_one(kind n)J(size(rn f z)n)(a(Nat.pred n)));intros K g v h bound model0.
   rewrite ArithmeticDomainSyntax.rename_formula_comp.
   apply(use _ _(ArithmeticSourceStageSelection.compose _ _ _ _ _ m v)(fun i=>if Nat.eq_dec i n then h else rn g(a i))).
   unfold size in *;rewrite ArithmeticTermTowerBounds.iterate_rename,rename_term_comp in bound,model0.
   intros i hi;destruct(Nat.eq_dec i n)as [->|other].
   + split;[exact bound|]. destruct n as [|n];[exact model0|].
     cbn[Nat.pred];destruct(Nat.eq_dec n(S n));[lia|exact model0].
   + destruct(prev i ltac:(lia))as [b p]. pose proof(v _ b)as bound0;pose proof(v _ p)as r.
     change(derives K(Le(rn g(a i))(price(rn g(size(rn f z)i)))))in bound0.
     rewrite row_ren in r;unfold size in bound0,r;rewrite ArithmeticTermTowerBounds.iterate_rename,rename_term_comp in bound0,r.
     split;[exact bound0|]. destruct(Nat.eq_dec(Nat.pred i)n);[lia|exact r].
Qed.
Definition frame z a n k t y:=slots z(a 0)(a 1)(a 2)(a 3)(a 4)(a 5)n k t y.
Theorem with_basis G V H W R z n k t y F (v:derives G(Le V z))(w:derives G(Le W z))
 (raw:derives G(model W R(Succ W)))(old:derives G(TypingProgram.model V R(Succ W)H))
 (kn:derives G(Le k n))(code:derives G(erases V H n t y))
 (use:forall J f,moves G J f->forall a,chosen 6 J(rn f z)a->
 derives J(basis(frame(rn f z)a(rn f n)(rn f k)(rn f t)(rn f y)))->derives J(rename_formula f F)):derives G F.
Proof.
 eapply(collect 6 G z F);intros J f m a bank;apply(use _ _ m a bank).
 pose proof(m _ raw)as r;rewrite model_rename in r;pose proof(m _ old)as h;rewrite model_ren in h.
 pose proof(m _ code)as c;rewrite erases_ren in c.
 exact(basis_from_code J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (m _ v)(m _ w)r h(snd(bank 0 ltac:(lia)))
 (snd(bank 1 ltac:(lia)))(snd(bank 2 ltac:(lia)))(snd(bank 3 ltac:(lia)))(snd(bank 4 ltac:(lia)))
 (snd(bank 5 ltac:(lia)))(m _ kn)c).
Qed.
Lemma table_codes G z a (bank:chosen 6 G z a)i (h:i<6):
 derives G(Le(a i)(ArithmeticTermTowerBounds.iterate 648 z)).
Proof.
 eapply transitive;[exact(fst(bank i h))|].
 unfold price,size;apply(ManuscriptErasureShift.Carrier.fee G(fun x=>ArithmeticFiniteSetActions.capacity(Succ x))
 (ArithmeticTermTowerBounds.iterate(height i)z)(target z)8).
 - unfold target;apply ArithmeticTermTowerBounds.height_monotone;unfold height;destruct i as [|[|[|[|i]]]];lia.
 - reflexivity.
 - vm_compute;lia.
Qed.
