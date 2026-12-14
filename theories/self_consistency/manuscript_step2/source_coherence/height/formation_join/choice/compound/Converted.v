(** All four original derivations have a real detour from a universe to a
    beta-redex classifier and back. The target product is formed separately. *)
From Stdlib Require Import Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.SelfConsistency Require ExplicitProofChecker.
From ManuscriptSourceDecoration Require Import SourceCut Coherence.
From ManuscriptWeakHead Require CheckedEquations PassMachine.
Local Abbreviation extend:=Context.cons.
Local Abbreviation top:=fzero.
Local Abbreviation up:=fsucc.

Definition extend_sort {n D}(w:@E.wf n D)i :=
 E.wf_extend D (𝓤 i) 0 (E.typ_sort D i w).
Definition beta_sort {n D}(w:@E.wf n D)a :
 E.equal D (app(lam(𝓤 0)(𝓤 a))(𝓤 0))(𝓤 a)(𝓤 0) :=
 E.equal_beta D (𝓤 0)(𝓤 0)(𝓤 a)(𝓤 0) 0 0
 (E.typ_sort D 0 w)(E.typ_sort _ 0(extend_sort w 0))
 (E.typ_sort _ a(extend_sort w 0))(E.typ_sort D 0 w).
Definition converted {n D t a}(w:@E.wf n D)(p:E.typ D t(𝓤 a)) : E.typ D t(𝓤 a) :=
 let eqn:=beta_sort w a in E.typ_conversion D t _ _ 0
 (E.typ_conversion D t _ _ 0 p (E.equal_symmetric D _ _ _ eqn)) eqn.
Definition rank j:=Nat.max 1 j.

Section Example.
Context {n}(D:Ctx nat n)(wd:E.wf D)(i j k:nat).
Let G:=extend D(𝓤 j).
Let w:=extend_sort wd j.
Definition operand : Term nat(S n):=Π (𝓤 k)(var(up top)).
Definition lifted : Term nat(S(S n)):=Π (𝓤 k)(var(up(up top))).
Definition family : Term nat(S(S n)):=Π (𝓤 i)(var(up top)).
Definition result : Term nat(S n):=Π (𝓤 i)lifted.

Definition operand_proof : E.typ G operand(𝓤(rank j)) :=
 converted w(E.typ_product G _ _ 0 j (E.typ_sort G k w)
   (converted (extend_sort w k)(E.typ_variable _ (up top)(extend_sort w k)))).
Definition lift_proof : E.typ(extend G(𝓤 i))lifted(𝓤(rank j)) :=
 let wx:=extend_sort w i in converted wx(E.typ_product _ _ _ 0 j
   (E.typ_sort _ k wx)(E.typ_variable _ (up(up top))(extend_sort wx k))).
Definition family_proof : E.typ(extend G(𝓤(rank j)))family(𝓤(rank(rank j))) :=
 let wu:=extend_sort w(rank j) in converted wu(E.typ_product _ _ _ 0(rank j)
   (converted wu(E.typ_sort _ i wu))(E.typ_variable _(up top)(extend_sort wu i))).
Definition result_proof : E.typ G result(𝓤(rank(rank j))) :=
 converted w(E.typ_product _ _ _ 0(rank j)(E.typ_sort G i w)lift_proof).

Lemma raw_shift : Syntax.shift operand=lifted.
Proof. reflexivity. Qed.
Lemma raw_cut : Syntax.subst family operand=result.
Proof. reflexivity. Qed.
Lemma full_shift : Syntax.shift(PassMachine.full(tag operand_proof))=PassMachine.full(tag lift_proof).
Proof. reflexivity. Qed.
Lemma full_cut : Syntax.subst(PassMachine.full(tag family_proof))(PassMachine.full(tag operand_proof))
                  =PassMachine.full(tag result_proof).
Proof. reflexivity. Qed.

Theorem independent T (q:E.typ G result T) :
 Syntax.subst(PassMachine.full(tag family_proof))(PassMachine.full(tag operand_proof))=PassMachine.full(tag q).
Proof.
 pose(out:=Coherence.compare _ _ _ _ result_proof _ _ q(fun z=>CheckedEquations.identical _)).
 rewrite full_cut,(snd out);reflexivity.
Qed.
End Example.
Print Assumptions independent.

(** A function with the required dependent result type can be a variable
    already in scope when Z is declared. Its type is closed over the prefix. *)
Section Caller.
Context {n}(D:Ctx nat n)(wd:E.wf D)(i j k:nat).
Let A:=@𝓤 nat n(rank j).
Let B:=@Π nat (S n)(𝓤 i)(var(up top)).
Let Bform:E.typ(extend D A)B(𝓤(rank(rank j))) :=
 let wz:=extend_sort wd(rank j) in E.typ_product _ _ _ 0(rank j)
 (E.typ_sort _ i wz)(E.typ_variable _(up top)(extend_sort wz i)).
Let function_type:=Π A B.
Let declaration:=E.typ_product D A B 0(rank(rank j))(E.typ_sort D(rank j)wd) Bform.
Let Df:=extend D function_type.
Let wf:=E.wf_extend D function_type _ declaration.
Let G:=extend Df(𝓤 j).
Let arg:=operand_proof Df wf j k.
Definition application : E.typ G(app(var(up top))(operand k))(result i k) :=
 E.typ_application G (𝓤(rank j)) (family i) (var(up top))(operand k)
  (E.typ_variable G(up top)(extend_sort wf j)) arg.
Definition application_original :=
 E.typing_original _ _ _ _ application.
End Caller.
Print Assumptions application_original.
