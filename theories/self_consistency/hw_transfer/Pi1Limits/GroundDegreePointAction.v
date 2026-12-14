(** The actual erased selector, applied to all its branches. Construct
    the signed key along this spine and bound its written weight. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation OriginalEndpoint.
From ManuscriptElaborationCost Require Import Weight.
From ManuscriptPricedSubstitution Require Import Certificate.
From Pi1Limits Require Import GroundDegreePointCertificate.
Import ListNotations CommonCodes Structural FiniteTables TaggedSyntax ScopedEvaluation OriginalEndpoint.
Unset Implicit Arguments.

Fixpoint projected k {n} i (xs:list(Term nat n)) : Term nat n :=
 match k with
 |0=>nth i xs (𝓤 0)
 |S j=>abs(projected j i (map shift xs++[V0]))
 end.

Lemma visible k:forall n (xs:list(Fin n)) i s, i<length xs+k ->
 forget s=projection k i (map (@var nat n) xs) ->
 erase s=projected k i (map (@var nat n) xs).
Proof.
 induction k;intros n xs i s live same.
 - destruct(nth_error xs i)as [index|]eqn:E.
   + pose proof(@nth_error_map _ _ (@var nat n) i xs)as C;rewrite E in C.
     cbn [option_map] in C;cbn [projection] in same;cbn [projected].
     rewrite (nth_error_nth _ _ _ C) in same. rewrite (nth_error_nth _ _ _ C).
     destruct s;cbn [forget] in same;inversion same;reflexivity.
   + apply nth_error_None in E;lia.
 - destruct s;cbn [forget projection] in same;try discriminate.
   injection same as ann body.
   cbn [erase projected];f_equal.
   set(ys:=map (@fsucc n) xs++[fzero]).
   assert(vars:map (@var nat (S n)) ys=map shift(map (@var nat n)xs)++[V0]).
   { unfold ys;rewrite map_app,!map_map;reflexivity. }
   rewrite <-vars in body |- *;apply IHk;[unfold ys;rewrite length_app,length_map;cbn;lia|exact body].
Qed.

Definition fits {n} (xs:list(Term nat n)) B:=forall x,In x xs->Weight.term x<=B.
Lemma extend_fits {n} (xs:list(Term nat n)) B:1<=B->fits xs B->fits (map shift xs++[V0]) B.
Proof. intros one small x [left|[<-|[]]]%in_app_iff;[|exact one].
 apply in_map_iff in left as [u [<- member]];unfold shift;rewrite term_ren;auto. Qed.
Lemma projected_cost k:forall n i (xs:list(Term nat n)) B,1<=B->fits xs B->
 Weight.term(projected k i xs)<=4*k+B.
Proof.
 induction k;intros n i xs B one bound.
 - destruct(Nat.lt_ge_cases i(length xs));cbn [projected].
   + apply bound,nth_In;assumption.
   + rewrite nth_overflow by lia;exact one.
 - specialize(IHk _ i _ _ one(extend_fits xs B one bound)).
   change(4+Weight.term(projected k i(map shift xs++[V0]))<=4*S k+B);lia.
Qed.
Lemma project_sub k:forall m n (f:Fin m->Term nat n)i xs,
 replace f(projected k i xs)=projected k i(map (replace f)xs).
Proof.
 induction k;intros;cbn [projected abs replace].
 - revert i;induction xs;intros [|i];cbn;auto.
 - rewrite IHk,map_app,!map_map.
   assert(same:map(fun t=>replace(transpose f)(shift t))xs=map(fun t=>shift(replace f t))xs).
   { apply map_ext;apply replace_shift. }
   now rewrite same.
Qed.
Lemma contractum {n} k i (xs:list(Term nat n)) a:
 subst(projected k i(map shift xs++[V0]))a=projected k i(xs++[a]).
Proof. unfold subst;rewrite project_sub,map_app,map_map.
 assert(same:map(fun t=>replace(fin_match a(fun i=>var i))(shift t))xs=xs).
 { rewrite <-(map_id xs) at 2;apply map_ext;intro t;apply replace_shift_substitution. }
 now rewrite same. Qed.

Definition lifted {n}(entries:list(Term nat n)):forall s t,
 equation s t->equation(table_apply s entries)(table_apply t entries).
Proof. induction entries as [|a es recur];intros s t e;[exact e|apply recur;exact(operator a e)]. Defined.
Lemma lifted_cost n (entries:list(Term nat n)) B (small:fits entries B):
 forall s t (e:equation s t),Weight.cost(lifted entries s t e)<=Weight.cost e+count e*(length entries*(1+B)).
Proof.
 revert small;induction entries as [|a es recur];intros small s t e.
 - change(Weight.cost e<=Weight.cost e+count e*(0*(1+B)));nia.
 - change(Weight.cost(lifted es _ _ (operator a e))<=Weight.cost e+count e*(S(length es)*(1+B))).
 specialize(recur ltac:(intros x h;apply small;now right) _ _ (operator a e)).
 destruct(operator_cost _ _ _ a e)as [w c];rewrite w,c in recur.
 pose proof(small a(or_introl eq_refl));nia.
Qed.
Definition budget q B:=(S q)^2*(12+4*B).
Lemma next_budget q B:budget (S q) B=budget q B+(2*q+3)*(12+4*B).
Proof. unfold budget;cbn [Nat.pow];nia. Qed.
Definition action {n}(entries:list(Term nat n)) i:
 forall xs B,1<=B->fits xs B->fits entries B->
 {e:equation(table_apply(projected(length entries)i xs)entries)
            (nth i(xs++entries)(𝓤 0)) |Weight.cost e<=budget(length entries)B}.
Proof.
 induction entries as [|a es recur];intros xs B one old fresh.
 - rewrite app_nil_r;exists(identical(nth i xs(𝓤 0))).
   pose proof(projected_cost 0 _ i xs B one old);cbn [projected] in H.
   change(S(Weight.term(nth i xs(𝓤 0)))<=budget 0 B);unfold budget;cbn;lia.
 - assert(a_fit:=fresh a(or_introl eq_refl)).
   assert(tail:fits es B)by(intros x h;apply fresh;now right).
   assert(plus:fits(xs++[a])B)by(intros x [h|[<-|[]]]%in_app_iff;auto).
   destruct(recur (xs++[a]) B one plus tail)as [later paid].
   replace (xs++a::es) with ((xs++[a])++es) by (rewrite <-app_assoc;reflexivity).
   set(body:=projected(length es)i(map shift xs++[V0])).
   set(beta:=contract (𝓤 dummy) body a).
   set(first:=lifted es _ _ beta).
   assert(cost_first:=lifted_cost _ es B tail _ _ beta).
   pose proof(projected_cost (length es) _ i _ B one (extend_fits xs B one old))as cost_body.
   assert(part:{e:equation(table_apply(app(abs body)a)es)(table_apply(projected(length es)i(xs++[a]))es) |
                  Weight.cost e<=5+Weight.term body+Weight.term a+length es*(1+B)}).
   { rewrite <-contractum. exists first.
     change(Weight.cost first<=5+Weight.term body+Weight.term a+1*(length es*(1+B))) in cost_first.
     change(Weight.cost first<=5+Weight.term body+Weight.term a+length es*(1+B));lia. }
   destruct part as [edge fee]. exists(compose edge later).
   change(1+Weight.cost edge+Weight.cost later<=budget (S(length es)) B).
   change(Weight.term body<=4*length es+B) in cost_body.
   change(Weight.cost edge<=5+Weight.term body+Weight.term a+length es*(1+B)) in fee.
   rewrite next_budget.
   nia.
Defined.
Print Assumptions action.

(** No input typing row. The same selected subject has its full six key
    and a checked equation to the indexed branch. *)
Definition read_point (entries:list(Term nat 0)) i B
 (within:i<length entries)(one:1<=B)(small:fits entries B):
 let q:=length entries in
 {s:expr 0 & {p:judgment empty s(carrier q)(level q) &
 {e:equation(table_apply(erase s)entries)(nth i entries(𝓤 0)) |
 forget s=FiniteTables.point q i /\
 FixedDegreeQuoteCap.degree(ActiveLabels.select p)<=1 /\
 mass p<=256*(S q)^2 /\ Weight.cost e<=budget q B /\
 bits e<=1+96*(2*budget q B+1)*budget q B}}}.
Proof.
 intros q;destruct(point_key q i)as [s [p [src [form [rank [price key]]]]]].
 pose proof(visible q 0 [] i s within src)as head.
 assert(path:{e:equation(table_apply(erase s)entries)(nth i entries(𝓤 0))|
                Weight.cost e<=budget q B}).
 { rewrite head;exact(action entries i [] B one (fun _ z=>False_rect _ z) small). }
 destruct path as [e paid];exists s,p,e;repeat split;try assumption.
 pose proof(written _ _ _ e);nia.
Defined.
Print Assumptions read_point.
