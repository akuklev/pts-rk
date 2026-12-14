(** A degree-three generator returns a degree-three function even though
    its own argument is a sort. The returned function applies a grade-two
    operand to the identity on the zero universe. *)
From PTSrk Require Import -(notations) Syntax.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels DegreePass PassBounds.
Definition base {n}:expr n:=sort 0.
Definition first {n}:expr n:=product 0 0 base base.
Definition second {n}:expr n:=product 1 1 first first.
Definition exposed_type {n}:expr n:=product 2 1 second first.
Definition value {n}:expr n:=abstraction base(variable fzero).
Definition argument {n}:expr n:=abstraction first(variable fzero).
Definition body {n}:expr(S n):=application(variable fzero)value.
Definition exposed {n}:expr n:=abstraction second (@body n).
Definition generator {n}:expr n:=abstraction base exposed.
Definition operator {n}:expr n:=application generator base.
Definition source {n}:expr n:=application operator argument.
Definition residual {n}:expr n:=application argument value.
Definition value_proof {n}(D:telescope n):judgment D value first 1:=
 intro_abs D 0 0 base _ base(ax_var(extend D base 0)fzero).
Definition argument_proof {n}(D:telescope n):judgment D argument second 2:=
 intro_abs D 1 1 first _ first(ax_var(extend D first 1)fzero).
Definition body_proof {n}(D:telescope n):judgment(extend D second 2)(@body n)first 1:=
 let E:=extend D second 2 in elim_app E 1 1 first first _ _ (ax_var E fzero)(value_proof E).
Definition exposed_proof {n}(D:telescope n):judgment D exposed exposed_type 3:=
 intro_abs D 2 1 second _ first(body_proof D).
Definition operator_proof {n}(D:telescope n):judgment D operator exposed_type 3:=
 elim_app D 0 3 base exposed_type _ _ (intro_abs D 0 3 base _ exposed_type(exposed_proof(extend D base 0)))(ax_sort D 0).
Definition source_proof {n}(D:telescope n):judgment D source first 1:=
 elim_app D 2 1 second first _ _ (operator_proof D)(argument_proof D).
Definition residual_proof {n}(D:telescope n):judgment D residual first 1:=
 elim_app D 1 1 first first _ _ (argument_proof D)(value_proof D).
(** Definitional equalities identify literal selected labels as well as full terms. *)
Definition child_fires : pass 3(select(operator_proof empty))=select(exposed_proof empty):=eq_refl.
Definition operand_grade : head(select(argument_proof empty))=2:=eq_refl.
Definition result_at_three : pass 3(select(source_proof empty))=select(residual_proof empty):=eq_refl.
Definition count_at_three : steps 3(select(source_proof empty))=2:=eq_refl.
Definition result_at_two : pass 2(select(residual_proof empty))=select(value_proof empty):=eq_refl.
