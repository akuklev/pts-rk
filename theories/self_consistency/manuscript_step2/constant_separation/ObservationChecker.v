(** A finite witness checker for the graph observations. The subject supplies
    the variable index and lambda annotation. Each application writes its
    domain, function witness and argument witness list. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes.
From PTSrk.FiniteObservations Require Import FiniteObservations.
Import ListNotations.

Fixpoint encode_token (t : token) : code :=
  match t with
  | ground => Atom NZero
  | arrow qs q => Pair (fold_right (fun t l => Pair (encode_token t) l) (Atom GEmpty) qs)
                       (encode_token q)
  end.
Definition encode_domain := fold_right (fun t l => Pair (encode_token t) l) (Atom GEmpty).

Fixpoint read_token (c : code) : option token :=
  match c with
  | Atom NZero => Some ground
  | Pair xs y => match read_domain xs, read_token y with
      | Some ts, Some t => Some (arrow ts t) | _,_ => None end
  | _ => None end
with read_domain (c : code) : option (list token) :=
  match c with
  | Atom GEmpty => Some []
  | Pair x xs => match read_token x, read_domain xs with
      | Some t, Some ts => Some (t::ts) | _,_ => None end
  | _ => None end.

Lemma token_induction (P : token -> Prop) (g : P ground)
  (a : forall l q, Forall P l -> P q -> P (arrow l q)) : forall q, P q.
Proof.
  fix traverse 1; intros [|l q]; [exact g|].
  apply a; [|apply traverse]. induction l; constructor; auto.
Qed.

Lemma domain_inverse xs : Forall (fun q => read_token (encode_token q) = Some q) xs ->
  read_domain (encode_domain xs) = Some xs.
Proof. induction 1; simpl; [reflexivity|now rewrite H,IHForall]. Qed.
Lemma token_inverse q : read_token (encode_token q) = Some q.
Proof.
  induction q using token_induction; [reflexivity|].
  change (match read_domain (encode_domain l), read_token (encode_token q) with
    | Some ts, Some t => Some (arrow ts t) | _,_ => None end = Some (arrow l q)).
  rewrite (domain_inverse _ H),IHq; reflexivity.
Qed.
Lemma domain_inverse_all xs : read_domain (encode_domain xs) = Some xs.
Proof. apply domain_inverse, Forall_forall; auto using token_inverse. Qed.

Lemma domain_cost xs : Forall (fun t => S (code_size (encode_token t)) <= 3*mass t) xs ->
  code_size (encode_domain xs) <= 1 + 3*list_sum (map mass xs).
Proof. induction 1; simpl; lia. Qed.
Lemma token_cost q : S (code_size (encode_token q)) <= 3*mass q.
Proof.
  induction q using token_induction; [simpl; lia|].
  change (S (S (code_size (encode_domain l) + code_size (encode_token q))) <=
    3 * S (list_sum (map mass l) + mass q)).
  pose proof (domain_cost _ H); lia.
Qed.
Lemma domain_cost_all xs : code_size (encode_domain xs) <= 1 + 3*list_sum (map mass xs).
Proof. apply domain_cost, Forall_forall; auto using token_cost. Qed.

Definition same_code (x y : code) : {x=y}+{x<>y}.
Proof. decide equality; decide equality. Defined.
Definition same_token (x y : token) : {x=y}+{x<>y}.
Proof.
  destruct (same_code (encode_token x) (encode_token y)) as [H|H].
  - left; pose proof (token_inverse x) as X; rewrite H,token_inverse in X; now inversion X.
  - right; intros ->; contradiction.
Defined.
Definition member l q := if in_dec same_token q l then true else false.
Lemma member_exact l q : member l q = true <-> In q l.
Proof. unfold member; destruct (in_dec _ _ _); intuition discriminate. Qed.

Fixpoint check_args (read : token -> code -> option nat) (xs : list token)
  (ds : code) : option nat :=
  match xs,ds with
  | [],Atom GEmpty => Some 0
  | q::ts,Pair d rest => match read q d, check_args read ts rest with
      | Some a,Some b => Some (a+b) | _,_ => None end
  | _,_ => None end.

Fixpoint check (selected : nat) {n} (M : Term nat n) :
    (Fin n -> token -> bool) -> token -> code -> option nat :=
  match M with
  | 𝓤 r => fun _ q d => match q,d with
      | ground,Atom CSort => if Nat.eqb r selected then Some 1 else None | _,_ => None end
  | Π _ _ => fun _ _ _ => None
  | var i => fun E q d => match d with
      | Atom CVar => if E i q then Some (mass q) else None | _ => None end
  | lam _ b => fun E t d => match t,d with
      | arrow xs q, Pair (Atom CAbstraction) db =>
        option_map (Nat.add (mass t)) (check selected b (fin_match (member xs) E) q db)
      | _,_ => None end
  | app f u => fun E q d => match d with
      | Pair domain (Pair df ds) => match read_domain domain with
        | Some xs => match check selected f E (arrow xs q) df,
                           check_args (check selected u E) xs ds with
          | Some h,Some j => Some (mass q + h + j) | _,_ => None end
        | None => None end
      | _ => None end
  end.

Definition reflects {n} (P : environment n) (E : Fin n -> token -> bool) :=
  forall i q k, P i q k <-> E i q = true /\ k = mass q.
Lemma reflects_extend {n} (P : environment n) E xs :
  reflects P E -> reflects (extend P xs) (fin_match (member xs) E).
Proof.
  intros H i q k; dependent elimination i; cbn; [now rewrite member_exact|apply H].
Qed.

Lemma write_args P read xs k :
 (forall q c, P q c -> exists d, read q d = Some c /\ code_size d + 3*mass q <= 6*c) ->
 payments P xs k ->
 exists ds, check_args read xs ds = Some k /\ code_size ds <= 1+6*k.
Proof.
  intros H A; induction A.
  - exists (Atom GEmpty); split; reflexivity.
  - destruct (H _ _ H0) as [d [D B]], IHA as [ds [Ds Bs]].
    exists (Pair d ds); split; [simpl; now rewrite D,Ds|cbn [code_size]].
    pose proof (mass_positive q); lia.
Qed.

Theorem write_observation selected {n} (M : Term nat n) : forall P E q k,
  reflects P E -> observe selected M P q k ->
  exists d, check selected M E q d = Some k /\ code_size d + 3*mass q <= 6*k.
Proof.
  induction M as [n r|n a IHa b IHb|n i|n a IHa b IHb|n f IHf u IHu];
    intros P E t c Ref V; cbn in V; try contradiction.
  - destruct V as [-> [-> ->]]; exists (Atom CSort); split; [simpl; now rewrite Nat.eqb_refl|simpl; lia].
  - apply Ref in V as [T ->]; exists (Atom CVar); split; [cbn; now rewrite T|].
    cbn [code_size]; pose proof (mass_positive t); lia.
  - destruct t as [|xs t]; [contradiction|]. destruct V as [j [-> V]].
    destruct (IHb _ _ _ _ (reflects_extend _ _ xs Ref) V) as [d [D C]].
    exists (Pair (Atom CAbstraction) d); split.
    + cbn [check]; now rewrite D.
    + cbn [code_size mass]; lia.
  - destruct V as [xs [h [j [-> [F A]]]]].
    destruct (IHf _ _ _ _ Ref F) as [df [F' B]].
    destruct (write_args _ _ _ _ (fun q c => IHu _ _ q c Ref) A) as [ds [A' C]].
    exists (Pair (encode_domain xs) (Pair df ds)); split.
    + cbn [check]; now rewrite domain_inverse_all,F',A'.
    + pose proof (domain_cost_all xs); pose proof (mass_positive t).
      cbn [code_size]; cbn [mass] in B; lia.
Qed.

Lemma read_args_sound P read xs d k :
  (forall t x c, read t x = Some c -> P t c) ->
  check_args read xs d = Some k -> payments P xs k.
Proof.
  intro H; revert d k; induction xs as [|t xs IH]; intros [a|x rest] k V;
    cbn in V; try discriminate.
  - destruct a; inversion V; constructor.
  - destruct (read t x) as [c|] eqn:R, (check_args read xs rest) as [j|] eqn:S;
      inversion V; subst. constructor; eauto.
Qed.

Theorem read_observation selected {n} (M : Term nat n) :
  forall P E q d k, reflects P E -> check selected M E q d = Some k ->
  observe selected M P q k.
Proof.
  induction M as [n r|n a IHa b IHb|n i|n a IHa b IHb|n f IHf u IHu];
    intros P E t d k Ref V; cbn in V |- *; try discriminate.
  - destruct t,d; try discriminate. destruct t; try discriminate.
    destruct (Nat.eqb r selected) eqn:B; inversion V; subst.
    apply Nat.eqb_eq in B; auto.
  - destruct d as [tag|]; [destruct tag|]; try discriminate.
    destruct (E i t) eqn:I; inversion V; subst; now apply Ref.
  - destruct t as [|xs t], d as [tag|[tag|] db]; try discriminate.
    destruct tag; try discriminate.
    destruct (check selected b (fin_match (member xs) E) t db) as [j|] eqn:R;
      inversion V; subst. exists j; split; auto; eapply IHb; eauto using reflects_extend.
  - destruct d as [tag|domain [tag|df ds]]; try discriminate.
    destruct (read_domain domain) as [xs|] eqn:X; try discriminate.
    destruct (check selected f E (arrow xs t) df) as [h|] eqn:F,
      (check_args (check selected u E) xs ds) as [j|] eqn:U; inversion V; subst.
    exists xs,h,j; repeat split; [eapply IHf; eauto|].
    eapply read_args_sound; [|exact U]; intros; eapply IHu; eauto.
Qed.

Lemma read_mass c :
  (forall t, read_token c = Some t -> mass t <= code_size c) /\
  (forall xs, read_domain c = Some xs -> list_sum (map mass xs) <= code_size c).
Proof.
  induction c as [tag|x [Tx Dx] y [Ty Dy]]; split; intros v V; simpl in V |- *.
  - destruct tag; inversion V; reflexivity.
  - destruct tag; inversion V; simpl; lia.
  - destruct (read_domain x) as [xs|] eqn:X, (read_token y) as [t|] eqn:Y;
      inversion V; subst. specialize (Dx xs eq_refl); specialize (Ty t eq_refl); simpl; lia.
  - destruct (read_token x) as [t|] eqn:X, (read_domain y) as [xs|] eqn:Y;
      inversion V; subst. specialize (Tx t eq_refl); specialize (Dy xs eq_refl); simpl; lia.
Qed.

Lemma args_price_bound read xs :
  (forall t d c, read t d = Some c -> forall L,
    mass t + 2*code_size d <= L -> c <= L*code_size d) ->
  forall ds k, check_args read xs ds = Some k -> forall L,
    list_sum (map mass xs) + 2*code_size ds <= L -> k <= L*code_size ds.
Proof.
  intro H; induction xs as [|t xs IH]; intros [tag|d ds] k V L Room;
    cbn in V; try discriminate.
  - destruct tag; inversion V; subst; lia.
  - destruct (read t d) as [c|] eqn:R, (check_args read xs ds) as [j|] eqn:S;
      inversion V; subst. change (mass t + list_sum (map mass xs) + 2*Datatypes.S(code_size d+code_size ds) <= L) in Room.
    cbn [code_size].
    specialize (H _ _ _ R L ltac:(lia)).
    specialize (IH ds j S L ltac:(lia)); nia.
Qed.

Theorem written_price selected {n} (M : Term nat n) :
  forall E t d k, check selected M E t d = Some k -> forall L,
    mass t + 2*code_size d <= L -> k <= L*code_size d.
Proof.
  induction M as [n r|n a IHa b IHb|n i|n a IHa b IHb|n f IHf u IHu];
    intros E t d k V L Room; cbn in V; try discriminate.
  - destruct t,d; try discriminate. destruct t; try discriminate.
    destruct (Nat.eqb r selected); inversion V; subst; cbn in *; lia.
  - destruct d as [tag|]; [destruct tag|]; try discriminate.
    destruct (E i t); inversion V; subst; cbn in *; lia.
  - destruct t as [|xs t], d as [tag|[tag|] db]; try discriminate.
    destruct tag; try discriminate.
    destruct (check selected b (fin_match (member xs) E) t db) as [j|] eqn:R;
      inversion V; subst. cbn [mass code_size] in Room |- *.
    specialize (IHb _ _ _ _ R L ltac:(lia)); nia.
  - destruct d as [tag|domain [tag|df ds]]; try discriminate.
    destruct (read_domain domain) as [xs|] eqn:X; try discriminate.
    destruct (check selected f E (arrow xs t) df) as [h|] eqn:F,
      (check_args (check selected u E) xs ds) as [j|] eqn:U; inversion V; subst.
    pose proof (proj2 (read_mass domain) _ X) as Cost.
    cbn [code_size] in Room |- *.
    specialize (IHf _ _ _ _ F L ltac:(cbn [mass]; lia)).
    pose proof (args_price_bound _ xs (IHu E) _ _ U L ltac:(lia)); nia.
Qed.

Print Assumptions read_observation.
Print Assumptions write_observation.
Print Assumptions written_price.
