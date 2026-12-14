(** Original proof data for both endpoints and the classifier of an arbitrary
    equality. The mutually recursive calls are all on strict source premises. *)
From PTSrk Require Import Syntax Context.
From ManuscriptSourceDecoration Require Import SourceCut Formation.
Record sides {n}(G:Ctx nat n)(t u T:Term nat n):Type:=pack {
 left:E.typ G t T; right:E.typ G u T; classifier:formation G T }.
Arguments pack {_ _ _ _ _} _ _ _.
Arguments left {_ _ _ _ _} _.
Arguments right {_ _ _ _ _} _.
Arguments classifier {_ _ _ _ _} _.
Fixpoint regular {n G t T}(p:@E.typ n G t T){struct p}:formation G T
 with ends {n G t u T}(e:@E.equal n G t u T){struct e}:sides G t u T.
Proof.
 - destruct p as [n G i w|n G i w|n G A B a b d f|n G A B t a b d f pt|
   n G A B f x op arg|n G t A B a p e].
   + exact(form 0(E.typ_sort G 0 w)).
   + exact(lookup_formed w i).
   + exact(form 0(E.typ_sort G _ (ctx_of d))).
   + exact(form _ (E.typ_product G A B a b d f)).
   + destruct (apart(proof(@regular _ _ _ _ op))) as [d h].
     exact(form (grade h)(cut_t arg(proof h))).
   + exact(form a(right(@ends _ _ _ _ _ e))).
 - destruct e as [n G t T p|n G x y T e|n G x y z T e f|n G A B t u a b d f pt arg|
   n G A A' B B' a b d f|n G A A' B t t' a b d f h|n G A B g h u v f x|
   n G t u T T' a f d].
   + exact(pack p p (@regular _ _ _ _ p)).
   + pose(h:=@ends _ _ _ _ _ e);exact(pack(right h)(left h)(classifier h)).
   + pose(h:=@ends _ _ _ _ _ e);pose(i:=@ends _ _ _ _ _ f);exact(pack(left h)(right i)(classifier h)).
   + exact(pack (E.typ_application G A B _ u(E.typ_lambda _ _ _ _ _ _ d f pt)arg)
                (cut_t arg pt)(form b(cut_t arg f))).
   + pose(a0:=@ends _ _ _ _ _ d);pose(b0:=@ends _ _ _ _ _ f).
     exact(pack(E.typ_product G A B a b(left a0)(left b0))
               (E.typ_product G A' B' a b(right a0)(change d(right a0)(right b0)))
               (form 0(E.typ_sort G _ (ctx_of(left a0))))).
   + pose(a0:=@ends _ _ _ _ _ d);pose(b0:=@ends _ _ _ _ _ f).
     pose(P:=E.typ_product _ _ _ _ _ (left a0) h).
     pose(orig:=E.typ_lambda G A B t a b(left a0)h(left b0)).
     pose(other:=E.typ_lambda G A' B t' a b(right a0)(change d(right a0)h)(change d(right a0)(right b0))).
     pose(edge:=E.equal_product G A A' B B a b d(E.equal_reflexive _ _ _ h)).
     exact(pack orig(E.typ_conversion _ _ _ _ _ other(E.equal_symmetric _ _ _ _ edge))(form _ P)).
   + pose(fun0:=@ends _ _ _ _ _ f);pose(args:=@ends _ _ _ _ _ x).
     destruct (apart(proof(classifier fun0))) as [[a d][b cod]].
     pose(transport:=instance_eq d cod(left args)(right args)x).
     pose(l:=E.typ_application _ _ _ _ _ (left fun0)(left args)).
     pose(r:=E.typ_application _ _ _ _ _ (right fun0)(right args)).
     exact(pack l(E.typ_conversion _ _ _ _ _ r(E.equal_symmetric _ _ _ _ transport))(form b(cut_t(left args)cod))).
   + pose(old:=@ends _ _ _ _ _ f);pose(dom:=@ends _ _ _ _ _ d).
     exact(pack(E.typ_conversion _ _ _ _ _ (left old)d)(E.typ_conversion _ _ _ _ _ (right old)d)(form a(right dom))).
Defined.
Print Assumptions regular.
Print Assumptions ends.
