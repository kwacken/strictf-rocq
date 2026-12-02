From Coq Require Import ssreflect Program.Equality.
From mathcomp Require Import ssreflect ssrbool eqtype ssrnat seq zify.
From Autosubst Require Import Autosubst.
From HB Require Import structures.
From FSN Require Import generic order autosubst_ssr f_type lc.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Notation "'∙'"    := (nil).
Notation "Γ ▹ τ" := (@cons _ τ Γ) (at level 6, left associativity, format "'[' Γ  ▹  '[' τ ']' ']'").

Section Ctx.
  Context {A : Type} `{Ids A} `{Rename A} `{Subst A} `{SubstLemmas A}.

  Definition ctx := list A.

  Definition get : ctx -> nat -> A := fun Γ n => nth (ids 0) Γ n.

  Lemma get_map {f : A -> A} : forall {Γ n}, n < size Γ -> get (map f Γ) n = f (get Γ n).
  Proof. eauto using nth_map. Qed.

  Lemma size_map {f : A -> A} : forall Γ, size (map f Γ) = size Γ.
  Proof. eauto using size_map. Qed.

  Lemma mmap_ren_uncomp : forall (Γ : ctx) ξ₁ ξ₂, Γ..[ren (ξ₁ >>> ξ₂)] = Γ..[ren ξ₁]..[ren ξ₂].
  Proof. elim. done. by intros; asimpl; rw; rewrite ren_uncomp. Qed.
End Ctx.
