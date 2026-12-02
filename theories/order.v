From mathcomp Require Import ssreflect ssrbool eqtype ssrnat seq zify.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Inductive star {X} (R : X -> X -> Type) (M : X): X -> Type :=
  | star_refl       : star R M M
  | star_step {N O} : star R M N -> R N O -> star R M O.

Lemma star_sing {X} {R : X -> X -> Type} {M N} : R M N -> star R M N.
  eapply star_step. constructor.
Qed.

Lemma star_step_front {X} {R : X -> X -> Type} {M N O} : R M N -> star R N O -> star R M O.
  induction 2. by eapply star_sing. eapply star_step; eauto.
Qed.

Lemma star_concat {X} {R : X -> X -> Type} {M N O} : star R M N -> star R N O -> star R M O.
  move=> H. elim=> //= *. eapply star_step; eauto.
Qed.

Lemma star_congr {X} {R : X -> X -> Type} {M N} {f : X -> X} (pres : forall N O, R N O -> R (f N) (f O)): star R M N -> star R (f M) (f N).
  elim; econstructor; eauto.
Qed.

Lemma star_cocongr {X} {R : X -> X -> Type} {M N} {f : X -> X} (pres : forall N O, R N O -> R (f O) (f N)): star R M N -> star R (f N) (f M).
  elim. econstructor.
  intros.
  eapply star_step_front. eapply pres. exact: r. eauto.
Qed.
