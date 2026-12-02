From Coq Require Import ssreflect Program.Equality Wellfounded.
From mathcomp Require Import ssreflect ssrbool eqtype ssrnat seq zify.
From Autosubst Require Import Autosubst.
From HB Require Import structures.
From FSN Require Import generic order autosubst_ssr.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Inductive tm : Type :=
  | tm_var : var -> tm
  | tm_abs : {bind tm} -> tm
  | tm_app : tm -> tm -> tm
.

Global Instance Ids_tm : Ids tm. derive. Defined.
Global Instance Rename_tm : Rename tm. derive. Defined.
Global Instance Subst_tm : Subst tm. derive. Defined.

Global Instance SubstLemmas_tm : SubstLemmas tm. derive. Qed.

Fixpoint eq_tm t u : bool :=
  match t, u with
  | tm_var x, tm_var y => x == y
  | tm_app t1 t2, tm_app u1 u2 => (eq_tm t1 u1) && (eq_tm t2 u2)
  | tm_abs t, tm_abs u => eq_tm t u
  | _, _ => false
  end.

Lemma eq_tmP : Equality.axiom eq_tm.
Proof.
  move=> t. induction t; destruct y=> //=; try econstructor; immediate.
  case_eqp; econstructor; immediate.
  case E: (eq_tm _ _); econstructor. f_equal. apply/IHt. done. case. apply/IHt. immediate.
  apply/iffP. apply/andP. by case=> /IHt1 -> /IHt2 ->. by case=> /IHt1 ? /IHt2 ?.
Qed.

HB.instance Definition _ := hasDecEq.Build tm eq_tmP.

Fixpoint size_tm (t : tm): nat :=
  match t with
  | tm_var x => 1
  | tm_abs t => 1 + size_tm t
  | tm_app t u => 1 + size_tm t + size_tm u
  end.

Lemma tm_size_wf : well_founded (Wf_nat.ltof tm size_tm).
Proof. exact: Wf_nat.well_founded_ltof. Qed.

Lemma tm_size_wf_ind : forall P : tm -> Prop, (forall x, (forall y, Wf_nat.ltof tm size_tm y x -> P y) -> P x) -> forall a, P a.
Proof. exact: (well_founded_ind tm_size_wf). Qed.

Lemma tm_size_wf_rec : forall P : tm -> Type, (forall x, (forall y, Wf_nat.ltof tm size_tm y x -> P y) -> P x) -> forall a, P a.
Proof. exact: (well_founded_induction_type tm_size_wf). Qed.


(*******************************************************************************
 * Conversion
 *)

Definition eta_expand M := (tm_abs (tm_app M.[ren(+1)] (tm_var 0))).

Inductive eta : tm -> tm -> Type :=
  | eta_eta   {M}      : eta (eta_expand M) M
  | eta_app_r {M M' N} : eta M M' -> eta (tm_app M N) (tm_app M' N)
  | eta_app_l {M N N'} : eta N N' -> eta (tm_app M N) (tm_app M N')
  | eta_abs   {M M'}   : eta M M' -> eta (tm_abs M)   (tm_abs M')
.

Definition eta_star := star eta.

Lemma eta_star_abs {M M'} : eta_star M M' -> eta_star (tm_abs M) (tm_abs M').
  eapply star_congr. by econstructor.
Qed.

Lemma eta_star_app_l {M M' N} : eta_star M M' -> eta_star (tm_app M N) (tm_app M' N).
  eapply (star_congr (f:=fun x => tm_app x N)). by econstructor.
Qed.

Lemma eta_star_app_r {M N N'} : eta_star N N' -> eta_star (tm_app M N) (tm_app M N').
  eapply star_congr. by econstructor.
Qed.
