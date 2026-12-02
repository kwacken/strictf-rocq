From Coq Require Import ssreflect Program.Equality.
From mathcomp Require Import ssreflect ssrbool eqtype ssrnat seq zify.
From Autosubst Require Import Autosubst.
From HB Require Import structures.
From FSN Require Import generic order autosubst_ssr f_type lc context.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Definition ctx_f := @ctx f_ty.

Reserved Notation "Γ ⊢ M ⦂ τ" (at level 20, M at level 99).

(******************** Standard definition of Curry-style System F ********************)

Inductive f_deriv (Γ : ctx_f) : tm -> f_ty -> Type :=
  | f_deriv_var        x    : x < size Γ -> Γ ⊢ tm_var x ⦂ get Γ x
  | f_deriv_abs {τ σ} {M}   : (Γ ▹ τ) ⊢ M ⦂ σ    -> Γ ⊢ tm_abs M ⦂ (f_arr τ σ)
  | f_deriv_app {τ σ} {M N} : Γ ⊢ M ⦂ (f_arr τ σ) -> Γ ⊢ N ⦂ τ -> Γ ⊢ tm_app M N ⦂ σ
  | f_deriv_inst{τ σ} {M}   : Γ ⊢ M ⦂ (f_abs τ)   -> Γ ⊢ M ⦂ (τ.[σ/])
  | f_deriv_gen {τ}   {M}   : (Γ..[ren(+1)]) ⊢ M ⦂ τ -> Γ ⊢ M ⦂ (f_abs τ)
where "Γ ⊢ M ⦂ τ" := (f_deriv Γ M τ).

Lemma f_deriv_inst_n : forall σ Γ τ M, Γ ⊢ M ⦂ (f_abs_n (size σ) τ) -> Γ ⊢ M ⦂ (τ.[f_psubn 0 σ]).
Proof.
  elim. autosubst.
  intros. revert_top.
  rewrite f_abs_n_r.
  move/X/(f_deriv_inst (σ:=a)).
  autosubst.
Qed.

Lemma f_deriv_gen_n : forall n Γ τ M, Γ..[ren (+n)] ⊢ M ⦂ τ -> Γ ⊢ M ⦂ f_abs_n n τ.
Proof.
  elim. autosubst.
  intros. revert_top.
  rewrite -(lift_comp n 1) mmap_ren_uncomp.
  move/f_deriv_gen/X. by rewrite f_abs_n_r.
Qed.

(******************** Term and type substitutions preserve derivability ********************)

Lemma f_deriv_ren {Γ₁ M τ} :
  Γ₁ ⊢ M ⦂ τ -> forall {Γ₂ ξ},
      (forall x, x < size Γ₁ -> ξ x < size Γ₂) ->
      (forall x, x < size Γ₁ -> get Γ₂ (ξ x) = get Γ₁ x) ->
  Γ₂ ⊢ M.[ren ξ] ⦂ τ.
Proof with eauto using f_deriv.
  induction 1; intros; asimpl... crw...
  - econstructor. use_hypothesis; destruct x; asimpl; eauto.
  - econstructor. use_hypothesis=> ?.
    by rewrite !size_map=> ?; inst.
    rewrite !size_map=> ?; inst. rewrite !get_map //. asimpl. immediate.
Qed.

Lemma f_deriv_weak {Γ M τ} : Γ ⊢ M ⦂ τ -> forall {σ}, Γ ▹ σ ⊢ M.[ren (+1)] ⦂ τ.
Proof. intros; eapply f_deriv_ren; eauto; by econstructor. Qed.

Lemma f_deriv_ty_subst {Γ M τ} : Γ ⊢ M ⦂ τ -> forall s, Γ..[s] ⊢ M ⦂ τ.[s].
Proof with eauto using f_deriv.
  induction 1; intros...
  - rewrite -get_map... econstructor. by rewrite size_map.
  - given (Γ..[s] ⊢ M ⦂ τ.[up s].[σ.[s]/]) by exact: (f_deriv_inst (σ:=σ.[s]) (IHX s)).
    autosubst.
  - given (Γ..[ren (+1)]..[up s] ⊢ M ⦂ τ.[up (s)]) by immediate.
    asimpl=> H.
    given (Γ..[s]..[ren (+1)] ⊢ M ⦂ τ.[up (s)]) by by asimpl.
    by econstructor.
Qed.

Lemma f_deriv_ty_ren {Γ M τ} : Γ ⊢ M ⦂ τ -> forall {ξ}, Γ..[ren ξ] ⊢ M ⦂ τ.[ren ξ] .
Proof. intros. by eapply f_deriv_ty_subst. Qed.

Lemma f_deriv_ty_weak {Γ M τ} : Γ ⊢ M ⦂ τ -> Γ..[ren (+1)] ⊢ M ⦂ τ.[ren (+1)].
Proof. intros. by eapply f_deriv_ty_ren. Qed.

Lemma f_deriv_subst {Γ₁ M τ} :
  Γ₁ ⊢ M ⦂ τ ->
  forall {Γ₂ s},
    (forall x, x < size Γ₁ ->  Γ₂ ⊢ s x ⦂ get Γ₁ x) ->
    Γ₂ ⊢ M.[s] ⦂ τ.
Proof with eauto using f_deriv.
  induction 1=> //=; intros...
  - econstructor. use_hypothesis. intros.
    destruct x=> //=. by econstructor.
    asimpl. eapply f_deriv_weak. eauto.
  - econstructor. use_hypothesis.
    rewrite size_map. intros. inst. rewrite get_map...
    by eapply f_deriv_ty_weak.
Qed.

Lemma f_deriv_gen_inv : forall Γ τ M, Γ ⊢ M ⦂ f_abs τ ->  Γ..[ren (+1)] ⊢ M ⦂ τ.
Proof. move=> Γ τ M. move/f_deriv_ty_weak/(f_deriv_inst (σ:=ids 0)). autosubst. Qed.

Lemma f_deriv_gen_n_inv : forall n Γ τ M, Γ ⊢ M ⦂ f_abs_n n τ ->  Γ..[ren (+n)] ⊢ M ⦂ τ.
Proof.
  elim. autosubst.
  intros. rewrite -(lift_comp n 1) mmap_ren_uncomp.
  eapply f_deriv_gen_inv. use_hypothesis.
  by rewrite -f_abs_n_r.
Qed.

Lemma f_deriv_gen_n_dehead : forall Γ τ M, Γ ⊢ M ⦂ τ ->  Γ..[ren (+(size_head τ))] ⊢ M ⦂ (τ °).
Proof. move=> Γ τ M. rewrite -{1}(f_head_decomp τ)=> /f_deriv_gen_n_inv //=. Qed.


(******************************************************************************
 * Our (two) notions, containment and subtyping, preserve typing in two ways:
 *
 * For containment, τ ≲ σ and ⊢ M ⦂ τ ⇒ ⊢ M ⦂ σ.
 *
 * For subtyping, because of our arrow and distributivity rules, we must allow
 * for η-expansion: τ ⊆ σ and ⊢ M ⦂ τ ⇒ N →*η M with ⊢ N ⦂ σ.
 *
 * Two intuitions for the latter:
 * - η-expansion is extensionality in λ-calculus
 * - The case of the arrow rule requires use "converting" both the argument
 *   and the result, which requires introducing a new abstraction.
 *)

(* All contain says is we can (iteratively) instantiate then generalize.
 * This is true for our derivations as well.
 *)
(* Lemma f_deriv_contain {Γ M τ σ} : τ ≲ σ -> Γ ⊢ M ⦂ τ -> Γ ⊢ M ⦂ σ. *)
(* Proof. *)
(*   move=> H1 H2. simplify using f_contain. *)
(*   do 2 revert_top. *)
(*   move/f_deriv_gen_n_inv/f_deriv_ty_subst=> H n. *)
(*   move: (H (f_psub τ0 n)). asimpl. *)
(*   have ->: forall τ n, (+ size τ) >>> f_psub τ n = ren (+n). elim=> //=. *)
(*   apply f_deriv_gen_n. *)
(* Qed. *)

(* (* We define the necessary η-expansions by induction on the subtyping judgement *) *)
(* Fixpoint f_ss_eta_expand {σ τ} (p : σ ⊂ τ) (M : tm): tm := *)
(*   match p with *)
(*   | f_ss_arr _ _ _ _ H1 H2 => tm_abs (f_ss_eta_expand H2 (tm_app M.[ren(+1)] (f_ss_eta_expand H1 (tm_var 0)))) *)
(*   | f_ss_distr _ _ => eta_expand M *)
(*   | f_ss_cong  _ _ H => f_ss_eta_expand H M *)
(*   | f_ss_contain _ _ _ => M *)
(*   end. *)

(* Lemma f_ss_eta_expand_valid {σ τ} : forall (p : σ ⊂ τ) M, eta_star (f_ss_eta_expand p M) M. *)
(*   elim=> //= *; try exact: star_refl. *)
(*     eapply star_concat. eapply star_concat. *)
(*     eapply eta_star_abs. use_hypothesis. *)
(*     eapply eta_star_abs. eapply eta_star_app_r. use_hypothesis. *)
(*     eapply star_sing. constructor. *)
(*     eapply star_sing. *)
(*     constructor. *)
(* Qed. *)

(* Lemma f_deriv_strict_subtype {σ τ} : forall (p : σ ⊂ τ) {Γ M}, Γ ⊢ M ⦂ σ -> Γ ⊢ f_ss_eta_expand p M ⦂ τ. *)
(* Proof. *)
(*   elim=> //=; intros. *)
(*   - econstructor. use_hypothesis. econstructor. *)
(*     eapply f_deriv_weak. eauto. use_hypothesis. by econstructor. *)
(*   - revert_top=> /f_deriv_ty_weak/(f_deriv_inst (σ:=ids 0)). asimpl. *)
(*     econstructor. apply f_deriv_gen. econstructor. apply f_deriv_weak. eauto. *)
(*     have: (Γ..[ren (+1)] ▹ (f_abs τ0).[ren (+1)]) ⊢ tm_var 0 ⦂ τ0.[ren (0 .: (+2))].[f_var 0/]. *)
(*     econstructor. asimpl. by econstructor. *)
(*     autosubst. *)
(*   - econstructor. use_hypothesis. by eapply f_deriv_gen_inv. *)
(*   - eapply f_deriv_contain; eauto. *)
(* Qed. *)

(* Fixpoint f_s_eta_expand {σ τ} (p : σ ⊆ τ) (M : tm): tm := *)
(*   match p with *)
(*   | star_refl         => M *)
(*   | star_step _ _ H p => f_ss_eta_expand p (f_s_eta_expand H M) *)
(*   end. *)

(* Lemma f_s_eta_expand_valid {σ τ} : forall (p : σ ⊆ τ) M, eta_star (f_s_eta_expand p M) M. *)
(* Proof. *)
(*   elim=> //= *. econstructor. *)
(*   eapply star_concat. eapply f_ss_eta_expand_valid. use_hypothesis. *)
(* Qed. *)

(* Lemma f_deriv_subtype {σ τ} : forall (p : σ ⊆ τ) {Γ M}, Γ ⊢ M ⦂ σ -> Γ ⊢ f_s_eta_expand p M ⦂ τ. *)
(* Proof. elim=> //= *. eauto using f_deriv_strict_subtype. Qed. *)
