From Coq Require Import ssreflect Program.Equality.
From mathcomp Require Import ssreflect ssrbool eqtype ssrnat seq zify.
From Autosubst Require Import Autosubst.
From HB Require Import structures.
From FSN Require Import generic order autosubst_ssr s_type f_type sysf_th lc context.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(******************** Strict Curry-style System F ********************)

Reserved Notation "Γ ⊢ₛ M ⦂ τ" (at level 20, M at level 99).

Inductive s_deriv : ctx_f -> tm -> f_ty -> Type :=
  | s_deriv_var {Γ} x τ   :  (forall x, x < size Γ -> strict_q (get Γ x))
                              -> x < size Γ
                              -> (get Γ x) ≲ₛ τ
                              -> strict τ
                           (* ---------------------------------------- *)
                           ->       Γ ⊢ₛ tm_var x ⦂ τ

  | s_deriv_abs {Γ} {τ σ} {M}   :         (Γ ▹ τ) ⊢ₛ M ⦂ σ
                               (* ----------------------------------- *)
                               ->     Γ ⊢ₛ tm_abs M ⦂ (f_arr τ σ)

  | s_deriv_app {Γ} {n} {τ σ} {M N} :    Γ ⊢ₛ M ⦂ (f_arr (f_abs_n n τ) σ)    ->    Γ..[ren(+n)] ⊢ₛ N ⦂ τ
                                   (* ----------------------------------------------------------------------- *)
                                   ->                           Γ ⊢ₛ tm_app M N ⦂ σ

where "Γ ⊢ₛ M ⦂ τ" := (@s_deriv Γ M τ).

Lemma s_deriv_ty_ren {Γ M τ} : Γ ⊢ₛ M ⦂ τ -> forall ξ, Γ..[ren ξ] ⊢ₛ M ⦂ τ.[ren ξ].
Proof.
  elim=> //=.
  - intros. econstructor.
    move=> ?. rewrite size_map.
    intros. rewrite get_map. eapply strict_q_ren. use_hypothesis. done. done.
    rewrite size_map. done.
    rewrite get_map; eauto.
    asimpl. by eapply s_m_ren.
    by eapply strict_ren.
  - econstructor. eauto.
  - intros. econstructor; asimpl.
    move: (X ξ). rewrite f_abs_n_upren. eauto.
    move: (X0 (iterate upren n ξ)).
    rewrite -up_upren_n_internal.
    asimpl.
    have ->: forall (sigma : var -> f_ty) (n : var), (+n) >>> upn n sigma = sigma >> ren (+n).
       move=> sigma. elim=> //= *; asimpl; try rw; autosubst.
    asimpl. done. intros. autosubst.
Qed.

Lemma s_deriv_strict_ctx : forall Γ M τ, Γ ⊢ₛ M ⦂ τ -> forall x, x < size Γ -> strict_q (get Γ x).
Proof.
  induction 1=> //=. intros. bind* (x.+1). inst. subst. done.
Qed.

Lemma s_deriv_strict_ty : forall Γ M τ, Γ ⊢ₛ M ⦂ τ -> strict τ.
  induction 1=> //=; intros.
  - econstructor.
    eapply strict_q_dehead.
    eapply (s_deriv_strict_ctx X (x:=0)). eauto. done.
  - by inversion IHX1.
Qed.

Definition s_gen_deriv Γ M τ := Γ..[ren (+(size_head τ))] ⊢ₛ M ⦂ (τ °).
Notation "Γ ⊢q M ⦂ τ"  := (s_gen_deriv Γ M τ) (at level 20, M at level 99).

Lemma s_gen_deriv_cnstr : forall n Γ M τ, Γ..[ren (+n)] ⊢ₛ M ⦂ τ -> Γ ⊢q M ⦂ f_abs_n n τ.
Proof.
  intros. unfold s_gen_deriv.
  rewrite dehead_n.
  rewrite f_abs_n_size_head.
  rewrite strict_size_head; eauto using s_deriv_strict_ty.
  rewrite dehead_strict; eauto using s_deriv_strict_ty.
  by rewrite addn0.
Qed.

Lemma s_deriv_gen_app {Γ} {φ σ} {M N} :    Γ ⊢ₛ M ⦂ (f_arr φ σ)    ->    Γ ⊢q N ⦂ φ
                                     (* ---------------------------------------------------- *)
                                     ->                Γ ⊢ₛ tm_app M N ⦂ σ.
Proof.
  rewrite -{1}(f_head_decomp φ). econstructor; eauto.
Qed.

Lemma s_gen_deriv_ty_ren : forall Γ M τ, Γ ⊢q M ⦂ τ -> forall ξ, Γ..[ren ξ] ⊢q M ⦂ τ.[ren ξ].
Proof.
  unfold s_gen_deriv. intros.
  rewrite size_head_ren.
  rewrite -dehead_ren.
  rewrite -up_upren_n_internal; try (intros; autosubst).
  asimpl.
  remember (ren (ξ >>> (+size_head τ))) as coq_is_awful.
  have ->: coq_is_awful = ren ξ >> ren (+size_head τ). autosubst.
  rewrite -up_liftn.
  have ->: Γ..[ren (+size_head τ) >> upn (size_head τ) (ren ξ)] = Γ..[ren (+size_head τ)]..[upn (size_head τ) (ren ξ)]. autosubst.
  rewrite !up_upren_n_internal; try (intros; autosubst).
  by eapply s_deriv_ty_ren.
Qed.

Definition strictify_ctx (Γ : ctx_f) := map strictify Γ.

Lemma strictify_ctx_ren : forall Γ ξ, (strictify_ctx Γ)..[ren ξ] = (strictify_ctx Γ..[ren ξ] ).
Proof. elim=> //= *; rewriter; asimpl; by rewrite strictify_ren. Qed.

Lemma s_deriv_ty_subst {Γ M τ} : Γ ⊢ₛ M ⦂ τ -> forall s, (strictify_ctx (Γ..[s]))..[ren(+size_head (strictify τ.[s]))] ⊢ₛ M ⦂ ((strictify (τ.[s])) °).
Proof.
  induction 1; intros.
  - econstructor; eauto; intros. rewrite !get_map. eapply strict_q_ren. eapply strictify_strict_q.
    revert_top. by rewrite !size_map.
    revert_top. by rewrite !size_map.
    revert_top. by rewrite !size_map.
    by rewrite !size_map.
    rewrite !get_map.
    asimpl.
    eapply s_m_trans; [eapply s_m_ren, s_m_subst | eapply s_m_dehead].
    done.
    eapply strictify_strict_q.
    done.
    by rewrite !size_map.
    by rewrite !size_map.
    eapply strictify_strict.
  - simpl. rewrite dehead_n. econstructor.
    rewrite f_abs_n_size_head /= addn0.
    obvious.
  - econstructor.
    move: (IHX1 s).
    rewrite /= f_abs_n_size_head /= addn0.
    rewrite dehead_n strictify_ren f_abs_n_up f_abs_n_up f_abs_n_strictify /=.
    rewrite -(f_head_decomp ((strictify τ.[upn n s].[upn n (ren (+size_head (strictify σ.[s])))]))).
    rewrite f_abs_n_merge.
    rewrite up_upren_n_internal; try (intros; autosubst).
    rewrite -strictify_ren size_head_ren.
    eauto.

    rewrite strictify_ren.
    rewrite -up_upren_n_internal; try (intros; autosubst).
    asimpl.
    bind (IHX2 (upn n s >> upn n (ren (+size_head (strictify σ.[s]))))) noeqn.
    rewrite !strictify_ctx_ren.
    asimpl.
    have ->: forall n (s : var -> f_ty), (+n) >>> s = ren (+n) >> s. autosubst.
    rewrite up_liftn.
    asimpl.
    have ->: forall n (s : var -> f_ty), (+n) >>> s = ren (+n) >> s. autosubst.
    rewrite up_liftn.
    rewrite -subst_comp.
    rewrite up_upren_n_internal; try (intros; autosubst).
    rewrite -strictify_ren.
    rewrite size_head_ren.
    asimpl.
    rewrite addnC -PeanoNat.Nat.add_assoc.
    done.
Qed.

Lemma strictify_ctx_strict_q : forall Γ, (forall x, x < size Γ -> strict_q (get Γ x)) -> strictify_ctx Γ = Γ.
Proof. elim=> //=. intros. rw. f_equal. eapply strict_q_strictify. move: (H0 0); eauto. intros.
       move: (H0 x.+1). eauto. Qed.

Lemma s_gen_deriv_ty_inst {Γ M τ σ} : Γ ⊢q M ⦂ f_abs_n (size τ) σ -> Γ ⊢q M ⦂ strictify (σ.[f_psubn 0 τ]).
Proof.
  unfold s_gen_deriv.
  rewrite dehead_n.
  rewrite f_abs_n_size_head addnC.
  move=> X.
  bind (@s_deriv_ty_subst Γ..[ren (+size_head σ + size τ)] M _ X (upn (size_head σ) (f_psubn 0 τ))) noeqn.
  rewrite addnC.
  have ->: Γ..[ren (+size τ + size_head σ)]..[upn (size_head σ) (f_psubn 0 τ)] = Γ..[ren(+size τ) >> (ren (+size_head σ) >> upn (size_head σ) (f_psubn 0 τ))]. rewrite addnC. autosubst.
  rewrite up_liftn.
  intros. rewrite -{2}(f_head_decomp σ). rewrite f_abs_n_up f_abs_n_strictify dehead_n.

  revert_top.
  have ->: (strictify_ctx Γ..[ren (+size τ) >> (f_psubn 0 τ >> ren (+size_head σ))])..[ren (+size_head (strictify (σ °).[upn (size_head σ) (f_psubn 0 τ)]))]
      = Γ..[ren (+size_head (strictify σ.[f_psubn 0 τ]))].
  rewrite strictify_ctx_ren. asimpl.
  rewrite PeanoNat.Nat.add_comm size_head_ssubst_coq.
  have ->: forall τ, (+size τ) >>> f_psubn 0 τ = ids. elim=> //=.
  asimpl.
  rewrite strictify_ctx_strict_q. done.
  intros. rewrite get_map. eapply strict_q_ren, strict_q_unren. rewrite -get_map.
  eapply s_deriv_strict_ctx.
  eauto. revert_top. by rewrite !size_map. revert_top. by rewrite !size_map.  revert_top. by rewrite !size_map.
  done.
Qed.

Lemma strictify_ctx_idem : forall Γ, strictify_ctx (strictify_ctx Γ) = strictify_ctx Γ.
Proof. elim=> //= *; rewriter. f_equal. eapply strictify_idem. Qed.

Lemma f_deriv_to_s_deriv {Γ M τ} : Γ ⊢ M ⦂ τ -> strictify_ctx Γ ⊢q M ⦂ strictify τ.
Proof.
  induction 1.
  - econstructor. intros. rewrite !get_map. eapply strict_q_ren. eapply strictify_strict_q.
    revert_top. by rewrite !size_map.
    revert_top. by rewrite !size_map.
    by rewrite !size_map.
    rewrite !get_map.
    eapply s_m_trans. eapply s_m_ren. eapply s_m_strictify. eapply f_m_refl. eapply s_m_dehead.
    eapply strictify_strict_q.
    done. rewrite size_map. done.
    eapply strictify_strict.
  - eapply s_gen_deriv_cnstr. eapply s_deriv_abs. done.
  - rewrite -{1}(f_head_decomp (strictify σ)).
    eapply s_gen_deriv_cnstr.
    eapply s_deriv_gen_app.
    unfold s_gen_deriv in IHX1. revert IHX1.
    rewrite f_abs_n_size_head /= addn0 dehead_n /= -{1}(f_head_decomp (strictify τ)) f_abs_n_upren.
    eauto.
    rewrite -f_abs_n_upren.
    rewrite f_head_decomp.
    by eapply s_gen_deriv_ty_ren.
  - bind (@s_gen_deriv_ty_inst (strictify_ctx Γ) M [::σ] (strictify τ)) noeqn as H.
    asimpl in *. rewrite strictify_strictify_subst in H. eauto.
  - revert_top. unfold s_gen_deriv. rewrite !strictify_ctx_ren. autosubst.
Qed.







