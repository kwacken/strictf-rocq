From Coq Require Import ssreflect Program.Equality.
From mathcomp Require Import ssreflect ssrbool eqtype ssrnat seq zify.
From Autosubst Require Import Autosubst.
From HB Require Import structures.
From FSN Require Import generic order autosubst_ssr f_type.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* A 'strict' f-type is of the form:
 *   strict := <var> | <headed> -> <strict>
 *   headed := f_abs_n n <strict>
 *
 * strict 'headed' are referred to as strict-quantified, strict_q.
 *
 * There is a function which produces a strict type for each f-type, 'strictify'.
 * The important characteristic of this is that they are equitypes:
 *   ∀ τ, strictify τ ≅ τ
 *
 * In this way, strict types are the normal forms of the rewriting relation f_equiv_ldistr.
 *)

Fixpoint strictb (τ : f_ty): bool :=
  match τ with
  | f_var x => true
  | f_arr τ σ => strictb (τ °) && strictb σ
  | f_abs _ => false
  end.

Definition strict_qb (τ : f_ty): bool := strictb (τ °).

Inductive strict : f_ty -> Prop :=
  | strict_var {x}   : strict (f_var x)
  | strict_arr {τ σ} : strict (τ°) -> strict σ -> strict (f_arr τ σ).

Inductive strict_q : f_ty -> Prop :=
  | strict_q_head {τ τ'} : f_headed τ τ' -> strict τ' -> strict_q τ.

Lemma strictP : forall τ, reflect (strict τ) (strictb τ).
Proof.
  induction τ using (f_ty_size_wf_rec); destruct τ=> //=; try econstructor.
  - econstructor.
  - move=> ?. simplify using strict.
  - apply/iffP. eapply andPP.
    use_hypothesis. unfold f_ty_size_leq, Wf_nat.ltof. simpl. bind* (size_dehead_leq τ1) noeqn. lia.
    use_hypothesis. unfold f_ty_size_leq, Wf_nat.ltof. simpl. lia.
    case. by econstructor. intros. simplify using strict. eauto.
Qed.

Lemma strict_qP : forall τ, reflect (strict_q τ) (strict_qb τ).
Proof.
  intros. case E: (strict_qb τ).
  econstructor. econstructor. eapply f_headed_dehead. revert_top. move/strictP. done.
  econstructor. move=> ?. simplify using strict_q.
  reverts. move=> τ /strictP H1 τ' /dehead_f_headed <-. done.
Qed.

Lemma strict_ren   : forall ξ τ, strict τ   -> strict τ.[ren ξ].
Proof. move=> ξ τ H. elim: H ξ; asimpl; econstructor; eauto. rewrite -dehead_ren; eauto. Qed.

Lemma strict_q_ren : forall ξ τ, strict_q τ -> strict_q τ.[ren ξ].
Proof. intros. simplify using strict_q. econstructor; eauto using f_headed_ren, strict_ren. Qed.

Lemma strict_q_dehead  : forall {τ}, strict_q τ -> strict (τ °).
Proof. by move=> ? [? ?] /dehead_f_headed ->. Qed.

Lemma strict_q_strict  : forall {τ}, strict τ -> strict_q τ.
Proof. intros. econstructor. simplify using strict; econstructor. done. Qed.

Lemma f_abs_n_strict_q: forall n τ, strict_q (f_abs_n n τ) -> strict_q τ.
Proof. elim=> //=. intros. simplify using strict_q. simplify using f_headed. eapply H. econstructor; eauto. Qed.

Lemma strict_q_f_abs_n  : forall n τ, strict_q τ -> strict_q (f_abs_n n τ).
Proof.
  destruct 1. econstructor. eapply f_headed_dehead.
  rewrite dehead_n (@dehead_f_headed τ τ') //=.
Qed.

Lemma dehead_strict_q  : forall {τ}, strict (τ °) -> strict_q τ.
Proof. econstructor; eauto using f_headed_dehead. Qed.

Lemma dehead_strict : forall {t}, strict t -> t ° = t.
Proof. elim=> //= *; obvious using strict. Qed.

(* Computes (headed) strict version of the type.
 * Alternatively, strict types are the image of this normalization function.
 *)
Fixpoint strictify (τ : f_ty): f_ty :=
  match τ with
  | f_var x => f_var x
  | f_arr τ σ =>
      let τ' := strictify τ in
      let σ' := strictify σ in
      let n  := size_head σ' in
      f_abs_n n (f_arr τ'.[ren (+n)] (σ' °))
  | f_abs τ => f_abs (strictify τ)
  end.

Lemma strictify_strict : forall τ, strict (strictify τ °).
Proof.
  elim=> //= *; try econstructor.
  rewrite dehead_n. econstructor; eauto; rewrite -dehead_ren; by apply strict_ren.
Qed.

Lemma strictify_strict_q : forall τ, strict_q (strictify τ).
Proof.
  econstructor; eauto using f_headed_dehead, strictify_strict.
Qed.

Lemma strict_size_head : forall {τ}, strict τ -> size_head τ = 0.
Proof. induction 1=> //=. Qed.

Lemma f_abs_n_strictify : forall n τ, strictify (f_abs_n n τ) = f_abs_n n (strictify τ).
Proof. elim=> //=; crush. Qed.

Lemma strictify_ren: forall τ ξ, (strictify τ).[ren ξ] = strictify τ.[ren ξ].
Proof.
  elim=> //=; intros; asimpl.
  - by rw.
  - have ->: (size_head (strictify f0.[ren ξ])) = (size_head (strictify f0)).
    rw-. by rewrite size_head_ren.
    rewrite f_abs_n_upren.
    simpl. f_equal. f_equal.
    rw-. asimpl. f_equal.
    f_equal.
    generalize (size_head (strictify f0))=> n. elim: n ξ=> //= n IH ξ.
    rewrite iterate_S. asimpl. by rw.
    rewrite dehead_ren. by rw.
Qed.


Lemma f_ty_strict_ind_shared :
forall P : f_ty -> Prop,
  (forall x : var, P (f_var x)) ->
  (forall τ σ : f_ty, strict_q τ -> P τ -> strict (τ °) -> P (τ °) -> strict σ -> P σ -> P (f_arr τ σ)) ->
  (forall τ : f_ty, strict_q τ -> P τ -> P (τ °) -> P (f_abs τ)) ->
   (forall f : f_ty, (strict f   -> P f) /\ (strict_q f -> P f)).
Proof.
  induction f using f_ty_size_wf_ind; unfold f_ty_size_leq, Wf_nat.ltof in *.
  have IH1: forall y : f_ty, (size_f_ty y < size_f_ty f)%coq_nat -> (strict y -> P y). crush.
  have IH2: forall y : f_ty, (size_f_ty y < size_f_ty f)%coq_nat -> (strict_q y -> P y). crush.
  destruct f; eauto.
  - split; intros; simplify using (strict, strict_q).
    simplify using f_headed.

    given* (strict_q _b) by (econstructor; eauto).
    use_hypothesis; eauto.
    + given (size_f_ty (_b °) < size_f_ty (f_abs _b))%coq_nat
        by (move: (size_dehead_leq _b)=> /=; lia).
      rewrite (dehead_f_headed H6). eauto.
  - have: strict (f_arr f1 f2) -> P (f_arr f1 f2).
    intros; simplify using strict.
    given* (strict_q f1) by eauto using dehead_strict_q.
    use_hypothesis; eauto.
    eapply IH2=> //=. lia.
    eapply IH1=> //=.
    given (size_f_ty (f1 °) <= size_f_ty f1)%coq_nat
        by (move: (size_dehead_leq f1)=> /=; lia). lia.
    eapply IH1=> //=. lia.

    split=> //= *. do 2 simplify using (strict_q, f_headed). eauto.
Qed.

Lemma f_ty_strict_ind :
forall P : f_ty -> Prop,
  (forall x : var, P (f_var x)) ->
  (forall τ σ : f_ty, strict_q τ -> P τ -> strict (τ °) -> P (τ °) -> strict σ -> P σ -> P (f_arr τ σ)) ->
  (forall τ : f_ty, strict_q τ -> P τ -> P (τ °) -> P (f_abs τ)) ->
   ((forall f : f_ty, strict f   -> P f) /\ (forall f : f_ty, strict_q f -> P f)).
Proof.
  intros. move: (f_ty_strict_ind_shared H H0 H1)=> IH.
  split=> *; inst; case: H3; eauto.
Qed.

Lemma strict_both_strictify : (forall τ, strict τ -> strictify τ = τ) /\ (forall τ, strict_q τ -> strictify τ = τ).
  eapply f_ty_strict_ind; crush; rewrite strict_size_head //= dehead_strict //=; autosubst.
Qed.

Lemma strict_strictify : forall τ, strict τ -> strictify τ = τ.
Proof. exact: (proj1 strict_both_strictify). Qed.

Lemma strict_q_strictify : forall τ, strict_q τ -> strictify τ = τ.
Proof. exact: (proj2 strict_both_strictify). Qed.


Lemma strict_q_unren : forall ξ τ,  strict_q τ.[ren ξ] -> strict_q τ
with strict_unren : forall ξ τ,  strict τ.[ren ξ] -> strict τ.
Proof.
  move=> ξ τ. elim: τ ξ; intros.
  - econstructor. econstructor. econstructor.
  - eapply (strict_q_f_abs_n 1).
    eapply (H (upren ξ)).
    eapply (f_abs_n_strict_q (n:=1)).
    revert_top. autosubst.
  - revert_top. simpl=> X.
    simplify using strict_q. simplify using f_headed. simplify using strict.
    econstructor. econstructor. econstructor.
    eapply strict_q_dehead. use_hypothesis. eapply dehead_strict_q. eauto.
    use_hypothesis. eauto.
  move=> ξ τ. elim: τ ξ; intros.
  - econstructor.
  - simplify using strict.
  - simpl in *. simplify using strict.
    econstructor.
    eapply strict_q_dehead. use_hypothesis. eapply dehead_strict_q. eauto.
    eauto.
Qed.


(******************************************************************************)
(* Strictness and Substitution *)

Fixpoint ssubst (s : var -> f_ty) (τ : f_ty): f_ty :=
  match τ with
  | f_var x => strictify (s x)
  | f_arr τ σ =>
      let τ' := ssubst s τ in
      let σ' := ssubst s σ in
      let n  := size_head σ' in
      f_abs_n n (f_arr τ'.[ren(+n)] (σ' °))
  | f_abs τ => f_abs (ssubst (up s) τ)
  end.

Lemma strictify_subst : forall τ s, strictify (τ.[s]) = ssubst s τ.
Proof. elim=> //=; crush. Qed.

Lemma strictify_idem : forall τ, strictify (strictify τ) = strictify τ.
Proof. intros. rewrite strict_q_strictify //=. eapply strictify_strict_q. Qed.

Lemma strictify_size_head : forall σ, size_head (strictify σ) = size_head σ + size_head (strictify (σ °)) .
Proof. elim=> //=; crush. Qed.

Lemma f_abs_n_ssubst: forall n τ s, ssubst s (f_abs_n n τ) = f_abs_n n (ssubst (upn n s) τ).
Proof. elim=> //=; obvious. rewrite -fold_upn_up. crush. Qed.

Lemma size_head_ssubst : forall τ s, size_head τ + size_head (strictify (τ °).[upn (size_head τ) s]) = size_head (strictify τ.[s]).
Proof. elim=> //=; intros. crush. rewrite fold_upn_up. lia. Qed.

Lemma size_head_ssubst_coq : forall τ s, (size_head τ + size_head (strictify (τ °).[upn (size_head τ) s]))%coq_nat = size_head (strictify τ.[s]).
Proof. elim=> //=; intros. crush. rewrite fold_upn_up. lia. Qed.

Lemma strictify_strictify_subst : forall τ s, strictify ((strictify τ).[s]) = (strictify (τ.[s])).
Proof.
  move=> τ.
  induction τ using f_ty_size_wf_ind; unfold f_ty_size_leq, Wf_nat.ltof in *;
    dependent destruction τ; simpl in *.
  - crush.
  - crush.
  - intros.
    rewrite f_abs_n_up f_abs_n_strictify /= f_abs_n_merge.
    f_equal.
    rewrite size_head_ssubst. rw. done. lia.
    f_equal.
    rewrite strictify_ren !subst_comp.
    have ->: forall s1 s2 s3, s1 >> (s2 >> s3) = (s1 >> s2) >> s3. intros. autosubst.
    rewrite up_liftn. asimpl.
    rewrite -subst_comp -strictify_ren H.
    f_equal.
    rewrite PeanoNat.Nat.add_comm size_head_ssubst_coq H. done. lia. lia.
    rewrite -(H τ2); try lia.
    have: (strictify τ2).[s] = f_abs_n (size_head (strictify τ2)) (strictify τ2 °).[upn (size_head (strictify τ2)) s].
    by rewrite -f_abs_n_up f_head_decomp.
    move=> ->. rewrite f_abs_n_strictify dehead_n. done.
Qed.

(******************************************************************************)
(* Strict Containment *)

(* Mitchell containment relies on substitution, which is changed in the case of
 * strict types. Strict substitution relies on left-distributivity, so our
 * containment relation must be a special case of ⊆, not just ≲ₘ.
 *)

Reserved Notation "τ ≲ₛ σ" (at level 20).

Inductive s_mitchell : f_ty -> f_ty -> Type :=
  | s_m_sub   {σ σ'}  : strict_q σ -> σ ≲ₘ σ' -> σ ≲ₛ strictify σ'
  | s_m_trans {τ σ ρ} : τ ≲ₛ σ -> σ ≲ₛ ρ -> τ ≲ₛ ρ
where "τ ≲ₛ σ" := (s_mitchell τ σ).

Definition s_m_sub_  {σ σ'} : strict_q σ -> strict_q σ' -> σ ≲ₘ σ' -> σ ≲ₛ σ'.
Proof. move=> H /strict_q_strictify {2}<-. econstructor; eauto. Qed.

Lemma s_m_strict_q : forall σ σ', σ ≲ₛ σ' -> strict_q σ'.
Proof. induction 1; eauto using strictify_strict_q. Qed.

Lemma s_m_strict_q_l : forall σ σ', σ ≲ₛ σ' -> strict_q σ.
Proof. induction 1; eauto. Qed.

Lemma s_m_refl : forall σ, strict_q σ -> σ ≲ₛ σ.
Proof. intros. eapply s_m_sub_; eauto using f_m_refl. Qed.

Lemma s_m_inst : forall σ τ, strict_q τ -> f_abs τ ≲ₛ strictify τ.[σ/].
Proof. intros. econstructor. by eapply (strict_q_f_abs_n 1). eapply f_m_inst. Qed.

Lemma s_m_inst_n : forall s τ, strict_q τ -> f_abs_n (size s) τ ≲ₛ strictify (τ.[f_psubn 0 s]).
Proof. intros. econstructor; eauto using strict_q_f_abs_n, f_m_inst_n. Qed.

Lemma s_m_ren : forall ξ τ σ, τ ≲ₛ σ -> τ.[ren ξ] ≲ₛ σ.[ren ξ].
Proof.
  induction 1; eauto using s_m_trans.
  rewrite strictify_ren. econstructor; eauto using strict_q_ren, f_m_ren.
Qed.

Lemma s_m_weak_r : forall τ, strict_q τ -> τ ≲ₛ f_abs τ.[ren(+1)].
Proof. intros. eapply s_m_sub_; eauto. by eapply (strict_q_f_abs_n 1), strict_q_ren. eapply f_m_weak_r. Qed.

Lemma s_m_weak_l : forall τ, strict_q τ -> f_abs τ.[ren(+1)] ≲ₛ τ.
Proof. intros. eapply s_m_sub_; eauto. by eapply (strict_q_f_abs_n 1), strict_q_ren. eapply f_m_weak_l. Qed.

Lemma s_m_cong_n : forall n τ σ, τ ≲ₛ σ -> f_abs_n n τ ≲ₛ f_abs_n n σ.
Proof.
  induction 1; eauto using s_m_trans.
  rewrite -f_abs_n_strictify.
  econstructor; eauto using strict_q_f_abs_n, f_m_cong_n.
Qed.

Lemma s_m_dehead : forall τ, strict_q τ -> τ.[ren (+size_head τ)] ≲ₛ (τ °).
Proof. intros. eapply s_m_sub_; eauto using strict_q_ren, strict_q_strict, strict_q_dehead, f_m_dehead. Qed.

Lemma s_m_cong : forall τ σ, τ ≲ₛ σ -> f_abs τ ≲ₛ f_abs σ.
Proof. exact: (s_m_cong_n 1). Qed.

Lemma s_m_cong_sub : forall τ σ σ' n, σ ≲ₘ σ' -> (f_abs_n (size τ) σ) ≲ₘ (f_abs_n n (σ'.[f_psubn n τ])).
Proof.
  intros. simplify using f_mitchell.
  rewrite f_abs_n_up !f_abs_n_merge.
  asimpl.
  rewrite f_psub_merge (addnC n).
  eapply f_mitchell_mk; eauto.
  by rewrite size_cat !size_map addnC.
Qed.

Lemma upn_merge {term : Type} {Ids_term : Ids term} {Rename_term : Rename term} : forall m n (s : var -> term), upn m (upn n s) = upn (m + n) s.
Proof. elim=> //=. intros. rewrite -fold_upn_up fold_up_upn. rw. f_equal. lia. Qed.

Lemma s_m_strictify : forall σ σ', σ ≲ₘ σ' ->  strictify σ ≲ₛ strictify σ'.
Proof.
  intros. simplify using f_mitchell. rename σ0 into σ.
  rewrite !f_abs_n_strictify.
  rewrite -(f_head_decomp (strictify σ)).
  rewrite -{3}(f_head_decomp (σ)).
  rewrite f_abs_n_up f_abs_n_strictify.
  rewrite -strictify_strictify_subst.
  rewrite -(f_head_decomp (strictify (σ °))).
  rewrite f_abs_n_up.
  have ->: forall σ, strictify (σ °) ° = (strictify σ °). elim=> //=; crush.
  rewrite -!f_abs_n_strictify.
  econstructor. eapply strict_q_f_abs_n, strict_q_f_abs_n. eapply strict_q_strict, strict_q_dehead. eapply strictify_strict_q.
  rewrite upn_merge.
  rewrite !f_abs_n_merge -addnA (addnC (size_head (strictify _))) -!strictify_size_head.
  rewrite -!f_abs_n_merge. rewrite -f_abs_n_up. econstructor.
Qed.

Lemma s_m_subst : forall σ σ' s, σ ≲ₛ σ' -> strictify σ.[s] ≲ₛ strictify σ'.[s].
Proof.
  induction 1.
  - revert_top=> /(f_m_subst s)/s_m_strictify.
    by rewrite strictify_strictify_subst.
  - econstructor 2; eauto.
Qed.

Lemma size_head_subst : forall σ s, size_head σ <= size_head σ.[s].
Proof. elim=> //=; crush. Qed.

Inductive f_fmitchell : f_ty -> f_ty -> Type :=
  | f_fm_sub {n τ σ} : size_head σ = 0 -> f_fmitchell (f_abs_n (size τ) σ) (f_abs_n n σ.[f_psubn n τ]).

Lemma f_abs_n_inj : forall n σ τ, f_abs_n n σ = f_abs_n n τ -> σ = τ.
Proof. elim=> //=; crush. Qed.

Lemma f_fmitchell_mk : forall τ n σ  m σ₁ σ₂, m = size_head σ₁ -> m = size τ -> σ₁ = (f_abs_n m σ) -> σ₂ = (f_abs_n n (σ.[f_psubn n τ])) -> f_fmitchell σ₁ σ₂.
Proof.
  intros. rw. rw. rw. econstructor. subst. do 2 revert_top.
  rewrite -(f_head_decomp σ₁).
  rewrite f_abs_n_size_head dehead_size_head addn0.
  move/f_abs_n_inj=> <- _. eapply dehead_size_head.
Qed.

Lemma m_to_f : forall σ σ', σ ≲ₘ σ' -> f_fmitchell σ σ'.
Proof.
  intros. simplify using f_mitchell.
  rename σ0 into σ.
  rewrite -(f_head_decomp σ).
  rewrite f_abs_n_up. rewrite !f_abs_n_merge.
  eapply (f_fmitchell_mk (τ:=(rev (fin_id_sub (size_head σ)))..[upn (size_head σ) (f_psubn n τ)] ++ τ..[ren(+(size_head σ))])(n:=(size_head σ) + n)); eauto.
  by rewrite f_abs_n_size_head dehead_size_head addn0 size_cat !size_map size_rev size_fin_id_sub addnC.
  by rewrite f_abs_n_size_head dehead_size_head addn0.
  by rewrite -f_psub_merge -subst_comp f_psub_id addnC.
Qed.

Lemma f_to_m : forall σ σ', f_fmitchell σ σ' -> σ ≲ₘ σ'.
Proof. intros. simplify using f_fmitchell. econstructor. Qed.

Inductive f_imitchell : f_ty -> f_ty -> Type :=
  | f_im_sub {n τ σ} : f_imitchell (f_abs_n (size τ) σ) (f_abs_n n σ.[upn (size τ) (ren(+n)) >> f_isub ids τ]).

Inductive f_fimitchell : f_ty -> f_ty -> Type :=
  | f_fim_sub {n τ σ} : size_head σ = 0 ->  f_fimitchell (f_abs_n (size τ) σ) (f_abs_n n σ.[upn (size τ) (ren(+n)) >> f_isub ids τ]).

Lemma i_to_m : forall σ σ', f_imitchell σ σ' -> σ ≲ₘ σ'.
Proof. intros. simplify using f_imitchell. rewrite f_isub_psub. rewrite -(size_rev τ). econstructor. Qed.

Lemma m_to_i : forall σ σ', σ ≲ₘ σ' -> f_imitchell σ σ' .
Proof. intros. simplify using f_mitchell. rewrite f_psub_isub. rewrite -(size_rev τ). econstructor. Qed.

Lemma f_to_fi : forall σ σ', f_fmitchell σ σ' -> f_fimitchell σ σ'.
Proof. intros. simplify using f_fmitchell. rewrite f_psub_isub. rewrite -(size_rev τ). econstructor. done. Qed.

Lemma fi_to_f : forall σ σ', f_fimitchell σ σ' -> f_fmitchell σ σ'.
Proof. intros. simplify using f_fimitchell. rewrite f_isub_psub. rewrite -(size_rev τ). econstructor. done. Qed.

Lemma isubsr_subst : forall τ σ σ', f_isubr τ σ σ' -> forall s, f_isubr τ..[s] σ.[s] σ'.[s].
Proof. induction 1. econstructor. simpl. econstructor. inst. by asimpl in *. Qed.

(* Inductive f_mitchell : f_ty -> f_ty -> Type := *)
(*   | f_fim_sub {n τ σ} : f_mitchell f_abs_n n (f_abs_n (size τ) σ).[ren(+n)] (f_abs_n n σ.[f_isub ids τ]). *)
(* And then, *)
(* we say something like n = 0 *)



(* Inductive f_fmitchell : f_ty -> f_ty -> Type := *)
(*   | f_fm_sub {n τ σ} : size_head σ = 0 -> f_fmitchell (f_abs_n (size τ) σ) (f_abs_n 0 σ.[f_psubn n τ]). *)


(* Reserved Notation "τ ∼ₛ σ" (at level 20). *)

(* Inductive s_instance : f_ty -> f_ty -> Type := *)
(*   | s_i_sub   {τ σ σ'} : strict_q σ -> f_isubr τ σ σ' -> size τ = size_head σ -> σ ∼ₛ strictify σ' *)
(*   | s_i_trans {τ σ ρ}  : τ ∼ₛ σ -> σ ∼ₛ ρ -> τ ∼ₛ ρ *)
(* where "τ ∼ₛ σ" := (s_instance τ σ). *)

(* Okay, there are "two things", the fact that we need to fully substitute all the binders *)
(*                               the fact that we need to not introduce new binders *)

(* Lemma s_i_s_m : forall σ σ', size_head σ' = 0 -> σ ≲ₛ σ' -> σ ∼ₛ σ'. *)
(* Proof. *)
(*   induction 2; intros. *)
(*   - simplify using f_mitchell. *)
(*     revert H. rewrite f_abs_n_strictify f_abs_n_size_head. destruct n; immediate. rewrite add0n=> H. *)
(*     econstructor. eauto. *)
(*     bind (@f_isubr_psub (rev τ) σ0 (ren(+0))) noeqn. *)
(*     asimpl. rewrite size_rev revK. eauto. *)
(*     case E: (size_head σ0 == 0). *)
(*     - rewrite size_rev f_abs_n_size_head. revert_top=> /eqP ->. by rewrite addn0. *)
(*     - exfalso. revert_top=> /eqP ?. use_hypothesis. *)
(*       revert_top. *)
(*       rewrite strictify_size_head=> H. *)
(*       have: size_head σ0.[f_psubn 0 τ] = 0. lia. *)
(*       have: size_head σ0 <= size_head σ0.[f_psubn 0 τ]. eapply size_head_subst. *)
(*       lia. *)
(*   -  econstructor; eauto. ; use_hypothesis; eauto. *)




(* Trans, ren, strictify, subst, dehead *)


(******************************************************************************)
(* TODO Strict by Construction *)

Inductive s_ty : Type :=
  | s_var : var -> s_ty
  | s_arr : qs_ty -> s_ty -> s_ty
with qs_ty : Type :=
  | qs_s   : s_ty -> qs_ty
  | qs_abs : {bind qs_ty} -> qs_ty
.

Fixpoint qs_s_abs_n (n : nat) (τ : s_ty): qs_ty :=
  match n with
  | O => qs_s τ
  | S n => qs_abs (qs_s_abs_n n τ)
  end.

Fixpoint qs_abs_n (n : nat) (φ : qs_ty): qs_ty :=
  match n with
  | O => φ
  | S n => qs_abs (qs_abs_n n φ)
  end.

Fixpoint size_qs (φ : qs_ty): nat :=
  match φ with
  | qs_s _ => 0
  | qs_abs φ => 1 + size_qs φ
  end.

Global Instance Ids_s_ty  : Ids s_ty  := s_var.
Global Instance Ids_qs_ty : Ids qs_ty := s_var >>> qs_s.

Fixpoint rename_s_ty (ξ : var -> var) (τ : s_ty): s_ty :=
  match τ with
  | s_var x => s_var (ξ x)
  | s_arr φ τ => s_arr (rename_qs_ty ξ φ) (rename_s_ty ξ τ)
  end
with rename_qs_ty (ξ : var -> var) (φ : qs_ty): qs_ty :=
  match φ with
  | qs_s τ => qs_s (rename_s_ty ξ τ)
  | qs_abs φ => qs_abs (rename_qs_ty (upren ξ) φ)
  end.

Global Instance Rename_s_ty  : Rename s_ty  := rename_s_ty.
Global Instance Rename_qs_ty : Rename qs_ty := rename_qs_ty.

Fixpoint qs_dehead (φ : qs_ty): s_ty :=
  match φ with
  | qs_s τ   => τ
  | qs_abs φ => qs_dehead φ
  end.

Fixpoint qs_strictify (τ : f_ty): qs_ty :=
  match τ with
  | f_var x => qs_s (s_var x)
  | f_arr τ σ =>
      let τ' := qs_strictify τ in
      let σ' := qs_strictify σ in
      let n  := size_qs σ' in
      qs_s_abs_n n (s_arr (rename (+n) τ') (qs_dehead σ'))
  | f_abs τ => qs_abs (qs_strictify τ)
  end.

Fixpoint s_inj (τ : s_ty): f_ty :=
  match τ with
  | s_var x => f_var x
  | s_arr φ τ => f_arr (qs_inj φ) (s_inj τ)
  end
with qs_inj (φ : qs_ty): f_ty :=
  match φ with
  | qs_s τ => s_inj τ
  | qs_abs φ => f_abs (qs_inj φ)
  end.

Lemma qs_inj_s_n : forall n τ, qs_inj (qs_s_abs_n n τ) = f_abs_n n (s_inj τ).
Proof. elim=> //=; crush. Qed.

Lemma qs_inj_n   : forall n φ, qs_inj (qs_abs_n n φ)   = f_abs_n n (qs_inj φ).
Proof. elim=> //=; crush. Qed.

Lemma qs_size_head_inj : forall φ, size_qs φ = size_head (qs_inj φ).
Proof. elim=> //=; crush; revert_top; case; obvious. Qed.

Lemma qs_inj_ren : forall φ ξ, qs_inj (rename ξ φ) = rename ξ (qs_inj φ)
with  s_inj_ren  : forall τ ξ, s_inj  (rename ξ τ) = rename ξ (s_inj τ).
Proof. elim=> //=; crush. elim=> //=; crush. Qed.

Fixpoint s_qs_subst (s : var -> qs_ty) (τ : s_ty): qs_ty :=
  match τ with
  | s_var x   => s x
  | s_arr φ σ =>
      let φ' := qs_qs_subst s φ in
      let σ' := s_qs_subst  s σ in
      let n  := size_qs σ' in
      qs_s_abs_n n (s_arr (rename (+n) φ') (qs_dehead σ'))
  end
with qs_qs_subst  (s : var -> qs_ty) (φ : qs_ty): qs_ty :=
  match φ with
  | qs_s τ   => s_qs_subst s τ
  | qs_abs φ => qs_abs (qs_qs_subst (up s) φ)
  end.

Definition s_s_subst (s : var -> qs_ty) (τ : s_ty): s_ty :=
  qs_dehead (s_qs_subst s τ).

Definition s_subst (s : var -> s_ty) (τ : s_ty): s_ty :=
  s_s_subst (s >>> qs_s) τ.

Global Instance HSubst_s_ty : HSubst qs_ty s_ty := s_s_subst.
Global Instance Subst_qs_ty : Subst  qs_ty      := qs_qs_subst.
Global Instance Subst_s_ty  : Subst   s_ty      := s_subst.

(*
Lemma qs_inj_strictify : forall τ, qs_inj (qs_strictify τ) = strictify τ.
Proof. (* TODO *) Admitted.

Lemma qs_strict_q_inj  : forall τ, strict_q (qs_inj τ).
Proof. (* TODO *) Admitted.
*)

