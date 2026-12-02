From Coq Require Import ssreflect Program.Equality Wellfounded.
From mathcomp Require Import ssreflect ssrbool eqtype ssrnat seq zify.
From Autosubst Require Import Autosubst.
From HB Require Import structures.
From FSN Require Import generic order autosubst_ssr.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Inductive f_ty : Type :=
  | f_var : var -> f_ty
  | f_abs : {bind f_ty} -> f_ty
  | f_arr : f_ty -> f_ty -> f_ty
.

Global Instance Ids_f_ty : Ids f_ty. derive. Defined.
Global Instance Rename_f_ty : Rename f_ty. derive. Defined.
Global Instance Subst_f_ty : Subst f_ty. derive. Defined.

Global Instance SubstLemmas_f_ty : SubstLemmas f_ty. derive. Qed.

Fixpoint eq_f_ty t u : bool :=
  match t, u with
  | f_var x, f_var y => x == y
  | f_arr t1 t2, f_arr u1 u2 => (eq_f_ty t1 u1) && (eq_f_ty t2 u2)
  | f_abs t, f_abs u => eq_f_ty t u
  | _, _ => false
  end.

Lemma eq_f_tyP : Equality.axiom eq_f_ty.
Proof.
  move=> t. induction t; destruct y=> //=; try econstructor; immediate.
  case_eqp; econstructor; immediate.
  case E: (eq_f_ty _ _); econstructor. f_equal. apply/IHt. done. case. apply/IHt. immediate.
  apply/iffP. apply/andP. by case=> /IHt1 -> /IHt2 ->. by case=> /IHt1 ? /IHt2 ?.
Qed.

HB.instance Definition _ := hasDecEq.Build f_ty eq_f_tyP.

Fixpoint size_f_ty (τ : f_ty): nat :=
  match τ with
  | f_var _   => 1
  | f_arr τ σ => 1 + (size_f_ty τ) + (size_f_ty σ)
  | f_abs τ   => 1 + (size_f_ty τ)
  end.

Definition f_ty_size_leq : f_ty -> f_ty -> Prop := Wf_nat.ltof f_ty size_f_ty.

Lemma f_ty_size_wf : well_founded f_ty_size_leq.
Proof. exact: Wf_nat.well_founded_ltof. Qed.

Lemma f_ty_size_wf_ind : forall P : f_ty -> Prop, (forall x, (forall y, f_ty_size_leq y x -> P y) -> P x) -> forall a, P a.
Proof. exact: (well_founded_ind f_ty_size_wf). Qed.

Lemma f_ty_size_wf_rec : forall P : f_ty -> Type, (forall x, (forall y, f_ty_size_leq y x -> P y) -> P x) -> forall a, P a.
Proof. exact: (well_founded_induction_type f_ty_size_wf). Qed.

(* The 'head' of a type is the outer list of universal quantifications.
 *
 * - f_headed is a functional relation: f_headed (∀...∀. τ) τ
 * - dehead is the function computing f_headed
 * - f_abs_n n introduces n abstractions, meaning f_headed (f_abs_n n τ) τ
 *)

Inductive f_headed : f_ty -> f_ty -> Prop :=
  | f_headed_var {x}   : f_headed (f_var x)   (f_var x)
  | f_headed_arr {τ σ} : f_headed (f_arr τ σ) (f_arr τ σ)
  | f_headed_abs {τ σ} : f_headed τ σ -> f_headed (f_abs τ) σ.

Fixpoint dehead (t : f_ty): f_ty :=
  match t with
  | f_abs t => dehead t
  | x => x
  end.

Notation "τ °" := (dehead τ) (at level 81, left associativity).

Lemma f_headed_dehead : forall τ, f_headed τ (τ °).
Proof. elim=> //=; by econstructor. Qed.

Lemma dehead_f_headed : forall τ σ, f_headed τ σ -> τ° = σ.
Proof. induction 1; eauto. Qed.

Fixpoint size_head (t : f_ty): nat :=
  match t with
  | f_abs t => S (size_head t)
  | x => 0
  end.

Fixpoint f_abs_n (n : nat) (t : f_ty): f_ty :=
  match n with
  | O => t
  | S n => f_abs (f_abs_n n t)
  end.

Lemma f_headed_ren : forall τ σ ξ, f_headed τ σ -> f_headed (τ.[ren ξ]) (σ.[ren (iterate upren (size_head τ) ξ)]).
Proof.
  move=> τ σ ξ H. elim: H ξ; econstructor; asimpl. rewrite iterate_Sr. asimpl. eauto.
Qed.

Lemma dehead_idem : forall τ, (τ ° °) = (τ °).
Proof. elim=> //=. Qed.

Lemma dehead_ren : forall ξ τ , (τ°).[ren (iterate upren (size_head τ) ξ)] = (τ.[ren ξ] °).
Proof.
  move=> ξ τ. elim: τ ξ=> //= *; asimpl; rewrite iterate_Sr. by rw.
Qed.

Lemma f_headed_dehead_refl : forall τ, f_headed (τ °) (τ °).
Proof. elim=> //=; constructor. Qed.

Lemma f_headed_n : forall n τ, f_headed (f_abs_n n (τ °)) (τ °).
Proof. elim=> //=. apply f_headed_dehead_refl. by econstructor. Qed.

Lemma dehead_n : forall n τ, (f_abs_n n τ)° = (τ°).
Proof. elim=> //=. Qed.

Lemma dehead_size_head : forall τ, size_head (τ °) = 0.
Proof. elim=> //=. Qed.

Lemma size_head_dehead : forall {τ}, size_head τ = 0 -> τ ° = τ.
Proof. elim=> //=; crush. Qed.

Lemma f_head_decomp : forall τ, f_abs_n (size_head τ) (τ °) = τ.
Proof.  elim=> //= *; by f_equal. Qed.

Lemma f_abs_n_size_head : forall n τ, size_head (f_abs_n n τ) = n + size_head τ.
Proof. elim=> //=; crush. Qed.

Lemma size_f_abs_n : forall n τ, size_f_ty (f_abs_n n τ) = n + (size_f_ty τ).
Proof. elim; crush. Qed.

Lemma size_dehead : forall τ, size_head τ + size_f_ty (τ °) = size_f_ty τ.
Proof. intros. by rewrite -{3}(f_head_decomp τ) size_f_abs_n. Qed.

Lemma size_dehead_leq : forall τ, size_f_ty (τ °) <= size_f_ty τ.
Proof. intros. rewrite -(size_dehead τ). lia. Qed.

Lemma size_head_ren : forall τ ξ, size_head τ.[ren ξ] = size_head τ.
Proof. elim=> //= *; asimpl; crush. Qed.

Lemma f_abs_n_r : forall n τ, f_abs_n n.+1 τ = f_abs_n n (f_abs τ).
Proof. elim; crush. Qed.

Lemma f_abs_n_merge : forall n m τ, f_abs_n n (f_abs_n m τ) = f_abs_n (n + m) τ.
Proof. elim=> //=; crush. Qed.

Lemma f_abs_n_up : forall n τ s, (f_abs_n n τ).[s] = (f_abs_n n τ.[upn n s]).
Proof. elim=> //= *. rw. by asimpl. Qed.

Lemma f_abs_n_upren : forall n τ ξ, (f_abs_n n τ).[ren ξ] = (f_abs_n n τ.[ren (iterate upren n ξ)]).
Proof. elim=> //= *. rewrite iterate_Sr. asimpl. rw. by asimpl. Qed.

(* Parallel and iterated substitutions. *)

Definition f_psub  (s : var -> f_ty) : seq f_ty -> var -> f_ty := foldr (fun t s => t .: s) s.
Definition f_psubn (n : nat) : seq f_ty -> var -> f_ty := f_psub (ren(+n)).

Fixpoint f_isub (s : var -> f_ty) (τ : seq f_ty): var -> f_ty :=
  match τ with
  | [::]  => s
  | τ::τs => upn (size τs) (τ .: ids) >> f_isub s τs
  end.

Definition f_isubn (n : nat) : seq f_ty -> var -> f_ty := f_isub (ren(+n)).

Fixpoint f_isub_dehead (s : var -> f_ty) (n : nat): var -> f_ty :=
  match n with
  | O  => s
  | S n => upn n (ids 0 .: ids) >> f_isub_dehead s n
  end.

(* Functional relation performing substitution of f_isub *)
Inductive f_isubr : seq f_ty -> f_ty -> f_ty -> Type :=
  | f_isubr_base σ        : f_isubr [::] σ σ
  | f_isubr_step τ τs σ ρ : f_isubr τs σ.[τ/] ρ -> f_isubr (τ::τs) (f_abs σ) ρ.

Lemma f_isubr_functional : forall τ σ ρ₁ ρ₂, f_isubr τ σ ρ₁ -> f_isubr τ σ ρ₂ -> ρ₁ = ρ₂.
Proof. elim=> //=; intros; simplify using f_isubr; [| revert_top]; simplify using f_isubr; eauto. Qed.

Lemma f_isubr_isub : forall τ σ s, f_isubr τ (f_abs_n (size τ) σ.[s]) σ.[s >> f_isub ids τ].
Proof.
  elim=> //=; intros; asimpl; econstructor.
  rewrite !f_abs_n_up subst_comp.
  bind (X σ (s >> upn (size l) (a .: ids))) noeqn.
  autosubst.
Qed.

Lemma f_isubr_psub : forall τ σ s, f_isubr τ (f_abs_n (size τ) σ).[s] σ.[f_psub s (rev τ)].
Proof. unfold f_psub. elim=> //=; intros; econstructor; asimpl; rewrite rev_cons foldr_rcons; eauto. Qed.

Lemma f_isub_psub : forall τ σ s, σ.[upn (size τ) s >> f_isub ids τ] = σ.[f_psub s (rev τ)].
Proof. intros. eapply f_isubr_functional. eapply f_isubr_isub. rewrite -f_abs_n_up. eapply f_isubr_psub. Qed.

Lemma f_psub_isub : forall τ σ s, σ.[f_psub s τ] = σ.[upn (size τ) s >> f_isub ids (rev τ)].
Proof. intros. by rewrite -size_rev f_isub_psub revK. Qed.

Lemma f_psub_subst : forall τ n s, f_psubn n τ >> upn n s = upn (size τ) s >> f_psubn n τ..[upn n s].
Proof. elim; intros. induction n. by asimpl. asimpl in *. rw. by asimpl. asimpl. rw. done. Qed.

Lemma f_psub_merge : forall τ τ' n m,
                     f_psubn n τ >> upn n (f_psubn m τ')
                   = f_psubn (n + m) (τ..[upn n (f_psubn m τ')] ++ τ'..[ren(+n)]).
Proof.
  elim; intros; asimpl.
  - induction τ'; asimpl. induction n; asimpl in *. done. crw. autosubst. crw-. induction n; asimpl. done. rw. autosubst.
  - by rw.
Qed.

Lemma map_const {A B}: forall (f : A -> B) x, (forall a, f a = x) -> forall ls rs, size ls = size rs -> map f ls = map f rs.
Proof. induction ls; destruct rs; immediate. case=> *. repeat rw. rewriter. Qed.

Definition fin_id_sub : nat -> seq f_ty := fun n => rev (mkseq (fun n => ids n) n).

Lemma fin_idS : forall n, fin_id_sub n.+1 = ids n :: fin_id_sub n.
Proof. intros. by rewrite /fin_id_sub mkseqS rev_rcons. Qed.

Lemma size_fin_id_sub : forall n, size (fin_id_sub n) = n.
Proof. intros. rewrite size_rev. eapply size_mkseq. Qed.

Lemma f_isub_id_psub : forall n σ s, f_isubr (fin_id_sub n) (f_abs_n n σ).[s] σ.[f_psub s (rev (fin_id_sub n))].
Proof. intros. bind (@f_isubr_psub (fin_id_sub n) σ s) noeqn. by rewrite size_fin_id_sub. Qed.

Lemma f_isub_id_isub : forall n σ s, f_isubr (fin_id_sub n) (f_abs_n n σ.[s]) σ.[s >> f_isub ids (fin_id_sub n)].
Proof. intros. bind (@f_isubr_isub (fin_id_sub n) σ s) noeqn. by rewrite size_fin_id_sub. Qed.

Lemma f_isubr_id : forall n σ, f_isubr (fin_id_sub n) (f_abs_n n σ).[ren(+n)] σ.
Proof. elim; intros. asimpl; econstructor. rewrite fin_idS /=; econstructor; autosubst. Qed.

Lemma f_psub_id : forall n σ, σ.[f_psubn n (rev (fin_id_sub n))] = σ.
Proof.
  intros. symmetry. eapply f_isubr_functional. eapply (f_isubr_id n).
  bind (f_isubr_psub (fin_id_sub n) σ (ren(+n))) noeqn.
  by rewrite size_fin_id_sub.
Qed.

Lemma f_isub_id : forall n σ, σ.[upn n (ren(+n)) >> f_isub ids (fin_id_sub n)] = σ.
Proof. intros. rewrite -{1}(size_fin_id_sub n) f_isub_psub. eapply f_psub_id. Qed.

(* Mitchell [1988] defines containment via the singular sub rule:
 *   ∀ α̅. σ ⊆ ∀ β̅. σ[α̅ ≔ τ̅], where β̅ ∉ FV(∀ α̅. σ)
 *
 * This does not imply the arrow rule or distrib.
 * Therefore, we have two relations, one with and one without these.
 *
 * The structure of (anti-)unification lattice is on the former.
 *)

(* Mitchell *)
Reserved Notation "τ ≲ₘ σ" (at level 20).
Reserved Notation "τ ≲ᵢ σ" (at level 20).

(* Containment *)
Reserved Notation "τ ⊂ σ" (at level 20).
Reserved Notation "τ ⊆ σ" (at level 20).

Inductive f_mitchell : f_ty -> f_ty -> Type :=
  | f_m_sub {τ σ n} : (f_abs_n (size τ) σ) ≲ₘ (f_abs_n n (σ.[f_psubn n τ]))
where "τ ≲ₘ σ" := (f_mitchell τ σ).

Definition f_mitchell_mk : forall τ σ n m σ₁ σ₂, m = size τ -> σ₁ = (f_abs_n m σ) -> σ₂ = (f_abs_n n (σ.[f_psubn n τ])) -> σ₁ ≲ₘ σ₂.
Proof. intros. subst. econstructor. Qed.

Inductive f_strict_contain : f_ty -> f_ty -> Type :=
  | f_sc_arr     {τ₁ τ₂ σ₁ σ₂} : τ₂ ⊂ τ₁ -> σ₁ ⊂ σ₂ -> (f_arr τ₁ σ₁) ⊂ (f_arr τ₂ σ₂)
  | f_sc_distr   {τ σ}         : f_abs (f_arr τ σ) ⊂ f_arr (f_abs τ) (f_abs σ)
  | f_sc_cong    {τ σ}         : τ ⊂ σ -> (f_abs τ) ⊂ (f_abs σ)
  | f_sc_contain {τ σ}         : τ ≲ₘ σ -> τ ⊂ σ
where "τ ⊂ σ" := (f_strict_contain τ σ).

Notation "τ ⊆ σ" := (star f_strict_contain τ σ).

Definition f_equiv (τ σ : f_ty): Type := (τ ⊆ σ) * (σ ⊆ τ).
Notation "τ ≅ σ" := (f_equiv τ σ) (at level 20).

(******************************************************************************)
(* Lemmata *)

Lemma f_m_refl : forall τ, τ ≲ₘ τ.
Proof. intros. move: (@f_m_sub [::] τ 0). autosubst. Qed.

Lemma f_m_inst : forall σ τ, f_abs τ ≲ₘ τ.[σ/].
Proof. intros. move: (@f_m_sub [:: σ] τ 0). autosubst. Qed.

Lemma f_m_inst_n : forall s τ, f_abs_n (size s) τ ≲ₘ τ.[f_psubn 0 s].
Proof. intros. move: (@f_m_sub s τ 0). autosubst. Qed.

Lemma f_m_subst : forall s τ σ, τ ≲ₘ σ -> τ.[s] ≲ₘ σ.[s].
Proof.
  intros.
  simplify using f_mitchell.
  rewrite !f_abs_n_up subst_comp f_psub_subst -subst_comp.
  eapply (f_mitchell_mk (τ:=τ0..[upn n s])). by rewrite size_map. eauto. eauto.
Qed.

Lemma f_m_ren : forall ξ τ σ, τ ≲ₘ σ -> τ.[ren ξ] ≲ₘ σ.[ren ξ].
Proof. intros. by eapply f_m_subst. Qed.

Lemma f_m_weak_r : forall τ, τ ≲ₘ f_abs τ.[ren(+1)].
Proof. intros. move: (@f_m_sub [::] τ 1). autosubst. Qed.

Lemma f_m_weak_l : forall τ, f_abs τ.[ren(+1)] ≲ₘ τ.
Proof. intros. bind (@f_m_sub [:: ids 0] τ.[ren(+1)] 0) noeqn. autosubst. Qed.

Lemma f_m_dehead : forall τ, τ.[ren (+size_head τ)] ≲ₘ (τ °).
Proof.
  intros.
  rewrite -{1}(f_head_decomp τ.[ren (+size_head τ)]) size_head_ren -dehead_ren.
  bind (@f_m_sub (rev (fin_id_sub (size_head τ))) (τ °).[ren (iterate upren (size_head τ) (+size_head τ))] 0) noeqn.
  rewrite -f_isub_psub -up_upren_n_internal; try (intros; autosubst).
  rewrite subst_comp.
  asimpl.
  have -> : forall f g h, f >> (g >> h) = f >> g >> h. intros. autosubst.
  by rewrite size_fin_id_sub up_comp_n -{4}(size_fin_id_sub (size_head τ)) f_isub_psub f_psub_id size_rev size_fin_id_sub.
Qed.

Lemma f_m_cong : forall τ σ, τ ≲ₘ σ -> f_abs τ ≲ₘ f_abs σ.
Proof.
  intros. simplify using f_mitchell.
  rename τ0 into τ. rename σ0 into σ.
  have ->: f_abs (f_abs_n (size τ) σ) = (f_abs_n ((size τ).+1) σ). done.
  have ->: f_abs (f_abs_n n σ.[f_psubn n τ]) = (f_abs_n n.+1 σ.[f_psubn n τ ]). done.
  have: (f_abs_n (size (rcons τ (ids n))) σ) ≲ₘ (f_abs_n n.+1 (σ.[f_psubn n.+1 (rcons τ (ids n))])). econstructor.
  rewrite size_rcons.
  have E: forall τ n, f_psubn n.+1 (rcons τ (ids n)) = f_psubn n τ. elim=> //=; intros. asimpl. done. rw. done.
  rewrite E. done.
Qed.

Lemma f_m_cong_n : forall n τ σ, τ ≲ₘ σ -> f_abs_n n τ ≲ₘ f_abs_n n σ.
Proof. induction n=> //= *; eapply f_m_cong; eauto. Qed.

Lemma f_m_cong_sub : forall τ σ σ' n, σ ≲ₘ σ' -> (f_abs_n (size τ) σ) ≲ₘ (f_abs_n n (σ'.[f_psubn n τ])).
Proof.
  intros. simplify using f_mitchell.
  rewrite f_abs_n_up !f_abs_n_merge.
  asimpl.
  rewrite f_psub_merge (addnC n).
  eapply f_mitchell_mk; eauto.
  by rewrite size_cat !size_map addnC.
Qed.

Lemma f_m_trans : forall τ σ ρ, τ ≲ₘ σ -> σ ≲ₘ ρ -> τ ≲ₘ ρ.
Proof. Admitted.

Lemma f_sc_inj : forall τ σ, τ ≲ₘ σ -> τ ⊂ σ.
Proof. by econstructor. Qed.

Lemma f_c_inj : forall τ σ, τ ≲ₘ σ -> τ ⊆ σ.
Proof. intros. eapply star_sing. by econstructor. Qed.

Lemma f_sc_refl : forall τ, τ ⊂ τ.
Proof. intros. eapply f_sc_inj. eapply f_m_refl. Qed.

Lemma f_c_refl : forall τ, τ ⊆ τ.
Proof. intros. constructor. Qed.

Lemma f_c_trans : forall σ τ ρ, σ ⊆ τ -> τ ⊆ ρ -> σ ⊆ ρ.
Proof. eauto using star_concat. Qed.

Lemma f_sc_inst : forall σ τ, f_abs τ ⊂ τ.[σ/].
Proof. intros. eapply f_sc_inj. eapply f_m_inst. Qed.

Lemma f_c_inst : forall σ τ, f_abs τ ⊆ τ.[σ/].
Proof. intros. eapply f_c_inj. eapply f_m_inst. Qed.

Lemma f_sc_inst_n : forall σ τ, f_abs_n (size σ) τ ⊂ τ.[f_psubn 0 σ ].
Proof. intros. eapply f_sc_inj. eapply f_m_inst_n. Qed.

Lemma f_c_inst_n : forall σ τ, f_abs_n (size σ) τ ⊆ τ.[f_psubn 0 σ].
Proof. intros. eapply f_c_inj. eapply f_m_inst_n. Qed.

Lemma f_sc_subst : forall s τ σ, τ ⊂ σ -> τ.[s] ⊂ σ.[s].
Proof. move=> s τ σ H. elim: H s; asimpl; econstructor; eauto using f_m_subst. Qed.

Lemma f_c_subst : forall s τ σ, τ ⊆ σ -> τ.[s] ⊆ σ.[s].
Proof. induction 1; econstructor; eauto using f_c_refl, f_sc_subst. Qed.

Lemma f_sc_ren : forall ξ τ σ, τ ⊂ σ -> τ.[ξ] ⊂ σ.[ξ].
Proof. exact: f_sc_subst. Qed.

Lemma f_sc_weak_r : forall τ, τ ⊂ f_abs τ.[ren(+1)].
Proof. intros. eapply f_sc_inj. eapply f_m_weak_r. Qed.

Lemma f_c_weak_r : forall τ, τ ⊆ f_abs τ.[ren(+1)].
Proof. intros. eapply f_c_inj. eapply f_m_weak_r. Qed.

Lemma f_sc_weak_l : forall τ, f_abs τ.[ren(+1)] ⊂ τ.
Proof. intros. eapply f_sc_inj. eapply f_m_weak_l. Qed.

Lemma f_c_weak_l : forall τ, f_abs τ.[ren(+1)] ⊆ τ.
Proof. intros. eapply f_c_inj. eapply f_m_weak_l. Qed.

Lemma f_equiv_weak : forall τ, f_abs τ.[ren(+1)] ≅ τ.
Proof. econstructor; eauto using f_c_weak_l, f_c_weak_r. Qed.

Lemma f_c_cong : forall τ σ, τ ⊆ σ -> f_abs τ ⊆ f_abs σ.
Proof. induction 1; econstructor; eauto using f_sc_cong. Qed.

Lemma f_c_cong_n : forall n τ σ, τ ⊆ σ -> f_abs_n n τ ⊆ f_abs_n n σ.
Proof. elim; eauto using f_c_cong. Qed.

Lemma f_c_arr {τ₁ τ₂ σ₁ σ₂} : σ₁ ⊆ τ₁ -> τ₂ ⊆ σ₂ -> (f_arr τ₁ τ₂) ⊆ (f_arr σ₁ σ₂).
  intros.
  have H1: f_arr τ₁ τ₂ ⊆ f_arr τ₁ σ₂.
  eapply star_congr. intros. eapply f_sc_arr. eapply f_sc_refl. done. done.
  have H2: f_arr τ₁ σ₂ ⊆ f_arr σ₁ σ₂.
  eapply (star_cocongr (f:=fun x => f_arr x σ₂)). intros. eapply f_sc_arr. done. eapply f_sc_refl. done.
  eapply star_concat; eauto.
Qed.

Lemma f_c_distr : forall σ τ, f_abs (f_arr τ σ) ⊆ f_arr (f_abs τ) (f_abs σ).
Proof. intros. eapply star_sing. eapply f_sc_distr. Qed.

Lemma f_c_distr_n : forall n σ τ, f_abs_n n (f_arr τ σ) ⊆ f_arr (f_abs_n n τ) (f_abs_n n σ).
Proof.
  elim. econstructor.
  intros. rewrite !f_abs_n_r.
  eauto using f_c_trans, f_c_cong_n, f_c_distr.
Qed.

Lemma f_c_ldistr_l {σ τ} :
   (f_abs (f_arr σ.[ren(+1)] τ)) ⊆ (f_arr σ (f_abs τ)).
Proof.
  eapply star_step. eapply star_sing.
  eapply f_sc_distr. apply f_sc_arr. apply f_sc_weak_r.
  eapply f_sc_refl.
Qed.

Lemma f_c_ldistr_r {σ τ} :
   (f_arr σ (f_abs τ)) ⊆ (f_abs (f_arr σ.[ren(+1)] τ)).
Proof.
  eapply star_step. eapply star_sing.
  eapply f_sc_weak_r. eapply f_sc_cong. eapply f_sc_arr. eapply f_sc_refl.
  given (f_abs τ.[ren (0 .: (+2))] ⊂ τ.[ren (0 .: (+2))].[f_var 0/]) by (eapply f_sc_inst).
  autosubst.
Qed.

Lemma f_equiv_ldistr {τ σ} : f_arr σ (f_abs τ) ≅ f_abs (f_arr σ.[ren(+1)] τ).
Proof. constructor. exact: f_c_ldistr_r. exact: f_c_ldistr_l. Qed.

Lemma f_c_ldistr_n_r : forall n σ τ,
   (f_arr σ (f_abs_n n τ)) ⊆ (f_abs_n n (f_arr σ.[ren(+n)] τ)).
Proof.
  elim; intros.
  - asimpl. eapply f_c_refl.
  - rewrite !f_abs_n_r.
    eapply f_c_trans.
    use_hypothesis.
    eapply f_c_cong_n.
    bind (@f_c_ldistr_r σ.[ren (+n)] τ) noeqn.
    autosubst.
Qed.

Lemma f_c_ldistr_n_l : forall n σ τ,
   (f_abs_n n (f_arr σ.[ren(+n)] τ)) ⊆ (f_arr σ (f_abs_n n τ)).
Proof.
  elim; intros.
  - asimpl. eapply f_c_refl.
  - rewrite !f_abs_n_r.
    eapply f_c_trans.
    eapply f_c_cong_n.
    bind (@f_c_ldistr_l σ.[ren (+n)] τ) noeqn.
    asimpl. eauto. eauto.
Qed.

Lemma f_equiv_ldistr_n : forall n σ τ, (f_arr σ (f_abs_n n τ)) ≅ (f_abs_n n (f_arr σ.[ren(+n)] τ)).
Proof. constructor. exact: f_c_ldistr_n_r. exact: f_c_ldistr_n_l. Qed.






