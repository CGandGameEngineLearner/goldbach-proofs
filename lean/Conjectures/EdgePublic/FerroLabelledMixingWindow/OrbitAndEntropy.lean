import Conjectures.EdgePublic.FerroLabelledMixingWindow.HeatKernelAndLiggett

namespace FerroPermCmp

open Finset BigOperators

section SubspaceTrace

lemma HPermOp_eq_torusGen (l : ℕ) :
    HPermOp l = torusGen l (wordAction (Torus l) ((l + 3) ^ 3)) := by
  ext v w
  unfold HPermOp
  rw [torusGen_apply, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e _
  simp only [swapFormOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    actOp_apply, wordAction, Equiv.swap_inv]
  rfl

noncomputable def subTrace {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (t : ℝ) (W : Submodule ℝ (ESpace α)) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ W),
    inner ℝ ((stdOrthonormalBasis ℝ W i : W) : ESpace α)
      (heatOp l A t ((stdOrthonormalBasis ℝ W i : W) : ESpace α))

lemma sum_inner_onb_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ E) (b₂ : OrthonormalBasis ι₂ ℝ E)
    (T : E →ₗ[ℝ] E) :
    ∑ i : ι₁, inner ℝ (b₁ i) (T (b₁ i)) = ∑ j : ι₂, inner ℝ (b₂ j) (T (b₂ j)) := by
  have hexp : ∀ (b : OrthonormalBasis ι₁ ℝ E) (c : OrthonormalBasis ι₂ ℝ E),
      ∑ i : ι₁, inner ℝ (b i) (T (b i)) =
        ∑ i : ι₁, ∑ j : ι₂, inner ℝ (b i) (c j) * inner ℝ (c j) (T (b i)) := by
    intro b c
    apply Finset.sum_congr rfl; intro i _
    have hrepr : T (b i) = ∑ j : ι₂, inner ℝ (c j) (T (b i)) • c j := (c.sum_repr' (T (b i))).symm
    conv_lhs => rw [hrepr]
    rw [inner_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [inner_smul_right]; ring
  rw [hexp b₁ b₂, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  have hrepr2 : b₂ j = ∑ i : ι₁, inner ℝ (b₁ i) (b₂ j) • b₁ i := (b₁.sum_repr' (b₂ j)).symm
  have hstep : inner ℝ (b₂ j) (T (b₂ j)) =
      inner ℝ (b₂ j) (T (∑ i : ι₁, inner ℝ (b₁ i) (b₂ j) • b₁ i)) := by rw [← hrepr2]
  rw [hstep, map_sum, inner_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [map_smul, inner_smul_right]

lemma subTrace_eq_sum_onb {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (t : ℝ) (W : Submodule ℝ (ESpace α))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ W) :
    subTrace l A t W = ∑ i : ι, inner ℝ ((b i : W) : ESpace α) (heatOp l A t ((b i : W) : ESpace α)) := by
  let b0 := stdOrthonormalBasis ℝ W
  let TW : W →ₗ[ℝ] W :=
    { toFun := fun v => ∑ i, inner ℝ ((b0 i : W) : ESpace α) (heatOp l A t (v : ESpace α)) • b0 i
      map_add' := fun u v => by
        simp only [Submodule.coe_add, map_add, inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [SetLike.val_smul, map_smul, inner_smul_right, RingHom.id_apply, smul_smul,
          Finset.smul_sum] }
  have hTW : ∀ u v : W, inner ℝ u (TW v) = inner ℝ (u : ESpace α) (heatOp l A t (v : ESpace α)) := by
    intro u v
    have hu : u = ∑ i, inner ℝ (b0 i) u • b0 i := (b0.sum_repr' u).symm
    have hu_coe : (u : ESpace α) = ∑ i, inner ℝ (b0 i) u • ((b0 i : W) : ESpace α) := by
      have := congr_arg Subtype.val hu; simpa using this
    rw [hu_coe, sum_inner]
    dsimp only [TW, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [inner_smul_right (x := u), inner_smul_left (y := heatOp l A t (v : ESpace α)),
      conj_trivial, real_inner_comm u (b0 i)]
    ring
  unfold subTrace
  have h1 := sum_inner_onb_eq b0 b TW
  simp_rw [hTW] at h1
  exact h1

lemma subTrace_top {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (t : ℝ) :
    subTrace l A t ⊤ = ∑ ω : α, (heatOp l A t (deltaVec ω)).ofLp ω := by
  let f : α → (⊤ : Submodule ℝ (ESpace α)) := fun ω => ⟨deltaVec ω, trivial⟩
  have horth : Orthonormal ℝ f := by
    constructor
    · intro ω
      change ‖deltaVec ω‖ = 1
      have hsq : ‖deltaVec ω‖ ^ 2 = 1 := by
        rw [norm_sq_eq_sum, Finset.sum_eq_single ω]
        · simp [deltaVec_apply]
        · intro u _ hne; simp [deltaVec_apply, hne]
        · intro h; exact absurd (Finset.mem_univ ω) h
      nlinarith [norm_nonneg (deltaVec ω)]
    · intro ω₁ ω₂ hne
      change inner ℝ (deltaVec ω₁) (deltaVec ω₂) = 0
      rw [inner_eq_sum]
      apply Finset.sum_eq_zero; intro u _
      simp only [deltaVec_apply]
      by_cases h1 : u = ω₁
      · subst h1; simp [hne]
      · simp [h1]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    intro v _
    have hv_eq : v = ∑ ω : α, v.1.ofLp ω • f ω := by
      apply Subtype.ext; ext u
      rw [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single u]
      · simp [f, deltaVec_apply]
      · intro ω _ hne; simp [f, deltaVec_apply, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ u) h
    rw [hv_eq]
    exact Submodule.sum_mem _ fun ω _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self ω))
  let b : OrthonormalBasis α ℝ (⊤ : Submodule ℝ (ESpace α)) := OrthonormalBasis.mk horth hspan
  have hb : ∀ ω : α, b ω = f ω := fun ω => by
    dsimp only [b]; exact congr_fun (OrthonormalBasis.coe_mk horth hspan) ω
  rw [subTrace_eq_sum_onb l A t ⊤ b]
  apply Finset.sum_congr rfl; intro ω _
  have hbw : ((b ω : (⊤ : Submodule ℝ (ESpace α))) : ESpace α) = deltaVec ω :=
    congr_arg Subtype.val (hb ω)
  rw [hbw, inner_eq_sum, Finset.sum_eq_single ω]
  · simp [deltaVec_apply]
  · intro τ _ hne; simp [deltaVec_apply, hne]
  · intro h; exact absurd (Finset.mem_univ ω) h

lemma heatOp_inner_nonneg {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (t : ℝ) (v : ESpace α) :
    0 ≤ inner ℝ v (heatOp l A t v) := by
  let hS := torusGen_isSymmetric l A
  let b := hS.eigenvectorBasis rfl
  let μ := hS.eigenvalues rfl
  have h1 : inner ℝ v (heatOp l A t v) =
      ∑ i, Real.exp (-t * μ i) * (inner ℝ (b i) v) ^ 2 := by
    rw [heatOp_apply_eig, inner_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [inner_smul_right, real_inner_comm v (b i)]
    ring
  rw [h1]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

lemma torusGen_preserves_orth {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) {W : Submodule ℝ (ESpace α)}
    (hW : ∀ v ∈ W, torusGen l A v ∈ W) :
    ∀ v ∈ Wᗮ, torusGen l A v ∈ Wᗮ := by
  intro v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro w hw
  rw [← torusGen_isSymmetric l A w v]
  exact hv (torusGen l A w) (hW w hw)

lemma heatOp_preserves_of_torusGen {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) {W : Submodule ℝ (ESpace α)}
    (hW : ∀ v ∈ W, torusGen l A v ∈ W) (t : ℝ) :
    ∀ v ∈ W, heatOp l A t v ∈ W := by
  let TW : W →ₗ[ℝ] W := (torusGen l A).restrict (fun x hx => hW x hx)
  have hTW : TW.IsSymmetric := fun x y => torusGen_isSymmetric l A x.1 y.1
  let b := hTW.eigenvectorBasis rfl
  let μ := hTW.eigenvalues rfl
  intro v hv
  have hv_eq : v = ∑ i, inner ℝ (b i) ⟨v, hv⟩ • (b i : W).1 := by
    have h := congr_arg Subtype.val (b.sum_repr' ⟨v, hv⟩)
    simpa using h.symm
  rw [hv_eq, map_sum]
  apply Submodule.sum_mem; intro i _
  rw [map_smul]
  apply Submodule.smul_mem
  have heig : torusGen l A (b i : W).1 = μ i • (b i : W).1 :=
    congr_arg Subtype.val (hTW.apply_eigenvectorBasis rfl i)
  rw [heatOp_eigenvalue l A t (μ i) heig]
  exact Submodule.smul_mem W _ (b i).2

lemma subTrace_eq_sum_eig {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (t : ℝ) {W : Submodule ℝ (ESpace α)}
    (hW : ∀ v ∈ W, torusGen l A v ∈ W) :
    let TW : W →ₗ[ℝ] W := (torusGen l A).restrict (fun x hx => hW x hx)
    have hTW : TW.IsSymmetric := fun x y => torusGen_isSymmetric l A x.1 y.1
    subTrace l A t W = ∑ i, Real.exp (-t * hTW.eigenvalues rfl i) := by
  intro TW hTW
  let b := hTW.eigenvectorBasis rfl
  rw [subTrace_eq_sum_onb l A t W b]
  apply Finset.sum_congr rfl; intro i _
  have heig : torusGen l A (b i : W).1 = hTW.eigenvalues rfl i • (b i : W).1 :=
    congr_arg Subtype.val (hTW.apply_eigenvectorBasis rfl i)
  rw [heatOp_eigenvalue l A t (hTW.eigenvalues rfl i) heig, inner_smul_right]
  have hnorm : inner ℝ ((b i : W) : ESpace α) ((b i : W) : ESpace α) = 1 := by
    change inner ℝ (b i) (b i) = 1
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  rw [hnorm, mul_one]

lemma subTrace_add_orth {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (t : ℝ) (W : Submodule ℝ (ESpace α)) :
    subTrace l A t ⊤ = subTrace l A t W + subTrace l A t Wᗮ := by
  let b1 := stdOrthonormalBasis ℝ W
  let b2 := stdOrthonormalBasis ℝ Wᗮ
  let n1 := Module.finrank ℝ W
  let n2 := Module.finrank ℝ Wᗮ
  let f : Fin n1 ⊕ Fin n2 → (⊤ : Submodule ℝ (ESpace α)) :=
    Sum.elim (fun i => ⟨(b1 i : W).1, trivial⟩) (fun j => ⟨(b2 j : Wᗮ).1, trivial⟩)
  have horth : Orthonormal ℝ f := by
    constructor
    · rintro (i | j)
      · change ‖(b1 i : W)‖ = 1; exact b1.orthonormal.1 i
      · change ‖(b2 j : Wᗮ)‖ = 1; exact b2.orthonormal.1 j
    · rintro (i₁ | j₁) (i₂ | j₂) hne
      · change inner ℝ (b1 i₁) (b1 i₂) = 0
        exact b1.orthonormal.2 (fun h => hne (congr_arg Sum.inl h))
      · change inner ℝ (b1 i₁ : W).1 (b2 j₂ : Wᗮ).1 = 0
        exact Submodule.inner_right_of_mem_orthogonal (b1 i₁).2 (b2 j₂).2
      · change inner ℝ (b2 j₁ : Wᗮ).1 (b1 i₂ : W).1 = 0
        exact Submodule.inner_left_of_mem_orthogonal (b1 i₂).2 (b2 j₁).2
      · change inner ℝ (b2 j₁) (b2 j₂) = 0
        exact b2.orthonormal.2 (fun h => hne (congr_arg Sum.inr h))
  have hcard : Fintype.card (Fin n1 ⊕ Fin n2) = Module.finrank ℝ (⊤ : Submodule ℝ (ESpace α)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, finrank_top]
    exact Submodule.finrank_add_finrank_orthogonal W
  have hspan_top : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range f)) =
        Module.finrank ℝ (⊤ : Submodule ℝ (ESpace α)) := by
      rw [finrank_span_eq_card horth.linearIndependent, hcard]
    rw [Submodule.eq_top_of_finrank_eq hdim]
  let bTop : OrthonormalBasis (Fin n1 ⊕ Fin n2) ℝ (⊤ : Submodule ℝ (ESpace α)) :=
    OrthonormalBasis.mk horth hspan_top
  have hbTop : ∀ k, bTop k = f k := fun k => by
    dsimp only [bTop]; exact congr_fun (OrthonormalBasis.coe_mk horth hspan_top) k
  rw [subTrace_eq_sum_onb l A t ⊤ bTop, Fintype.sum_sum_type]
  have h1 : ∑ i : Fin n1, inner ℝ ((bTop (Sum.inl i) : (⊤ : Submodule ℝ (ESpace α))) : ESpace α)
      (heatOp l A t ((bTop (Sum.inl i) : (⊤ : Submodule ℝ (ESpace α))) : ESpace α)) =
      subTrace l A t W := by
    unfold subTrace
    apply Finset.sum_congr rfl; intro i _
    rw [hbTop (Sum.inl i)]; rfl
  have h2 : ∑ j : Fin n2, inner ℝ ((bTop (Sum.inr j) : (⊤ : Submodule ℝ (ESpace α))) : ESpace α)
      (heatOp l A t ((bTop (Sum.inr j) : (⊤ : Submodule ℝ (ESpace α))) : ESpace α)) =
      subTrace l A t Wᗮ := by
    unfold subTrace
    apply Finset.sum_congr rfl; intro j _
    rw [hbTop (Sum.inr j)]; rfl
  rw [h1, h2]

lemma subTrace_le_of_le {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (t : ℝ) {U V : Submodule ℝ (ESpace α)} (hUV : U ≤ V) :
    subTrace l A t U ≤ subTrace l A t V := by
  let U' : Submodule ℝ V := U.comap V.subtype
  let b1 := stdOrthonormalBasis ℝ U'
  let b2 := stdOrthonormalBasis ℝ U'ᗮ
  let n1 := Module.finrank ℝ U'
  let n2 := Module.finrank ℝ U'ᗮ
  let f : Fin n1 ⊕ Fin n2 → V := Sum.elim (fun i => (b1 i : U').1) (fun j => (b2 j : U'ᗮ).1)
  have horth : Orthonormal ℝ f := by
    constructor
    · rintro (i | j)
      · change ‖(b1 i : U')‖ = 1; exact b1.orthonormal.1 i
      · change ‖(b2 j : U'ᗮ)‖ = 1; exact b2.orthonormal.1 j
    · rintro (i₁ | j₁) (i₂ | j₂) hne
      · change inner ℝ (b1 i₁) (b1 i₂) = 0
        exact b1.orthonormal.2 (fun h => hne (congr_arg Sum.inl h))
      · change inner ℝ (b1 i₁ : U').1 (b2 j₂ : U'ᗮ).1 = 0
        exact Submodule.inner_right_of_mem_orthogonal (b1 i₁).2 (b2 j₂).2
      · change inner ℝ (b2 j₁ : U'ᗮ).1 (b1 i₂ : U').1 = 0
        exact Submodule.inner_left_of_mem_orthogonal (b1 i₂).2 (b2 j₁).2
      · change inner ℝ (b2 j₁) (b2 j₂) = 0
        exact b2.orthonormal.2 (fun h => hne (congr_arg Sum.inr h))
  have hcard : Fintype.card (Fin n1 ⊕ Fin n2) = Module.finrank ℝ V := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact Submodule.finrank_add_finrank_orthogonal U'
  have hspan_top : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range f)) = Module.finrank ℝ V := by
      rw [finrank_span_eq_card horth.linearIndependent, hcard]
    rw [Submodule.eq_top_of_finrank_eq hdim]
  let bV : OrthonormalBasis (Fin n1 ⊕ Fin n2) ℝ V := OrthonormalBasis.mk horth hspan_top
  have hbV : ∀ k, bV k = f k := fun k => by
    dsimp only [bV]; exact congr_fun (OrthonormalBasis.coe_mk horth hspan_top) k
  let eU : U' ≃ₗᵢ[ℝ] U :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hUV x.2⟩, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      norm_map' := fun _ => rfl }
  rw [subTrace_eq_sum_onb l A t U (b1.map eU), subTrace_eq_sum_onb l A t V bV, Fintype.sum_sum_type]
  have hleft : ∑ i : Fin n1, inner ℝ (((b1.map eU) i : U) : ESpace α)
      (heatOp l A t (((b1.map eU) i : U) : ESpace α)) =
      ∑ i : Fin n1, inner ℝ ((bV (Sum.inl i) : V) : ESpace α)
        (heatOp l A t ((bV (Sum.inl i) : V) : ESpace α)) := by
    apply Finset.sum_congr rfl; intro i _
    rw [hbV (Sum.inl i)]; rfl
  rw [hleft]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun (j : Fin n2) _ =>
    heatOp_inner_nonneg l A t ((bV (Sum.inr j) : V) : ESpace α))

lemma subTrace_weightSpace_Rsq_le (l : ℕ) (nu : Fin ((l + 3) ^ 3) → ℕ)
    (hsum : ∑ a : Fin ((l + 3) ^ 3), nu a = (l + 3) ^ 3) :
    let N : ℕ := (l + 3) ^ 3
    let z0 : Fin N := ⟨0, by positivity⟩
    let p : ℕ := N - nu z0
    subTrace l (wordAction (Torus l) N) (((l : ℝ) + 3) ^ 2) (WeightSpace (Torus l) N nu) ≤
      (multiCoeff nu z0 : ℝ) * (3000 : ℝ) ^ p := by
  intro N z0 p
  let S := Finset.univ.filter (fun w : Word (Torus l) N => colorCount w = nu)
  have hmem : ∀ w : S, deltaVec w.1 ∈ WeightSpace (Torus l) N nu := by
    intro w u hu
    simp only [deltaVec_apply]
    have hne : u ≠ w.1 := fun h => hu (h.symm ▸ (Finset.mem_filter.mp w.2).2)
    simp [hne]
  let f : S → WeightSpace (Torus l) N nu := fun w => ⟨deltaVec w.1, hmem w⟩
  have horth : Orthonormal ℝ f := by
    constructor
    · intro w
      change ‖deltaVec w.1‖ = 1
      have hsq : ‖deltaVec w.1‖ ^ 2 = 1 := by
        rw [norm_sq_eq_sum, Finset.sum_eq_single w.1]
        · simp [deltaVec_apply]
        · intro u _ hne; simp [deltaVec_apply, hne]
        · intro h; exact absurd (Finset.mem_univ w.1) h
      nlinarith [norm_nonneg (deltaVec w.1)]
    · intro w₁ w₂ hne
      change inner ℝ (deltaVec w₁.1) (deltaVec w₂.1) = 0
      rw [inner_eq_sum]
      apply Finset.sum_eq_zero; intro u _
      simp only [deltaVec_apply]
      by_cases h1 : u = w₁.1
      · subst h1
        have h2 : w₁.1 ≠ w₂.1 := fun h => hne (Subtype.ext h)
        simp [h2]
      · simp [h1]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    intro v _
    have hv_eq : v = ∑ w : S, v.1.ofLp w.1 • f w := by
      apply Subtype.ext; ext u
      rw [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply]
      by_cases hcc : colorCount u = nu
      · have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcc⟩
        rw [Finset.sum_eq_single (⟨u, huS⟩ : S)]
        · simp [f, deltaVec_apply]
        · intro w _ hne
          have hne' : u ≠ w.1 := fun h => hne (Subtype.ext h.symm)
          simp [f, deltaVec_apply, hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [v.2 u hcc]
        symm; apply Finset.sum_eq_zero; intro w _
        have hne' : u ≠ w.1 := fun h => hcc (h.symm ▸ (Finset.mem_filter.mp w.2).2)
        simp [f, deltaVec_apply, hne']
    rw [hv_eq]
    exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self w))
  let b : OrthonormalBasis S ℝ (WeightSpace (Torus l) N nu) := OrthonormalBasis.mk horth hspan
  have hb : ∀ w : S, b w = f w := fun w => by
    dsimp only [b]; exact congr_fun (OrthonormalBasis.coe_mk horth hspan) w
  rw [subTrace_eq_sum_onb l (wordAction (Torus l) N) (((l : ℝ) + 3) ^ 2) _ b]
  have hsum_eq : ∑ w : S, inner ℝ ((b w : WeightSpace (Torus l) N nu) : ESpace (Word (Torus l) N))
      (heatOp l (wordAction (Torus l) N) (((l : ℝ) + 3) ^ 2) ((b w : WeightSpace (Torus l) N nu) : ESpace (Word (Torus l) N))) =
      ∑ w ∈ S, (heatOp l (wordAction (Torus l) N) (((l : ℝ) + 3) ^ 2) (deltaVec w)).ofLp w := by
    rw [← Finset.sum_coe_sort S]
    apply Finset.sum_congr rfl; intro w _
    have hbw : ((b w : WeightSpace (Torus l) N nu) : ESpace (Word (Torus l) N)) = deltaVec w.1 :=
      congr_arg Subtype.val (hb w)
    rw [hbw, inner_eq_sum, Finset.sum_eq_single w.1]
    · simp [deltaVec_apply]
    · intro u _ hne; simp [deltaVec_apply, hne]
    · intro h; exact absurd (Finset.mem_univ w.1) h
  rw [hsum_eq]
  exact word_weight_trace_Rsq_le l nu hsum

end SubspaceTrace

section EntropyBound

private lemma sum_inv_sq_le_two (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 (n + 1), (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have hsplit : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Ico 1 (m + 1) := by simp
      have hstrong : ∀ r : ℕ, 1 ≤ r →
          ∑ k ∈ Finset.Ico 1 (r + 1), (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (r : ℝ) := by
        intro r hr
        induction r with
        | zero => omega
        | succ t iht =>
          by_cases ht : t = 0
          · subst ht; norm_num
          · have ht1 : 1 ≤ t := by omega
            have hsp : Finset.Ico 1 (t + 2) = insert (t + 1) (Finset.Ico 1 (t + 1)) := by
              ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp)]
            have hstep : (1 : ℝ) / (((t + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (t : ℝ) - 1 / ((t + 1 : ℕ) : ℝ) := by
              have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
              have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
              rw [div_sub_div _ _ ht_pos.ne' ht1_pos.ne']
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              push_cast; nlinarith
            linarith [iht ht1]
      have h := hstrong (m + 1) (by omega)
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      linarith [div_pos one_pos hpos]

lemma multiCoeff_entropy_le {N : ℕ} (nu : Fin N → ℕ) (z0 : Fin N)
    (hp : 1 ≤ ∑ a ∈ Finset.univ.erase z0, nu a) :
    let p : ℕ := ∑ a ∈ Finset.univ.erase z0, nu a
    Real.log (multiCoeff nu z0 : ℝ) ≤
      ∑ a ∈ (Finset.univ.erase z0).filter (fun a => 0 < nu a),
        (nu a : ℝ) * Real.log ((p : ℝ) / (nu a : ℝ)) := by
  intro p
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let q : Fin N → ℝ := fun a => (nu a : ℝ) / (p : ℝ)
  have hq_nn : ∀ a, 0 ≤ q a := fun a => div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hq_sum : ∑ a ∈ Finset.univ.erase z0, q a = 1 := by
    dsimp only [q]
    rw [← Finset.sum_div]
    have h1 : ∑ a ∈ Finset.univ.erase z0, (nu a : ℝ) = (p : ℝ) := by exact_mod_cast rfl
    rw [h1, div_self hp_pos.ne']
  let S := Finset.univ.filter (fun f : Fin p → Fin N =>
    ∀ a : Fin N, (Finset.univ.filter fun j : Fin p => f j = a).card = if a = z0 then 0 else nu a)
  have hS_card : S.card = multiCoeff nu z0 := by
    have hA_card : (Finset.univ : Finset (Fin p)).card = ∑ a ∈ Finset.univ.erase z0, nu a := by
      simp [p]
    let nu' : Fin N → ℕ := fun a => if a = z0 then 0 else nu a
    have hsum' : ∑ a : Fin N, nu' a = Fintype.card (Fin p) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      simp only [nu', ite_true, zero_add, Fintype.card_fin]
      have hcongr : ∑ a ∈ Finset.univ.erase z0, (if a = z0 then 0 else nu a) =
          ∑ a ∈ Finset.univ.erase z0, nu a :=
        Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_erase.mp ha).1]
      rw [hcongr]
    have hA_eq : Finset.univ.filter (fun w : Word (Fin p) N =>
        colorCount w = nu' ∧ Finset.univ.filter (fun j : Fin p => w j ≠ z0) = Finset.univ) = S := by
      ext f
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, nu']
      constructor
      · intro ⟨h1, _⟩ a; exact congr_fun h1 a
      · intro h
        refine ⟨funext h, ?_⟩
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro hj
        have h0 := h z0
        simp only [ite_true] at h0
        have hmem : j ∈ Finset.univ.filter (fun k : Fin p => f k = z0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        have hpos : 0 < (Finset.univ.filter fun k : Fin p => f k = z0).card :=
          Finset.card_pos.mpr ⟨j, hmem⟩
        omega
    have hm_eq : multiCoeff nu' z0 = multiCoeff nu z0 := by
      unfold multiCoeff
      have h1 : ∑ a ∈ Finset.univ.erase z0, nu' a = ∑ a ∈ Finset.univ.erase z0, nu a :=
        Finset.sum_congr rfl fun a ha => by simp [nu', (Finset.mem_erase.mp ha).1]
      have h2 : ∏ a ∈ Finset.univ.erase z0, (nu' a).factorial =
          ∏ a ∈ Finset.univ.erase z0, (nu a).factorial :=
        Finset.prod_congr rfl fun a ha => by simp [nu', (Finset.mem_erase.mp ha).1]
      rw [h1, h2]
    rw [← hA_eq, ← hm_eq]
    apply card_words_with_support nu' z0 Finset.univ _ hsum'
    rw [Finset.card_univ, Fintype.card_fin]
    have h1 : ∑ a ∈ Finset.univ.erase z0, nu' a = ∑ a ∈ Finset.univ.erase z0, nu a :=
      Finset.sum_congr rfl fun a ha => by simp [nu', (Finset.mem_erase.mp ha).1]
    rw [h1]
  have hprod_val : ∀ f ∈ S, ∏ j : Fin p, q (f j) = ∏ a ∈ Finset.univ.erase z0, (q a) ^ (nu a) := by
    intro f hf
    have hcnt := (Finset.mem_filter.mp hf).2
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.erase z0) (g := f)]
    · apply Finset.prod_congr rfl; intro a ha
      have hne : a ≠ z0 := (Finset.mem_erase.mp ha).1
      have hcongr : ∏ j ∈ Finset.univ.filter (fun j : Fin p => f j = a), q (f j) =
          ∏ _j ∈ Finset.univ.filter (fun j : Fin p => f j = a), q a :=
        Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      rw [hcongr, Finset.prod_const, hcnt a, ite_eq_right_iff.mpr (fun hc => absurd hc hne)]
    · intro j _
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hj
      have h0 := hcnt z0
      simp only [ite_true] at h0
      have hpos : 0 < (Finset.univ.filter fun k : Fin p => f k = z0).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      omega
  have hS_sub : S ⊆ Fintype.piFinset (fun _ : Fin p => Finset.univ.erase z0) := by
    intro f hf
    rw [Fintype.mem_piFinset]
    intro j
    have hcnt := (Finset.mem_filter.mp hf).2 z0
    simp only [ite_true] at hcnt
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hj
    have hpos : 0 < (Finset.univ.filter fun k : Fin p => f k = z0).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    omega
  have hsum_le_one : (multiCoeff nu z0 : ℝ) * ∏ a ∈ Finset.univ.erase z0, (q a) ^ (nu a) ≤ 1 := by
    have h1 : (multiCoeff nu z0 : ℝ) * ∏ a ∈ Finset.univ.erase z0, (q a) ^ (nu a) =
        ∑ f ∈ S, ∏ j : Fin p, q (f j) := by
      rw [Finset.sum_congr rfl hprod_val, Finset.sum_const, hS_card, nsmul_eq_mul]
    rw [h1]
    have h2 : ∑ f ∈ S, ∏ j : Fin p, q (f j) ≤
        ∑ f ∈ Fintype.piFinset (fun _ : Fin p => Finset.univ.erase z0), ∏ j : Fin p, q (f j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun f _ _ => Finset.prod_nonneg fun j _ => hq_nn (f j)
    have h3' : ∑ f ∈ Fintype.piFinset (fun _ : Fin p => Finset.univ.erase z0), ∏ j : Fin p, q (f j) =
        (∑ a ∈ Finset.univ.erase z0, q a) ^ p := by
      have h5 : ∑ f ∈ Fintype.piFinset (fun _ : Fin p => Finset.univ.erase z0), ∏ j : Fin p, q (f j) =
          ∏ _j : Fin p, ∑ a ∈ Finset.univ.erase z0, q a :=
        (Finset.prod_univ_sum (t := fun _ : Fin p => Finset.univ.erase z0) (f := fun _ a => q a)).symm
      rw [h5, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h3', hq_sum, one_pow] at h2
    exact h2
  have hprod_pos : 0 < ∏ a ∈ Finset.univ.erase z0, (q a) ^ (nu a) := by
    apply Finset.prod_pos; intro a _
    by_cases h0 : nu a = 0
    · rw [h0, pow_zero]; norm_num
    · exact pow_pos (div_pos (by exact_mod_cast Nat.pos_of_ne_zero h0) hp_pos) _
  have hm_pos : 0 < (multiCoeff nu z0 : ℝ) := by
    have hnat : 0 < multiCoeff nu z0 := by
      have heq : multiCoeff nu z0 = Nat.multinomial (Finset.univ.erase z0) nu := by
        unfold multiCoeff
        exact (Nat.eq_div_of_mul_eq_right
          (Finset.prod_pos fun _ _ => Nat.factorial_pos _).ne'
          (Nat.multinomial_spec (Finset.univ.erase z0) nu)).symm
      rw [heq]
      exact Nat.multinomial_pos (Finset.univ.erase z0) nu
    exact_mod_cast hnat
  have hlog : Real.log ((multiCoeff nu z0 : ℝ) * ∏ a ∈ Finset.univ.erase z0, (q a) ^ (nu a)) ≤ 0 := by
    rw [← Real.log_one]
    exact Real.log_le_log (mul_pos hm_pos hprod_pos) hsum_le_one
  rw [Real.log_mul hm_pos.ne' hprod_pos.ne'] at hlog
  have hlog_prod : Real.log (∏ a ∈ Finset.univ.erase z0, (q a) ^ (nu a)) =
      -∑ a ∈ (Finset.univ.erase z0).filter (fun a => 0 < nu a),
        (nu a : ℝ) * Real.log ((p : ℝ) / (nu a : ℝ)) := by
    rw [Real.log_prod (fun a _ => by
      by_cases h0 : nu a = 0
      · simp [h0]
      · exact pow_ne_zero _ (div_ne_zero (by exact_mod_cast h0) hp_pos.ne'))]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_filter_of_ne (p := fun a => 0 < nu a)]
    · apply Finset.sum_congr rfl; intro a ha
      have hnu : 0 < nu a := (Finset.mem_filter.mp ha).2
      have hnu_pos : (0 : ℝ) < (nu a : ℝ) := by exact_mod_cast hnu
      rw [Real.log_pow]
      dsimp only [q]
      rw [Real.log_div hnu_pos.ne' hp_pos.ne', Real.log_div hp_pos.ne' hnu_pos.ne']
      ring
    · intro a _ hne
      by_contra h0; push Not at h0
      have hnu0 : nu a = 0 := by omega
      apply hne; simp [hnu0]
  linarith

private lemma sum_geom_four_le (K : ℕ) :
    ∑ m ∈ Finset.range K, ((1 : ℝ) / 4) ^ m ≤ 4 / 3 := by
  have h := geom_sum_eq (by norm_num : (1 : ℝ) / 4 ≠ 1) K
  rw [h]
  have hrew : (((1 : ℝ) / 4) ^ K - 1) / (1 / 4 - 1) = (4 / 3) * (1 - ((1 : ℝ) / 4) ^ K) := by ring
  rw [hrew]
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 4) ^ K := by positivity
  linarith

private lemma sum_lin_geom_four_le (K : ℕ) :
    ∑ m ∈ Finset.range K, ((m : ℝ) + 1) * ((1 : ℝ) / 4) ^ m ≤ 2 := by
  have hstrong : ∀ k : ℕ,
      ∑ m ∈ Finset.range k, ((m : ℝ) + 1) * ((1 : ℝ) / 4) ^ m ≤
        16 / 9 - (12 * (k : ℝ) + 16) / 9 * ((1 : ℝ) / 4) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ t iht =>
      rw [Finset.sum_range_succ, pow_succ]
      push_cast
      have hident : 16 / 9 - (12 * (t : ℝ) + 16) / 9 * ((1 : ℝ) / 4) ^ t + ((t : ℝ) + 1) * ((1 : ℝ) / 4) ^ t =
          16 / 9 - (12 * ((t : ℝ) + 1) + 16) / 9 * (((1 : ℝ) / 4) ^ t * (1 / 4)) := by ring
      linarith
  have h := hstrong K
  have hnn : 0 ≤ (12 * (K : ℝ) + 16) / 9 * ((1 : ℝ) / 4) ^ K := by positivity
  linarith

private lemma topVec_log_sum_le (l p : ℕ)
    {v : ESpace (Word (Torus l) ((l + 3) ^ 3))} {nu : Fin ((l + 3) ^ 3) → ℕ}
    (hv_top : IsTopVec (Torus l) ((l + 3) ^ 3) v nu) (hv_ne : v ≠ 0)
    (hp1 : 1 ≤ p)
    (hp_sum : ∑ a ∈ Finset.univ.erase (⟨0, by positivity⟩ : Fin ((l + 3) ^ 3)), nu a = p)
    {u : ℝ} (hu1 : 1 ≤ u)
    (hE : torusEnergy l v ≤ u * (p : ℝ) / (((l : ℝ) + 3) ^ 2) * ‖v‖ ^ 2) :
    ∑ a ∈ Finset.univ.erase (⟨0, by positivity⟩ : Fin ((l + 3) ^ 3)),
        (nu a : ℝ) * Real.log (a.1 : ℝ) ≤
      (p : ℝ) * (25 + 4 * Real.log u) := by
  let R : ℕ := l + 3
  let N : ℕ := (l + 3) ^ 3
  let z0 : Fin N := ⟨0, by positivity⟩
  have hR_pos : (0 : ℝ) < (R : ℝ) := by dsimp [R]; positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hv_pos : (0 : ℝ) < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  let q0 : ℕ := Nat.ceil (Real.sqrt (48 * u))
  have hq0_ge1 : 1 ≤ q0 := by
    have hsq : (1 : ℝ) ≤ Real.sqrt (48 * u) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have h1 : (1 : ℝ) ≤ (q0 : ℝ) := hsq.trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hq0_sq : 48 * u ≤ (q0 : ℝ) ^ 2 := by
    have h1 : Real.sqrt (48 * u) ≤ (q0 : ℝ) := Nat.le_ceil _
    have h2 : Real.sqrt (48 * u) ^ 2 ≤ (q0 : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg (48 * u)]
    rwa [Real.sq_sqrt (by linarith)] at h2
  have hq0_le : (q0 : ℝ) ≤ 8 * Real.sqrt u := by
    have h1 : (q0 : ℝ) < Real.sqrt (48 * u) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (48 * u) ≤ 7 * Real.sqrt u := by
      rw [Real.sqrt_mul (by norm_num)]
      have h48 : Real.sqrt 48 ≤ 7 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg u]
    have h3 : (1 : ℝ) ≤ Real.sqrt u := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    linarith
  have hlog_q0 : Real.log (q0 : ℝ) ≤ 2.1 + (1 / 2) * Real.log u := by
    have hq0_pos : (0 : ℝ) < (q0 : ℝ) := by exact_mod_cast hq0_ge1
    have hu_pos : (0 : ℝ) < u := by linarith
    have h1 := Real.log_le_log hq0_pos hq0_le
    rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hu_pos).ne', Real.log_sqrt hu_pos.le] at h1
    have hlog8 : Real.log (8 : ℝ) ≤ 2.1 := by
      have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
      rw [h8, Real.log_pow]; push_cast
      linarith [Real.log_two_lt_d9]
    linarith
  have htail_m : ∀ m : ℕ,
      ((∑ a ∈ Finset.univ.filter (fun a : Fin N => (q0 * 2 ^ m) ^ 3 ≤ a.1), nu a : ℕ) : ℝ) ≤
        (p : ℝ) * ((1 : ℝ) / 4) ^ m := by
    intro m
    let q := q0 * 2 ^ m
    by_cases hqR : q ≤ R
    · have hq1 : 1 ≤ q := Nat.mul_pos hq0_ge1 (pow_pos (by norm_num) m)
      have hq_bd := torus_topVec_tail_q l q hq1 hqR hv_top hv_ne
      have hL_le : (((R + q - 1) / q : ℕ) : ℝ) * (q : ℝ) ≤ 2 * (R : ℝ) := by
        have hnat : ((R + q - 1) / q) * q ≤ 2 * R := by
          have h1 : ((R + q - 1) / q) * q ≤ R + q - 1 := Nat.div_mul_le_self (R + q - 1) q
          omega
        exact_mod_cast hnat
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hL_sq : 12 * (((R + q - 1) / q : ℕ) : ℝ) ^ 2 ≤ 48 * (R : ℝ) ^ 2 / ((q : ℝ) ^ 2) := by
        rw [le_div_iff₀ (sq_pos_of_pos hq_pos)]
        calc 12 * (((R + q - 1) / q : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2
            = 12 * ((((R + q - 1) / q : ℕ) : ℝ) * (q : ℝ)) ^ 2 := by ring
          _ ≤ 12 * (2 * (R : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL_le 2) (by norm_num)
          _ = 48 * (R : ℝ) ^ 2 := by ring
      have hE' : torusEnergy l v ≤ u * (p : ℝ) / ((R : ℝ) ^ 2) * ‖v‖ ^ 2 := by
        dsimp only [R]; push_cast; exact hE
      have hmul : ((∑ a ∈ Finset.univ.filter (fun a : Fin N => q ^ 3 ≤ a.1), nu a : ℕ) : ℝ) * ‖v‖ ^ 2 ≤
          (48 * u / ((q : ℝ) ^ 2)) * (p : ℝ) * ‖v‖ ^ 2 := by
        calc ((∑ a ∈ Finset.univ.filter (fun a : Fin N => q ^ 3 ≤ a.1), nu a : ℕ) : ℝ) * ‖v‖ ^ 2
            ≤ 12 * (((R + q - 1) / q : ℕ) : ℝ) ^ 2 * torusEnergy l v := hq_bd
          _ ≤ (48 * (R : ℝ) ^ 2 / ((q : ℝ) ^ 2)) * (u * (p : ℝ) / ((R : ℝ) ^ 2) * ‖v‖ ^ 2) :=
              mul_le_mul hL_sq hE' (torusEnergy_nonneg l v) (by positivity)
          _ = (48 * u / ((q : ℝ) ^ 2)) * (p : ℝ) * ‖v‖ ^ 2 := by field_simp
      have hdiv : ((∑ a ∈ Finset.univ.filter (fun a : Fin N => q ^ 3 ≤ a.1), nu a : ℕ) : ℝ) ≤
          (48 * u / ((q : ℝ) ^ 2)) * (p : ℝ) := le_of_mul_le_mul_right hmul hv_pos
      have hq_eq : (q : ℝ) ^ 2 = (q0 : ℝ) ^ 2 * (4 : ℝ) ^ m := by
        dsimp only [q]; push_cast
        rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
      have h48_le : 48 * u / ((q : ℝ) ^ 2) ≤ ((1 : ℝ) / 4) ^ m := by
        rw [hq_eq, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) m]
      calc ((∑ a ∈ Finset.univ.filter (fun a : Fin N => (q0 * 2 ^ m) ^ 3 ≤ a.1), nu a : ℕ) : ℝ)
          ≤ (48 * u / ((q : ℝ) ^ 2)) * (p : ℝ) := hdiv
        _ ≤ ((1 : ℝ) / 4) ^ m * (p : ℝ) := mul_le_mul_of_nonneg_right h48_le hp_pos.le
        _ = (p : ℝ) * ((1 : ℝ) / 4) ^ m := mul_comm _ _
    · have hempty : Finset.univ.filter (fun a : Fin N => q ^ 3 ≤ a.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro a _
        have hlt : R < q := not_le.mp hqR
        have hcub : N < q ^ 3 := by
          dsimp only [N]
          exact Nat.pow_lt_pow_left hlt (by norm_num)
        have ha : a.1 < N := a.2
        omega
      rw [hempty]; simp
  let S_low := (Finset.univ.erase z0).filter fun a => a.1 < q0 ^ 3
  let S_hi := (Finset.univ.erase z0).filter fun a => q0 ^ 3 ≤ a.1
  have hsplit : ∑ a ∈ Finset.univ.erase z0, (nu a : ℝ) * Real.log (a.1 : ℝ) =
      ∑ a ∈ S_low, (nu a : ℝ) * Real.log (a.1 : ℝ) +
      ∑ a ∈ S_hi, (nu a : ℝ) * Real.log (a.1 : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase z0) (fun a => a.1 < q0 ^ 3) _).symm.trans (by
      congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
      ext a; simp [S_hi, not_lt])
  change ∑ a ∈ Finset.univ.erase z0, (nu a : ℝ) * Real.log (a.1 : ℝ) ≤ _
  rw [hsplit]
  have hlow : ∑ a ∈ S_low, (nu a : ℝ) * Real.log (a.1 : ℝ) ≤ (p : ℝ) * (3 * Real.log (q0 : ℝ)) := by
    have h1 : ∑ a ∈ S_low, (nu a : ℝ) * Real.log (a.1 : ℝ) ≤
        ∑ a ∈ S_low, (nu a : ℝ) * (3 * Real.log (q0 : ℝ)) := by
      apply Finset.sum_le_sum; intro a ha
      have hlt : a.1 < q0 ^ 3 := (Finset.mem_filter.mp ha).2
      have ha_ne : a ≠ z0 := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1
      have ha_pos : (0 : ℝ) < (a.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Fin.val_ne_of_ne ha_ne)
      have hle : (a.1 : ℝ) ≤ (q0 : ℝ) ^ 3 := by exact_mod_cast le_of_lt hlt
      have hlg := Real.log_le_log ha_pos hle
      rw [Real.log_pow] at hlg; push_cast at hlg
      exact mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg _)
    have h2 : ∑ a ∈ S_low, (nu a : ℝ) ≤ (p : ℝ) := by
      rw [← hp_sum, Nat.cast_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    rw [← Finset.sum_mul] at h1
    have hlog_nn : 0 ≤ 3 * Real.log (q0 : ℝ) :=
      mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hq0_ge1))
    nlinarith
  let K : ℕ := N + 1
  let shell (m : ℕ) : Finset (Fin N) :=
    S_hi.filter fun a => (q0 * 2 ^ m) ^ 3 ≤ a.1 ∧ a.1 < (q0 * 2 ^ (m + 1)) ^ 3
  have hcov : ∀ a ∈ S_hi, ∃ m ∈ Finset.range K, a ∈ shell m := by
    intro a ha
    have ha_ge : q0 ^ 3 ≤ a.1 := (Finset.mem_filter.mp ha).2
    let T := (Finset.range K).filter fun m => (q0 * 2 ^ m) ^ 3 ≤ a.1
    have hTne : T.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using ha_ge⟩⟩
    let m := T.max' hTne
    have hm_mem := Finset.mem_filter.mp (Finset.max'_mem T hTne)
    have hm_lt : m < K := Finset.mem_range.mp hm_mem.1
    have hge_m : (q0 * 2 ^ m) ^ 3 ≤ a.1 := hm_mem.2
    have hlt_m1 : a.1 < (q0 * 2 ^ (m + 1)) ^ 3 := by
      by_contra hge; push Not at hge
      have hm1_lt : m + 1 < K := by
        have h2m : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
        have hcub : 2 ^ (m + 1) ≤ (q0 * 2 ^ (m + 1)) ^ 3 := by
          have h1 : 2 ^ (m + 1) ≤ q0 * 2 ^ (m + 1) := Nat.le_mul_of_pos_left _ hq0_ge1
          exact h1.trans (Nat.le_self_pow (by norm_num) _)
        have haN : a.1 < N := a.2
        omega
      have hm1_in : m + 1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1_lt, hge⟩
      have := Finset.le_max' T (m + 1) hm1_in
      omega
    exact ⟨m, Finset.mem_range.mpr hm_lt, Finset.mem_filter.mpr ⟨ha, hge_m, hlt_m1⟩⟩
  have hhi : ∑ a ∈ S_hi, (nu a : ℝ) * Real.log (a.1 : ℝ) ≤
      (p : ℝ) * (4 * Real.log (q0 : ℝ) + 6) := by
    have hsub_u : S_hi ⊆ (Finset.range K).biUnion shell := by
      intro a ha
      obtain ⟨m, hm, ham⟩ := hcov a ha
      exact Finset.mem_biUnion.mpr ⟨m, hm, ham⟩
    have hnn : ∀ a ∈ (Finset.range K).biUnion shell, 0 ≤ (nu a : ℝ) * Real.log (a.1 : ℝ) := by
      intro a ha
      obtain ⟨m, _, ham⟩ := Finset.mem_biUnion.mp ha
      have ha_ne : a ≠ z0 := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ham).1).1).1
      have ha1 : (1 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Fin.val_ne_of_ne ha_ne)
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ha1)
    have hpw : Set.PairwiseDisjoint (↑(Finset.range K)) shell := by
      intro m₁ _ m₂ _ hne
      show Disjoint (shell m₁) (shell m₂)
      rw [Finset.disjoint_left]
      intro a h1 h2
      have ha1 := (Finset.mem_filter.mp h1).2
      have ha2 := (Finset.mem_filter.mp h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : m₁ + 1 ≤ m₂ := hlt
        have hpow : (q0 * 2 ^ (m₁ + 1)) ^ 3 ≤ (q0 * 2 ^ m₂) ^ 3 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left q0 (Nat.pow_le_pow_right (by norm_num) hle)) 3
        omega
      · have hle : m₂ + 1 ≤ m₁ := hgt
        have hpow : (q0 * 2 ^ (m₂ + 1)) ^ 3 ≤ (q0 * 2 ^ m₁) ^ 3 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left q0 (Nat.pow_le_pow_right (by norm_num) hle)) 3
        omega
    have h1 : ∑ a ∈ S_hi, (nu a : ℝ) * Real.log (a.1 : ℝ) ≤
        ∑ m ∈ Finset.range K, ∑ a ∈ shell m, (nu a : ℝ) * Real.log (a.1 : ℝ) := by
      rw [← Finset.sum_biUnion hpw]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun a ha _ => hnn a ha)
    have hshell : ∀ m ∈ Finset.range K,
        ∑ a ∈ shell m, (nu a : ℝ) * Real.log (a.1 : ℝ) ≤
          (p : ℝ) * ((1 : ℝ) / 4) ^ m * (3 * Real.log (q0 : ℝ) + 3 * ((m : ℝ) + 1)) := by
      intro m _
      have hpt : ∀ a ∈ shell m,
          (nu a : ℝ) * Real.log (a.1 : ℝ) ≤
            (nu a : ℝ) * (3 * Real.log (q0 : ℝ) + 3 * ((m : ℝ) + 1)) := by
        intro a ha
        have hha := Finset.mem_filter.mp ha
        have ha_ne : a ≠ z0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hha.1).1).1
        have ha_pos : (0 : ℝ) < (a.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Fin.val_ne_of_ne ha_ne)
        have hle : (a.1 : ℝ) ≤ ((q0 : ℝ) * (2 : ℝ) ^ (m + 1)) ^ 3 := by exact_mod_cast le_of_lt hha.2.2
        have hlg := Real.log_le_log ha_pos hle
        have hq0_ne : (q0 : ℝ) ≠ 0 := by exact_mod_cast (show q0 ≠ 0 by omega)
        rw [Real.log_pow, Real.log_mul hq0_ne (by positivity), Real.log_pow] at hlg
        push_cast at hlg
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have hbd : Real.log (a.1 : ℝ) ≤ 3 * Real.log (q0 : ℝ) + 3 * ((m : ℝ) + 1) := by nlinarith
        exact mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg _)
      have hsum_sh := Finset.sum_le_sum hpt
      rw [← Finset.sum_mul] at hsum_sh
      have hmass : ∑ a ∈ shell m, (nu a : ℝ) ≤ (p : ℝ) * ((1 : ℝ) / 4) ^ m := by
        have hsub : shell m ⊆ Finset.univ.filter (fun a : Fin N => (q0 * 2 ^ m) ^ 3 ≤ a.1) := by
          intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩
        have hleN : ∑ a ∈ shell m, nu a ≤
            ∑ a ∈ Finset.univ.filter (fun a : Fin N => (q0 * 2 ^ m) ^ 3 ≤ a.1), nu a :=
          Finset.sum_le_sum_of_subset hsub
        have hle : ∑ a ∈ shell m, (nu a : ℝ) ≤
            ((∑ a ∈ Finset.univ.filter (fun a : Fin N => (q0 * 2 ^ m) ^ 3 ≤ a.1), nu a : ℕ) : ℝ) := by
          rw [← Nat.cast_sum]; exact_mod_cast hleN
        exact hle.trans (htail_m m)
      have hfac_nn : 0 ≤ 3 * Real.log (q0 : ℝ) + 3 * ((m : ℝ) + 1) := by
        have h1 : 0 ≤ Real.log (q0 : ℝ) := Real.log_nonneg (by exact_mod_cast hq0_ge1)
        have h2 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
        linarith
      exact hsum_sh.trans (mul_le_mul_of_nonneg_right hmass hfac_nn)
    have h2 := Finset.sum_le_sum hshell
    have h3 : ∑ m ∈ Finset.range K,
          (p : ℝ) * ((1 : ℝ) / 4) ^ m * (3 * Real.log (q0 : ℝ) + 3 * ((m : ℝ) + 1)) =
        (p : ℝ) * (3 * Real.log (q0 : ℝ)) * (∑ m ∈ Finset.range K, ((1 : ℝ) / 4) ^ m) +
        3 * (p : ℝ) * (∑ m ∈ Finset.range K, ((m : ℝ) + 1) * ((1 : ℝ) / 4) ^ m) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro m _; ring
    rw [h3] at h2
    have hg1 := sum_geom_four_le K
    have hg2 := sum_lin_geom_four_le K
    have hlog_nn : 0 ≤ Real.log (q0 : ℝ) := Real.log_nonneg (by exact_mod_cast hq0_ge1)
    have h4 : (p : ℝ) * (3 * Real.log (q0 : ℝ)) * (∑ m ∈ Finset.range K, ((1 : ℝ) / 4) ^ m) +
        3 * (p : ℝ) * (∑ m ∈ Finset.range K, ((m : ℝ) + 1) * ((1 : ℝ) / 4) ^ m) ≤
        (p : ℝ) * (4 * Real.log (q0 : ℝ) + 6) := by
      have ha := mul_le_mul_of_nonneg_left hg1 (mul_nonneg hp_pos.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hlog_nn))
      have hb := mul_le_mul_of_nonneg_left hg2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hp_pos.le)
      linarith
    exact h1.trans (h2.trans h4)
  have hlog_u_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
  calc ∑ a ∈ S_low, (nu a : ℝ) * Real.log (a.1 : ℝ) + ∑ a ∈ S_hi, (nu a : ℝ) * Real.log (a.1 : ℝ)
      ≤ (p : ℝ) * (3 * Real.log (q0 : ℝ)) + (p : ℝ) * (4 * Real.log (q0 : ℝ) + 6) := add_le_add hlow hhi
    _ = (p : ℝ) * (7 * Real.log (q0 : ℝ) + 6) := by ring
    _ ≤ (p : ℝ) * (25 + 4 * Real.log u) :=
        mul_le_mul_of_nonneg_left (by linarith [hlog_q0, hlog_u_nn]) hp_pos.le

theorem topVec_multiCoeff_bound (l : ℕ)
    {v : ESpace (Word (Torus l) ((l + 3) ^ 3))} {nu : Fin ((l + 3) ^ 3) → ℕ}
    (hv_top : IsTopVec (Torus l) ((l + 3) ^ 3) v nu) (hv_ne : v ≠ 0)
    {u : ℝ} (hu1 : 1 ≤ u)
    (hE : let N : ℕ := (l + 3) ^ 3
      let z0 : Fin N := ⟨0, by positivity⟩
      let p : ℕ := N - nu z0
      torusEnergy l v ≤ u * (p : ℝ) / (((l : ℝ) + 3) ^ 2) * ‖v‖ ^ 2) :
    let N : ℕ := (l + 3) ^ 3
    let z0 : Fin N := ⟨0, by positivity⟩
    let p : ℕ := N - nu z0
    (multiCoeff nu z0 : ℝ) ≤ Real.exp (60 * (p : ℝ) * (1 + Real.log u)) := by
  intro N z0 p
  have hsum_nu : ∑ a : Fin N, nu a = N := by
    have hex : ∃ w : Word (Torus l) N, v.ofLp w ≠ 0 := by
      by_contra h0; push Not at h0; exact hv_ne (by ext w; exact h0 w)
    obtain ⟨w, hw⟩ := hex
    have hcc : colorCount w = nu := by by_contra hne; exact hw (hv_top.1 w hne)
    have h1 := sum_colorCount w
    have hcard : Fintype.card (Torus l) = N := by simp [Torus, N]
    rw [hcc, hcard] at h1; exact h1
  have hnu0_le : nu z0 ≤ N := by
    rw [← hsum_nu]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ z0)
  have hp_sum : ∑ a ∈ Finset.univ.erase z0, nu a = p := by
    have h1 : nu z0 + ∑ a ∈ Finset.univ.erase z0, nu a = N := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ z0)]; exact hsum_nu
    omega
  by_cases hp0 : p = 0
  · have hm1 : multiCoeff nu z0 = 1 := by
      unfold multiCoeff
      rw [hp_sum, hp0, Nat.factorial_zero]
      have hall0 : ∀ a ∈ Finset.univ.erase z0, nu a = 0 := by
        intro a ha
        have hle : nu a ≤ ∑ b ∈ Finset.univ.erase z0, nu b :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
        omega
      rw [Finset.prod_eq_one (fun a ha => by rw [hall0 a ha, Nat.factorial_zero])]
      norm_num
    rw [hm1, hp0]; simp
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hent := multiCoeff_entropy_le nu z0 (by rw [hp_sum]; exact hp1)
  dsimp only at hent
  rw [hp_sum] at hent
  have hgibbs : ∑ a ∈ (Finset.univ.erase z0).filter (fun a => 0 < nu a),
      (nu a : ℝ) * Real.log ((p : ℝ) / (nu a : ℝ)) ≤
      (p : ℝ) + 2 * ∑ a ∈ Finset.univ.erase z0, (nu a : ℝ) * Real.log (a.1 : ℝ) := by
    have hpt : ∀ a ∈ (Finset.univ.erase z0).filter (fun a => 0 < nu a),
        (nu a : ℝ) * Real.log ((p : ℝ) / (nu a : ℝ)) ≤
        (p : ℝ) / ((a.1 : ℝ) ^ 2) - (nu a : ℝ) + 2 * (nu a : ℝ) * Real.log (a.1 : ℝ) := by
      intro a ha
      have ha_ne : a ≠ z0 := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1
      have ha1 : 1 ≤ a.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ha_ne)
      have ha_pos : (0 : ℝ) < (a.1 : ℝ) := by exact_mod_cast ha1
      have hnu_pos : (0 : ℝ) < (nu a : ℝ) := by exact_mod_cast (Finset.mem_filter.mp ha).2
      have hx_pos : 0 < (p : ℝ) / ((nu a : ℝ) * (a.1 : ℝ) ^ 2) := by positivity
      have hlog_le : Real.log ((p : ℝ) / ((nu a : ℝ) * (a.1 : ℝ) ^ 2)) ≤
          (p : ℝ) / ((nu a : ℝ) * (a.1 : ℝ) ^ 2) - 1 := Real.log_le_sub_one_of_pos hx_pos
      have hlog_eq : Real.log ((p : ℝ) / (nu a : ℝ)) =
          Real.log ((p : ℝ) / ((nu a : ℝ) * (a.1 : ℝ) ^ 2)) + 2 * Real.log (a.1 : ℝ) := by
        rw [Real.log_div hp_pos.ne' hnu_pos.ne', Real.log_div hp_pos.ne' (by positivity),
          Real.log_mul hnu_pos.ne' (by positivity), Real.log_pow]
        push_cast; ring
      rw [hlog_eq]
      have hmul := mul_le_mul_of_nonneg_left hlog_le hnu_pos.le
      have hcancel : (nu a : ℝ) * ((p : ℝ) / ((nu a : ℝ) * (a.1 : ℝ) ^ 2) - 1) =
          (p : ℝ) / ((a.1 : ℝ) ^ 2) - (nu a : ℝ) := by field_simp
      linarith
    have hsum1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum1
    have hterm1 : ∑ a ∈ (Finset.univ.erase z0).filter (fun a => 0 < nu a), (p : ℝ) / ((a.1 : ℝ) ^ 2) ≤
        2 * (p : ℝ) := by
      have hsub : ∑ a ∈ (Finset.univ.erase z0).filter (fun a => 0 < nu a), (p : ℝ) / ((a.1 : ℝ) ^ 2) ≤
          ∑ a ∈ Finset.univ.erase z0, (p : ℝ) / ((a.1 : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      have hbij : ∑ a ∈ Finset.univ.erase z0, (p : ℝ) / ((a.1 : ℝ) ^ 2) =
          (p : ℝ) * ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
        · intro a ha
          have hne : a ≠ z0 := (Finset.mem_erase.mp ha).1
          exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne), a.2⟩
        · intro a₁ _ a₂ _ h; exact Fin.ext h
        · intro k hk
          have hk' := Finset.mem_Ico.mp hk
          exact ⟨⟨k, hk'.2⟩, Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (show k ≠ z0.1 by dsimp [z0]; omega), Finset.mem_univ _⟩, rfl⟩
        · intro a _; ring
      have hN1 : 1 ≤ N := Nat.one_le_pow 3 (l + 3) (by omega)
      have hle2 : ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
        have h := sum_inv_sq_le_two (N - 1)
        have hsub1 : N - 1 + 1 = N := by omega
        rw [hsub1] at h; exact h
      nlinarith
    have hterm2 : ∑ a ∈ (Finset.univ.erase z0).filter (fun a => 0 < nu a), (nu a : ℝ) = (p : ℝ) := by
      rw [← hp_sum, Nat.cast_sum]
      exact Finset.sum_filter_of_ne fun a _ hne => Nat.pos_of_ne_zero (by exact_mod_cast hne)
    have hterm3 : ∑ a ∈ (Finset.univ.erase z0).filter (fun a => 0 < nu a),
        2 * (nu a : ℝ) * Real.log (a.1 : ℝ) =
        2 * ∑ a ∈ Finset.univ.erase z0, (nu a : ℝ) * Real.log (a.1 : ℝ) := by
      rw [Finset.mul_sum]
      symm
      rw [← Finset.sum_filter_of_ne (p := fun a => 0 < nu a)]
      · apply Finset.sum_congr rfl; intro a _; ring
      · intro a _ hne
        by_contra h0; push Not at h0
        have hnu0 : nu a = 0 := by omega
        apply hne; simp [hnu0]
    linarith
  have hlog_sum := topVec_log_sum_le l p hv_top hv_ne hp1 hp_sum hu1 hE
  have hfinal_log : Real.log (multiCoeff nu z0 : ℝ) ≤ 60 * (p : ℝ) * (1 + Real.log u) := by
    have hlog_u_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
    nlinarith
  have hm_pos : 0 < (multiCoeff nu z0 : ℝ) := by
    have hnat : 0 < multiCoeff nu z0 := by
      have heq : multiCoeff nu z0 = Nat.multinomial (Finset.univ.erase z0) nu := by
        unfold multiCoeff
        exact (Nat.eq_div_of_mul_eq_right
          (Finset.prod_pos fun _ _ => Nat.factorial_pos _).ne'
          (Nat.multinomial_spec (Finset.univ.erase z0) nu)).symm
      rw [heq]
      exact Nat.multinomial_pos (Finset.univ.erase z0) nu
    exact_mod_cast hnat
  rw [← Real.exp_log hm_pos]
  exact Real.exp_le_exp.mpr hfinal_log

end EntropyBound

section AlgebraicOrbitAndMultiplicity

noncomputable def torusEquivFin (l : ℕ) : Torus l ≃ Fin ((l + 3) ^ 3) :=
  Fintype.equivFinOfCardEq (by simp [Torus])

noncomputable def bijWord (l : ℕ) (π : Equiv.Perm (Torus l)) :
    Word (Torus l) ((l + 3) ^ 3) :=
  fun x => torusEquivFin l (π⁻¹ x)

lemma bijWord_injective (l : ℕ) : Function.Injective (bijWord l) := by
  intro π₁ π₂ h
  have hinv : π₁⁻¹ = π₂⁻¹ := Equiv.ext fun x => (torusEquivFin l).injective (congr_fun h x)
  exact inv_injective hinv

lemma wordAction_bijWord (l : ℕ) (σ π : Equiv.Perm (Torus l)) :
    (wordAction (Torus l) ((l + 3) ^ 3)).act σ (bijWord l π) = bijWord l (π.trans σ) := by
  funext x
  simp only [wordAction, bijWord]
  rfl

noncomputable def P_bij (l : ℕ) :
    ESpace (Word (Torus l) ((l + 3) ^ 3)) →ₗ[ℝ] ESpace (Equiv.Perm (Torus l)) where
  toFun v := toE fun π => v.ofLp (bijWord l π)
  map_add' _ _ := by ext π; simp [toE]
  map_smul' _ _ := by ext π; simp [toE]

lemma P_bij_apply (l : ℕ) (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) (π : Equiv.Perm (Torus l)) :
    (P_bij l v).ofLp π = v.ofLp (bijWord l π) := rfl

lemma P_bij_surjective (l : ℕ) : Function.Surjective (P_bij l) := by
  intro f
  refine ⟨∑ π : Equiv.Perm (Torus l), f.ofLp π • deltaVec (bijWord l π), ?_⟩
  ext σ
  rw [P_bij_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single σ]
  · simp [deltaVec_apply]
  · intro π _ hne
    have hbw : bijWord l σ ≠ bijWord l π := fun h => hne (bijWord_injective l h).symm
    simp [deltaVec_apply, hbw]
  · intro h; exact absurd (Finset.mem_univ σ) h

lemma P_bij_intertwines (l : ℕ) (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    P_bij l (HPermOp l v) = torusGen l (permAct l) (P_bij l v) := by
  rw [HPermOp_eq_torusGen]
  ext π
  rw [P_bij_apply, torusGen_apply, torusGen_apply]
  congr 1

noncomputable def tenAct (l : ℕ) (g : Fin ((l + 3) ^ 3) → Fin ((l + 3) ^ 3) → ℝ) :
    ESpace (Word (Torus l) ((l + 3) ^ 3)) →ₗ[ℝ] ESpace (Word (Torus l) ((l + 3) ^ 3)) where
  toFun v := toE fun w => ∑ u : Word (Torus l) ((l + 3) ^ 3),
    (∏ x : Torus l, g (w x) (u x)) * v.ofLp u
  map_add' u v := by
    ext w
    simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _; ring
  map_smul' c v := by
    ext w
    simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _; ring

lemma tenAct_apply (l : ℕ) (g : Fin ((l + 3) ^ 3) → Fin ((l + 3) ^ 3) → ℝ)
    (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) (w : Word (Torus l) ((l + 3) ^ 3)) :
    (tenAct l g v).ofLp w =
      ∑ u : Word (Torus l) ((l + 3) ^ 3), (∏ x : Torus l, g (w x) (u x)) * v.ofLp u := rfl

lemma tenAct_id (l : ℕ) (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    tenAct l (fun a b => if a = b then 1 else 0) v = v := by
  ext w
  rw [tenAct_apply, Finset.sum_eq_single w]
  · simp
  · intro u _ hne
    have hex : ∃ x : Torus l, w x ≠ u x := by
      by_contra hall; push Not at hall; exact hne (funext fun x => (hall x).symm)
    obtain ⟨x, hx⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx]), zero_mul]
  · intro h; exact absurd (Finset.mem_univ w) h

lemma tenAct_comp (l : ℕ) (g h : Fin ((l + 3) ^ 3) → Fin ((l + 3) ^ 3) → ℝ)
    (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    tenAct l g (tenAct l h v) =
      tenAct l (fun a c => ∑ b : Fin ((l + 3) ^ 3), g a b * h b c) v := by
  ext w
  simp only [tenAct_apply]
  have h1 : ∑ u : Word (Torus l) ((l + 3) ^ 3),
      (∏ x : Torus l, g (w x) (u x)) *
        ∑ z : Word (Torus l) ((l + 3) ^ 3), (∏ x : Torus l, h (u x) (z x)) * v.ofLp z =
      ∑ z : Word (Torus l) ((l + 3) ^ 3),
        (∑ u : Word (Torus l) ((l + 3) ^ 3), ∏ x : Torus l, (g (w x) (u x) * h (u x) (z x))) * v.ofLp z := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.prod_mul_distrib]; ring
  rw [h1]
  apply Finset.sum_congr rfl; intro z _
  congr 1
  exact (Fintype.prod_sum (fun (x : Torus l) (b : Fin ((l + 3) ^ 3)) => g (w x) b * h b (z x))).symm

lemma tenAct_comm_actOp (l : ℕ) (g : Fin ((l + 3) ^ 3) → Fin ((l + 3) ^ 3) → ℝ)
    (σ : Equiv.Perm (Torus l)) (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    tenAct l g (actOp (Torus l) ((l + 3) ^ 3) σ v) =
      actOp (Torus l) ((l + 3) ^ 3) σ (tenAct l g v) := by
  ext w
  rw [tenAct_apply, actOp_apply, tenAct_apply]
  let eW : Word (Torus l) ((l + 3) ^ 3) ≃ Word (Torus l) ((l + 3) ^ 3) :=
    { toFun := fun u => u ∘ ⇑σ
      invFun := fun u => u ∘ ⇑σ⁻¹
      left_inv := fun u => funext fun x => by simp [Function.comp_apply]
      right_inv := fun u => funext fun x => by simp [Function.comp_apply] }
  refine Fintype.sum_equiv eW _ _ fun u => ?_
  simp only [actOp_apply, eW, Equiv.coe_fn_mk, Function.comp_apply]
  congr 1
  exact (Fintype.prod_equiv σ _ _ fun x => rfl).symm

lemma tenAct_comm_HPermOp (l : ℕ) (g : Fin ((l + 3) ^ 3) → Fin ((l + 3) ^ 3) → ℝ)
    (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    tenAct l g (HPermOp l v) = HPermOp l (tenAct l g v) := by
  unfold HPermOp
  simp only [LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl; intro e _
  simp only [swapFormOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_smul, map_sub, tenAct_comm_actOp]

noncomputable def OrbitSpan (l : ℕ) (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    Submodule ℝ (ESpace (Word (Torus l) ((l + 3) ^ 3))) :=
  Submodule.span ℝ { u | ∃ g : Fin ((l + 3) ^ 3) → Fin ((l + 3) ^ 3) → ℝ, u = tenAct l g v }

lemma self_mem_OrbitSpan (l : ℕ) (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    v ∈ OrbitSpan l v :=
  Submodule.subset_span ⟨fun a b => if a = b then 1 else 0, (tenAct_id l v).symm⟩

lemma tenAct_mem_OrbitSpan (l : ℕ) (v : ESpace (Word (Torus l) ((l + 3) ^ 3)))
    (g : Fin ((l + 3) ^ 3) → Fin ((l + 3) ^ 3) → ℝ) {u : ESpace (Word (Torus l) ((l + 3) ^ 3))}
    (hu : u ∈ OrbitSpan l v) :
    tenAct l g u ∈ OrbitSpan l v := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨h, rfl⟩
    rw [tenAct_comp]
    exact Submodule.subset_span ⟨_, rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

private lemma poly_coeff_mem_submodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) :
    ∀ (d : ℕ) (c : Fin (d + 1) → E),
      (∀ t : ℝ, (∑ k : Fin (d + 1), t ^ k.1 • c k) ∈ W) → ∀ k, c k ∈ W := by
  intro d
  induction d with
  | zero =>
    intro c hc k
    have h0 := hc 0
    have h1 : ∑ j : Fin 1, (0 : ℝ) ^ j.1 • c j = c 0 := by
      rw [Fin.sum_univ_one]; simp
    rw [h1] at h0
    have hk : k = 0 := Fin.eq_zero k
    rw [hk]; exact h0
  | succ d ih =>
    intro c hc
    let c' : Fin (d + 1) → E := fun j =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 2) => j.1 < k.1),
        ((k.1.choose j.1 : ℕ) : ℝ) • c k
    have hdiff : ∀ t : ℝ, (∑ j : Fin (d + 1), t ^ j.1 • c' j) ∈ W := by
      intro t
      have hmem : (∑ k : Fin (d + 2), (t + 1) ^ k.1 • c k) - (∑ k : Fin (d + 2), t ^ k.1 • c k) ∈ W :=
        Submodule.sub_mem W (hc (t + 1)) (hc t)
      have heq : (∑ k : Fin (d + 2), (t + 1) ^ k.1 • c k) - (∑ k : Fin (d + 2), t ^ k.1 • c k) =
          ∑ j : Fin (d + 1), t ^ j.1 • c' j := by
        rw [← Finset.sum_sub_distrib]
        have hbin : ∀ k : Fin (d + 2),
            (t + 1) ^ k.1 • c k - t ^ k.1 • c k =
              ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => j.1 < k.1),
                (t ^ j.1 * ((k.1.choose j.1 : ℕ) : ℝ)) • c k := by
          intro k
          rw [← sub_smul, ← Finset.sum_smul]
          congr 1
          rw [add_pow]
          have htop : ∑ m ∈ Finset.range (k.1 + 1), t ^ m * 1 ^ (k.1 - m) * (k.1.choose m : ℝ) =
              t ^ k.1 + ∑ m ∈ Finset.range k.1, t ^ m * (k.1.choose m : ℝ) := by
            rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
              Nat.cast_one, mul_one, add_comm]
            congr 1
            apply Finset.sum_congr rfl; intro m _; simp
          rw [htop, add_sub_cancel_left]
          refine Finset.sum_bij (fun m hm => ⟨m, by have := Finset.mem_range.mp hm; have := k.2; omega⟩)
            ?_ ?_ ?_ ?_
          · intro m hm; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩
          · intro m₁ _ m₂ _ h; exact congr_arg Fin.val h
          · intro j hj; exact ⟨j.1, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩
          · intro m _; rfl
        simp_rw [hbin]
        have hpush : ∀ k : Fin (d + 2),
            ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => j.1 < k.1),
              (t ^ j.1 * ((k.1.choose j.1 : ℕ) : ℝ)) • c k =
            ∑ j : Fin (d + 1),
              if j.1 < k.1 then (t ^ j.1 * ((k.1.choose j.1 : ℕ) : ℝ)) • c k else 0 := by
          intro k; rw [Finset.sum_filter]
        simp_rw [hpush]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        dsimp only [c']
        rw [Finset.smul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro k _
        split_ifs
        · rw [smul_smul]
        · rfl
      rwa [heq] at hmem
    have hlead_mem : c' ⟨d, Nat.lt_succ_self d⟩ ∈ W := ih c' hdiff ⟨d, Nat.lt_succ_self d⟩
    have hlead_eq : c' ⟨d, Nat.lt_succ_self d⟩ = (((d + 1 : ℕ) : ℝ)) • c (Fin.last (d + 1)) := by
      dsimp only [c']
      rw [Finset.sum_eq_single (Fin.last (d + 1))]
      · simp [Fin.last, Nat.choose_succ_self_right]
      · intro k hk hne
        have hlt : d < k.1 := (Finset.mem_filter.mp hk).2
        have hle : k.1 < d + 2 := k.2
        exact absurd (Fin.ext (by simp [Fin.last]; omega)) hne
      · intro h
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.last]⟩) h
    rw [hlead_eq] at hlead_mem
    have htop_mem : c (Fin.last (d + 1)) ∈ W := by
      have hne : (((d + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have := Submodule.smul_mem W ((((d + 1 : ℕ) : ℝ))⁻¹) hlead_mem
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
    have hlow : ∀ t : ℝ, (∑ k : Fin (d + 1), t ^ k.1 • c k.castSucc) ∈ W := by
      intro t
      have h1 := hc t
      rw [Fin.sum_univ_castSucc] at h1
      have h2 := Submodule.sub_mem W h1 (Submodule.smul_mem W (t ^ (d + 1)) htop_mem)
      simpa [Fin.last] using h2
    have hlow_mem := ih (fun k => c k.castSucc) hlow
    intro k
    refine Fin.lastCases htop_mem (fun j => hlow_mem j) k

lemma T_op_mem_of_tenAct_closed (l : ℕ)
    {W : Submodule ℝ (ESpace (Word (Torus l) ((l + 3) ^ 3)))}
    (hW : ∀ g u, u ∈ W → tenAct l g u ∈ W)
    (a b : Fin ((l + 3) ^ 3)) {u : ESpace (Word (Torus l) ((l + 3) ^ 3))} (hu : u ∈ W) :
    T_op (Torus l) ((l + 3) ^ 3) a b u ∈ W := by
  let N : ℕ := (l + 3) ^ 3
  let c : Fin (N + 1) → ESpace (Word (Torus l) N) := fun k =>
    toE fun w => ∑ S ∈ Finset.powersetCard k.1 (Finset.univ : Finset (Torus l)),
      ∑ z : Word (Torus l) N,
        (∏ x ∈ S, if w x = a ∧ z x = b then (1 : ℝ) else 0) *
        (∏ x ∈ Finset.univ \ S, if w x = z x then (1 : ℝ) else 0) * u.ofLp z
  have hpoly : ∀ t : ℝ, (∑ k : Fin (N + 1), t ^ k.1 • c k) ∈ W := by
    intro t
    let gt : Fin N → Fin N → ℝ := fun i j =>
      (if i = j then (1 : ℝ) else 0) + t * (if i = a ∧ j = b then (1 : ℝ) else 0)
    have heq : tenAct l gt u = ∑ k : Fin (N + 1), t ^ k.1 • c k := by
      ext w
      rw [tenAct_apply, WithLp.ofLp_sum, Finset.sum_apply]
      have hexp : ∀ z : Word (Torus l) N,
          ∏ x : Torus l, gt (w x) (z x) =
            ∑ S : Finset (Torus l),
              t ^ S.card * ((∏ x ∈ S, if w x = a ∧ z x = b then (1 : ℝ) else 0) *
                (∏ x ∈ Finset.univ \ S, if w x = z x then (1 : ℝ) else 0)) := by
        intro z
        have hpa := Finset.prod_add (s := (Finset.univ : Finset (Torus l)))
          (f := fun x => if w x = z x then (1 : ℝ) else 0)
          (g := fun x => t * (if w x = a ∧ z x = b then (1 : ℝ) else 0))
        rw [hpa]
        refine Finset.sum_bij (fun (S : Finset (Torus l)) _ => Finset.univ \ S)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro S₁ _ S₂ _ h
          have h' : Finset.univ \ (Finset.univ \ S₁) = Finset.univ \ (Finset.univ \ S₂) :=
            congr_arg (fun T : Finset (Torus l) => Finset.univ \ T) h
          rwa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S₁),
            Finset.sdiff_sdiff_eq_self (Finset.subset_univ S₂)] at h'
        · intro T _
          exact ⟨Finset.univ \ T, Finset.mem_powerset.mpr (Finset.subset_univ _),
            Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)⟩
        · intro S _
          rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S), Finset.prod_mul_distrib,
            Finset.prod_const]
          ring
      simp_rw [hexp, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hfib : ∀ S : Finset (Torus l), S.card ∈ Finset.range (N + 1) := by
        intro S
        have hle : S.card ≤ Fintype.card (Torus l) := Finset.card_le_univ S
        have hcard : Fintype.card (Torus l) = N := by simp [Torus, N]
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (N + 1)) (g := Finset.card) (fun S _ => hfib S)]
      refine Finset.sum_bij (fun k hk => (⟨k, Finset.mem_range.mp hk⟩ : Fin (N + 1)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro k₁ _ k₂ _ h; exact congr_arg Fin.val h
      · intro k _; exact ⟨k.1, Finset.mem_range.mpr k.2, Fin.ext rfl⟩
      · intro k hk
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, c, toE, Finset.mul_sum]
        have hpc : Finset.univ.filter (fun S : Finset (Torus l) => S.card = k) =
            Finset.powersetCard k (Finset.univ : Finset (Torus l)) := by
          ext S; simp [Finset.mem_powersetCard]
        rw [hpc]
        apply Finset.sum_congr rfl; intro S hS
        have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
        rw [hSc]
        apply Finset.sum_congr rfl; intro z _; ring
    rw [← heq]
    exact hW gt u hu
  have hc1_mem : c ⟨1, by have : 1 ≤ N := Nat.one_le_pow 3 (l + 3) (by omega); omega⟩ ∈ W :=
    poly_coeff_mem_submodule W N c hpoly ⟨1, by have : 1 ≤ N := Nat.one_le_pow 3 (l + 3) (by omega); omega⟩
  have hc1_eq : c ⟨1, by have : 1 ≤ N := Nat.one_le_pow 3 (l + 3) (by omega); omega⟩ =
      T_op (Torus l) N a b u := by
    ext w
    rw [T_op_apply]
    dsimp only [c, toE]
    rw [WithLp.ofLp_toLp]
    symm
    refine Finset.sum_bij (fun (x : Torus l) _ => ({x} : Finset (Torus l)))
      (fun x _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton x⟩) ?_ ?_ ?_
    · intro x₁ _ x₂ _ h; exact Finset.singleton_injective h
    · intro S hS
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
      exact ⟨x, Finset.mem_univ _, rfl⟩
    · intro x _
      symm
      by_cases hwa : w x = a
      · simp only [hwa, ite_true]
        rw [Finset.sum_eq_single (Function.update w x b)]
        · rw [Finset.prod_singleton]
          have h1 : (if a = a ∧ Function.update w x b x = b then (1 : ℝ) else 0) = 1 := by simp
          have h2 : ∏ y ∈ Finset.univ \ {x},
              (if w y = Function.update w x b y then (1 : ℝ) else 0) = 1 := by
            apply Finset.prod_eq_one; intro y hy
            have hne : y ≠ x := by simpa using hy
            simp [Function.update, hne]
          rw [hwa, h1, h2]; ring
        · intro z _ hne
          by_cases hzb : z x = b
          · have hex : ∃ y : Torus l, y ≠ x ∧ w y ≠ z y := by
              by_contra hall; push Not at hall
              apply hne; funext y
              by_cases hyx : y = x
              · subst hyx; simp [hzb]
              · simp [Function.update, hyx, hall y hyx]
            obtain ⟨y, hyx, hwy⟩ := hex
            have hmem : y ∈ Finset.univ \ {x} := by simp [hyx]
            rw [Finset.prod_eq_zero hmem (by simp [hwy]), mul_zero, zero_mul]
          · rw [Finset.prod_singleton, ite_eq_right_iff.mpr (fun hc => absurd hc.2 hzb), zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hwa, ite_false]
        apply Finset.sum_eq_zero; intro z _
        rw [Finset.prod_singleton, ite_eq_right_iff.mpr (fun hc => absurd hc.1 hwa), zero_mul, zero_mul]
  rwa [hc1_eq] at hc1_mem

lemma T_op_mem_OrbitSpan (l : ℕ) (v : ESpace (Word (Torus l) ((l + 3) ^ 3)))
    (a b : Fin ((l + 3) ^ 3)) {u : ESpace (Word (Torus l) ((l + 3) ^ 3))}
    (hu : u ∈ OrbitSpan l v) :
    T_op (Torus l) ((l + 3) ^ 3) a b u ∈ OrbitSpan l v :=
  T_op_mem_of_tenAct_closed l (fun g _ hw => tenAct_mem_OrbitSpan l v g hw) a b hu

lemma weightProj_mem_of_T_op_closed {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ}
    {K : Submodule ℝ (ESpace (Word X N))}
    (hK : ∀ a : Fin N, ∀ u ∈ K, T_op X N a a u ∈ K)
    (nu : Fin N → ℕ) {u : ESpace (Word X N)} (hu : u ∈ K) :
    toE (fun w => if colorCount w = nu then u.ofLp w else 0) ∈ K := by
  let M : ℕ := Fintype.card X
  have hsingle : ∀ (a : Fin N) (k : ℕ) (v : ESpace (Word X N)), v ∈ K →
      toE (fun w => if colorCount w a = k then v.ofLp w else 0) ∈ K := by
    intro a k v hv
    let step (m : ℕ) (x : ESpace (Word X N)) : ESpace (Word X N) :=
      ((1 : ℝ) / ((k : ℝ) - (m : ℝ))) • (T_op X N a a x - (m : ℝ) • x)
    let applyList (L : List ℕ) (x : ESpace (Word X N)) : ESpace (Word X N) :=
      L.foldr step x
    have hL_mem : ∀ (L : List ℕ) (x : ESpace (Word X N)), x ∈ K → applyList L x ∈ K := by
      intro L
      induction L with
      | nil => intro x hx; exact hx
      | cons m tl ih =>
        intro x hx
        have htl := ih x hx
        exact Submodule.smul_mem K _ (Submodule.sub_mem K (hK a _ htl) (Submodule.smul_mem K _ htl))
    have hL_apply : ∀ (L : List ℕ) (x : ESpace (Word X N)) (w : Word X N),
        (applyList L x).ofLp w =
          (L.map fun (m : ℕ) => ((colorCount w a : ℝ) - (m : ℝ)) / ((k : ℝ) - (m : ℝ))).prod * x.ofLp w := by
      intro L
      induction L with
      | nil => intro x w; simp [applyList]
      | cons m tl ih =>
        intro x w
        simp only [applyList, List.foldr_cons, step, List.map_cons, List.prod_cons,
          WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [T_op_diag_apply, ih x w]
        ring
    let L0 : List ℕ := ((Finset.range (M + 1)).erase k).toList
    have heq : applyList L0 v = toE (fun w => if colorCount w a = k then v.ofLp w else 0) := by
      ext w
      dsimp only [toE]
      rw [WithLp.ofLp_toLp, hL_apply]
      by_cases hck : colorCount w a = k
      · rw [ite_eq_left_iff.mpr (fun hc => absurd hck hc), hck]
        have h1 : (L0.map fun (m : ℕ) => ((k : ℝ) - (m : ℝ)) / ((k : ℝ) - (m : ℝ))).prod = 1 := by
          apply List.prod_eq_one
          intro r hr
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
          have hne : m ≠ k := (Finset.mem_erase.mp (Finset.mem_toList.mp hm)).1
          have hsub : (k : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
          exact div_self hsub
        rw [h1, one_mul]
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hck)]
        have hmem : colorCount w a ∈ L0 := by
          rw [Finset.mem_toList]
          refine Finset.mem_erase.mpr ⟨hck, Finset.mem_range.mpr ?_⟩
          have hle : colorCount w a ≤ M := Finset.card_le_univ _
          omega
        have h0mem : (0 : ℝ) ∈ L0.map fun (m : ℕ) => ((colorCount w a : ℝ) - (m : ℝ)) / ((k : ℝ) - (m : ℝ)) :=
          List.mem_map.mpr ⟨colorCount w a, hmem, by simp⟩
        rw [List.prod_eq_zero h0mem, zero_mul]
    rw [← heq]
    exact hL_mem L0 v hv
  have hfold : ∀ (S : Finset (Fin N)) (v : ESpace (Word X N)), v ∈ K →
      toE (fun w => if ∀ a ∈ S, colorCount w a = nu a then v.ofLp w else 0) ∈ K := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro v hv
      have : toE (fun w => if ∀ a ∈ (∅ : Finset (Fin N)), colorCount w a = nu a then v.ofLp w else 0) = v := by
        ext w; simp [toE]
      rwa [this]
    | @insert a s ha ih =>
      intro v hv
      have h1 := ih v hv
      have h2 := hsingle a (nu a) _ h1
      have heq : toE (fun w => if colorCount w a = nu a then
          (toE (fun w => if ∀ b ∈ s, colorCount w b = nu b then v.ofLp w else 0)).ofLp w else 0) =
          toE (fun w => if ∀ b ∈ insert a s, colorCount w b = nu b then v.ofLp w else 0) := by
        ext w
        simp only [toE, WithLp.ofLp_toLp, Finset.mem_insert]
        by_cases h1 : colorCount w a = nu a <;> by_cases h2 : ∀ b ∈ s, colorCount w b = nu b
        · simp [h1]
        · simp [h1]
        · simp [h1]
        · simp [h1]
      rwa [heq] at h2
  have hfull := hfold Finset.univ u hu
  have heq : toE (fun w => if ∀ a ∈ (Finset.univ : Finset (Fin N)), colorCount w a = nu a then u.ofLp w else 0) =
      toE (fun w => if colorCount w = nu then u.ofLp w else 0) := by
    ext w
    simp only [toE, WithLp.ofLp_toLp, Finset.mem_univ, true_implies]
    by_cases h : colorCount w = nu
    · simp [h]
    · have h' : ¬ ∀ a, colorCount w a = nu a := fun hall => h (funext hall)
      simp [h, h']
  rwa [heq] at hfull

noncomputable def WordEigenspace (l : ℕ) (lam : ℝ) :
    Submodule ℝ (ESpace (Word (Torus l) ((l + 3) ^ 3))) :=
  LinearMap.ker (HPermOp l - lam • LinearMap.id)

noncomputable def PermEigenspace (l : ℕ) (lam : ℝ) :
    Submodule ℝ (ESpace (Equiv.Perm (Torus l))) :=
  LinearMap.ker (torusGen l (permAct l) - lam • LinearMap.id)

noncomputable def TopSpace (l : ℕ) (lam : ℝ) (nu : Fin ((l + 3) ^ 3) → ℕ) :
    Submodule ℝ (ESpace (Word (Torus l) ((l + 3) ^ 3))) :=
  { carrier := { v | v ∈ WordEigenspace l lam ∧ IsTopVec (Torus l) ((l + 3) ^ 3) v nu }, add_mem' := fun ⟨h1, ht1⟩ ⟨h2, ht2⟩ =>
      ⟨Submodule.add_mem _ h1 h2,
        ⟨fun w hw => by simp [ht1.1 w hw, ht2.1 w hw],
         fun a b hab => by rw [map_add, ht1.2 a b hab, ht2.2 a b hab, add_zero]⟩⟩,
    zero_mem' := ⟨Submodule.zero_mem _, ⟨fun _ _ => rfl, fun _ _ _ => map_zero _⟩⟩,
    smul_mem' := fun c _ ⟨h1, ht1⟩ =>
      ⟨Submodule.smul_mem _ c h1,
        ⟨fun w hw => by simp [ht1.1 w hw],
         fun a b hab => by rw [map_smul, ht1.2 a b hab, smul_zero]⟩⟩ }

lemma eigenspace_eq_iSup_orbitSpan (l : ℕ) (lam : ℝ) :
    WordEigenspace l lam =
      ⨆ (nu : Fin ((l + 3) ^ 3) → ℕ), ⨆ (v : TopSpace l lam nu), OrbitSpan l v.1 := by
  classical
  let N : ℕ := (l + 3) ^ 3
  let S_top : Submodule ℝ (ESpace (Word (Torus l) N)) :=
    ⨆ (nu : Fin N → ℕ), ⨆ (v : TopSpace l lam nu), OrbitSpan l v.1
  have hle : S_top ≤ WordEigenspace l lam := by
    refine iSup_le fun nu => iSup_le fun v => Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    show ((HPermOp l - lam • LinearMap.id) : ESpace (Word (Torus l) ((l + 3) ^ 3)) →ₗ[ℝ] _) (tenAct l g v.1) = 0
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [← tenAct_comm_HPermOp]
    have hv : HPermOp l v.1 = lam • v.1 := sub_eq_zero.mp v.2.1
    rw [hv, map_smul, sub_self]
  refine le_antisymm ?_ hle
  have hS_Top : ∀ (a b : Fin N) (u : ESpace (Word (Torus l) N)),
      u ∈ S_top → T_op (Torus l) N a b u ∈ S_top := by
    intro a b u hu
    have hmap : Submodule.map (T_op (Torus l) N a b) S_top ≤ S_top := by
      dsimp only [S_top]
      rw [Submodule.map_iSup]
      refine iSup_le fun nu => ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun v => ?_
      refine le_trans ?_ (le_iSup_of_le nu (le_iSup_of_le v le_rfl))
      rintro _ ⟨x, hx, rfl⟩
      exact T_op_mem_OrbitSpan l v.1 a b hx
    exact hmap ⟨u, hu, rfl⟩
  let K : Submodule ℝ (ESpace (Word (Torus l) N)) := WordEigenspace l lam ⊓ S_topᗮ
  have hK_Top : ∀ (a b : Fin N) (u : ESpace (Word (Torus l) N)),
      u ∈ K → T_op (Torus l) N a b u ∈ K := by
    intro a b u ⟨huE, huO⟩
    refine ⟨?_, ?_⟩
    · show ((HPermOp l - lam • LinearMap.id) : ESpace (Word (Torus l) ((l + 3) ^ 3)) →ₗ[ℝ] _) (T_op (Torus l) N a b u) = 0
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      have hu_eig : HPermOp l u = lam • u := sub_eq_zero.mp huE
      rw [HPermOp_comm_T_op, hu_eig, map_smul, sub_self]
    · change T_op (Torus l) N a b u ∈ S_topᗮ
      rw [Submodule.mem_orthogonal]
      intro x hx
      rw [T_op_adjoint]
      exact Submodule.inner_right_of_mem_orthogonal (hS_Top b a x hx) huO
  have hK_bot : K = ⊥ := by
    by_contra hne
    obtain ⟨u, huK, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    let Wset : Finset (Fin N → ℕ) :=
      Finset.univ.image (fun w : Word (Torus l) N => colorCount w)
    have hex_nu : ∃ nu ∈ Wset, ∃ x ∈ K ⊓ WeightSpace (Torus l) N nu, x ≠ 0 := by
      have hex_w : ∃ w : Word (Torus l) N, u.ofLp w ≠ 0 := by
        by_contra h0; push Not at h0; exact hu_ne (by ext w; exact h0 w)
      obtain ⟨w0, hw0⟩ := hex_w
      let nu0 := colorCount w0
      refine ⟨nu0, Finset.mem_image.mpr ⟨w0, Finset.mem_univ _, rfl⟩,
        toE (fun w => if colorCount w = nu0 then u.ofLp w else 0), ⟨?_, ?_⟩, ?_⟩
      · exact weightProj_mem_of_T_op_closed (fun a x hx => hK_Top a a x hx) nu0 huK
      · intro w hcc; simp [toE, hcc]
      · intro h0
        have := congr_arg (fun z : ESpace (Word (Torus l) N) => z.ofLp w0) h0
        simp [toE, nu0] at this
        exact hw0 this
    let Active := Wset.filter fun nu => ∃ x ∈ K ⊓ WeightSpace (Torus l) N nu, x ≠ 0
    have hAct_ne : Active.Nonempty := by
      obtain ⟨nu, hnu, hx⟩ := hex_nu
      exact ⟨nu, Finset.mem_filter.mpr ⟨hnu, hx⟩⟩
    obtain ⟨nu_min, hmin_mem, hmin_le⟩ :=
      Finset.exists_min_image Active (fun nu => ∑ a : Fin N, a.1 * nu a) hAct_ne
    obtain ⟨x, ⟨hxK, hxW⟩, hx_ne⟩ := (Finset.mem_filter.mp hmin_mem).2
    have hx_top : IsTopVec (Torus l) N x nu_min := by
      refine ⟨hxW, fun a b hab => ?_⟩
      by_contra hT_ne
      let y := T_op (Torus l) N a b x
      have hyK : y ∈ K := hK_Top a b x hxK
      have hex_w : ∃ w : Word (Torus l) N, y.ofLp w ≠ 0 := by
        by_contra h0; push Not at h0; exact hT_ne (by ext w; exact h0 w)
      obtain ⟨w1, hw1⟩ := hex_w
      have hy_cc : ∀ w : Word (Torus l) N, y.ofLp w ≠ 0 →
          colorCount w = fun c => if c = a then nu_min a + 1 else if c = b then nu_min b - 1 else nu_min c := by
        intro w hw
        rw [T_op_apply] at hw
        have hex_site : ∃ s : Torus l, w s = a ∧ x.ofLp (Function.update w s b) ≠ 0 := by
          by_contra hall; push Not at hall
          apply hw; apply Finset.sum_eq_zero; intro s _
          split_ifs with hs
          · exact hall s hs
          · rfl
        obtain ⟨s, hws, hxs⟩ := hex_site
        have hcc_upd : colorCount (Function.update w s b) = nu_min := by
          by_contra hne'; exact hxs (hxW _ hne')
        funext c
        have hne_ab : a ≠ b := ne_of_lt hab
        have hrel : ∀ c : Fin N, colorCount (Function.update w s b) c =
            if c = b then colorCount w b + 1 else if c = a then colorCount w a - 1 else colorCount w c := by
          intro c
          unfold colorCount
          by_cases hcb : c = b
          · rw [hcb]; simp only [ite_true]
            have hset : Finset.univ.filter (fun z : Torus l => Function.update w s b z = b) =
                insert s (Finset.univ.filter fun z : Torus l => w z = b) := by
              ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hzs : z = s
              · subst hzs; simp
              · simp [Function.update, hzs]
            have hnot : s ∉ Finset.univ.filter (fun z : Torus l => w z = b) := by
              simp [hws, hne_ab]
            rw [hset, Finset.card_insert_of_notMem hnot]
          · simp only [hcb, ite_false]
            by_cases hca : c = a
            · rw [hca]; simp only [ite_true]
              have hset : Finset.univ.filter (fun z : Torus l => Function.update w s b z = a) =
                  (Finset.univ.filter fun z : Torus l => w z = a).erase s := by
                ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                by_cases hzs : z = s
                · subst hzs; simp [hne_ab.symm]
                · simp [Function.update, hzs]
              have hmem_s : s ∈ Finset.univ.filter (fun z : Torus l => w z = a) := by simp [hws]
              rw [hset, Finset.card_erase_of_mem hmem_s]
            · simp only [hca, ite_false]
              congr 1; ext z
              by_cases hzs : z = s
              · subst hzs; simp [Ne.symm hcb, hws, Ne.symm hca]
              · simp [Function.update, hzs]
        have hcb_eq := congr_fun hcc_upd b
        rw [hrel b] at hcb_eq; simp only [ite_true] at hcb_eq
        have hca_eq := congr_fun hcc_upd a
        rw [hrel a] at hca_eq; simp only [hne_ab, ite_false, ite_true] at hca_eq
        have hwa_pos : 1 ≤ colorCount w a :=
          Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hws⟩⟩
        have hcc_c := congr_fun hcc_upd c
        rw [hrel c] at hcc_c
        by_cases hca : c = a
        · rw [hca]; simp only [ite_true]; rw [hca] at hcc_c; simp only [hne_ab, ite_false, ite_true] at hcc_c; omega
        · simp only [hca, ite_false]
          by_cases hcb : c = b
          · rw [hcb]; simp only [ite_true]; rw [hcb] at hcc_c; simp only [ite_true] at hcc_c; omega
          · simp only [hcb, ite_false, hca] at hcc_c ⊢; exact hcc_c
      let nu' := colorCount w1
      have hnu'_eq : nu' = fun c => if c = a then nu_min a + 1 else if c = b then nu_min b - 1 else nu_min c :=
        hy_cc w1 hw1
      have hyW : y ∈ WeightSpace (Torus l) N nu' := by
        intro w hcc
        by_contra hne'
        exact hcc ((hy_cc w hne').trans hnu'_eq.symm)
      have hnu'_act : nu' ∈ Active :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w1, Finset.mem_univ _, rfl⟩, y, ⟨hyK, hyW⟩, hT_ne⟩
      have hle_sum := hmin_le nu' hnu'_act
      have hnb_pos : 1 ≤ nu_min b := by
        have hb0 := congr_fun hnu'_eq b
        have hne_ba : b ≠ a := ne_of_gt hab
        simp only [hne_ba, ite_false, ite_true] at hb0
        have hex_site : ∃ s : Torus l, w1 s = a ∧ x.ofLp (Function.update w1 s b) ≠ 0 := by
          rw [T_op_apply] at hw1
          by_contra hall; push Not at hall
          apply hw1; apply Finset.sum_eq_zero; intro s _
          split_ifs with hs; exact hall s hs; rfl
        obtain ⟨s, _, hxs⟩ := hex_site
        have hcc_upd : colorCount (Function.update w1 s b) = nu_min := by
          by_contra hne'; exact hxs (hxW _ hne')
        rw [← congr_fun hcc_upd b]
        exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      have hlt_sum : ∑ c : Fin N, c.1 * nu' c < ∑ c : Fin N, c.1 * nu_min c := by
        have hne_ab : a ≠ b := ne_of_lt hab
        have hsplit1 : ∑ c : Fin N, c.1 * nu' c =
            a.1 * nu' a + b.1 * nu' b + ∑ c ∈ (Finset.univ.erase a).erase b, c.1 * nu' c := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_ab.symm, Finset.mem_univ b⟩)]
          ring
        have hsplit2 : ∑ c : Fin N, c.1 * nu_min c =
            a.1 * nu_min a + b.1 * nu_min b + ∑ c ∈ (Finset.univ.erase a).erase b, c.1 * nu_min c := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_ab.symm, Finset.mem_univ b⟩)]
          ring
        have hrest : ∑ c ∈ (Finset.univ.erase a).erase b, c.1 * nu' c =
            ∑ c ∈ (Finset.univ.erase a).erase b, c.1 * nu_min c := by
          apply Finset.sum_congr rfl; intro c hc
          have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
          have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          rw [congr_fun hnu'_eq c]; simp [hca, hcb]
        have ha_eq : nu' a = nu_min a + 1 := by rw [congr_fun hnu'_eq a]; simp
        have hb_eq : nu' b = nu_min b - 1 := by rw [congr_fun hnu'_eq b]; simp [hne_ab.symm]
        rw [hsplit1, hsplit2, hrest, ha_eq, hb_eq]
        have hlt_ab : a.1 < b.1 := hab
        have hmul_add : a.1 * (nu_min a + 1) = a.1 * nu_min a + a.1 := Nat.mul_succ a.1 (nu_min a)
        have hmul_sub : b.1 * (nu_min b - 1) + b.1 = b.1 * nu_min b := by
          cases hnb : nu_min b with
          | zero => omega
          | succ k => simp [Nat.mul_succ]
        omega
      omega
    have hx_in_S : x ∈ S_top :=
      Submodule.mem_iSup_of_mem nu_min
        (Submodule.mem_iSup_of_mem (⟨x, ⟨hxK.1, hx_top⟩⟩ : TopSpace l lam nu_min) (self_mem_OrbitSpan l x))
    have h0 : inner ℝ x x = 0 := Submodule.inner_right_of_mem_orthogonal hx_in_S hxK.2
    exact hx_ne (inner_self_eq_zero.mp h0)
  intro u huE
  let bS := stdOrthonormalBasis ℝ S_top
  let p : ESpace (Word (Torus l) N) := ∑ i, inner ℝ ((bS i : S_top) : ESpace (Word (Torus l) N)) u • (bS i : S_top).1
  have hp_mem : p ∈ S_top := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bS i).2
  have hdiff_orth : u - p ∈ S_topᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    have hx_eq : (⟨x, hx⟩ : S_top) = ∑ i, inner ℝ (bS i) ⟨x, hx⟩ • bS i := (bS.sum_repr' ⟨x, hx⟩).symm
    have hx_coe : x = ∑ i, inner ℝ ((bS i : S_top) : ESpace (Word (Torus l) N)) x • (bS i : S_top).1 := by
      have := congr_arg Subtype.val hx_eq; simpa using this
    rw [hx_coe, sum_inner]
    apply Finset.sum_eq_zero; intro i _
    rw [inner_smul_left, conj_trivial, inner_sub_right]
    have hp_i : inner ℝ ((bS i : S_top) : ESpace (Word (Torus l) N)) p =
        inner ℝ ((bS i : S_top) : ESpace (Word (Torus l) N)) u := by
      dsimp only [p]
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_right]
        have h1 : inner ℝ ((bS i : S_top) : ESpace (Word (Torus l) N)) (bS i : S_top).1 = 1 := by
          change inner ℝ (bS i) (bS i) = 1
          rw [real_inner_self_eq_norm_sq, bS.orthonormal.1 i, one_pow]
        rw [h1, mul_one]
      · intro j _ hne
        rw [inner_smul_right]
        have h0 : inner ℝ ((bS i : S_top) : ESpace (Word (Torus l) N)) (bS j : S_top).1 = 0 := by
          change inner ℝ (bS i) (bS j) = 0
          exact bS.orthonormal.2 hne.symm
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hp_i, sub_self, mul_zero]
  have hdiff : u - p ∈ K := ⟨Submodule.sub_mem _ huE (hle hp_mem), hdiff_orth⟩
  rw [hK_bot, Submodule.mem_bot] at hdiff
  have hu_eq : u = p := sub_eq_zero.mp hdiff
  rw [hu_eq]; exact hp_mem

def VPermTorus (l k : ℕ) : Submodule ℝ (ESpace (Equiv.Perm (Torus l))) :=
  Submodule.span ℝ { v : ESpace (Equiv.Perm (Torus l)) |
    ∃ S : Finset (Torus l), S.card ≤ k ∧
      ∀ π₁ π₂ : Equiv.Perm (Torus l), (∀ y ∈ S, π₁ y = π₂ y) → v.ofLp π₁ = v.ofLp π₂ }

lemma VPermTorus_torusGen_inv (l k : ℕ) :
    ∀ v ∈ VPermTorus l k, torusGen l (permAct l) v ∈ VPermTorus l k := by
  intro v hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro f ⟨S, hSc, hf⟩
    apply Submodule.subset_span
    refine ⟨S, hSc, fun π₁ π₂ hagree => ?_⟩
    rw [torusGen_apply, torusGen_apply]
    congr 1; apply Finset.sum_congr rfl; intro e _
    have h1 : f.ofLp π₁ = f.ofLp π₂ := hf π₁ π₂ hagree
    have h2 : f.ofLp ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) π₁) =
        f.ofLp ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) π₂) := by
      apply hf; intro y hy
      simp only [permAct, Equiv.trans_apply, hagree y hy]
    rw [h1, h2]
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

private lemma card_words_fin (m : ℕ) (nu : Fin m → ℕ) (z0 : Fin m)
    (hsum : ∑ a : Fin m, nu a = m) :
    let p : ℕ := m - nu z0
    (Finset.univ.filter (fun h : Word (Fin m) m => colorCount h = nu)).card =
      m.choose p * multiCoeff nu z0 := by
  intro p
  have hnu0_le : nu z0 ≤ m := by
    rw [← hsum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ z0)
  have hp_sum : ∑ a ∈ Finset.univ.erase z0, nu a = p := by
    have h1 : nu z0 + ∑ a ∈ Finset.univ.erase z0, nu a = m := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ z0)]; exact hsum
    omega
  let Hnu : Finset (Word (Fin m) m) := Finset.univ.filter (fun h => colorCount h = nu)
  let supp : Word (Fin m) m → Finset (Fin m) := fun h => Finset.univ.filter fun c => h c ≠ z0
  have hmaps : ∀ h ∈ Hnu, supp h ∈ Finset.powersetCard p (Finset.univ : Finset (Fin m)) := by
    intro h hh
    have hcc : colorCount h = nu := (Finset.mem_filter.mp hh).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    have hdisj : Disjoint (supp h) (Finset.univ.filter fun c : Fin m => h c = z0) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    have hunion : supp h ∪ Finset.univ.filter (fun c : Fin m => h c = z0) = Finset.univ := by
      ext c; simp only [supp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em' (h c = z0)
    have h1 : (supp h).card + (Finset.univ.filter fun c : Fin m => h c = z0).card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have h2 : (Finset.univ.filter fun c : Fin m => h c = z0).card = nu z0 := congr_fun hcc z0
    omega
  change Hnu.card = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ A ∈ Finset.powersetCard p (Finset.univ : Finset (Fin m)),
      (Hnu.filter fun h => supp h = A).card = multiCoeff nu z0 := by
    intro A hA
    have hfilt : Hnu.filter (fun h => supp h = A) =
        Finset.univ.filter (fun h : Word (Fin m) m =>
          colorCount h = nu ∧ Finset.univ.filter (fun c => h c ≠ z0) = A) := by
      ext h; simp [Hnu, supp]
    rw [hfilt]
    exact card_words_with_support nu z0 A ((Finset.mem_powersetCard.mp hA).2.trans hp_sum.symm)
      (by simpa using hsum)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma P_bij_OrbitSpan_bound (l : ℕ) (nu : Fin ((l + 3) ^ 3) → ℕ)
    (hsum : ∑ a : Fin ((l + 3) ^ 3), nu a = (l + 3) ^ 3)
    {v : ESpace (Word (Torus l) ((l + 3) ^ 3))}
    (hv : v ∈ WeightSpace (Torus l) ((l + 3) ^ 3) nu) :
    let N : ℕ := (l + 3) ^ 3
    let z0 : Fin N := ⟨0, by positivity⟩
    let p : ℕ := N - nu z0
    Submodule.map (P_bij l) (OrbitSpan l v) ≤ VPermTorus l p ∧
      Module.finrank ℝ (Submodule.map (P_bij l) (OrbitSpan l v)) ≤
        N.choose p * multiCoeff nu z0 := by
  intro N z0 p
  have hnu0_le : nu z0 ≤ N := by
    dsimp only [N]; rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ z0)
  have hp_sum : ∑ a ∈ Finset.univ.erase z0, nu a = p := by
    have h1 : nu z0 + ∑ a ∈ Finset.univ.erase z0, nu a = N := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ z0)]; exact hsum
    omega
  let Hnu : Finset (Word (Fin N) N) := Finset.univ.filter (fun h => colorCount h = nu)
  let fh : Word (Fin N) N → ESpace (Equiv.Perm (Torus l)) := fun h =>
    toE fun π => v.ofLp (fun x => h (torusEquivFin l (π⁻¹ x)))
  have hfh_mem : ∀ h ∈ Hnu, fh h ∈ VPermTorus l p := by
    intro h hh
    have hcc : colorCount h = nu := (Finset.mem_filter.mp hh).2
    let S : Finset (Torus l) := Finset.univ.filter fun y => h (torusEquivFin l y) ≠ z0
    have hSc : S.card = p := by
      have hdisj : Disjoint S (Finset.univ.filter fun y : Torus l => h (torusEquivFin l y) = z0) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
      have hunion : S ∪ Finset.univ.filter (fun y : Torus l => h (torusEquivFin l y) = z0) = Finset.univ := by
        ext y; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em' (h (torusEquivFin l y) = z0)
      have h1 : S.card + (Finset.univ.filter fun y : Torus l => h (torusEquivFin l y) = z0).card =
          Fintype.card (Torus l) := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      have h2 : (Finset.univ.filter fun y : Torus l => h (torusEquivFin l y) = z0).card = nu z0 := by
        rw [← congr_fun hcc z0]
        unfold colorCount
        refine Finset.card_bij (fun y _ => torusEquivFin l y) ?_ ?_ ?_
        · intro y hy; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
        · intro y₁ _ y₂ _ heq; exact (torusEquivFin l).injective heq
        · intro c hc
          refine ⟨(torusEquivFin l).symm c, ?_, by simp⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hc).2⟩
      have h3 : Fintype.card (Torus l) = N := by simp [Torus, N]
      omega
    apply Submodule.subset_span
    refine ⟨S, hSc.le, fun π₁ π₂ hagree => ?_⟩
    dsimp only [fh, toE]
    rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    apply congr_arg v.ofLp; funext x
    by_cases h1 : π₁⁻¹ x ∈ S
    · have h2 : π₂ (π₁⁻¹ x) = x := by rw [← hagree (π₁⁻¹ x) h1]; exact Equiv.apply_symm_apply π₁ x
      have h3 : π₂⁻¹ x = π₁⁻¹ x := by
        calc π₂⁻¹ x = π₂⁻¹ (π₂ (π₁⁻¹ x)) := congr_arg (fun z => π₂⁻¹ z) h2.symm
          _ = π₁⁻¹ x := Equiv.symm_apply_apply π₂ (π₁⁻¹ x)
      rw [h3]
    · have h2 : π₂⁻¹ x ∉ S := by
        intro hmem
        have h3 : π₁ (π₂⁻¹ x) = x := by rw [hagree (π₂⁻¹ x) hmem]; exact Equiv.apply_symm_apply π₂ x
        have h4 : π₁⁻¹ x = π₂⁻¹ x := by
          calc π₁⁻¹ x = π₁⁻¹ (π₁ (π₂⁻¹ x)) := congr_arg (fun z => π₁⁻¹ z) h3.symm
            _ = π₂⁻¹ x := Equiv.symm_apply_apply π₁ (π₂⁻¹ x)
        exact h1 (h4.symm ▸ hmem)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1 h2
      rw [h1, h2]
  have hspan_le : Submodule.map (P_bij l) (OrbitSpan l v) ≤
      Submodule.span ℝ (fh '' (Hnu : Set (Word (Fin N) N))) := by
    rintro _ ⟨u, hu, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨g, rfl⟩
      have hrew : P_bij l (tenAct l g v) =
          ∑ h ∈ Hnu, (∏ c : Fin N, g c (h c)) • fh h := by
        ext π
        rw [P_bij_apply, tenAct_apply, WithLp.ofLp_sum, Finset.sum_apply]
        let eW : Word (Torus l) N ≃ Word (Fin N) N :=
          { toFun := fun u c => u (π ((torusEquivFin l).symm c))
            invFun := fun h x => h (torusEquivFin l (π⁻¹ x))
            left_inv := fun u => funext fun x => by simp
            right_inv := fun h => funext fun c => by simp }
        have h1 : ∑ u : Word (Torus l) N, (∏ x : Torus l, g (bijWord l π x) (u x)) * v.ofLp u =
            ∑ h : Word (Fin N) N, (∏ c : Fin N, g c (h c)) * (fh h).ofLp π := by
          refine Fintype.sum_equiv eW _ _ fun u => ?_
          have hval : (fh (eW u)).ofLp π = v.ofLp u := by
            dsimp only [fh, toE, eW, Equiv.coe_fn_mk]
            rw [WithLp.ofLp_toLp]; apply congr_arg v.ofLp; funext x; simp
          rw [hval]
          congr 1
          let eX : Torus l ≃ Fin N := π.symm.trans (torusEquivFin l)
          exact Fintype.prod_equiv eX _ _ fun x => by
            simp [eX, eW, bijWord]
        rw [h1]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ Hnu)]
        · apply Finset.sum_congr rfl; intro h _; simp
        · intro h _ hh
          have hcc_ne : colorCount h ≠ nu := by simpa [Hnu] using hh
          have hcc_u : colorCount (fun x : Torus l => h (torusEquivFin l (π⁻¹ x))) ≠ nu := by
            intro heq; apply hcc_ne; rw [← heq]
            funext a; unfold colorCount
            let eX : Torus l ≃ Fin N := π.symm.trans (torusEquivFin l)
            refine Finset.card_bij (fun c _ => eX.symm c) ?_ ?_ ?_
            · intro c hc
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [eX] using (Finset.mem_filter.mp hc).2⟩
            · intro c₁ _ c₂ _ he; exact eX.symm.injective he
            · intro x hx
              refine ⟨eX x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [eX] using (Finset.mem_filter.mp hx).2⟩, by simp⟩
          have hfh0 : (fh h).ofLp π = 0 := hv _ hcc_u
          rw [hfh0, mul_zero]
      rw [hrew]
      exact Submodule.sum_mem _ fun h hh =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, hh, rfl⟩)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  refine ⟨hspan_le.trans (Submodule.span_le.mpr ?_), ?_⟩
  · rintro _ ⟨h, hh, rfl⟩; exact hfh_mem h hh
  · have hcard_Hnu : Hnu.card = N.choose p * multiCoeff nu z0 := card_words_fin N nu z0 hsum
    let L : (Hnu → ℝ) →ₗ[ℝ] ESpace (Equiv.Perm (Torus l)) :=
      { toFun := fun c => ∑ h : Hnu, c h • fh h.1
        map_add' := fun c₁ c₂ => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul, Finset.smul_sum] }
    have hle_range : Submodule.map (P_bij l) (OrbitSpan l v) ≤ LinearMap.range L := by
      refine hspan_le.trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨h, hh, rfl⟩
      refine ⟨fun x => if x.1 = h then 1 else 0, ?_⟩
      change (∑ x : Hnu, (if x.1 = h then (1 : ℝ) else 0) • fh x.1) = fh h
      rw [Finset.sum_eq_single (⟨h, hh⟩ : Hnu)]
      · simp
      · intro x _ hne
        have hne' : x.1 ≠ h := fun he => hne (Subtype.ext he)
        simp [hne']
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have h1 := Submodule.finrank_mono hle_range
    have h2 : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Hnu → ℝ) :=
      LinearMap.finrank_range_le L
    have h3 : Module.finrank ℝ (Hnu → ℝ) = Hnu.card := by
      rw [Module.finrank_pi, Fintype.card_coe]
    exact h1.trans (h2.trans (h3.le.trans hcard_Hnu.le))

end AlgebraicOrbitAndMultiplicity

end FerroPermCmp
