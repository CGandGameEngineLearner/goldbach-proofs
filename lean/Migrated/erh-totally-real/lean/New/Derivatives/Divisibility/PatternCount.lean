import Lib.CM.Integrality.ThetaExponentOfFormalParameters
import Lib.CM.Integrality.ThetaFrobeniusWord
import Lib.CM.Integrality.ThetaMultiplierTorus
import New.Derivatives.Divisibility.Count

/-!
# Translated-Pattern Count Discharge of `ERH.PatternCountContract` from Named Native Inputs

Implements the PR `#1258` translated-pattern transfer (`translated-pattern-transfer.md` eqs. (7)–(8),
`physical-sharpness-inputs.md` §§2–5, `erh-11` E-11147 & Theorem T):

* `ERH.NativeCMWord`: the Frobenius permutation `g`, complex conjugation `c`, and CM-type mark
  predicate `mark` at an unramified prime `p`, defining `exitTimes`, signed `partner`, and native
  Cartier `radius` with the proved rate identity
  `1 / (p - 1) - W.radius p r = ∑'_{e ∈ W.exitTimes r, 0 < e} p⁻ᵉ`.
* `ERH.NativeChartInputs`: named native chart inputs on a single-copy principal-line Hermitian frame
  `u` (integral equivariant chart `Y` with modulo-`p` Frobenius recurrence, `[p]`-multiplication
  quotient `U = D ^ p + p • H`, similitude law for a prime-to-`p` finite group `Γ`, degree-2 bound,
  and critical-monomial first-radius condition).
* `ERH.NativeFormalParamInputs`: named formal-parameter inputs (`Fc` and `[p]`-multiplication
  non-linear part `Nl_j = -X_{predMark j} ^ (p ^ predExp j) + p • N'_j`), constructing the unique
  integral equivariant chart `Y` internally via `New.Raynaud.exists_chart` and `extChart`.
* `ERH.TranslatedCommonFrame`: `erh-17`'s Common-Frame representation eq. (7) with per-place
  `p`-adic unit rescaling `s_scale` (`physical-sharpness-inputs.md` §5 item 1 &
  `critique-translated-pattern-transfer-erh-12.md` Remark 2), including `of_chartPrefactor` for
  `H_f = K_f ∘ X_chart` with `K_f` integral and `X_chart` centered integral at the scales `t`.
* `ERH.patternCountContract_of_nativeChart` and `ERH.patternCountContract_of_formalParameters`:
  discharge `ERH.PatternCountContract W.exitTimes W.partner 1 ℱ` directly from these named native
  inputs without assuming `HasPatternForm`, preserving the long-row `collisionSumOn` term in
  downstream consumers (`JetExponent`, `ThetaLiftGauge`, `LocalDivisibility`).
-/

noncomputable section

open Finset MvPowerSeries New New.Raynaud
open scoped Classical MvPowerSeries.WithPiTopology

namespace ERH

/-! ## 1. Unit-rescaling invariance of `ERH.PatternCountContract` -/

/-- Per-place `p`-adic unit rescaling (`‖s_scale τ‖ = 1`) preserves `ERH.PatternCountContract`
verbatim (`critique-translated-pattern-transfer-erh-12.md` Remark 2 & `physical-sharpness-inputs.md`
§5 item 1). -/
theorem PatternCountContract.of_rescale_unit {p : ℕ} [Fact p.Prime] {Φ n' n : Type} [Fintype Φ]
    [Fintype n'] [Fintype n] {S : Φ → Set ℕ} {pr : ℕ → Φ → Φ} {vπ : ℝ}
    {ℱ : Set (MvPowerSeries (Φ × n' × n) ℂ_[p])}
    (s_scale : Φ → ℂ_[p]) (hs_unit : ∀ τ, ‖s_scale τ‖ = 1)
    (hC : ERH.PatternCountContract S pr vπ
      {G | ∃ F ∈ ℱ, G = F.rescale (fun z : Φ × n' × n ↦ s_scale z.1)}) :
    ERH.PatternCountContract S pr vπ ℱ := by
  obtain ⟨π, ϖ, ρ, κc, hπ_dvd, hvπ, hπ, hκc, hϖ, h_rate, h_all⟩ := hC
  refine ⟨π, fun τ ↦ s_scale τ * ϖ τ, ρ, κc, hπ_dvd, hvπ, hπ, hκc, ?_, h_rate, ?_⟩
  · intro τ
    rw [norm_mul, hs_unit τ, one_mul, hϖ τ]
  · intro F hF
    obtain ⟨l, W, hW⟩ := h_all (F.rescale fun z : Φ × n' × n ↦ s_scale z.1) ⟨F, hF, rfl⟩
    refine ⟨l, W, ?_⟩
    have h_comp :
        F.rescale (fun x : Φ × n' × n ↦ s_scale x.1 * ϖ x.1) =
          (F.rescale (fun x : Φ × n' × n ↦ s_scale x.1)).rescale
            (fun x : Φ × n' × n ↦ ϖ x.1) := by
      ext d
      simp only [coeff_rescale, Finsupp.prod, mul_pow, prod_mul_distrib, mul_assoc, mul_left_comm]
    rw [h_comp, hW]

/-- Congruence of `ERH.PatternCountContract` in the partner map `pr`: only values `pr e τ` for
`e ∈ S τ` are ever read by `CouplingPattern.ofSourceExits S pr`. -/
theorem PatternCountContract.congr_partner {p : ℕ} [Fact p.Prime] {Φ n' n : Type} [Fintype Φ]
    [Fintype n'] [Fintype n] {S : Φ → Set ℕ} {pr₁ pr₂ : ℕ → Φ → Φ} {vπ : ℝ}
    {ℱ : Set (MvPowerSeries (Φ × n' × n) ℂ_[p])}
    (hpr : ∀ (τ : Φ) (e : ℕ), e ∈ S τ → pr₁ e τ = pr₂ e τ)
    (hC : ERH.PatternCountContract S pr₁ vπ ℱ) :
    ERH.PatternCountContract S pr₂ vπ ℱ := by
  classical
  have h_coup : ∀ (τ : Φ) (e : ℕ),
      (CouplingPattern.ofSourceExits S pr₁).coupling (p := p) (c := n' × n) τ e =
        (CouplingPattern.ofSourceExits S pr₂).coupling (p := p) (c := n' × n) τ e := by
    intro τ e
    unfold CouplingPattern.coupling CouplingPattern.ofSourceExits
    dsimp only
    by_cases he : e ∈ S τ
    · rw [ite_eq_left he]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx1 : x.1 = τ := Finset.mem_singleton.1 (Finset.mem_product.1 hx).1
      rw [hx1, hpr τ e he]
    · rw [ite_eq_right he]
      simp
  have h_csum : ∀ (l : Φ → ℕ → ℕ → valRingCp p),
      (CouplingPattern.ofSourceExits S pr₁).couplingSum (p := p) (c := n' × n) l =
        (CouplingPattern.ofSourceExits S pr₂).couplingSum (p := p) (c := n' × n) l := by
    intro l
    unfold CouplingPattern.couplingSum CouplingPattern.labelSum
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    ext d
    simp only [h_coup]
  obtain ⟨π, ϖ, ρ, κc, hπ_dvd, hvπ, hπ, hκc, hϖ, h_rate, h_all⟩ := hC
  refine ⟨π, ϖ, ρ, κc, hπ_dvd, hvπ, hπ, hκc, hϖ, h_rate, fun F hF ↦ ?_⟩
  obtain ⟨l, W, hW⟩ := h_all F hF
  exact ⟨l, W, by rwa [h_csum l] at hW⟩

/-- Per-place `p`-integral rescaling (`‖s_scale τ‖ ≤ 1`, not necessarily a unit) preserves
`ERH.PatternCountContract` (`upper-per-place-gauge.md` §4 eq. (8)). -/
theorem PatternCountContract.of_rescale_le_one {p : ℕ} [Fact p.Prime] {Φ n' n : Type} [Fintype Φ]
    [Fintype n'] [Fintype n] {S : Φ → Set ℕ} {pr : ℕ → Φ → Φ} {vπ : ℝ}
    {ℱ : Set (MvPowerSeries (Φ × n' × n) ℂ_[p])}
    (s_scale : Φ → ℂ_[p]) (hs : ∀ τ, ‖s_scale τ‖ ≤ 1)
    (hC : ERH.PatternCountContract S pr vπ ℱ) :
    ERH.PatternCountContract S pr vπ
      {G | ∃ F ∈ ℱ, G = F.rescale (fun z : Φ × n' × n ↦ s_scale z.1)} := by
  classical
  let u : Φ → valRingCp p := fun τ ↦ ⟨s_scale τ, hs τ⟩
  let Z : Φ × n' × n → MvPowerSeries (Φ × n' × n) (valRingCp p) := fun x ↦ u x.1 • X x
  have hZ : ∀ x, constantCoeff (Z x) = 0 := fun x ↦ by simp [Z]
  have hZ_subst : HasSubst Z := hasSubst_of_constantCoeff_zero hZ
  have h_coup (τ : Φ) (e : ℕ) :
      ((CouplingPattern.ofSourceExits S pr).coupling (p := p) (c := n' × n) τ e).subst Z =
        (u τ ^ (p ^ e) * u (pr e τ)) •
          (CouplingPattern.ofSourceExits S pr).coupling (p := p) (c := n' × n) τ e := by
    rw [← substAlgHom_apply hZ_subst]
    unfold CouplingPattern.coupling CouplingPattern.ofSourceExits
    dsimp only
    by_cases he : e ∈ S τ
    · rw [ite_eq_left he, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx1 : x.1 = τ := Finset.mem_singleton.1 (Finset.mem_product.1 hx).1
      rw [map_mul, map_pow, substAlgHom_apply, substAlgHom_apply, subst_X hZ_subst, subst_X hZ_subst]
      simp only [Z, hx1, smul_pow, smul_mul_smul_comm]
    · rw [ite_eq_right he, Finset.empty_product, Finset.sum_empty, map_zero, smul_zero]
  obtain ⟨π, ϖ, ρ, κc, hπ_dvd, hvπ, hπ, hκc, hϖ, h_rate, h_all⟩ := hC
  refine ⟨π, ϖ, ρ, κc, hπ_dvd, hvπ, hπ, hκc, hϖ, h_rate, ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  obtain ⟨lp, hlp⟩ := h_all F hF
  have h_subst :
      (F.rescale fun x : Φ × n' × n ↦ (u x.1 : ℂ_[p])).rescale (fun x : Φ × n' × n ↦ ϖ x.1) =
        F.subst fun x : Φ × n' × n ↦ ϖ x.1 • seriesToCp (Z x) := by
    rw [rescale_rescale, rescale_eq_subst]
    congr! with x
    simp [Z, smul_smul, mul_comm]
  have h_csum :
      ((CouplingPattern.ofSourceExits S pr).couplingSum (p := p) (c := n' × n) lp).subst Z =
        (CouplingPattern.ofSourceExits S pr).couplingSum (p := p) (c := n' × n)
          (fun τ e j ↦ (u τ ^ (p ^ e) * u (pr e τ)) ^ (p ^ j) * lp τ e j) := by
    rw [← substAlgHom_apply hZ_subst, CouplingPattern.couplingSum,
      CouplingPattern.couplingSum, map_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [substAlgHom_apply]
    refine (CouplingPattern.hasSum_subst_labelSum (𝔓 := CouplingPattern.ofSourceExits S pr)
      (l := lp) hZ τ).unique ?_
    refine (CouplingPattern.hasSum_labelSum (p := p)
      (𝔓 := CouplingPattern.ofSourceExits S pr)
      (l := fun τ e j ↦ (u τ ^ (p ^ e) * u (pr e τ)) ^ (p ^ j) * lp τ e j) (c := n' × n) τ).congr_fun
      fun ⟨e, j⟩ ↦ ?_
    rw [h_coup τ e, smul_pow, smul_smul, mul_comm (lp τ e j)]
  refine ⟨fun τ e j ↦ (u τ ^ (p ^ e) * u (pr e τ)) ^ (p ^ j) * lp τ e j, ?_⟩
  unfold HasPatternForm
  change ∃ W, (F.rescale fun x : Φ × n' × n ↦ (u x.1 : ℂ_[p])).rescale (fun x ↦ ϖ x.1) = _
  rw [h_subst, ← h_csum]
  exact hlp.exists_subst_eq_mul_expSubst hZ

/-- Transport of `ERH.PatternCountContract` along a bijection `eΦ : Φ₁ ≃ Φ₂` of place indices. -/
theorem PatternCountContract.equiv {p : ℕ} [Fact p.Prime] {Φ₁ Φ₂ n' n : Type}
    [Fintype Φ₁] [Fintype Φ₂] [Fintype n'] [Fintype n]
    (eΦ : Φ₁ ≃ Φ₂) {S : Φ₁ → Set ℕ} {pr : ℕ → Φ₁ → Φ₁} {vπ : ℝ}
    {ℱ₂ : Set (MvPowerSeries (Φ₂ × n' × n) ℂ_[p])}
    (hC : ERH.PatternCountContract S pr vπ
      {F₁ | ∃ F₂ ∈ ℱ₂, F₁ = rename (eΦ.symm.prodCongr (Equiv.refl (n' × n))) F₂}) :
    ERH.PatternCountContract (fun τ ↦ S (eΦ.symm τ)) (fun e τ ↦ eΦ (pr e (eΦ.symm τ))) vπ ℱ₂ := by
  let eProd : Φ₁ × n' × n ≃ Φ₂ × n' × n := eΦ.prodCongr (Equiv.refl (n' × n))
  have h_coeff_ren : ∀ {A : Type} [CommRing A] (e : Φ₁ × n' × n ≃ Φ₂ × n' × n)
      (F : MvPowerSeries (Φ₁ × n' × n) A) (d : Φ₂ × n' × n →₀ ℕ),
      coeff d (rename e F) = coeff (d.comapDomain e e.injective.injOn) F := by
    intro A _ e F d
    have h_emb : Finsupp.embDomain e.toEmbedding (d.comapDomain e e.injective.injOn) = d := by
      ext x
      rw [Finsupp.embDomain_apply, dite_eq_left ⟨e.symm x, e.apply_symm_apply x⟩,
        Finsupp.comapDomain_apply]
      congr 1
      exact Classical.choose_spec (⟨e.symm x, e.apply_symm_apply x⟩ : ∃ y, e y = x)
    conv_lhs => rw [← h_emb]
    exact coeff_embDomain_rename e.toEmbedding F _
  have h_ser_comm : ∀ (F : MvPowerSeries (Φ₁ × n' × n) (valRingCp p)),
      rename eProd (seriesToCp F) = seriesToCp (rename eProd F) := fun F ↦ by
    ext d
    change coeff d (rename eProd (seriesToCp F)) = ((coeff d (rename eProd F) : valRingCp p) : ℂ_[p])
    rw [h_coeff_ren, h_coeff_ren]
    rfl
  have h_ren_exp : ∀ (g : MvPowerSeries (Φ₁ × n' × n) ℂ_[p]), constantCoeff g = 0 →
      rename eProd (expSubst g) = expSubst (rename eProd g) := by
    intro g hg
    have hX : HasSubst (fun x : Φ₁ × n' × n ↦
        (X (eProd x) : MvPowerSeries (Φ₂ × n' × n) ℂ_[p])) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
    have h_ren_subst : ∀ f : MvPowerSeries (Φ₁ × n' × n) ℂ_[p],
        rename eProd f = f.subst (fun x ↦ X (eProd x)) := by
      intro f
      ext d
      rw [coeff_subst hX, h_coeff_ren]
      have h_emb : Finsupp.embDomain eProd.toEmbedding
          (d.comapDomain eProd eProd.injective.injOn) = d := by
        ext x
        rw [Finsupp.embDomain_apply, dite_eq_left ⟨eProd.symm x, eProd.apply_symm_apply x⟩,
          Finsupp.comapDomain_apply]
        congr 1
        exact Classical.choose_spec (⟨eProd.symm x, eProd.apply_symm_apply x⟩ : ∃ y, eProd y = x)
      have h_prod_eq : ∀ a : Φ₁ × n' × n →₀ ℕ,
          a.prod (fun x k ↦ (X (eProd x) : MvPowerSeries (Φ₂ × n' × n) ℂ_[p]) ^ k) =
            monomial (Finsupp.embDomain eProd.toEmbedding a) 1 := by
        intro a
        induction a using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb =>
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), ha, hb,
            monomial_mul_monomial, one_mul, Finsupp.embDomain_add]
        | single x k =>
          rw [Finsupp.prod_single_index (h := fun x k ↦
            (X (eProd x) : MvPowerSeries (Φ₂ × n' × n) ℂ_[p]) ^ k) (pow_zero _),
            X_pow_eq, Finsupp.embDomain_single]
          rfl
      rw [finsum_eq_single _ (d.comapDomain eProd eProd.injective.injOn)]
      · rw [h_prod_eq, h_emb, coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one]
      · intro a ha
        rw [h_prod_eq, coeff_monomial, ite_eq_right, smul_zero]
        intro h_eq
        apply ha
        apply Finsupp.embDomain_injective eProd.toEmbedding
        exact h_eq.symm.trans h_emb.symm
    rw [h_ren_subst (expSubst g), subst_expSubst hg hX, h_ren_subst g]
  obtain ⟨π, ϖ, ρ, κc, hπ_dvd, hvπ, hπ, hκc, hϖ, h_rate, h_all⟩ := hC
  refine ⟨π, fun τ ↦ ϖ (eΦ.symm τ), fun τ ↦ ρ (eΦ.symm τ), κc, hπ_dvd, hvπ, hπ, hκc,
    fun τ ↦ hϖ (eΦ.symm τ), fun τ ↦ h_rate (eΦ.symm τ), fun F₂ hF₂ ↦ ?_⟩
  obtain ⟨l, W, hW⟩ := h_all (rename eProd.symm F₂) ⟨F₂, hF₂, rfl⟩
  refine ⟨fun τ e j ↦ l (eΦ.symm τ) e j, rename eProd W, ?_⟩
  have h_resc :
      F₂.rescale (fun x : Φ₂ × n' × n ↦ ϖ (eΦ.symm x.1)) =
        rename eProd ((rename eProd.symm F₂).rescale (fun x : Φ₁ × n' × n ↦ ϖ x.1)) := by
    ext d
    rw [h_coeff_ren, coeff_rescale, coeff_rescale]
    have h_emb : Finsupp.embDomain eProd.symm.toEmbedding d =
        d.comapDomain eProd eProd.injective.injOn := by
      ext x
      rw [Finsupp.embDomain_apply, dite_eq_left ⟨eProd x, eProd.symm_apply_apply x⟩,
        Finsupp.comapDomain_apply]
      congr 1
      exact eProd.symm.injective
        ((Classical.choose_spec (⟨eProd x, eProd.symm_apply_apply x⟩ : ∃ y, eProd.symm y = x)).trans
          (eProd.symm_apply_apply x).symm)
    have h_cf : coeff (d.comapDomain eProd eProd.injective.injOn) (rename eProd.symm F₂) =
        coeff d F₂ := by
      rw [← h_emb]
      exact coeff_embDomain_rename eProd.symm.toEmbedding F₂ d
    rw [h_cf]
    congr 1
    rw [← h_emb, Finsupp.prod_embDomain]
    rfl
  have h_coup :
      rename eProd ((CouplingPattern.ofSourceExits S pr).couplingSum l :
          MvPowerSeries (Φ₁ × n' × n) (valRingCp p)) =
        ((CouplingPattern.ofSourceExits (fun τ ↦ S (eΦ.symm τ))
          (fun e τ ↦ eΦ (pr e (eΦ.symm τ)))).couplingSum (fun τ e j ↦ l (eΦ.symm τ) e j) :
            MvPowerSeries (Φ₂ × n' × n) (valRingCp p)) := by
    rw [CouplingPattern.couplingSum, map_sum, CouplingPattern.couplingSum]
    rw [← Equiv.sum_comp eΦ.symm]
    refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
    ext d
    rw [h_coeff_ren]
    have h_lhs := WithPiTopology.hasSum_iff_hasSum_coeff.1
      (CouplingPattern.hasSum_labelSum (p := p) (𝔓 := CouplingPattern.ofSourceExits S pr) (l := l)
        (c := n' × n) (eΦ.symm τ₂))
      (d.comapDomain eProd eProd.injective.injOn)
    have h_rhs := WithPiTopology.hasSum_iff_hasSum_coeff.1
      (CouplingPattern.hasSum_labelSum (p := p)
        (𝔓 := CouplingPattern.ofSourceExits (fun τ ↦ S (eΦ.symm τ))
          (fun e τ ↦ eΦ (pr e (eΦ.symm τ))))
        (l := fun τ e j ↦ l (eΦ.symm τ) e j) (c := n' × n) τ₂) d
    refine congrArg Subtype.val (h_lhs.unique (h_rhs.congr_fun fun x ↦ ?_))
    have h_term :
        rename eProd (l (eΦ.symm τ₂) x.1 x.2 •
          ((CouplingPattern.ofSourceExits S pr).coupling (p := p) (c := n' × n)
            (eΦ.symm τ₂) x.1 ^ p ^ x.2)) =
        l (eΦ.symm τ₂) x.1 x.2 •
          ((CouplingPattern.ofSourceExits (fun τ ↦ S (eΦ.symm τ))
            (fun e τ ↦ eΦ (pr e (eΦ.symm τ)))).coupling (p := p) (c := n' × n) τ₂ x.1 ^ p ^ x.2) := by
      by_cases hx : x.1 ∈ S (eΦ.symm τ₂)
      · simp [CouplingPattern.coupling, CouplingPattern.ofSourceExits, hx, map_smul, map_pow,
          map_sum, map_mul, rename_X, eProd]
      · simp [CouplingPattern.coupling, CouplingPattern.ofSourceExits, hx]
    exact (by rw [← h_term, h_coeff_ren] :
      coeff d (l (eΦ.symm τ₂) x.1 x.2 •
        ((CouplingPattern.ofSourceExits (fun τ ↦ S (eΦ.symm τ))
          (fun e τ ↦ eΦ (pr e (eΦ.symm τ)))).coupling (p := p) (c := n' × n) τ₂ x.1 ^ p ^ x.2)) =
      coeff (d.comapDomain eProd eProd.injective.injOn)
        (l (eΦ.symm τ₂) x.1 x.2 •
          ((CouplingPattern.ofSourceExits S pr).coupling (p := p) (c := n' × n)
            (eΦ.symm τ₂) x.1 ^ p ^ x.2))).symm
  rw [h_resc, hW, map_mul, h_ser_comm,
    h_ren_exp _ (by simp [CouplingPattern.constantCoeff_couplingSum]), map_smul, h_ser_comm, h_coup]

/-! ## 2. Native CM word, exit times, partner map, and Cartier radius -/

/-- A native unramified CM Frobenius word on a finite set of embeddings `R`: Frobenius permutation
`g`, complex-conjugation involution `c` commuting with `g`, and CM-type mark predicate `mark`
exchanged with its complement by `c`. -/
structure NativeCMWord (R : Type) where
  g : Equiv.Perm R
  c : R → R
  mark : R → Prop
  hc : Function.Involutive c
  comm : Function.Commute c g
  cm : ∀ r, mark (c r) ↔ ¬ mark r

namespace NativeCMWord

variable {R : Type} (W : NativeCMWord R)

/-- The marked embeddings of the CM word `W`. -/
abbrev Mark : Type := {r : R // W.mark r}

/-- Positive Frobenius steps from a marked embedding `τ` that land outside the marked CM type. -/
def exitTimes (τ : W.Mark) : Set ℕ :=
  {e | 0 < e ∧ ¬ W.mark (W.g^[e] τ.val)}

/-- Signed Frobenius partner on marked embeddings: `c (g^e τ)` whenever `g^e τ` is unmarked (so
`c (g^e τ)` is marked), defaulting to `τ` otherwise. -/
noncomputable def partner (e : ℕ) (τ : W.Mark) : W.Mark :=
  if h : W.mark (W.c (W.g^[e] τ.val)) then ⟨W.c (W.g^[e] τ.val), h⟩ else τ

lemma partner_val_of_mem_exitTimes {τ : W.Mark} {e : ℕ} (he : e ∈ W.exitTimes τ) :
    (W.partner e τ).val = W.c (W.g^[e] τ.val) := by
  have hm : W.mark (W.c (W.g^[e] τ.val)) := (W.cm _).2 he.2
  simp [partner, hm]

/-- Native Cartier radius `ρ_τ = ∑'_{j ≥ 1, mark (g^j τ)} p⁻ʲ` of a marked embedding `τ`. -/
noncomputable def radius (p : ℕ) (τ : W.Mark) : ℝ :=
  ∑' j : ℕ, if 0 < j ∧ W.mark (W.g^[j] τ.val) then (p : ℝ)⁻¹ ^ j else 0

/-- **Native exit-rate identity (`translated-pattern-transfer.md` eq. (10)):** for every prime `p`
and every marked embedding `τ`, `1 / (p - 1) - ρ_τ = ∑'_{e ∈ exitTimes τ, 0 < e} p⁻ᵉ`. -/
theorem one_div_sub_radius_eq_tsum_exitTimes {p : ℕ} [hp : Fact p.Prime] (τ : W.Mark) :
    1 / ((p : ℝ) - 1) - W.radius p τ =
      ∑' e : ℕ, if e ∈ W.exitTimes τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0 := by
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have h_geom : Summable fun j : ℕ ↦ (p : ℝ)⁻¹ ^ j :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  have h_summ_pos : Summable fun j : ℕ ↦ if 0 < j then (p : ℝ)⁻¹ ^ j else 0 :=
    h_geom.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
      (fun j ↦ by split_ifs; exact le_rfl; positivity)
  have h_summ_mark :
      Summable fun j : ℕ ↦ if 0 < j ∧ W.mark (W.g^[j] τ.val) then (p : ℝ)⁻¹ ^ j else 0 :=
    h_geom.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
      (fun j ↦ by split_ifs; exact le_rfl; positivity)
  have h_summ_exit :
      Summable fun j : ℕ ↦ if j ∈ W.exitTimes τ ∧ 0 < j then (p : ℝ)⁻¹ ^ j else 0 :=
    h_geom.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
      (fun j ↦ by split_ifs; exact le_rfl; positivity)
  have h_split :
      (∑' j : ℕ, if 0 < j then (p : ℝ)⁻¹ ^ j else 0) =
        W.radius p τ + ∑' e : ℕ, if e ∈ W.exitTimes τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0 := by
    rw [radius, ← h_summ_mark.tsum_add h_summ_exit]
    refine tsum_congr fun j ↦ ?_
    by_cases hj : 0 < j <;> by_cases hm : W.mark (W.g^[j] τ.val) <;>
      simp [exitTimes, hj, hm]
  have h_univ : (∑' j : ℕ, if 0 < j then (p : ℝ)⁻¹ ^ j else 0) = 1 / ((p : ℝ) - 1) := by
    have h_shift : (∑' j : ℕ, if 0 < j then (p : ℝ)⁻¹ ^ j else 0) =
        ∑' j : ℕ, (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ j := by
      rw [← Nat.succ_injective.tsum_eq (fun j hj ↦ by cases j <;> simp_all)]
      exact tsum_congr fun j ↦ by simp [_root_.pow_succ']
    rw [h_shift, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)]
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hpsub : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hpsub]
  linarith

section ExtChart

variable [Fintype R]

private theorem exists_mark_back {r : R} (hr : W.mark (W.g r)) : ∃ k, W.mark (W.g.symm^[k] r) := by
  have hn : 0 < orderOf W.g := orderOf_pos W.g
  refine ⟨orderOf W.g - 1, ?_⟩
  have h1 : W.g.symm^[orderOf W.g - 1] r = W.g r := by
    have h2 : (W.g⁻¹) ^ (orderOf W.g - 1) = W.g := by
      have h3 : (W.g⁻¹) ^ (orderOf W.g - 1) * W.g ^ orderOf W.g = W.g := by
        conv_lhs => rw [show orderOf W.g = orderOf W.g - 1 + 1 by omega, pow_succ, ← mul_assoc]
        rw [show orderOf W.g - 1 + 1 - 1 = orderOf W.g - 1 by omega, inv_pow, inv_mul_cancel,
          one_mul]
      rwa [pow_orderOf_eq_one, mul_one] at h3
    have h4 : W.g.symm^[orderOf W.g - 1] r = ((W.g⁻¹) ^ (orderOf W.g - 1)) r := by
      rw [← Equiv.Perm.iterate_eq_pow]
      rfl
    rw [h4, h2]
  rw [h1]
  exact hr

/-- The previous marked embedding reached from `j : W.Mark` by walking backwards along `W.g⁻¹`. -/
noncomputable def predMark (j : W.Mark) : W.Mark :=
  let h := W.exists_mark_back (r := W.g.symm j.1) (by rw [Equiv.apply_symm_apply]; exact j.2)
  ⟨W.g.symm^[Nat.find h] (W.g.symm j.1), Nat.find_spec h⟩

/-- The positive Frobenius distance from `W.predMark j` to `j`. -/
noncomputable def predExp (j : W.Mark) : ℕ :=
  Nat.find (W.exists_mark_back (r := W.g.symm j.1) (by rw [Equiv.apply_symm_apply]; exact j.2)) + 1

lemma predExp_eq_iff (j : W.Mark) (k : ℕ) :
    W.predExp j = k + 1 ↔
      W.mark (W.g.symm^[k] (W.g.symm j.1)) ∧ ∀ m < k, ¬W.mark (W.g.symm^[m] (W.g.symm j.1)) := by
  unfold predExp
  rw [Nat.add_right_cancel_iff, Nat.find_eq_iff]

section EquivTransport

variable {R₁ R₂ : Type} (W₁ : NativeCMWord R₁) (W₂ : NativeCMWord R₂) (e : R₁ ≃ R₂)

/-- Transport of marked embeddings along an equivariant bijection `e : R₁ ≃ R₂`. -/
def markEquivOfEquiv (hmark : ∀ r, W₂.mark (e r) ↔ W₁.mark r) : W₁.Mark ≃ W₂.Mark where
  toFun r := ⟨e r.1, (hmark r.1).2 r.2⟩
  invFun r := ⟨e.symm r.1, (hmark (e.symm r.1)).1 (by rw [e.apply_symm_apply]; exact r.2)⟩
  left_inv r := Subtype.ext (e.symm_apply_apply r.1)
  right_inv r := Subtype.ext (e.apply_symm_apply r.1)

lemma iterate_g_of_equiv (hg : ∀ r, e (W₁.g r) = W₂.g (e r)) (k : ℕ) (r : R₁) :
    e (W₁.g^[k] r) = W₂.g^[k] (e r) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← hg, ih]

lemma iterate_g_symm_of_equiv (hg : ∀ r, e (W₁.g r) = W₂.g (e r)) (k : ℕ) (r : R₁) :
    e (W₁.g.symm^[k] r) = W₂.g.symm^[k] (e r) := by
  have hg' (x : R₁) : e (W₁.g.symm x) = W₂.g.symm (e x) := by
    apply W₂.g.injective
    rw [← hg, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  induction k generalizing r with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← hg', ih]

lemma exitTimes_of_equiv (hg : ∀ r, e (W₁.g r) = W₂.g (e r))
    (hmark : ∀ r, W₂.mark (e r) ↔ W₁.mark r) (r : W₁.Mark) :
    W₂.exitTimes (markEquivOfEquiv W₁ W₂ e hmark r) = W₁.exitTimes r := by
  ext k
  simp only [exitTimes, Set.mem_ofPred_eq, markEquivOfEquiv, Equiv.coe_fn_mk,
    ← iterate_g_of_equiv W₁ W₂ e hg, hmark]

lemma partner_of_equiv (hg : ∀ r, e (W₁.g r) = W₂.g (e r))
    (hc : ∀ r, e (W₁.c r) = W₂.c (e r)) (hmark : ∀ r, W₂.mark (e r) ↔ W₁.mark r)
    (k : ℕ) (r : W₁.Mark) :
    W₂.partner k (markEquivOfEquiv W₁ W₂ e hmark r) =
      markEquivOfEquiv W₁ W₂ e hmark (W₁.partner k r) := by
  apply Subtype.ext
  simp only [partner, markEquivOfEquiv, Equiv.coe_fn_mk, ← iterate_g_of_equiv W₁ W₂ e hg, ← hc]
  by_cases h : W₁.mark (W₁.c (W₁.g^[k] r.1))
  · have h' : W₂.mark (e (W₁.c (W₁.g^[k] r.1))) := (hmark _).2 h
    simp [h, h']
  · have h' : ¬ W₂.mark (e (W₁.c (W₁.g^[k] r.1))) := fun hh ↦ h ((hmark _).1 hh)
    simp [h, h']

lemma radius_of_equiv (hg : ∀ r, e (W₁.g r) = W₂.g (e r))
    (hmark : ∀ r, W₂.mark (e r) ↔ W₁.mark r) (p : ℕ) (r : W₁.Mark) :
    W₂.radius p (markEquivOfEquiv W₁ W₂ e hmark r) = W₁.radius p r := by
  simp only [radius, markEquivOfEquiv, Equiv.coe_fn_mk, ← iterate_g_of_equiv W₁ W₂ e hg, hmark]

lemma predExp_of_equiv [Fintype R₁] [Fintype R₂] (hg : ∀ r, e (W₁.g r) = W₂.g (e r))
    (hmark : ∀ r, W₂.mark (e r) ↔ W₁.mark r) (r : W₁.Mark) :
    W₂.predExp (markEquivOfEquiv W₁ W₂ e hmark r) = W₁.predExp r := by
  have hg' (x : R₁) : e (W₁.g.symm x) = W₂.g.symm (e x) := by
    apply W₂.g.injective
    rw [← hg, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hiff (k : ℕ) :
      W₂.mark (W₂.g.symm^[k] (W₂.g.symm (e r.1))) ↔ W₁.mark (W₁.g.symm^[k] (W₁.g.symm r.1)) := by
    rw [← hg', ← iterate_g_symm_of_equiv W₁ W₂ e hg, hmark]
  simp only [predExp, markEquivOfEquiv, Equiv.coe_fn_mk]
  congr 1
  exact Nat.find_congr' (hiff _)

lemma predMark_of_equiv [Fintype R₁] [Fintype R₂] (hg : ∀ r, e (W₁.g r) = W₂.g (e r))
    (hmark : ∀ r, W₂.mark (e r) ↔ W₁.mark r) (r : W₁.Mark) :
    W₂.predMark (markEquivOfEquiv W₁ W₂ e hmark r) =
      markEquivOfEquiv W₁ W₂ e hmark (W₁.predMark r) := by
  have hg' (x : R₁) : e (W₁.g.symm x) = W₂.g.symm (e x) := by
    apply W₂.g.injective
    rw [← hg, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hiff (k : ℕ) :
      W₂.mark (W₂.g.symm^[k] (W₂.g.symm (e r.1))) ↔ W₁.mark (W₁.g.symm^[k] (W₁.g.symm r.1)) := by
    rw [← hg', ← iterate_g_symm_of_equiv W₁ W₂ e hg, hmark]
  have hfind : Nat.find (W₂.exists_mark_back (r := W₂.g.symm (e r.1))
      (by rw [Equiv.apply_symm_apply]; exact (hmark r.1).2 r.2)) =
      Nat.find (W₁.exists_mark_back (r := W₁.g.symm r.1)
        (by rw [Equiv.apply_symm_apply]; exact r.2)) :=
    Nat.find_congr' (hiff _)
  apply Subtype.ext
  change W₂.g.symm^[Nat.find _] (W₂.g.symm (e r.1)) = e (W₁.g.symm^[Nat.find _] (W₁.g.symm r.1))
  rw [← hg', ← iterate_g_symm_of_equiv W₁ W₂ e hg]
  exact congrArg e (congrArg (fun k ↦ W₁.g.symm^[k] (W₁.g.symm r.1)) hfind)

end EquivTransport

private noncomputable def extChart {A : Type*} [CommRing A] (p : ℕ)
    (Ym : W.Mark → MvPowerSeries W.Mark A) (r : R) : MvPowerSeries W.Mark A :=
  if h : ∃ k, W.mark (W.g.symm^[k] r) then Ym ⟨W.g.symm^[Nat.find h] r, Nat.find_spec h⟩ ^ p ^ Nat.find h
  else 0

omit [Fintype R] in
private theorem extChart_eq {A : Type*} [CommRing A] {p : ℕ}
    (Ym : W.Mark → MvPowerSeries W.Mark A) {r : R} {k : ℕ}
    (hk : W.mark (W.g.symm^[k] r)) (hmin : ∀ k' < k, ¬ W.mark (W.g.symm^[k'] r)) :
    W.extChart p Ym r = Ym ⟨W.g.symm^[k] r, hk⟩ ^ p ^ k := by
  have h : ∃ k, W.mark (W.g.symm^[k] r) := ⟨k, hk⟩
  have hf : Nat.find h = k := (Nat.find_eq_iff h).2 ⟨hk, hmin⟩
  have key : ∀ (n : ℕ) (hn : W.mark (W.g.symm^[n] r)), n = k →
      Ym ⟨W.g.symm^[n] r, hn⟩ ^ p ^ n = Ym ⟨W.g.symm^[k] r, hk⟩ ^ p ^ k := by
    rintro n hn rfl; rfl
  rw [extChart, dite_eq_left_of_eq_true (eq_true h)]
  exact key _ _ hf

omit [Fintype R] in
private theorem extChart_of_mark {A : Type*} [CommRing A] {p : ℕ}
    (Ym : W.Mark → MvPowerSeries W.Mark A) (i : W.Mark) :
    W.extChart p Ym i.1 = Ym i := by
  have h := W.extChart_eq (p := p) Ym (r := i.1) (k := 0) i.2 (fun _ hk' ↦ absurd hk' (by omega))
  rw [h, pow_zero, pow_one]
  rfl

omit [Fintype R] in
private theorem extChart_of_not_mark {A : Type*} [CommRing A] {p : ℕ} (hp : p ≠ 0)
    (Ym : W.Mark → MvPowerSeries W.Mark A) {r : R} (hr : ¬ W.mark (W.g r)) :
    W.extChart p Ym (W.g r) = W.extChart p Ym r ^ p := by
  have hstep : ∀ k, W.g.symm^[k + 1] (W.g r) = W.g.symm^[k] r := fun k ↦ by
    rw [Function.iterate_succ_apply, Equiv.symm_apply_apply]
  by_cases h : ∃ k, W.mark (W.g.symm^[k] r)
  · have hk := Nat.find_spec h
    have hmin : ∀ k' < Nat.find h, ¬ W.mark (W.g.symm^[k'] r) := fun k' hk' ↦ Nat.find_min h hk'
    have hk1 : W.mark (W.g.symm^[Nat.find h + 1] (W.g r)) := by rw [hstep]; exact hk
    have hmin1 : ∀ k' < Nat.find h + 1, ¬ W.mark (W.g.symm^[k'] (W.g r)) := by
      intro k' hk'
      rcases Nat.eq_zero_or_pos k' with h0 | h0
      · rw [h0]; exact hr
      · obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
        rw [hstep]; exact hmin k'' (by omega)
    have key : ∀ (x y : R) (hx : W.mark x) (hy : W.mark y), x = y →
        Ym ⟨x, hx⟩ = Ym ⟨y, hy⟩ := by
      rintro x y hx hy rfl; rfl
    rw [W.extChart_eq Ym hk1 hmin1, W.extChart_eq Ym hk hmin, key _ _ hk1 hk (hstep _),
      ← pow_mul, pow_succ]
  · have h' : ¬ ∃ k, W.mark (W.g.symm^[k] (W.g r)) := by
      rintro ⟨k, hk⟩
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0] at hk; exact hr hk
      · obtain ⟨k'', rfl⟩ : ∃ k'', k = k'' + 1 := ⟨k - 1, by omega⟩
        rw [hstep] at hk; exact h ⟨k'', hk⟩
    rw [extChart, extChart, dite_eq_right_of_eq_false (eq_false h'),
      dite_eq_right_of_eq_false (eq_false h), zero_pow hp]

omit [Fintype R] in
private theorem constantCoeff_extChart {A : Type*} [CommRing A] {p : ℕ} (hp : p ≠ 0)
    (Ym : W.Mark → MvPowerSeries W.Mark A) (hY0 : ∀ i, constantCoeff (Ym i) = 0) (r : R) :
    constantCoeff (W.extChart p Ym r) = 0 := by
  rw [extChart]
  split_ifs with h
  · rw [map_pow, hY0, zero_pow (pow_ne_zero _ hp)]
  · exact map_zero _

private theorem extChart_symm_pow {A : Type*} [CommRing A] {p : ℕ}
    (Ym : W.Mark → MvPowerSeries W.Mark A) (j : W.Mark) :
    W.extChart p Ym (W.g.symm j.1) ^ p = Ym (W.predMark j) ^ p ^ W.predExp j := by
  have h := W.exists_mark_back (r := W.g.symm j.1) (by rw [Equiv.apply_symm_apply]; exact j.2)
  rw [W.extChart_eq Ym (Nat.find_spec h) (fun k' hk' ↦ Nat.find_min h hk'), ← pow_mul, predExp,
    pow_succ]
  rfl

private theorem extChart_recurrence {A : Type*} [CommRing A] {p : ℕ} (hp : p ≠ 0) (c : A)
    (Ym : W.Mark → MvPowerSeries W.Mark A)
    (hmarked : ∀ j : W.Mark, C c ∣ Ym j - (X j + Ym (W.predMark j) ^ p ^ W.predExp j)) (r : R) :
    C c ∣ W.extChart p Ym (W.g r) -
      ((if h : W.mark (W.g r) then X (⟨W.g r, h⟩ : W.Mark) else 0) +
        W.extChart p Ym r ^ p) := by
  by_cases h : W.mark (W.g r)
  · rw [dite_eq_left_of_eq_true (eq_true h), W.extChart_of_mark Ym ⟨W.g r, h⟩]
    have hsymm : W.extChart p Ym r ^ p =
        Ym (W.predMark ⟨W.g r, h⟩) ^ p ^ W.predExp ⟨W.g r, h⟩ := by
      have h1 := W.extChart_symm_pow (p := p) Ym ⟨W.g r, h⟩
      simpa using h1
    rw [hsymm]
    exact hmarked ⟨W.g r, h⟩
  · rw [dite_eq_right_of_eq_false (eq_false h), zero_add, W.extChart_of_not_mark hp Ym h, sub_self]
    exact dvd_zero _

end ExtChart

end NativeCMWord

/-! ## 3. Chart-to-`varietySum` reduction modulo `p` -/

section ChartReduction

variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [Fintype R]

/-- The quotient of the valuation ring of the completed algebraic closure by `(p)` has characteristic `p`. -/
theorem charP_valRingCp_mod_prime :
    CharP (valRingCp p ⧸ Ideal.span {(p : valRingCp p)}) p := by
  let J := Ideal.span {(p : valRingCp p)}
  let red := Ideal.Quotient.mk J
  let : Nontrivial (valRingCp p ⧸ J) := by
    rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top,
      isUnit_integer_iff_norm_eq_one]
    have pp : (1 : ℝ) < p := mod_cast hp.out.one_lt
    exact (by simpa [norm_p_eq_inv] using (inv_lt_one_of_one_lt₀ pp) :
      ‖((p : valRingCp p) : ℂ_[p])‖ < 1).ne
  rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast red, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]

private theorem map_mod_eq_of_dvd {σ : Type*} {A B : MvPowerSeries σ (valRingCp p)}
    (h : C (p : valRingCp p) ∣ A - B) :
    A.map (Ideal.Quotient.mk (Ideal.span {(p : valRingCp p)})) =
      B.map (Ideal.Quotient.mk (Ideal.span {(p : valRingCp p)})) := by
  ext d
  rw [coeff_map, coeff_map, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact C_dvd_iff_forall_dvd_coeff.mp h d

private theorem exists_varietySum_of_support {M : Type} [Fintype M]
    (π : valRingCp p) (Ξ : MvPowerSeries M (valRingCp p))
    (ptn : M → ℕ → M) (S : M → Set ℕ)
    (support : ∀ d, ¬ π ∣ coeff d Ξ → ∃ r e j, e ∈ S r ∧
      d = p ^ j • (Finsupp.single r (p ^ e) + Finsupp.single (ptn r e) 1)) :
    ∃ l : M → ℕ → ℕ → valRingCp p, (∀ r e j, e ∉ S r → l r e j = 0) ∧
      C π ∣ Ξ - varietySum ptn l := by
  let deg (z : M × ℕ × ℕ) : M →₀ ℕ :=
    p ^ z.2.2 • (Finsupp.single z.1 (p ^ z.2.1) + Finsupp.single (ptn z.1 z.2.1) 1)
  let present (d : M →₀ ℕ) := ∃ z : M × ℕ × ℕ, z.2.1 ∈ S z.1 ∧ d = deg z
  let pick (d : M →₀ ℕ) (h : present d) := Classical.choose h
  have spec (d) (h : present d) : (pick d h).2.1 ∈ S (pick d h).1 ∧ d = deg (pick d h) :=
    Classical.choose_spec h
  let l (z : M × ℕ × ℕ) : valRingCp p :=
    if h : present (deg z) then if z = pick (deg z) h then coeff (deg z) Ξ else 0 else 0
  refine ⟨fun r e j ↦ l (r, e, j), ?_, C_dvd_iff_forall_dvd_coeff.mpr ?_⟩
  · intro r e j he
    dsimp only [l]
    split
    · rename_i h
      split
      · rename_i eq
        have mem := (spec _ h).1
        rw [← eq] at mem
        exact (he mem).elim
      · rfl
    · rfl
  intro d
  have rowCoeff (r : M) : coeff d (varietyLabelSum ptn (fun r e j ↦ l (r, e, j)) r) =
      ∑' x : ℕ × ℕ, if d = deg (r, x) then l (r, x) else 0 := by
    rw [← (WithPiTopology.hasSum_iff_hasSum_coeff.mp
      (hasSum_varietyLabelSum ptn (fun r e j ↦ l (r, e, j)) r) d).tsum_eq]
    congr 1
    funext x
    rw [coeff_smul, X_pow_eq, X, monomial_mul_monomial, monomial_pow, coeff_monomial]
    simp [deg]
  rw [map_sub, varietySum, map_sum]
  simp_rw [rowCoeff]
  by_cases h : present d
  · have term (z : M × ℕ × ℕ) : (if d = deg z then l z else 0) =
        if z = pick d h then coeff d Ξ else 0 := by
      by_cases hd : d = deg z
      · subst d; simp [l, h]
      · have ne : z ≠ pick d h := fun e ↦ hd (e ▸ (spec d h).2)
        simp [hd, ne]
    let z := pick d h
    have byRow (r : M) : (∑' x : ℕ × ℕ, if d = deg (r, x) then l (r, x) else 0) =
        if r = z.1 then coeff d Ξ else 0 := by
      simp_rw [term]
      change (∑' x : ℕ × ℕ, if (r, x) = z then coeff d Ξ else 0) = _
      rcases z with ⟨r₀, x₀⟩
      by_cases hr : r = r₀
      · subst r; simp
      · simp [hr]
    simp_rw [byRow]
    simp
  · have term (z : M × ℕ × ℕ) : (if d = deg z then l z else 0) = 0 := by
      split
      · rename_i hd; subst d; simp [l, h]
      · rfl
    simp_rw [term]
    simp only [tsum_zero, sum_const_zero, sub_zero]
    by_contra hn
    obtain ⟨r, e, j, he, hd⟩ := support d hn
    exact h ⟨(r, e, j), he, hd⟩

/-- The marked Frobenius recurrence and finite exponent model give a residue expansion
supported on the positive exits of the word. -/
theorem exists_varietySum_of_marked_recurrence {I : Type*} (W : NativeCMWord R)
    (Y : R → MvPowerSeries W.Mark (valRingCp p))
    (Y0 : ∀ r, (p : valRingCp p) ∣ constantCoeff (Y r))
    (recY : ∀ r, C (p : valRingCp p) ∣ Y (W.g r) -
      ((if h : W.mark (W.g r) then X (⟨W.g r, h⟩ : W.Mark) else 0) + (Y r) ^ p))
    (T : Finset I) (src : I → R) (exp : I → ℕ) (b b' : I → valRingCp p)
    (Ξ : MvPowerSeries W.Mark (valRingCp p))
    (model : C (p : valRingCp p) ∣ Ξ - ∑ i ∈ T,
      let A := Y (src i) ^ p ^ (exp i) * Y (W.c (W.g^[exp i] (src i)))
      C (b i) * A + C (b' i) * A ^ p) :
    ∃ l : W.Mark → ℕ → ℕ → valRingCp p,
      (∀ r e j, e ∉ W.exitTimes r → l r e j = 0) ∧
      C (p : valRingCp p) ∣ Ξ - varietySum (fun r e ↦ W.partner e r) l := by
  refine exists_varietySum_of_support (p : valRingCp p) Ξ (fun r e ↦ W.partner e r) W.exitTimes ?_
  let J := Ideal.span {(p : valRingCp p)}
  let red := Ideal.Quotient.mk J
  let : CharP (valRingCp p ⧸ J) p := charP_valRingCp_mod_prime
  let inc : W.Mark ↪ R := Function.Embedding.subtype W.mark
  let lift := (rename (R := valRingCp p ⧸ J) inc).toRingHom.comp (MvPowerSeries.map red)
  let Z r := lift (Y r)
  have eq_of_div {A B : MvPowerSeries W.Mark (valRingCp p)} (h : C (p : valRingCp p) ∣ A - B) :
      lift A = lift B :=
    congrArg (rename inc) (map_mod_eq_of_dvd h)
  have hZ0 r : constantCoeff (Z r) = 0 := by
    change constantCoeff (rename inc ((Y r).map red)) = 0
    rw [constantCoeff_rename]
    exact (Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton).2 (Y0 r)
  have hZ r : Z (W.g r) = (if W.mark (W.g r) then X (W.g r) else 0) + (Z r) ^ p := by
    have h := eq_of_div (recY r)
    by_cases hm : W.mark (W.g r) <;> simpa [Z, lift, hm, inc] using h
  have hmodel : lift Ξ = ThetaWord.couplingSum T src (fun i ↦ W.c (W.g^[exp i] (src i))) exp
      (fun i ↦ red (b i)) (fun i ↦ red (b' i)) Z p := by
    simpa [lift, Z, ThetaWord.couplingSum, smul_eq_C_mul] using eq_of_div model
  intro d hd
  have hn : coeff (Finsupp.embDomain inc d) (lift Ξ) ≠ 0 := by
    change coeff _ (rename inc (Ξ.map red)) ≠ 0
    rw [coeff_embDomain_rename, coeff_map]
    exact fun hz ↦ hd ((Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton).1 hz)
  rw [hmodel] at hn
  obtain ⟨i, k, t, hi, hk, hout, eq⟩ :=
    ThetaWord.support_couplingSum T src exp W.g W.c W.hc W.comm W.mark W.cm Z hZ0 hZ _ _ hn
  let r : W.Mark := ⟨i, hi⟩
  refine ⟨r, k, t, ⟨hk, hout⟩, Finsupp.embDomain_injective inc ?_⟩
  rw [eq]
  simp only [smul_add, Finsupp.smul_single, Finsupp.embDomain_add, Finsupp.embDomain_single]
  have hpr : inc (W.partner k r) = W.c (W.g^[k] i) := W.partner_val_of_mem_exitTimes ⟨hk, hout⟩
  rw [hpr]
  rfl

private def prodUnitEquiv (M : Type) : M ≃ M × Unit :=
  (Equiv.prodPUnit M).symm

private theorem coeff_rename_prodPUnit {M : Type} {A : Type*} [CommRing A]
    (f : MvPowerSeries M A) (d : M × Unit →₀ ℕ) :
    coeff d (rename (prodUnitEquiv M) f) =
      coeff (d.comapDomain (prodUnitEquiv M) (prodUnitEquiv M).injective.injOn) f := by
  have h_emb : Finsupp.embDomain (prodUnitEquiv M).toEmbedding
      (d.comapDomain (prodUnitEquiv M) (prodUnitEquiv M).injective.injOn) = d := by
    ext ⟨m, ⟨⟩⟩
    simp [Finsupp.embDomain_apply, prodUnitEquiv]
  conv_lhs => rw [← h_emb]
  exact coeff_embDomain_rename (prodUnitEquiv M).toEmbedding f _

private theorem rename_varietySum_eq_ofSourceExits {M : Type} [Fintype M] [DecidableEq M]
    (S : M → Set ℕ) (pr : ℕ → M → M) (l : M → ℕ → ℕ → valRingCp p)
    (hl0 : ∀ r e j, e ∉ S r → l r e j = 0) :
    rename (prodUnitEquiv M) (varietySum (fun r e ↦ pr e r) l) =
      ((CouplingPattern.ofSourceExits S pr).couplingSum l :
        MvPowerSeries (M × Unit) (valRingCp p)) := by
  rw [varietySum, map_sum, CouplingPattern.couplingSum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ext d
  rw [coeff_rename_prodPUnit]
  have h_lhs := WithPiTopology.hasSum_iff_hasSum_coeff.1
    (hasSum_varietyLabelSum (fun r e ↦ pr e r) l r)
    (d.comapDomain (prodUnitEquiv M) (prodUnitEquiv M).injective.injOn)
  have h_rhs := WithPiTopology.hasSum_iff_hasSum_coeff.1
    (CouplingPattern.hasSum_labelSum (p := p) (𝔓 := CouplingPattern.ofSourceExits S pr) (l := l)
      (c := Unit) r) d
  refine congrArg Subtype.val (h_lhs.unique (h_rhs.congr_fun fun x ↦ ?_))
  by_cases hx : x.1 ∈ S r
  · have h_term :
        rename (prodUnitEquiv M) (l r x.1 x.2 • (X r ^ p ^ x.1 * X (pr x.1 r) :
          MvPowerSeries M (valRingCp p)) ^ p ^ x.2) =
        l r x.1 x.2 •
          ((CouplingPattern.ofSourceExits S pr).coupling (c := Unit) r x.1 ^ p ^ x.2) := by
      simp [CouplingPattern.coupling, CouplingPattern.ofSourceExits, hx, map_smul, map_pow,
        map_mul, rename_X, prodUnitEquiv]
    exact (by rw [← h_term, coeff_rename_prodPUnit] :
      coeff d (l r x.1 x.2 •
        ((CouplingPattern.ofSourceExits S pr).coupling (c := Unit) r x.1 ^ p ^ x.2)) =
      coeff (d.comapDomain (prodUnitEquiv M) (prodUnitEquiv M).injective.injOn)
        (l r x.1 x.2 • (X r ^ p ^ x.1 * X (pr x.1 r) :
          MvPowerSeries M (valRingCp p)) ^ p ^ x.2)).symm
  · simp [hl0 r x.1 x.2 hx]

private theorem rename_expSubst_eq {M : Type} [Finite M] (g : MvPowerSeries M ℂ_[p])
    (hg : constantCoeff g = 0) :
    rename (prodUnitEquiv M) (expSubst g) = expSubst (rename (prodUnitEquiv M) g) := by
  have hX : HasSubst (fun m : M ↦ (X (prodUnitEquiv M m) : MvPowerSeries (M × Unit) ℂ_[p])) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  have h_ren : ∀ f : MvPowerSeries M ℂ_[p],
      rename (prodUnitEquiv M) f = f.subst (fun m ↦ X (prodUnitEquiv M m)) := by
    intro f
    ext d
    rw [coeff_subst hX, coeff_rename_prodPUnit]
    have h_emb : Finsupp.embDomain (prodUnitEquiv M).toEmbedding
        (d.comapDomain (prodUnitEquiv M) (prodUnitEquiv M).injective.injOn) = d := by
      ext ⟨m, ⟨⟩⟩
      simp [Finsupp.embDomain_apply, prodUnitEquiv]
    have h_prod_eq : ∀ a : M →₀ ℕ,
        a.prod (fun m k ↦ (X (prodUnitEquiv M m) : MvPowerSeries (M × Unit) ℂ_[p]) ^ k) =
          monomial (Finsupp.embDomain (prodUnitEquiv M).toEmbedding a) 1 := by
      intro a
      induction a using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), ha, hb,
          monomial_mul_monomial, one_mul, Finsupp.embDomain_add]
      | single m k =>
        rw [Finsupp.prod_single_index (h := fun m k ↦
          (X (prodUnitEquiv M m) : MvPowerSeries (M × Unit) ℂ_[p]) ^ k) (pow_zero _),
          X_pow_eq, Finsupp.embDomain_single]
        rfl
    rw [finsum_eq_single _ (d.comapDomain (prodUnitEquiv M) (prodUnitEquiv M).injective.injOn)]
    · rw [h_prod_eq, h_emb, coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro a ha
      rw [h_prod_eq, coeff_monomial, ite_eq_right, smul_zero]
      intro h_eq
      apply ha
      apply Finsupp.embDomain_injective (prodUnitEquiv M).toEmbedding
      exact h_eq.symm.trans h_emb.symm
  rw [h_ren (expSubst g), subst_expSubst hg hX, h_ren g]

end ChartReduction

/-! ## 4. Named Native Inputs & Discharge of `ERH.PatternCountContract` -/

/-- **Named native chart inputs** (`physical-sharpness-inputs.md` §§2–4, `translated-pattern-transfer.md`
§1) on a single-copy principal-line Hermitian frame `u : MvPowerSeries (W.Mark × Unit) ℂ_[p]`:
* a finite prime-to-`p` similitude group `Γ` with eigencharacters `w` and Frobenius-fixed multiplier
  `ν`;
* critical scale `s` (`p ∣ s ^ (p - 1)`) and native Cartier coordinate scales `t` (`‖t τ‖ = p^(-ρ_τ)`);
* an integral equivariant chart `Y` satisfying the modulo-`p` Frobenius recurrence;
* the `[p]`-multiplication quotient `U = D ^ p + p • H` and logarithmic similitudes of `Θ = u(t · Z)`;
* the degree-2 bound `hquad` and critical-monomial first-radius condition `hradius`. -/
structure NativeChartInputs (p : ℕ) [Fact p.Prime] {R : Type} [Fintype R]
    (W : NativeCMWord R) (u : MvPowerSeries (W.Mark × Unit) ℂ_[p]) where
  Γ : Type
  [instGroupΓ : Group Γ]
  [instFintypeΓ : Fintype Γ]
  hcard : (Nat.card Γ).Coprime p
  w : W.Mark → Γ →* ℂ_[p]ˣ
  ν : Γ →* ℂ_[p]ˣ
  hν : ν ^ p = ν
  s : valRingCp p
  hs₀ : s ≠ 0
  hs : (p : valRingCp p) ∣ s ^ (p - 1)
  t : W.Mark → valRingCp p
  ht_norm : ∀ τ : W.Mark, ‖(t τ : ℂ_[p])‖ = (p : ℝ) ^ (-W.radius p τ)
  Θ : MvPowerSeries W.Mark ℂ_[p]
  hΘ_eq : u.rescale (fun x : W.Mark × Unit ↦ (t x.1 : ℂ_[p])) =
    rename (prodUnitEquiv W.Mark) Θ
  hΘ1 : constantCoeff Θ = 1
  Y : R → MvPowerSeries W.Mark (valRingCp p)
  hY0 : ∀ r : R, constantCoeff (Y r) = 0
  recY : ∀ r : R, C (p : valRingCp p) ∣ Y (W.g r) -
    ((if h : W.mark (W.g r) then X (⟨W.g r, h⟩ : W.Mark) else 0) + (Y r) ^ p)
  hYeq : ∀ γ (i : W.Mark), rescale (fun j : W.Mark ↦ (w j γ : ℂ_[p])) (seriesToCp (Y i)) =
    (w i γ : ℂ_[p]) • seriesToCp (Y i)
  U : (MvPowerSeries W.Mark (valRingCp p))ˣ
  D : MvPowerSeries W.Mark (valRingCp p)
  H : MvPowerSeries W.Mark (valRingCp p)
  hu : constantCoeff (U : MvPowerSeries W.Mark (valRingCp p)) = 1
  hpow : (U : MvPowerSeries W.Mark (valRingCp p)) = D ^ p + (p : valRingCp p) • H
  hmul : rescale (fun _ ↦ (p : ℂ_[p])) Θ = Θ ^ p ^ 2 *
    (rescale (fun i : W.Mark ↦ (t i : ℂ_[p]))
      (seriesToCp (U : MvPowerSeries W.Mark (valRingCp p)))).subst
        (fun i : W.Mark ↦ seriesToCp (Y i))
  hsim : ∀ γ : Γ, ∃ V : MvPowerSeries W.Mark (valRingCp p), constantCoeff V = 1 ∧
    rescale (fun i : W.Mark ↦ (w i γ : ℂ_[p])) (mvLogOf Θ) =
      (ν γ : ℂ_[p]) • mvLogOf Θ + mvLogOf (seriesToCp V)
  hquad : ∀ d : W.Mark →₀ ℕ, d.degree = 2 → monomialCharacter w d = ν →
    ‖coeff d (mvLogOf Θ)‖ ≤ ‖(s : ℂ_[p])‖
  I : Type
  T : Finset I
  src : I → W.Mark
  dst : I → W.Mark
  exp : I → ℕ
  hexp : ∀ i ∈ T, 1 ≤ exp i
  hdst : ∀ i ∈ T, (dst i : R) = W.c (W.g^[exp i] (src i))
  hinj : Set.InjOn (fun i ↦ Finsupp.single (src i) (p ^ exp i) + Finsupp.single (dst i) 1) T
  hradius : ∀ m : W.Mark →₀ ℕ, monomialCharacter w m = ν → (∃ j, ¬ p ∣ m j) →
    ∃ b : valRingCp p, m.prod (fun i k ↦ t i ^ k) = s * b ∧
      (m ∉ T.image (fun i ↦ Finsupp.single (src i) (p ^ exp i) + Finsupp.single (dst i) 1) →
        (p : valRingCp p) ∣ b)

attribute [instance] NativeChartInputs.instGroupΓ NativeChartInputs.instFintypeΓ

/-- **Principal-line pattern normal form from named native chart inputs:** discharges
`HasPatternForm (CouplingPattern.ofSourceExits W.exitTimes W.partner) t (-s/p) l u` directly from
`ERH.NativeChartInputs`. -/
theorem NativeChartInputs.hasPatternForm {p : ℕ} [hp : Fact p.Prime] {R : Type} [Fintype R]
    {W : NativeCMWord R} {u : MvPowerSeries (W.Mark × Unit) ℂ_[p]}
    (N : NativeChartInputs p W u) :
    ∃ l : W.Mark → ℕ → ℕ → valRingCp p,
      HasPatternForm (CouplingPattern.ofSourceExits W.exitTimes W.partner)
        (fun τ : W.Mark ↦ (N.t τ : ℂ_[p])) (-(N.s : ℂ_[p]) / p) l u := by
  set mon : N.I → (W.Mark →₀ ℕ) :=
    fun i ↦ Finsupp.single (N.src i) (p ^ N.exp i) + Finsupp.single (N.dst i) 1 with hmon
  obtain ⟨Wf, Ξ, a, -, hΞ0, hΘfac, hlow, hhigh⟩ :=
    exists_eq_mul_expSubst_of_chart N.hΘ1 (fun i : W.Mark ↦ N.Y i) (fun i ↦ N.hY0 i)
      N.w N.ν N.hcard N.hν N.hYeq N.U N.D N.H N.hu N.hpow N.s N.hs₀ N.hs N.t
      N.hmul N.hsim N.hquad (N.T.image mon) N.hradius
  have hYs : HasSubst (fun i : W.Mark ↦ N.Y i) := hasSubst_of_constantCoeff_zero fun i ↦ N.hY0 i
  let A : N.I → MvPowerSeries W.Mark (valRingCp p) :=
    fun i ↦ N.Y (N.src i) ^ p ^ N.exp i * N.Y (N.dst i)
  have hsingle (r : W.Mark) (n : ℕ) :
      (Finsupp.single r n).prod (fun x k ↦ N.Y (x : R) ^ k) = N.Y r ^ n :=
    Finsupp.prod_single_index (pow_zero _)
  have hprod (i : N.I) : (mon i).prod (fun r n ↦ N.Y r ^ n) = A i := by
    have h := Finsupp.prod_add_index' (f := Finsupp.single (N.src i) (p ^ N.exp i))
      (g := Finsupp.single (N.dst i) 1) (h := fun (r : W.Mark) n ↦ N.Y (r : R) ^ n)
      (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
    rw [hsingle, hsingle, pow_one] at h
    exact h
  have hprod_p (i : N.I) : (p • mon i).prod (fun r n ↦ N.Y r ^ n) = A i ^ p := by
    have h := Finsupp.prod_add_index' (f := Finsupp.single (N.src i) (p * p ^ N.exp i))
      (g := Finsupp.single (N.dst i) p) (h := fun (r : W.Mark) n ↦ N.Y (r : R) ^ n)
      (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
    rw [hsingle, hsingle] at h
    have h_smul : p • mon i =
        Finsupp.single (N.src i) (p * p ^ N.exp i) + Finsupp.single (N.dst i) p := by
      simp only [hmon, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h_smul, h, mul_pow, ← pow_mul, mul_comm p]
  have hprim (i : N.I) (hi : i ∈ N.T) : ¬ p ∣ mon i (N.dst i) := by
    have h1 : mon i (N.dst i) = (if N.src i = N.dst i then p ^ N.exp i else 0) + 1 := by
      simp [hmon, Finsupp.single_apply]
    rw [h1]
    split_ifs
    · exact fun h ↦ hp.out.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right
        (dvd_pow_self p (Nat.one_le_iff_ne_zero.1 (N.hexp i hi)))).1 h))
    · simpa using hp.out.one_lt.ne'
  have hdisj : Disjoint (N.T.image mon) ((N.T.image mon).image fun m ↦ p • m) := by
    rw [Finset.disjoint_left]
    intro m hm hm'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨m', -, h_eq⟩ := Finset.mem_image.1 hm'
    exact hprim i hi (by rw [← h_eq]; exact ⟨m' (N.dst i), by simp⟩)
  have hsmul_inj : Function.Injective fun m : W.Mark →₀ ℕ ↦ p • m := fun m m' h ↦ by
    ext r
    have := DFunLike.congr_fun h r
    simpa [hp.out.ne_zero] using this
  have hS : (∑ m ∈ N.T.image mon ∪ (N.T.image mon).image (fun m ↦ p • m), monomial m (a m)).subst
      (fun i : W.Mark ↦ N.Y i) =
        ∑ i ∈ N.T, (C (a (mon i)) * A i + C (a (p • mon i)) * A i ^ p) := by
    rw [sum_union hdisj, sum_image fun _ _ _ _ h ↦ hsmul_inj h, sum_image N.hinj, sum_image N.hinj,
      ← sum_add_distrib, ← coe_substAlgHom hYs, map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_add, coe_substAlgHom hYs, subst_monomial hYs, subst_monomial hYs, hprod, hprod_p]
    rfl
  have hord (i : N.I) (hi : i ∈ N.T) : (3 : ℕ∞) ≤ (A i).order := by
    have h2 : 2 ≤ p ^ N.exp i :=
      hp.out.two_le.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 (N.hexp i hi)) p)
    calc (3 : ℕ∞) ≤ ((p ^ N.exp i : ℕ) : ℕ∞) + 1 := by exact_mod_cast Nat.succ_le_succ h2
      _ ≤ (N.Y (N.src i) ^ p ^ N.exp i).order + (N.Y (N.dst i)).order :=
        add_le_add (le_order_pow_of_constantCoeff_eq_zero _ (N.hY0 _))
          (one_le_order_iff_constCoeff_eq_zero.2 (N.hY0 _))
      _ ≤ (A i).order := le_order_mul
  have hmodel : C (p : valRingCp p) ∣ Ξ - ∑ i ∈ N.T,
      (let B := N.Y (N.src i : R) ^ p ^ N.exp i * N.Y (W.c (W.g^[N.exp i] (N.src i : R)))
      C (a (mon i)) * B + C (a (p • mon i)) * B ^ p) := by
    have h_eq : ∑ i ∈ N.T,
        (let B := N.Y (N.src i : R) ^ p ^ N.exp i * N.Y (W.c (W.g^[N.exp i] (N.src i : R)))
        C (a (mon i)) * B + C (a (p • mon i)) * B ^ p) =
        ∑ i ∈ N.T, (C (a (mon i)) * A i + C (a (p • mon i)) * A i ^ p) :=
      sum_congr rfl fun i hi ↦ by simp only [A, N.hdst i hi]
    rw [h_eq, ← hS, C_dvd_iff_forall_dvd_coeff]
    intro d
    by_cases hd : 3 ≤ d.degree
    · exact hhigh d hd
    · rw [hS, map_sub, map_sum]
      have h_zero : ∑ i ∈ N.T, coeff d (C (a (mon i)) * A i + C (a (p • mon i)) * A i ^ p) = 0 := by
        refine sum_eq_zero fun i hi ↦ ?_
        have hlt : ((d.degree : ℕ) : ℕ∞) < (A i).order :=
          lt_of_lt_of_le (by exact_mod_cast not_le.1 hd) (hord i hi)
        have hlt' : ((d.degree : ℕ) : ℕ∞) < (A i ^ p).order :=
          lt_of_lt_of_le hlt ((le_self_nsmul zero_le hp.out.ne_zero).trans (le_order_pow p))
        rw [map_add, coeff_C_mul, coeff_C_mul, coeff_of_lt_order hlt, coeff_of_lt_order hlt',
          mul_zero, mul_zero, add_zero]
      rw [h_zero, sub_zero]
      exact hlow d (not_le.1 hd)
  obtain ⟨l, hl0, hl_dvd⟩ := exists_varietySum_of_marked_recurrence W N.Y
    (fun r ↦ by rw [N.hY0 r]; exact dvd_zero _) N.recY N.T (fun i ↦ (N.src i : R)) N.exp
    (fun i ↦ a (mon i)) (fun i ↦ a (p • mon i)) Ξ hmodel
  have hκp : ‖(-(N.s : ℂ_[p]) / p) * ((p : valRingCp p) : ℂ_[p])‖ ≤
      (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ) := by
    have hpC : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hmul_eq : (-(N.s : ℂ_[p]) / p) * ((p : valRingCp p) : ℂ_[p]) = -(N.s : ℂ_[p]) := by
      change (-(N.s : ℂ_[p]) / p) * (p : ℂ_[p]) = -(N.s : ℂ_[p])
      field_simp [hpC]
    rw [hmul_eq, norm_neg]
    exact norm_le_of_dvd_pow N.hs
  have hΞ'_zero : constantCoeff (rename (prodUnitEquiv W.Mark) Ξ) = 0 := by
    rw [constantCoeff_rename, hΞ0]
  have h_dvd' : C (p : valRingCp p) ∣
      rename (prodUnitEquiv W.Mark) Ξ -
        ((CouplingPattern.ofSourceExits W.exitTimes W.partner).couplingSum l :
          MvPowerSeries (W.Mark × Unit) (valRingCp p)) := by
    rw [← rename_varietySum_eq_ofSourceExits W.exitTimes W.partner l hl0]
    obtain ⟨Q, hQ⟩ := hl_dvd
    refine ⟨rename (prodUnitEquiv W.Mark) Q, ?_⟩
    have h1 := congrArg (rename (prodUnitEquiv W.Mark)) hQ
    simpa only [map_sub, map_mul, rename_C] using h1
  have h_ser_comm : ∀ F : MvPowerSeries W.Mark (valRingCp p),
      rename (prodUnitEquiv W.Mark) (seriesToCp F) = seriesToCp (rename (prodUnitEquiv W.Mark) F) :=
    fun F ↦ by
      ext d
      change coeff d (rename (prodUnitEquiv W.Mark) (seriesToCp F)) =
        ((coeff d (rename (prodUnitEquiv W.Mark) F) : valRingCp p) : ℂ_[p])
      rw [coeff_rename_prodPUnit, coeff_rename_prodPUnit]
      rfl
  have hu_eq : u.rescale (fun x : W.Mark × Unit ↦ (N.t x.1 : ℂ_[p])) =
      seriesToCp (rename (prodUnitEquiv W.Mark) Wf) *
        expSubst ((-(N.s : ℂ_[p]) / p) • seriesToCp (rename (prodUnitEquiv W.Mark) Ξ)) := by
    rw [N.hΘ_eq, hΘfac, map_mul, h_ser_comm,
      rename_expSubst_eq _ (by simp [hΞ0]), map_smul, h_ser_comm]
  exact ⟨l, HasPatternForm.of_dvd_sub (π := (p : valRingCp p)) hκp hΞ'_zero h_dvd' hu_eq⟩

/-- **Named formal-parameter native inputs** (`physical-sharpness-inputs.md` §§2–4, `erh-11`
E-11147): instead of supplying the exponential chart `Y` on all embeddings, supplies only the
formal-parameter frame `Fc` and the integral `[p]`-multiplication non-linear part
`Nl_j = -X_{predMark j} ^ (p ^ predExp j) + p • N'_j` on marked embeddings, from which the unique
integral equivariant chart `Y` and its modulo-`p` Frobenius recurrence are constructed
automatically. -/
structure NativeFormalParamInputs (p : ℕ) [Fact p.Prime] {R : Type} [Fintype R]
    (W : NativeCMWord R) (u : MvPowerSeries (W.Mark × Unit) ℂ_[p]) where
  Γ : Type
  [instGroupΓ : Group Γ]
  [instFintypeΓ : Fintype Γ]
  hcard : (Nat.card Γ).Coprime p
  w : W.Mark → Γ →* ℂ_[p]ˣ
  ν : Γ →* ℂ_[p]ˣ
  hν : ν ^ p = ν
  s : valRingCp p
  hs₀ : s ≠ 0
  hs : (p : valRingCp p) ∣ s ^ (p - 1)
  t : W.Mark → valRingCp p
  ht_norm : ∀ τ : W.Mark, ‖(t τ : ℂ_[p])‖ = (p : ℝ) ^ (-W.radius p τ)
  Fc : MvPowerSeries W.Mark ℂ_[p]
  hFc1 : constantCoeff Fc = 1
  Nl : W.Mark → MvPowerSeries W.Mark (valRingCp p)
  N' : W.Mark → MvPowerSeries W.Mark (valRingCp p)
  hN' : ∀ j (e : W.Mark →₀ ℕ), e.degree < 2 → coeff e (N' j) = 0
  hNN' : ∀ j, Nl j = -X (W.predMark j) ^ p ^ W.predExp j + (p : valRingCp p) • N' j
  hNeq : ∀ γ j, rescale (fun i : W.Mark ↦ (w i γ : ℂ_[p])) (seriesToCp (Nl j)) =
    (w j γ : ℂ_[p]) • seriesToCp (Nl j)
  hu_eq : ∀ Yc : W.Mark → MvPowerSeries W.Mark ℂ_[p],
    (∀ j, constantCoeff (Yc j) = 0) →
    (∀ j (d : W.Mark →₀ ℕ), d.degree ≤ 1 → coeff d (Yc j) = coeff d (X j : MvPowerSeries W.Mark ℂ_[p])) →
    (∀ j, rescale (fun _ ↦ (p : ℂ_[p])) (Yc j) =
      (p : ℂ_[p]) • (Yc j + (seriesToCp (Nl j)).subst Yc)) →
    u.rescale (fun x : W.Mark × Unit ↦ (t x.1 : ℂ_[p])) =
      rename (prodUnitEquiv W.Mark) (Fc.subst Yc)
  U : (MvPowerSeries W.Mark (valRingCp p))ˣ
  D : MvPowerSeries W.Mark (valRingCp p)
  H₀ : MvPowerSeries W.Mark (valRingCp p)
  hu : constantCoeff (U : MvPowerSeries W.Mark (valRingCp p)) = 1
  hpow : (U : MvPowerSeries W.Mark (valRingCp p)) = D ^ p + (p : valRingCp p) • H₀
  hFmul : (rescale (fun _ ↦ (p : ℂ_[p])) Fc).subst (fun j ↦ seriesToCp (X j + Nl j)) =
    Fc ^ p ^ 2 *
      rescale (fun i : W.Mark ↦ (t i : ℂ_[p]))
        (seriesToCp (U : MvPowerSeries W.Mark (valRingCp p)))
  hFsim : ∀ γ : Γ, ∃ V : MvPowerSeries W.Mark (valRingCp p), constantCoeff V = 1 ∧
    rescale (fun i : W.Mark ↦ (w i γ : ℂ_[p])) (mvLogOf Fc) =
      (ν γ : ℂ_[p]) • mvLogOf Fc + mvLogOf (seriesToCp V)
  hquad : ∀ Yc : W.Mark → MvPowerSeries W.Mark ℂ_[p], (∀ j, constantCoeff (Yc j) = 0) →
    ∀ d : W.Mark →₀ ℕ, d.degree = 2 → monomialCharacter w d = ν →
      ‖coeff d (mvLogOf (Fc.subst Yc))‖ ≤ ‖(s : ℂ_[p])‖
  I : Type
  T : Finset I
  src : I → W.Mark
  dst : I → W.Mark
  exp : I → ℕ
  hexp : ∀ i ∈ T, 1 ≤ exp i
  hdst : ∀ i ∈ T, (dst i : R) = W.c (W.g^[exp i] (src i))
  hinj : Set.InjOn (fun i ↦ Finsupp.single (src i) (p ^ exp i) + Finsupp.single (dst i) 1) T
  hradius : ∀ m : W.Mark →₀ ℕ, monomialCharacter w m = ν → (∃ j, ¬ p ∣ m j) →
    ∃ b : valRingCp p, m.prod (fun i k ↦ t i ^ k) = s * b ∧
      (m ∉ T.image (fun i ↦ Finsupp.single (src i) (p ^ exp i) + Finsupp.single (dst i) 1) →
        (p : valRingCp p) ∣ b)

attribute [instance] NativeFormalParamInputs.instGroupΓ NativeFormalParamInputs.instFintypeΓ

private theorem NativeFormalParamInputs.exists_toChartInputs {p : ℕ} [hp : Fact p.Prime] {R : Type}
    [Fintype R] {W : NativeCMWord R} {u : MvPowerSeries (W.Mark × Unit) ℂ_[p]}
    (F : NativeFormalParamInputs p W u) :
    ∃ C : NativeChartInputs p W u, C.t = F.t := by
  have hNl : ∀ j (e : W.Mark →₀ ℕ), e.degree < 2 → coeff e (F.Nl j) = 0 := by
    intro j e he
    have hq : 2 ≤ p ^ W.predExp j :=
      hp.out.two_le.trans (Nat.le_self_pow (by rw [NativeCMWord.predExp]; omega) p)
    rw [F.hNN', map_add, map_neg, coeff_X_pow, coeff_smul, F.hN' j e he, ite_eq_right, neg_zero,
      mul_zero, add_zero]
    rintro rfl
    rw [Finsupp.degree_single] at he
    omega
  have hNlc : ∀ j (e : W.Mark →₀ ℕ), e.degree < 2 → coeff e (seriesToCp (F.Nl j)) = 0 :=
    fun j e he ↦ by
      change ((coeff e (F.Nl j) : valRingCp p) : ℂ_[p]) = 0
      rw [hNl j e he]; rfl
  let hch := exists_chart (fun j ↦ seriesToCp (F.Nl j)) hNlc
  let Yc := Classical.choose hch
  have hYc_spec := Classical.choose_spec hch
  have hYc0 : ∀ j, constantCoeff (Yc j) = 0 := hYc_spec.1
  have hlin : ∀ j (d : W.Mark →₀ ℕ), d.degree ≤ 1 →
      coeff d (Yc j) = coeff d (X j : MvPowerSeries W.Mark ℂ_[p]) := hYc_spec.2.1
  have hfe : ∀ j, rescale (fun _ ↦ (p : ℂ_[p])) (Yc j) =
      (p : ℂ_[p]) • (Yc j + (seriesToCp (F.Nl j)).subst Yc) := hYc_spec.2.2
  have hYs : HasSubst Yc := hasSubst_of_constantCoeff_zero hYc0
  have hY1 : ∀ j (d : W.Mark →₀ ℕ), d.degree ≤ 1 → ‖coeff d (Yc j)‖ ≤ 1 := fun j d hd ↦ by
    rw [hlin j d hd, coeff_X]
    split_ifs
    · exact norm_one.le
    · rw [norm_zero]; exact zero_le_one
  have hYint := norm_coeff_le_one_of_functionalEquation F.Nl hNl Yc hYc0 hY1 hfe
  let Ym : W.Mark → MvPowerSeries W.Mark (valRingCp p) := fun j d ↦ ⟨Yc j d, hYint j d⟩
  have hYm : ∀ j, seriesToCp (Ym j) = Yc j := fun j ↦ by ext d; rfl
  have hYm_fun : (fun i ↦ seriesToCp (Ym i)) = Yc := funext hYm
  have hYm0 : ∀ j, constantCoeff (Ym j) = 0 := fun j ↦
    Subtype.ext (hYc0 j)
  have hYm_lin : ∀ j (d : W.Mark →₀ ℕ), d.degree ≤ 1 →
      coeff d (Ym j) = coeff d (X j : MvPowerSeries W.Mark (valRingCp p)) := fun j d hd ↦ by
    apply Subtype.ext
    change coeff d (Yc j) = ((coeff d (X j : MvPowerSeries W.Mark (valRingCp p)) : valRingCp p) : ℂ_[p])
    rw [hlin j d hd, coeff_X, coeff_X]
    split_ifs <;> rfl
  have hYeqc : ∀ γ i, rescale (fun j : W.Mark ↦ (F.w j γ : ℂ_[p])) (Yc i) =
      (F.w i γ : ℂ_[p]) • Yc i := fun γ i ↦
    rescale_eq_smul_of_functionalEquation (fun j ↦ seriesToCp (F.Nl j)) hNlc Yc hYc0 hlin hfe
      (fun j ↦ (F.w j γ : ℂ_[p])) (fun j ↦ Units.ne_zero _) (F.hNeq γ) i
  have hYeq : ∀ γ (i : W.Mark),
      rescale (fun j : W.Mark ↦ (F.w j γ : ℂ_[p])) (seriesToCp (W.extChart p Ym i)) =
        (F.w i γ : ℂ_[p]) • seriesToCp (W.extChart p Ym i) := fun γ i ↦ by
    rw [W.extChart_of_mark Ym i, hYm i]
    exact hYeqc γ i
  have hmarked : ∀ j : W.Mark,
      C (p : valRingCp p) ∣ Ym j - (X j + Ym (W.predMark j) ^ p ^ W.predExp j) := fun j ↦
    dvd_sub_of_functionalEquation F.Nl F.N' W.predMark (fun i ↦ p ^ W.predExp i)
      (fun i ↦ hp.out.two_le.trans (Nat.le_self_pow (by rw [NativeCMWord.predExp]; omega) p))
      F.hNN' Ym hYm0 hYm_lin (fun i ↦ by rw [hYm_fun, hYm i]; exact hfe i) j
  refine ⟨
    { Γ := F.Γ
      instGroupΓ := F.instGroupΓ
      instFintypeΓ := F.instFintypeΓ
      hcard := F.hcard
      w := F.w
      ν := F.ν
      hν := F.hν
      s := F.s
      hs₀ := F.hs₀
      hs := F.hs
      t := F.t
      ht_norm := F.ht_norm
      Θ := F.Fc.subst Yc
      hΘ_eq := F.hu_eq Yc hYc0 hlin hfe
      hΘ1 := constantCoeff_subst_of_one F.hFc1 hYc0
      Y := W.extChart p Ym
      hY0 := W.constantCoeff_extChart hp.out.ne_zero Ym hYm0
      recY := W.extChart_recurrence hp.out.ne_zero (p : valRingCp p) Ym hmarked
      hYeq := hYeq
      U := F.U
      D := F.D
      H := F.H₀
      hu := F.hu
      hpow := F.hpow
      hmul := by
        have hYext_fun : (fun i : W.Mark ↦ seriesToCp (W.extChart p Ym i)) = Yc := by
          funext i; rw [W.extChart_of_mark Ym i, hYm i]
        rw [hYext_fun, rescale_subst_chart F.Fc F.Nl
          (fun j ↦ by rw [← coeff_zero_eq_constantCoeff_apply]; exact hNl j 0 (by simp))
          _ F.hFmul Yc hYc0 hfe, ← coe_substAlgHom hYs, map_mul, map_pow]
      hsim := fun γ ↦ by
        obtain ⟨V, hV1, hV⟩ := F.hFsim γ
        have h1 := exists_mvLogOf_subst_chart F.Fc F.hFc1 Ym hYm0 _
          (fun i ↦ by rw [hYm i]; exact hYeqc γ i) _ V hV1 hV
        rwa [hYm_fun] at h1
      hquad := F.hquad Yc hYc0
      I := F.I
      T := F.T
      src := F.src
      dst := F.dst
      exp := F.exp
      hexp := F.hexp
      hdst := F.hdst
      hinj := F.hinj
      hradius := F.hradius }, rfl⟩

/-- Constructs `ERH.NativeChartInputs` from `ERH.NativeFormalParamInputs` via
`New.Raynaud.exists_chart`, `norm_coeff_le_one_of_functionalEquation`,
`rescale_eq_smul_of_functionalEquation`, `dvd_sub_of_functionalEquation`, and `extChart`. -/
noncomputable def NativeFormalParamInputs.toChartInputs {p : ℕ} [hp : Fact p.Prime] {R : Type}
    [Fintype R] {W : NativeCMWord R} {u : MvPowerSeries (W.Mark × Unit) ℂ_[p]}
    (F : NativeFormalParamInputs p W u) : NativeChartInputs p W u :=
  F.exists_toChartInputs.choose

/-- **`erh-17` Common-Frame representation eq. (7) with unit rescaling** (`translated-pattern-transfer.md`
§1 eq. (7), `physical-sharpness-inputs.md` §5 item 1, `critique-translated-pattern-transfer-erh-12.md`
Remark 2): every `F ∈ ℱ` (the `p`-adic jet series of the translated standard module) agrees, up to a
per-place `p`-adic unit rescaling `s_scale`, with `(∏ i : n' × n, u(z_{·, i})) ^ N_f * H_f` where
`H_f(t · Z)` is integral (`N_f : ℕ` arbitrary, including `p ∣ N_f`). -/
structure TranslatedCommonFrame (p : ℕ) [Fact p.Prime] {Φ n' n : Type} [Fintype Φ] [Fintype n']
    [Fintype n] (u : MvPowerSeries (Φ × Unit) ℂ_[p]) (t : Φ → ℂ_[p])
    (ℱ : Set (MvPowerSeries (Φ × n' × n) ℂ_[p])) where
  s_scale : Φ → ℂ_[p]
  hs_unit : ∀ τ : Φ, ‖s_scale τ‖ = 1
  h_rep : ∀ F ∈ ℱ, ∃ (N_f : ℕ) (H_f : MvPowerSeries (Φ × n' × n) ℂ_[p]),
    H_f.rescale (fun z : Φ × n' × n ↦ t z.1) ∈ seriesToCp.range ∧
    F.rescale (fun z : Φ × n' × n ↦ s_scale z.1) =
      (∏ i : n' × n, u.subst fun z : Φ × Unit ↦ MvPowerSeries.X (z.1, i)) ^ N_f * H_f

private theorem TranslatedCommonFrame.of_chartPrefactor_h_rep {p : ℕ} [Fact p.Prime] {Φ n' n : Type}
    [Fintype Φ] [Fintype n'] [Fintype n] {u : MvPowerSeries (Φ × Unit) ℂ_[p]} {t : Φ → ℂ_[p]}
    {ℱ : Set (MvPowerSeries (Φ × n' × n) ℂ_[p])}
    (s_scale : Φ → ℂ_[p])
    (X_chart : Φ × n' × n → MvPowerSeries (Φ × n' × n) ℂ_[p])
    (hX0 : ∀ z, constantCoeff (X_chart z) = 0)
    (hX_int : ∀ z, (X_chart z).rescale (fun x : Φ × n' × n ↦ t x.1) ∈ seriesToCp.range)
    (h_rep : ∀ F ∈ ℱ, ∃ (N_f : ℕ) (K_f : MvPowerSeries (Φ × n' × n) (valRingCp p)),
      F.rescale (fun z : Φ × n' × n ↦ s_scale z.1) =
        (∏ i : n' × n, u.subst fun z : Φ × Unit ↦ MvPowerSeries.X (z.1, i)) ^ N_f *
          (seriesToCp K_f).subst X_chart) :
    ∀ F ∈ ℱ, ∃ (N_f : ℕ) (H_f : MvPowerSeries (Φ × n' × n) ℂ_[p]),
      H_f.rescale (fun z : Φ × n' × n ↦ t z.1) ∈ seriesToCp.range ∧
      F.rescale (fun z : Φ × n' × n ↦ s_scale z.1) =
        (∏ i : n' × n, u.subst fun z : Φ × Unit ↦ MvPowerSeries.X (z.1, i)) ^ N_f * H_f := by
  intro F hF
  obtain ⟨N_f, K_f, hF_eq⟩ := h_rep F hF
  refine ⟨N_f, (seriesToCp K_f).subst X_chart, ?_, hF_eq⟩
  have hXs : HasSubst X_chart := hasSubst_of_constantCoeff_zero hX0
  choose Y_int hY_int using hX_int
  have hY_zero : ∀ z, constantCoeff (Y_int z) = 0 := fun z ↦ by
    apply Subtype.ext
    have h1 : constantCoeff (seriesToCp (Y_int z)) = 0 := by
      rw [hY_int z, constantCoeff_rescale_mv, hX0 z]
    exact h1
  refine ⟨K_f.subst Y_int, ?_⟩
  rw [rescale_subst_eq _ hXs, map_subst (hasSubst_of_constantCoeff_zero hY_zero)]
  congr 1
  funext z
  exact hY_int z

/-- Composing an integral formal-parameter prefactor `K_f ∈ R[[X]]` with a centered integral scaled
chart `X_chart(t · Z) ∈ R[[Z]]` yields an integral prefactor `H_f = K_f ∘ X_chart` for
`ERH.TranslatedCommonFrame` (`translated-pattern-transfer.md` L53–54). -/
noncomputable def TranslatedCommonFrame.of_chartPrefactor {p : ℕ} [Fact p.Prime] {Φ n' n : Type}
    [Fintype Φ] [Fintype n'] [Fintype n] {u : MvPowerSeries (Φ × Unit) ℂ_[p]} {t : Φ → ℂ_[p]}
    {ℱ : Set (MvPowerSeries (Φ × n' × n) ℂ_[p])}
    (s_scale : Φ → ℂ_[p]) (hs_unit : ∀ τ : Φ, ‖s_scale τ‖ = 1)
    (X_chart : Φ × n' × n → MvPowerSeries (Φ × n' × n) ℂ_[p])
    (hX0 : ∀ z, constantCoeff (X_chart z) = 0)
    (hX_int : ∀ z, (X_chart z).rescale (fun x : Φ × n' × n ↦ t x.1) ∈ seriesToCp.range)
    (h_rep : ∀ F ∈ ℱ, ∃ (N_f : ℕ) (K_f : MvPowerSeries (Φ × n' × n) (valRingCp p)),
      F.rescale (fun z : Φ × n' × n ↦ s_scale z.1) =
        (∏ i : n' × n, u.subst fun z : Φ × Unit ↦ MvPowerSeries.X (z.1, i)) ^ N_f *
          (seriesToCp K_f).subst X_chart) :
    TranslatedCommonFrame p u t ℱ where
  s_scale := s_scale
  hs_unit := hs_unit
  h_rep := TranslatedCommonFrame.of_chartPrefactor_h_rep s_scale X_chart hX0 hX_int h_rep

/-- **Main PR `#1258` Discharge Theorem (chart inputs):** `ERH.PatternCountContract` is a theorem
for the native CM word `W`, exit set `W.exitTimes`, signed partner `W.partner`, and divisor `π = p`
(`vπ = 1`) from `ERH.NativeChartInputs` and `ERH.TranslatedCommonFrame` (with zero assumed
`HasPatternForm` and zero assumed `h_rate`). -/
theorem patternCountContract_of_nativeChart {p : ℕ} [hp : Fact p.Prime] {R n' n : Type}
    [Fintype R] [Fintype n'] [Fintype n] {W : NativeCMWord R}
    {u : MvPowerSeries (W.Mark × Unit) ℂ_[p]}
    {ℱ : Set (MvPowerSeries (W.Mark × n' × n) ℂ_[p])}
    (N : NativeChartInputs p W u)
    (C : TranslatedCommonFrame p u (fun τ : W.Mark ↦ (N.t τ : ℂ_[p])) ℱ) :
    ERH.PatternCountContract W.exitTimes W.partner 1 ℱ := by
  obtain ⟨l, hu_pat⟩ := N.hasPatternForm
  have hpC : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hπ_norm : ‖((p : valRingCp p) : ℂ_[p])‖ = (p : ℝ) ^ (-(1 : ℝ)) := by
    change ‖(p : ℂ_[p])‖ = (p : ℝ) ^ (-(1 : ℝ))
    rw [norm_p_eq_inv, Real.rpow_neg_one]
  have hκc : ‖(-(N.s : ℂ_[p]) / p) * ((p : valRingCp p) : ℂ_[p])‖ ≤
      (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ) := by
    have hmul_eq : (-(N.s : ℂ_[p]) / p) * ((p : valRingCp p) : ℂ_[p]) = -(N.s : ℂ_[p]) := by
      change (-(N.s : ℂ_[p]) / p) * (p : ℂ_[p]) = -(N.s : ℂ_[p])
      field_simp [hpC]
    rw [hmul_eq, norm_neg]
    exact norm_le_of_dvd_pow N.hs
  have h_rate (τ : W.Mark) :
      1 / ((p : ℝ) - 1) - W.radius p τ =
        1 * ∑' e : ℕ, if e ∈ W.exitTimes τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0 := by
    rw [one_mul]
    exact W.one_div_sub_radius_eq_tsum_exitTimes τ
  refine PatternCountContract.of_rescale_unit C.s_scale C.hs_unit ?_
  exact ERH.patternCountContract_of_principalLine (π := (p : valRingCp p)) (vπ := 1)
    dvd_rfl zero_le_one hπ_norm hκc N.ht_norm h_rate hu_pat (by
      rintro _ ⟨F, hF, rfl⟩
      exact C.h_rep F hF)

/-- **Main PR `#1258` Discharge Theorem (formal-parameter inputs):** `ERH.PatternCountContract` is a
theorem directly from `ERH.NativeFormalParamInputs` (constructing the unique integral equivariant
exponential chart `Y` internally from `[p]`-multiplication `Nl`) and `ERH.TranslatedCommonFrame`. -/
theorem patternCountContract_of_formalParameters {p : ℕ} [Fact p.Prime] {R n' n : Type}
    [Fintype R] [Fintype n'] [Fintype n] {W : NativeCMWord R}
    {u : MvPowerSeries (W.Mark × Unit) ℂ_[p]}
    {ℱ : Set (MvPowerSeries (W.Mark × n' × n) ℂ_[p])}
    (N : NativeFormalParamInputs p W u)
    (C : TranslatedCommonFrame p u (fun τ : W.Mark ↦ (N.t τ : ℂ_[p])) ℱ) :
    ERH.PatternCountContract W.exitTimes W.partner 1 ℱ := by
  have ht : N.toChartInputs.t = N.t := N.exists_toChartInputs.choose_spec
  exact patternCountContract_of_nativeChart N.toChartInputs (ht ▸ C)

/-! ## 5. Finite-Field Teichmüller Torus Discharge (Eliminating `hquad`, `hradius`, and `ht_norm`) -/

section TorusDischarge

open New.CarryWeight

private def finShift (n : ℕ) : Equiv.Perm (Fin n) where
  toFun x := ⟨(x.1 + 1) % n, Nat.mod_lt _ x.pos⟩
  invFun x := ⟨(x.1 + (n - 1)) % n, Nat.mod_lt _ x.pos⟩
  left_inv x := by
    have hx := x.2
    refine Fin.ext ?_
    change ((x.1 + 1) % n + (n - 1)) % n = x.1
    rw [Nat.mod_add_mod, show x.1 + 1 + (n - 1) = x.1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hx]
  right_inv x := by
    have hx := x.2
    refine Fin.ext ?_
    change ((x.1 + (n - 1)) % n + 1) % n = x.1
    rw [Nat.mod_add_mod, show x.1 + (n - 1) + 1 = x.1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hx]

private theorem finShift_iterate (n e : ℕ) (x : Fin n) :
    ((finShift n)^[e] x).1 = (x.1 + e) % n := by
  induction e with
  | zero => rw [Function.iterate_zero, id, add_zero, Nat.mod_eq_of_lt x.2]
  | succ e ih =>
    rw [Function.iterate_succ_apply']
    change (((finShift n)^[e] x).1 + 1) % n = _
    rw [ih, Nat.mod_add_mod, add_assoc]

/-- The positions of the Frobenius orbits of the places above an unramified prime `p`:
`x < 2 * m i` at each inert place `i : ι`, and `(x, o)` (`x < h j`, `o : Bool`) on the two
conjugate orbits at each split place `j : κ`. -/
abbrev TorusPos {ι κ : Type} (m : ι → ℕ) (h : κ → ℕ) : Type :=
  (Σ i : ι, Fin (2 * m i)) ⊕ (Σ j : κ, Fin (h j) × Bool)

private def posShift {ι κ : Type} (m : ι → ℕ) (h : κ → ℕ) : Equiv.Perm (TorusPos m h) :=
  Equiv.sumCongr (Equiv.sigmaCongrRight fun i ↦ finShift (2 * m i))
    (Equiv.sigmaCongrRight fun j ↦ (finShift (h j)).prodCongr (Equiv.refl Bool))

private theorem posShift_iterate_inl {ι κ : Type} (m : ι → ℕ) (h : κ → ℕ) (e : ℕ) (i : ι)
    (x : Fin (2 * m i)) :
    (posShift m h)^[e] (Sum.inl ⟨i, x⟩) = Sum.inl ⟨i, (finShift (2 * m i))^[e] x⟩ := by
  induction e with
  | zero => rfl
  | succ e ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl

private theorem posShift_iterate_inr {ι κ : Type} (m : ι → ℕ) (h : κ → ℕ) (e : ℕ) (j : κ)
    (x : Fin (h j)) (o : Bool) :
    (posShift m h)^[e] (Sum.inr ⟨j, (x, o)⟩) = Sum.inr ⟨j, ((finShift (h j))^[e] x, o)⟩ := by
  induction e with
  | zero => rfl
  | succ e ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl

private def posConj {ι κ : Type} (m : ι → ℕ) (h : κ → ℕ) : TorusPos m h → TorusPos m h :=
  Sum.elim (fun a ↦ Sum.inl ⟨a.1, (finShift (2 * m a.1))^[m a.1] a.2⟩)
    (fun b ↦ Sum.inr ⟨b.1, (b.2.1, !b.2.2)⟩)

private def posMark {ι κ : Type} (m : ι → ℕ) (h : κ → ℕ) (bZ : ι → ℕ → ℤ) (bZ' : κ → ℕ → ℤ) :
    TorusPos m h → Prop :=
  Sum.elim (fun a ↦ bZ a.1 a.2 = 1) (fun b ↦ (bZ' b.1 b.2.1 = 1 ↔ b.2.2 = false))

private theorem posConj_involutive {ι κ : Type} (m : ι → ℕ) (h : κ → ℕ) :
    Function.Involutive (posConj m h) := by
  rintro (⟨i, x⟩ | ⟨j, x, o⟩)
  · change (Sum.inl ⟨i, (finShift (2 * m i))^[m i] ((finShift (2 * m i))^[m i] x)⟩ :
      TorusPos m h) = _
    congr 2
    refine Fin.ext ?_
    rw [finShift_iterate, finShift_iterate, Nat.mod_add_mod,
      show x.1 + m i + m i = x.1 + 2 * m i by omega, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
  · change (Sum.inr ⟨j, (x, !!o)⟩ : TorusPos m h) = _
    rw [Bool.not_not]

private theorem posConj_commute {ι κ : Type} (m : ι → ℕ) (h : κ → ℕ) :
    Function.Commute (posConj m h) (posShift m h) := by
  rintro (⟨i, x⟩ | ⟨j, x, o⟩)
  · change (Sum.inl ⟨i, (finShift (2 * m i))^[m i] (finShift (2 * m i) x)⟩ : TorusPos m h) =
      Sum.inl ⟨i, finShift (2 * m i) ((finShift (2 * m i))^[m i] x)⟩
    congr 2
    exact (Function.iterate_succ_apply (finShift (2 * m i)) (m i) x).symm.trans
      (Function.iterate_succ_apply' (finShift (2 * m i)) (m i) x)
  · rfl

private theorem posMark_conj {ι κ : Type} (m : ι → ℕ) (h : κ → ℕ) (bZ : ι → ℕ → ℤ)
    (bZ' : κ → ℕ → ℤ) (hb : ∀ i x, bZ i x = 0 ∨ bZ i x = 1)
    (hbc : ∀ i x, bZ i ((x + m i) % (2 * m i)) = 1 - bZ i (x % (2 * m i))) (r : TorusPos m h) :
    posMark m h bZ bZ' (posConj m h r) ↔ ¬ posMark m h bZ bZ' r := by
  rcases r with ⟨i, x⟩ | ⟨j, x, o⟩
  · change bZ i ((finShift (2 * m i))^[m i] x).1 = 1 ↔ ¬ bZ i x.1 = 1
    rw [finShift_iterate, hbc, Nat.mod_eq_of_lt x.2]
    rcases hb i x.1 with h0 | h0 <;> rw [h0] <;> norm_num
  · change (bZ' j x.1 = 1 ↔ (!o) = false) ↔ ¬ (bZ' j x.1 = 1 ↔ o = false)
    cases o <;> simp

private def posPlace {ι κ : Type} (m : ι → ℕ) (h : κ → ℕ) : TorusPos m h → ι ⊕ κ :=
  Sum.elim (fun a ↦ Sum.inl a.1) (fun b ↦ Sum.inr b.1)

private def posVal {ι κ : Type} (m : ι → ℕ) (h : κ → ℕ) : TorusPos m h → ℕ :=
  Sum.elim (fun a ↦ a.2.1) (fun b ↦ b.2.1.1)

private def posOrb {ι κ : Type} (m : ι → ℕ) (h : κ → ℕ) : TorusPos m h → Bool :=
  Sum.elim (fun _ ↦ false) (fun b ↦ b.2.2)

private theorem pos_eq_iff {ι κ : Type} (m : ι → ℕ) (h : κ → ℕ) (r r' : TorusPos m h) :
    r = r' ↔ posPlace m h r = posPlace m h r' ∧ posVal m h r = posVal m h r' ∧
      posOrb m h r = posOrb m h r' := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    rcases r with ⟨i, x⟩ | ⟨j, x, o⟩ <;> rcases r' with ⟨i', x'⟩ | ⟨j', x', o'⟩
    · obtain rfl : i = i' := Sum.inl.inj h1
      obtain rfl : x = x' := Fin.ext h2
      rfl
    · exact absurd h1 (by simp [posPlace])
    · exact absurd h1 (by simp [posPlace])
    · obtain rfl : j = j' := Sum.inr.inj h1
      obtain rfl : x = x' := Fin.ext h2
      obtain rfl : o = o' := h3
      rfl

private theorem inl_eq_iff {ι κ : Type} {m : ι → ℕ} {h : κ → ℕ} {i : ι} (y y' : Fin (2 * m i)) :
    (Sum.inl ⟨i, y⟩ : TorusPos m h) = Sum.inl ⟨i, y'⟩ ↔ y.1 = y'.1 :=
  ⟨fun hh ↦ ((pos_eq_iff m h _ _).1 hh).2.1, fun hh ↦ by rw [Fin.ext hh]⟩

private theorem inl_ne_of_ne {ι κ : Type} {m : ι → ℕ} {h : κ → ℕ} {i i0 : ι} (hi : i ≠ i0)
    (y : Fin (2 * m i)) (y' : Fin (2 * m i0)) :
    (Sum.inl ⟨i, y⟩ : TorusPos m h) ≠ Sum.inl ⟨i0, y'⟩ :=
  fun hh ↦ hi (Sum.inl.inj ((pos_eq_iff m h _ _).1 hh).1)

private theorem inr_eq_iff {ι κ : Type} {m : ι → ℕ} {h : κ → ℕ} {j : κ} (y y' : Fin (h j))
    (o o' : Bool) :
    (Sum.inr ⟨j, (y, o)⟩ : TorusPos m h) = Sum.inr ⟨j, (y', o')⟩ ↔ y.1 = y'.1 ∧ o = o' :=
  ⟨fun hh ↦ ((pos_eq_iff m h _ _).1 hh).2, fun hh ↦ by rw [Fin.ext hh.1, hh.2]⟩

private theorem inr_ne_of_ne {ι κ : Type} {m : ι → ℕ} {h : κ → ℕ} {j j0 : κ} (hj : j ≠ j0)
    (b : Fin (h j) × Bool) (b' : Fin (h j0) × Bool) :
    (Sum.inr ⟨j, b⟩ : TorusPos m h) ≠ Sum.inr ⟨j0, b'⟩ :=
  fun hh ↦ hj (Sum.inr.inj ((pos_eq_iff m h _ _).1 hh).1)

/-- The cyclic finite-field CM Frobenius word above an unramified prime `p`: inert places `ι` of
residue degree `2 * m i` and split pairs `κ` of residue degree `h j`, with CM-type indicators
`b, b'`. -/
structure TorusCMWord (ι κ : Type) [Fintype ι] [Fintype κ] where
  m : ι → ℕ
  h : κ → ℕ
  hm : ∀ i, 0 < m i
  hh : ∀ j, 0 < h j
  b : ι → ℕ → ℚ
  bZ : ι → ℕ → ℤ
  hbZ : ∀ i x, b i x = (bZ i x : ℚ)
  hb : ∀ i x, bZ i x = 0 ∨ bZ i x = 1
  hbc : ∀ i x, b i ((x + m i) % (2 * m i)) = 1 - b i (x % (2 * m i))
  b' : κ → ℕ → ℚ
  bZ' : κ → ℕ → ℤ
  hbZ' : ∀ j x, b' j x = (bZ' j x : ℚ)
  hb' : ∀ j x, bZ' j x = 0 ∨ bZ' j x = 1

namespace TorusCMWord

variable {ι κ : Type} [Fintype ι] [Fintype κ] (W : TorusCMWord ι κ)

private theorem hbcZ (i : ι) (x : ℕ) :
    W.bZ i ((x + W.m i) % (2 * W.m i)) = 1 - W.bZ i (x % (2 * W.m i)) := by
  have h1 := W.hbc i x
  rw [W.hbZ, W.hbZ] at h1
  exact_mod_cast h1

/-- The underlying `ERH.NativeCMWord` on `TorusPos W.m W.h`. -/
def toNativeCMWord : NativeCMWord (TorusPos W.m W.h) where
  g := posShift W.m W.h
  c := posConj W.m W.h
  mark := posMark W.m W.h W.bZ W.bZ'
  hc := posConj_involutive W.m W.h
  comm := posConj_commute W.m W.h
  cm := posMark_conj W.m W.h W.bZ W.bZ' W.hb W.hbcZ

@[simp] lemma g_inl (i : ι) (x : Fin (2 * W.m i)) :
    W.toNativeCMWord.g (Sum.inl ⟨i, x⟩) =
      Sum.inl ⟨i, ⟨(x.1 + 1) % (2 * W.m i), Nat.mod_lt _ x.pos⟩⟩ := rfl

@[simp] lemma g_inr (j : κ) (x : Fin (W.h j)) (o : Bool) :
    W.toNativeCMWord.g (Sum.inr ⟨j, (x, o)⟩) =
      Sum.inr ⟨j, (⟨(x.1 + 1) % W.h j, Nat.mod_lt _ x.pos⟩, o)⟩ := rfl

@[simp] lemma c_inl (i : ι) (x : Fin (2 * W.m i)) :
    W.toNativeCMWord.c (Sum.inl ⟨i, x⟩) =
      Sum.inl ⟨i, ⟨(x.1 + W.m i) % (2 * W.m i), Nat.mod_lt _ x.pos⟩⟩ := by
  change (Sum.inl ⟨i, (finShift (2 * W.m i))^[W.m i] x⟩ : TorusPos W.m W.h) = _
  congr 2
  exact Fin.ext (finShift_iterate (2 * W.m i) (W.m i) x)

@[simp] lemma c_inr (j : κ) (x : Fin (W.h j)) (o : Bool) :
    W.toNativeCMWord.c (Sum.inr ⟨j, (x, o)⟩) = Sum.inr ⟨j, (x, !o)⟩ := rfl

@[simp] lemma mark_inl (i : ι) (x : Fin (2 * W.m i)) :
    W.toNativeCMWord.mark (Sum.inl ⟨i, x⟩) ↔ W.bZ i x.1 = 1 := Iff.rfl

@[simp] lemma mark_inr (j : κ) (x : Fin (W.h j)) (o : Bool) :
    W.toNativeCMWord.mark (Sum.inr ⟨j, (x, o)⟩) ↔ (W.bZ' j x.1 = 1 ↔ o = false) := Iff.rfl

/-- Canonical positive common denominator `(p - 1) * ∏ i, (p^(2 m i) - 1) * ∏ j, (p^(h j) - 1)`
clearing all `markRadius` denominators of `W` and divisible by `p - 1`. -/
def radiusDenom (p : ℕ) : ℕ :=
  (p - 1) * (∏ i : ι, (p ^ (2 * W.m i) - 1)) * (∏ j : κ, (p ^ W.h j - 1))

lemma dvd_radiusDenom_p_sub_one (p : ℕ) : (p - 1) ∣ W.radiusDenom p :=
  dvd_mul_of_dvd_left (dvd_mul_right _ _) _

lemma radiusDenom_pos {p : ℕ} [hp : Fact p.Prime] : 0 < W.radiusDenom p := by
  have hp1 : 1 < p := hp.out.one_lt
  refine Nat.mul_pos (Nat.mul_pos (by omega) ?_) ?_
  · exact Finset.prod_pos fun i _ ↦
      Nat.sub_pos_of_lt (one_lt_pow₀ hp1 (by have := W.hm i; omega))
  · exact Finset.prod_pos fun j _ ↦
      Nat.sub_pos_of_lt (one_lt_pow₀ hp1 (W.hh j).ne')

/-- Unconditional uniformizer root `ϖ ∈ valRingCp p` satisfying `‖ϖ‖ ^ W.radiusDenom p = p⁻¹`. -/
noncomputable def varpi (p : ℕ) [hp : Fact p.Prime] : valRingCp p :=
  let h := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) (W.radiusDenom_pos (p := p))
  ⟨h.choose, by
    change ‖h.choose‖ ≤ 1
    have hpow : ‖h.choose‖ ^ W.radiusDenom p = (p : ℝ)⁻¹ := by
      rw [← norm_pow, h.choose_spec, norm_p_eq_inv]
    have hle : ‖h.choose‖ ^ W.radiusDenom p ≤ 1 := by
      rw [hpow]
      exact inv_le_one_of_one_le₀ (mod_cast hp.out.one_le)
    by_contra hgt
    rw [not_le] at hgt
    have hgt_pow : 1 < ‖h.choose‖ ^ W.radiusDenom p :=
      one_lt_pow₀ hgt (W.radiusDenom_pos (p := p)).ne'
    linarith⟩

lemma varpi_norm (p : ℕ) [hp : Fact p.Prime] :
    ‖(W.varpi p : ℂ_[p])‖ ^ W.radiusDenom p = (p : ℝ)⁻¹ := by
  let h := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) (W.radiusDenom_pos (p := p))
  change ‖h.choose‖ ^ W.radiusDenom p = (p : ℝ)⁻¹
  rw [← norm_pow, h.choose_spec, norm_p_eq_inv]

/-- Exact integer exponent `W.radiusExp p r : ℕ` satisfying
`(W.radiusExp p r : ℚ) = W.radiusDenom p * markRadius ... (W.markEquiv r)`. -/
noncomputable def radiusExp (p : ℕ) (r : W.toNativeCMWord.Mark) : ℕ :=
  match r with
  | ⟨Sum.inl ⟨i, x⟩, _⟩ =>
      W.radiusDenom p / (p ^ (2 * W.m i) - 1) *
        ∑ a ∈ range (2 * W.m i),
          p ^ (2 * W.m i - 1 - a) * if W.bZ i ((x.1 + a + 1) % (2 * W.m i)) = 1 then 1 else 0
  | ⟨Sum.inr ⟨j, (x, o)⟩, _⟩ =>
      W.radiusDenom p / (p ^ W.h j - 1) *
        ∑ a ∈ range (W.h j),
          p ^ (W.h j - 1 - a) *
            if (W.bZ' j ((x.1 + a + 1) % W.h j) = 1 ↔ o = false) then 1 else 0

/-- Identification of the marked positions `W.toNativeCMWord.Mark` with `MarkIdx W.m W.h W.bZ`. -/
def markEquiv : W.toNativeCMWord.Mark ≃ MarkIdx W.m W.h W.bZ where
  toFun r := match r with
    | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a.1, ⟨a.2, ha⟩⟩
    | ⟨Sum.inr b, _⟩ => Sum.inr ⟨b.1, b.2.1⟩
  invFun s := match s with
    | Sum.inl a => ⟨Sum.inl ⟨a.1, a.2.1⟩, a.2.2⟩
    | Sum.inr b => ⟨Sum.inr ⟨b.1, (b.2, decide (W.bZ' b.1 b.2 ≠ 1))⟩, by
        change (W.bZ' b.1 b.2 = 1 ↔ decide (W.bZ' b.1 b.2 ≠ 1) = false)
        simp⟩
  left_inv r := by
    rcases r with ⟨⟨i, x⟩ | ⟨j, x, o⟩, hr⟩
    · rfl
    · have ho : (W.bZ' j x.1 = 1 ↔ o = false) := hr
      refine Subtype.ext ?_
      change (Sum.inr ⟨j, (x, decide (W.bZ' j x.1 ≠ 1))⟩ : TorusPos W.m W.h) = Sum.inr ⟨j, (x, o)⟩
      have h1 : decide (W.bZ' j x.1 ≠ 1) = o := by cases o <;> simp_all
      rw [h1]
  right_inv s := by
    rcases s with ⟨i, x, hx⟩ | ⟨j, x⟩ <;> rfl

/-- A periodic binary word has rational discounted weight, including at every cyclic shift. -/
theorem carryRadius_eq_tsum {p L : ℕ} [hp : Fact p.Prime] (hL : 0 < L)
    (ind : ℕ → ℚ) (hind : ∀ x, ind x = 0 ∨ ind x = 1) (x : ℕ) :
    ((CarryWeight.radius p L ind x : ℚ) : ℝ) =
      ∑' j : ℕ, if 0 < j ∧ ind ((x + j) % L) = 1 then (p : ℝ)⁻¹ ^ j else 0 := by
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hpL_gt : (1 : ℝ) < (p : ℝ) ^ L := one_lt_pow₀ hp1 hL.ne'
  have h_inv_lt : ((p : ℝ)⁻¹ ^ L) < 1 := by
    rw [inv_pow]
    exact inv_lt_one_of_one_lt₀ hpL_gt
  let f : ℕ → ℝ := fun j ↦ if 0 < j ∧ ind ((x + j) % L) = 1 then (p : ℝ)⁻¹ ^ j else 0
  have h_geom : Summable fun j : ℕ ↦ (p : ℝ)⁻¹ ^ j :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  have hf_summ : Summable f :=
    h_geom.of_nonneg_of_le (fun j ↦ by dsimp [f]; split_ifs <;> positivity)
      (fun j ↦ by dsimp [f]; split_ifs; exact le_rfl; positivity)
  let e : ℕ × Fin L → ℕ := fun qa ↦ qa.1 * L + (qa.2.1 + 1)
  have he_inj : Function.Injective e := by
    rintro ⟨q₁, a₁⟩ ⟨q₂, a₂⟩ h_eq
    dsimp [e] at h_eq
    have ha1 := a₁.2
    have ha2 := a₂.2
    have hq : q₁ = q₂ := by
      have h1 : (L * q₁ + a₁.1) / L = (L * q₂ + a₂.1) / L := congrArg (· / L) (by nlinarith)
      rw [Nat.mul_add_div hL, Nat.mul_add_div hL, Nat.div_eq_of_lt ha1, Nat.div_eq_of_lt ha2] at h1
      omega
    subst hq
    exact Prod.ext rfl (Fin.ext (by dsimp at h_eq ⊢; omega))
  have he_range : Function.support f ⊆ Set.range e := by
    intro j hj
    rcases j with _ | j'
    · exact absurd (by simp [f]) hj
    · refine ⟨(j' / L, ⟨j' % L, Nat.mod_lt j' hL⟩), ?_⟩
      dsimp [e]
      have hdiv := Nat.div_add_mod j' L
      nlinarith
  have h_tsum_prod : ∑' j : ℕ, f j = ∑' qa : ℕ × Fin L, f (e qa) :=
    (he_inj.tsum_eq he_range).symm
  have h_term (q : ℕ) (a : Fin L) :
      f (e (q, a)) = ((p : ℝ)⁻¹ ^ L) ^ q * ((ind ((x + a.1 + 1) % L) : ℝ) * (p : ℝ)⁻¹ ^ (a.1 + 1)) := by
    have hmod : (x + (q * L + (a.1 + 1))) % L = (x + a.1 + 1) % L := by
      rw [show x + (q * L + (a.1 + 1)) = (x + a.1 + 1) + L * q by ring, Nat.add_mul_mod_self_left]
    have hpow : (p : ℝ)⁻¹ ^ (q * L + (a.1 + 1)) = ((p : ℝ)⁻¹ ^ L) ^ q * (p : ℝ)⁻¹ ^ (a.1 + 1) := by
      rw [pow_add, ← pow_mul, mul_comm L q]
    dsimp [f, e]
    rw [hmod, hpow]
    rcases hind ((x + a.1 + 1) % L) with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  have h_summ_pair : Summable fun qa : ℕ × Fin L ↦ f (e qa) :=
    hf_summ.comp_injective he_inj
  rw [show (∑' j : ℕ, if 0 < j ∧ ind ((x + j) % L) = 1 then (p : ℝ)⁻¹ ^ j else 0) = ∑' j, f j
    from rfl, h_tsum_prod, h_summ_pair.tsum_prod]
  have h_inner (q : ℕ) :
      (∑' a : Fin L, f (e (q, a))) =
        ((p : ℝ)⁻¹ ^ L) ^ q * ∑ a ∈ range L, (ind ((x + a + 1) % L) : ℝ) * (p : ℝ)⁻¹ ^ (a + 1) := by
    rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ h_term q a
  simp_rw [h_inner, tsum_mul_right,
    tsum_geometric_of_lt_one (by positivity) h_inv_lt]
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hpL_ne : (p : ℝ) ^ L ≠ 0 := pow_ne_zero L hp_ne
  have hden_ne : (p : ℝ) ^ L - 1 ≠ 0 := by linarith
  have h1_sub : 1 - (p : ℝ)⁻¹ ^ L = ((p : ℝ) ^ L - 1) / (p : ℝ) ^ L := by
    rw [inv_pow]
    field_simp [hpL_ne]
  have h_sum_eq :
      (p : ℝ) ^ L * ∑ a ∈ range L, (ind ((x + a + 1) % L) : ℝ) * (p : ℝ)⁻¹ ^ (a + 1) =
        ∑ a ∈ range L, (p : ℝ) ^ (L - 1 - a) * (ind ((x + a + 1) % L) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have haL : a < L := mem_range.1 ha
    have hpow_split : (p : ℝ) ^ L = (p : ℝ) ^ (L - 1 - a) * (p : ℝ) ^ (a + 1) := by
      rw [← pow_add, show L - 1 - a + (a + 1) = L by omega]
    rw [inv_pow, hpow_split]
    field_simp [pow_ne_zero (a + 1) hp_ne]
  rw [CarryWeight.radius]
  push_cast
  rw [h1_sub, inv_div, div_mul_eq_mul_div, h_sum_eq]

/-- The rational cyclic radius `markRadius` equals the infinite-series native Cartier radius
`W.toNativeCMWord.radius p r` at every marked position `r`. -/
theorem markRadius_eq_radius {p : ℕ} [hp : Fact p.Prime] (r : W.toNativeCMWord.Mark) :
    ((markRadius p W.m W.h W.b W.bZ W.b' W.bZ' (W.markEquiv r) : ℚ) : ℝ) =
      W.toNativeCMWord.radius p r := by
  rcases r with ⟨⟨i, x⟩ | ⟨j, x, o⟩, hr⟩
  · have h_ind : ∀ y, W.b i y = 0 ∨ W.b i y = 1 := fun y ↦ by
      rw [W.hbZ]; rcases W.hb i y with h | h <;> simp [h]
    have h_eq := carryRadius_eq_tsum (p := p) (L := 2 * W.m i) (by have := W.hm i; omega)
      (W.b i) h_ind x.1
    change ((CarryWeight.radius p (2 * W.m i) (W.b i) x.1 : ℚ) : ℝ) =
      W.toNativeCMWord.radius p ⟨Sum.inl ⟨i, x⟩, hr⟩
    rw [h_eq, NativeCMWord.radius]
    refine tsum_congr fun k ↦ ?_
    have hshift : W.toNativeCMWord.g^[k] (Sum.inl ⟨i, x⟩) =
        Sum.inl ⟨i, (finShift (2 * W.m i))^[k] x⟩ := posShift_iterate_inl W.m W.h k i x
    have hmark_iff : W.toNativeCMWord.mark (W.toNativeCMWord.g^[k] (Sum.inl ⟨i, x⟩)) ↔
        W.b i ((x.1 + k) % (2 * W.m i)) = 1 := by
      rw [hshift]
      change W.bZ i ((finShift (2 * W.m i))^[k] x).1 = 1 ↔ W.b i ((x.1 + k) % (2 * W.m i)) = 1
      rw [finShift_iterate, W.hbZ]
      exact_mod_cast Iff.rfl
    by_cases hk : 0 < k <;> by_cases hm : W.b i ((x.1 + k) % (2 * W.m i)) = 1 <;>
      simp [hk, hm, hmark_iff]
  · have ho : (W.bZ' j x.1 = 1 ↔ o = false) := hr
    have h_ind_t : ∀ y, W.b' j y = 0 ∨ W.b' j y = 1 := fun y ↦ by
      rw [W.hbZ']; rcases W.hb' j y with h | h <;> simp [h]
    have h_ind_f : ∀ y, (1 - W.b' j y) = 0 ∨ (1 - W.b' j y) = 1 := fun y ↦ by
      rcases h_ind_t y with h | h <;> simp [h]
    cases o
    · have h1 : W.bZ' j x.1 = 1 := ho.2 rfl
      change ((if W.bZ' j x.1 = 1 then CarryWeight.radius p (W.h j) (W.b' j) x.1
        else CarryWeight.radius p (W.h j) (fun y ↦ 1 - W.b' j y) x.1 : ℚ) : ℝ) =
        W.toNativeCMWord.radius p ⟨Sum.inr ⟨j, (x, false)⟩, hr⟩
      rw [ite_eq_left h1, carryRadius_eq_tsum (p := p) (W.hh j) (W.b' j) h_ind_t x.1,
        NativeCMWord.radius]
      refine tsum_congr fun k ↦ ?_
      have hshift : W.toNativeCMWord.g^[k] (Sum.inr ⟨j, (x, false)⟩) =
          Sum.inr ⟨j, ((finShift (W.h j))^[k] x, false)⟩ :=
        posShift_iterate_inr W.m W.h k j x false
      have hmark_iff : W.toNativeCMWord.mark (W.toNativeCMWord.g^[k] (Sum.inr ⟨j, (x, false)⟩)) ↔
          W.b' j ((x.1 + k) % W.h j) = 1 := by
        rw [hshift]
        change (W.bZ' j ((finShift (W.h j))^[k] x).1 = 1 ↔ false = false) ↔
          W.b' j ((x.1 + k) % W.h j) = 1
        rw [finShift_iterate, W.hbZ']
        simp only [iff_true]
        exact_mod_cast Iff.rfl
      by_cases hk : 0 < k <;> by_cases hm : W.b' j ((x.1 + k) % W.h j) = 1 <;>
        simp [hk, hm, hmark_iff]
    · have h0 : ¬ W.bZ' j x.1 = 1 := fun h1 ↦ by
        have := ho.1 h1; exact absurd this (by decide)
      change ((if W.bZ' j x.1 = 1 then CarryWeight.radius p (W.h j) (W.b' j) x.1
        else CarryWeight.radius p (W.h j) (fun y ↦ 1 - W.b' j y) x.1 : ℚ) : ℝ) =
        W.toNativeCMWord.radius p ⟨Sum.inr ⟨j, (x, true)⟩, hr⟩
      rw [ite_eq_right h0, carryRadius_eq_tsum (p := p) (W.hh j) (fun y ↦ 1 - W.b' j y)
        h_ind_f x.1, NativeCMWord.radius]
      refine tsum_congr fun k ↦ ?_
      have hshift : W.toNativeCMWord.g^[k] (Sum.inr ⟨j, (x, true)⟩) =
          Sum.inr ⟨j, ((finShift (W.h j))^[k] x, true)⟩ :=
        posShift_iterate_inr W.m W.h k j x true
      have hmark_iff : W.toNativeCMWord.mark (W.toNativeCMWord.g^[k] (Sum.inr ⟨j, (x, true)⟩)) ↔
          1 - W.b' j ((x.1 + k) % W.h j) = 1 := by
        rw [hshift]
        change (W.bZ' j ((finShift (W.h j))^[k] x).1 = 1 ↔ true = false) ↔
          1 - W.b' j ((x.1 + k) % W.h j) = 1
        rw [finShift_iterate, W.hbZ']
        rcases W.hb' j ((x.1 + k) % W.h j) with h' | h' <;> simp [h']
      by_cases hk : 0 < k <;> by_cases hm : 1 - W.b' j ((x.1 + k) % W.h j) = 1 <;>
        simp [hk, hm, hmark_iff]

/-- Exact rational identity `(W.radiusExp p r : ℚ) = W.radiusDenom p * markRadius ...`. -/
theorem radiusExp_spec {p : ℕ} [hp : Fact p.Prime] (r : W.toNativeCMWord.Mark) :
    (W.radiusExp p r : ℚ) =
      W.radiusDenom p * markRadius p W.m W.h W.b W.bZ W.b' W.bZ' (W.markEquiv r) := by
  have hp1 : 1 < p := hp.out.one_lt
  have h_helper {L : ℕ} (hL : 0 < L) (hdvd : p ^ L - 1 ∣ W.radiusDenom p) (ind : ℕ → ℚ)
      (indN : ℕ → ℕ) (hind : ∀ a, ind a = (indN a : ℚ)) (x : ℕ) :
      ((W.radiusDenom p / (p ^ L - 1) * ∑ a ∈ range L, p ^ (L - 1 - a) * indN ((x + a + 1) % L) :
        ℕ) : ℚ) = (W.radiusDenom p : ℚ) * CarryWeight.radius p L ind x := by
    have hpL_gt : 1 < p ^ L := one_lt_pow₀ hp1 hL.ne'
    have hden_pos : (0 : ℚ) < ((p ^ L - 1 : ℕ) : ℚ) := mod_cast Nat.sub_pos_of_lt hpL_gt
    have hden_cast : ((p ^ L - 1 : ℕ) : ℚ) = (p : ℚ) ^ L - 1 := by
      rw [Nat.cast_sub hpL_gt.le, Nat.cast_pow, Nat.cast_one]
    have hmul_div : ((W.radiusDenom p / (p ^ L - 1) : ℕ) : ℚ) * ((p : ℚ) ^ L - 1) =
        (W.radiusDenom p : ℚ) := by
      rw [← hden_cast, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    have hden_ne : (p : ℚ) ^ L - 1 ≠ 0 := by rw [← hden_cast]; exact hden_pos.ne'
    rw [CarryWeight.radius, mul_div_assoc', eq_div_iff hden_ne]
    push_cast
    rw [mul_right_comm, hmul_div]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hind]
  rcases r with ⟨⟨i, x⟩ | ⟨j, x, o⟩, hr⟩
  · have hdvd : p ^ (2 * W.m i) - 1 ∣ W.radiusDenom p :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _) _
    have hind (y : ℕ) : W.b i y = ((if W.bZ i y = 1 then 1 else 0 : ℕ) : ℚ) := by
      rw [W.hbZ]; rcases W.hb i y with h | h <;> simp [h]
    exact h_helper (by have := W.hm i; omega) hdvd (W.b i) _ hind x.1
  · have ho : (W.bZ' j x.1 = 1 ↔ o = false) := hr
    have hdvd : p ^ W.h j - 1 ∣ W.radiusDenom p :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
    cases o
    · have h1 : W.bZ' j x.1 = 1 := ho.2 rfl
      change ((W.radiusDenom p / (p ^ W.h j - 1) * ∑ a ∈ range (W.h j),
          p ^ (W.h j - 1 - a) * if (W.bZ' j ((x.1 + a + 1) % W.h j) = 1 ↔ false = false) then 1 else 0 :
          ℕ) : ℚ) =
        (W.radiusDenom p : ℚ) * (if W.bZ' j x.1 = 1 then CarryWeight.radius p (W.h j) (W.b' j) x.1
          else CarryWeight.radius p (W.h j) (fun y ↦ 1 - W.b' j y) x.1)
      rw [ite_eq_left h1]
      have hind (y : ℕ) : W.b' j y = ((if (W.bZ' j y = 1 ↔ false = false) then 1 else 0 : ℕ) : ℚ) := by
        rw [W.hbZ']; rcases W.hb' j y with h | h <;> simp [h]
      exact h_helper (W.hh j) hdvd (W.b' j) _ hind x.1
    · have h0 : ¬ W.bZ' j x.1 = 1 := fun h1 ↦ absurd (ho.1 h1) (by decide)
      change ((W.radiusDenom p / (p ^ W.h j - 1) * ∑ a ∈ range (W.h j),
          p ^ (W.h j - 1 - a) * if (W.bZ' j ((x.1 + a + 1) % W.h j) = 1 ↔ true = false) then 1 else 0 :
          ℕ) : ℚ) =
        (W.radiusDenom p : ℚ) * (if W.bZ' j x.1 = 1 then CarryWeight.radius p (W.h j) (W.b' j) x.1
          else CarryWeight.radius p (W.h j) (fun y ↦ 1 - W.b' j y) x.1)
      rw [ite_eq_right h0]
      have hind (y : ℕ) :
          1 - W.b' j y = ((if (W.bZ' j y = 1 ↔ true = false) then 1 else 0 : ℕ) : ℚ) := by
        rw [W.hbZ']; rcases W.hb' j y with h | h <;> simp [h]
      exact h_helper (W.hh j) hdvd (fun y ↦ 1 - W.b' j y) _ hind x.1

/-- Norm of the canonical power `W.varpi p ^ W.radiusExp p r` equals `p ^ (-W.toNativeCMWord.radius p r)`. -/
theorem norm_varpi_pow_radiusExp {p : ℕ} [hp : Fact p.Prime] (r : W.toNativeCMWord.Mark) :
    ‖((W.varpi p ^ W.radiusExp p r : valRingCp p) : ℂ_[p])‖ =
      (p : ℝ) ^ (-W.toNativeCMWord.radius p r) := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hN_pos : 0 < W.radiusDenom p := W.radiusDenom_pos
  have hN_ne : (W.radiusDenom p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
  have hϖ_pos : 0 < ‖(W.varpi p : ℂ_[p])‖ := by
    by_contra h0
    have hnorm0 : ‖(W.varpi p : ℂ_[p])‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
    have h1 := W.varpi_norm p
    rw [hnorm0, zero_pow hN_pos.ne'] at h1
    exact (inv_pos.2 hp_pos).ne h1
  have hϖ_eq : ‖(W.varpi p : ℂ_[p])‖ = (p : ℝ) ^ (-(1 / (W.radiusDenom p : ℝ))) := by
    have h1 : ‖(W.varpi p : ℂ_[p])‖ =
        (‖(W.varpi p : ℂ_[p])‖ ^ W.radiusDenom p) ^ (1 / (W.radiusDenom p : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hϖ_pos.le, mul_one_div_cancel hN_ne, Real.rpow_one]
    rw [h1, W.varpi_norm p, Real.rpow_neg hp_pos.le, ← Real.inv_rpow hp_pos.le]
  have ha_real : (W.radiusExp p r : ℝ) = (W.radiusDenom p : ℝ) * W.toNativeCMWord.radius p r := by
    have hq := congrArg (Rat.cast (K := ℝ)) (W.radiusExp_spec (p := p) r)
    rw [Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, W.markRadius_eq_radius r] at hq
    exact hq
  change ‖(W.varpi p : ℂ_[p]) ^ W.radiusExp p r‖ = _
  rw [norm_pow, hϖ_eq, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ha_real]
  congr 1
  field_simp [hN_ne]

/-- Given any Cartier scale `t : W.toNativeCMWord.Mark → valRingCp p` of exact norm
`p ^ (-W.toNativeCMWord.radius p r)`, returns the unit ratio `t r / W.varpi p ^ W.radiusExp p r`
in `valRingCp p`. -/
noncomputable def scaleUnit {p : ℕ} [hp : Fact p.Prime]
    (t : W.toNativeCMWord.Mark → valRingCp p)
    (ht : ∀ r, ‖(t r : ℂ_[p])‖ = (p : ℝ) ^ (-W.toNativeCMWord.radius p r))
    (r : W.toNativeCMWord.Mark) : valRingCp p :=
  ⟨(t r : ℂ_[p]) / ((W.varpi p ^ W.radiusExp p r : valRingCp p) : ℂ_[p]), by
    change ‖(t r : ℂ_[p]) / ((W.varpi p ^ W.radiusExp p r : valRingCp p) : ℂ_[p])‖ ≤ 1
    rw [norm_div, ht r, W.norm_varpi_pow_radiusExp r,
      div_self (Real.rpow_pos_of_pos (mod_cast hp.out.pos) _).ne']⟩

theorem scaleUnit_norm {p : ℕ} [hp : Fact p.Prime]
    (t : W.toNativeCMWord.Mark → valRingCp p)
    (ht : ∀ r, ‖(t r : ℂ_[p])‖ = (p : ℝ) ^ (-W.toNativeCMWord.radius p r))
    (r : W.toNativeCMWord.Mark) : ‖(W.scaleUnit t ht r : ℂ_[p])‖ = 1 := by
  change ‖(t r : ℂ_[p]) / ((W.varpi p ^ W.radiusExp p r : valRingCp p) : ℂ_[p])‖ = 1
  rw [norm_div, ht r, W.norm_varpi_pow_radiusExp r,
    div_self (Real.rpow_pos_of_pos (mod_cast hp.out.pos) _).ne']

theorem scaleUnit_mul_varpi_pow {p : ℕ} [hp : Fact p.Prime]
    (t : W.toNativeCMWord.Mark → valRingCp p)
    (ht : ∀ r, ‖(t r : ℂ_[p])‖ = (p : ℝ) ^ (-W.toNativeCMWord.radius p r))
    (r : W.toNativeCMWord.Mark) :
    W.scaleUnit t ht r * W.varpi p ^ W.radiusExp p r = t r := by
  apply Subtype.ext
  have hne : ((W.varpi p ^ W.radiusExp p r : valRingCp p) : ℂ_[p]) ≠ 0 := by
    rw [← norm_ne_zero_iff, W.norm_varpi_pow_radiusExp r]
    exact (Real.rpow_pos_of_pos (mod_cast hp.out.pos) _).ne'
  change ((t r : ℂ_[p]) / ((W.varpi p ^ W.radiusExp p r : valRingCp p) : ℂ_[p])) *
    ((W.varpi p ^ W.radiusExp p r : valRingCp p) : ℂ_[p]) = (t r : ℂ_[p])
  exact div_mul_cancel₀ _ hne

private theorem apply_inl_eq_expI (d : W.toNativeCMWord.Mark →₀ ℕ) (i : ι) (y : Fin (2 * W.m i))
    (hr : W.toNativeCMWord.mark (Sum.inl ⟨i, y⟩)) :
    d ⟨Sum.inl ⟨i, y⟩, hr⟩ = expI (Finsupp.equivMapDomain W.markEquiv d) i y.1 := by
  have hy : W.bZ i y.1 = 1 := hr
  rw [expI, dite_eq_left ⟨y.2, hy⟩, Finsupp.equivMapDomain_apply]
  rfl

private theorem apply_inr_eq_expS (d : W.toNativeCMWord.Mark →₀ ℕ) (j : κ) (y : Fin (W.h j))
    (o : Bool) (hr : W.toNativeCMWord.mark (Sum.inr ⟨j, (y, o)⟩)) :
    (o = false → d ⟨Sum.inr ⟨j, (y, o)⟩, hr⟩ =
        expS W.bZ' (Finsupp.equivMapDomain W.markEquiv d) j y.1 ∧
      expS' W.bZ' (Finsupp.equivMapDomain W.markEquiv d) j y.1 = 0) ∧
    (o = true → d ⟨Sum.inr ⟨j, (y, o)⟩, hr⟩ =
        expS' W.bZ' (Finsupp.equivMapDomain W.markEquiv d) j y.1 ∧
      expS W.bZ' (Finsupp.equivMapDomain W.markEquiv d) j y.1 = 0) := by
  have ho : (W.bZ' j y.1 = 1 ↔ o = false) := hr
  have hd : d ⟨Sum.inr ⟨j, (y, o)⟩, hr⟩ =
      Finsupp.equivMapDomain W.markEquiv d (Sum.inr ⟨j, y⟩) := by
    have h1 : (Sum.inr ⟨j, y⟩ : MarkIdx W.m W.h W.bZ) = W.markEquiv ⟨Sum.inr ⟨j, (y, o)⟩, hr⟩ :=
      rfl
    rw [h1, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
  have hS : expS W.bZ' (Finsupp.equivMapDomain W.markEquiv d) j y.1 =
      if W.bZ' j y.1 = 1 then Finsupp.equivMapDomain W.markEquiv d (Sum.inr ⟨j, y⟩) else 0 := by
    rw [expS, dite_eq_left y.2]
  have hS' : expS' W.bZ' (Finsupp.equivMapDomain W.markEquiv d) j y.1 =
      if W.bZ' j y.1 = 1 then 0 else Finsupp.equivMapDomain W.markEquiv d (Sum.inr ⟨j, y⟩) := by
    rw [expS', dite_eq_left y.2]
  constructor
  · intro hof
    have h1 : W.bZ' j y.1 = 1 := ho.2 hof
    rw [hS, hS', ite_eq_left h1, ite_eq_left h1]
    exact ⟨hd, rfl⟩
  · intro hot
    have h1 : ¬ W.bZ' j y.1 = 1 := fun h2 ↦ by rw [ho.1 h2] at hot; exact absurd hot (by decide)
    rw [hS, hS', ite_eq_right h1, ite_eq_right h1]
    exact ⟨hd, rfl⟩

private theorem eq_single_add_single (d : W.toNativeCMWord.Mark →₀ ℕ)
    (u v : W.toNativeCMWord.Mark) (n : ℕ)
    (hval : ∀ r : W.toNativeCMWord.Mark,
      d r = (if r.1 = u.1 then n else 0) + (if r.1 = v.1 then 1 else 0)) :
    d = Finsupp.single u n + Finsupp.single v 1 := by
  ext r
  rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply, hval r]
  have h1 : (r.1 = u.1) ↔ u = r :=
    ⟨fun hh ↦ (Subtype.ext hh).symm, fun hh ↦ (congrArg Subtype.val hh).symm⟩
  have h2 : (r.1 = v.1) ↔ v = r :=
    ⟨fun hh ↦ (Subtype.ext hh).symm, fun hh ↦ (congrArg Subtype.val hh).symm⟩
  by_cases hu : u = r <;> by_cases hv : v = r
  · rw [ite_eq_left (h1.2 hu), ite_eq_left (h2.2 hv), ite_eq_left hu, ite_eq_left hv]
  · rw [ite_eq_left (h1.2 hu), ite_eq_right (fun hh ↦ hv (h2.1 hh)), ite_eq_left hu, ite_eq_right hv]
  · rw [ite_eq_right (fun hh ↦ hu (h1.1 hh)), ite_eq_left (h2.2 hv), ite_eq_right hu, ite_eq_left hv]
  · rw [ite_eq_right (fun hh ↦ hu (h1.1 hh)), ite_eq_right (fun hh ↦ hv (h2.1 hh)),
      ite_eq_right hu, ite_eq_right hv]

private theorem exists_pair_of_isInertCoupling {p : ℕ}
    (d : W.toNativeCMWord.Mark →₀ ℕ)
    (hcoup : IsInertCoupling p W.bZ' (Finsupp.equivMapDomain W.markEquiv d)) :
    ∃ (u : W.toNativeCMWord.Mark) (e : ℕ), 1 ≤ e ∧ e ≤ ∑ i, W.m i + ∑ j, W.h j ∧
      ¬ W.toNativeCMWord.mark (W.toNativeCMWord.g^[e] u.1) ∧
      d = Finsupp.single u (p ^ e) + Finsupp.single (W.toNativeCMWord.partner e u) 1 := by
  obtain ⟨i0, ⟨x, hx, a, ha1, ham, hbx, hrun, hshape⟩, hoffI, hoffS⟩ := hcoup
  obtain ⟨u, hu⟩ : ∃ u : W.toNativeCMWord.Mark, u.1 = Sum.inl ⟨i0, ⟨x, hx⟩⟩ :=
    ⟨⟨Sum.inl ⟨i0, ⟨x, hx⟩⟩, hbx⟩, rfl⟩
  have hval : ((finShift (2 * W.m i0))^[a] ⟨x, hx⟩).1 = (x + a) % (2 * W.m i0) :=
    finShift_iterate _ _ _
  have hgu : W.toNativeCMWord.g^[a] u.1 = Sum.inl ⟨i0, (finShift (2 * W.m i0))^[a] ⟨x, hx⟩⟩ := by
    rw [hu]; exact posShift_iterate_inl W.m W.h a i0 ⟨x, hx⟩
  have hun : ¬ W.toNativeCMWord.mark (W.toNativeCMWord.g^[a] u.1) := by
    rw [hgu]
    change ¬ W.bZ i0 ((finShift (2 * W.m i0))^[a] ⟨x, hx⟩).1 = 1
    rw [hval, hrun a ha1 le_rfl]
    norm_num
  have hlt : (x + a + W.m i0) % (2 * W.m i0) < 2 * W.m i0 := Nat.mod_lt _ (by omega)
  have hv : (W.toNativeCMWord.partner a u).1 =
      Sum.inl ⟨i0, ⟨(x + a + W.m i0) % (2 * W.m i0), hlt⟩⟩ := by
    rw [W.toNativeCMWord.partner_val_of_mem_exitTimes ⟨by omega, hun⟩, hgu]
    change (Sum.inl ⟨i0, (finShift (2 * W.m i0))^[W.m i0]
      ((finShift (2 * W.m i0))^[a] ⟨x, hx⟩)⟩ : TorusPos W.m W.h) = _
    rw [inl_eq_iff, finShift_iterate, hval, Nat.mod_add_mod]
  refine ⟨u, a, ha1, (ham.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i0))).trans (Nat.le_add_right _ _), hun,
    W.eq_single_add_single d u _ _ fun r ↦ ?_⟩
  rw [hu, hv]
  rcases r with ⟨⟨i, y⟩ | ⟨j, y, o⟩, hr⟩
  · by_cases hi : i = i0
    · subst hi
      rw [W.apply_inl_eq_expI, hshape y.1 y.2]
      simp only [inl_eq_iff]
    · rw [W.apply_inl_eq_expI, hoffI i hi y.1 y.2, ite_eq_right (inl_ne_of_ne hi _ _),
        ite_eq_right (inl_ne_of_ne hi _ _)]
  · have h0 : d ⟨Sum.inr ⟨j, (y, o)⟩, hr⟩ = 0 := by
      obtain ⟨h1, h2⟩ := W.apply_inr_eq_expS d j y o hr
      cases o
      · rw [(h1 rfl).1, (hoffS j y.1 y.2).1]
      · rw [(h2 rfl).1, (hoffS j y.1 y.2).2]
    rw [h0, ite_eq_right Sum.inr_ne_inl, ite_eq_right Sum.inr_ne_inl]

private theorem exists_pair_of_isSplitCoupling {p : ℕ}
    (d : W.toNativeCMWord.Mark →₀ ℕ)
    (hcoup : IsSplitCoupling p W.bZ' (Finsupp.equivMapDomain W.markEquiv d)) :
    ∃ (u : W.toNativeCMWord.Mark) (e : ℕ), 1 ≤ e ∧ e ≤ ∑ i, W.m i + ∑ j, W.h j ∧
      ¬ W.toNativeCMWord.mark (W.toNativeCMWord.g^[e] u.1) ∧
      d = Finsupp.single u (p ^ e) + Finsupp.single (W.toNativeCMWord.partner e u) 1 := by
  obtain ⟨j0, ⟨x, hx, a, ha1, hah, hcase⟩, hoffI, hoff⟩ := hcoup
  have hval : ((finShift (W.h j0))^[a] ⟨x, hx⟩).1 = (x + a) % W.h j0 := finShift_iterate _ _ _
  have hlt : (x + a) % W.h j0 < W.h j0 := Nat.mod_lt _ (by omega)
  have hale : a ≤ ∑ i, W.m i + ∑ j, W.h j := (hah.le.trans (Finset.single_le_sum
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j0))).trans (Nat.le_add_left _ _)
  obtain ⟨o₀, hmark, hrun', hsh⟩ : ∃ o₀ : Bool, (W.bZ' j0 x = 1 ↔ o₀ = false) ∧
      (¬ (W.bZ' j0 ((x + a) % W.h j0) = 1 ↔ o₀ = false)) ∧
      ∀ (y : Fin (W.h j0)) (o : Bool) (hr : W.toNativeCMWord.mark (Sum.inr ⟨j0, (y, o)⟩)),
        d ⟨Sum.inr ⟨j0, (y, o)⟩, hr⟩ =
          (if y.1 = x ∧ o = o₀ then p ^ a else 0) +
            (if y.1 = (x + a) % W.h j0 ∧ o = !o₀ then 1 else 0) := by
    rcases hcase with ⟨hbx, hrun, hshape⟩ | ⟨hbx, hrun, hshape⟩
    · refine ⟨false, ⟨fun _ ↦ rfl, fun _ ↦ hbx⟩, ?_, fun y o hr ↦ ?_⟩
      · rw [hrun a ha1 le_rfl]; norm_num
      · obtain ⟨h1, h2⟩ := W.apply_inr_eq_expS d j0 y o hr
        cases o
        · rw [(h1 rfl).1, (hshape y.1 y.2).1]; simp
        · rw [(h2 rfl).1, (hshape y.1 y.2).2]; simp
    · refine ⟨true, ⟨fun hh ↦ by rw [hbx] at hh; exact absurd hh (by norm_num),
        fun hh ↦ absurd hh (by decide)⟩, ?_, fun y o hr ↦ ?_⟩
      · rw [hrun a ha1 le_rfl]; simp
      · obtain ⟨h1, h2⟩ := W.apply_inr_eq_expS d j0 y o hr
        cases o
        · rw [(h1 rfl).1, (hshape y.1 y.2).2]; simp
        · rw [(h2 rfl).1, (hshape y.1 y.2).1]; simp
  obtain ⟨u, hu⟩ : ∃ u : W.toNativeCMWord.Mark, u.1 = Sum.inr ⟨j0, (⟨x, hx⟩, o₀)⟩ :=
    ⟨⟨Sum.inr ⟨j0, (⟨x, hx⟩, o₀)⟩, hmark⟩, rfl⟩
  have hgu : W.toNativeCMWord.g^[a] u.1 = Sum.inr ⟨j0, ((finShift (W.h j0))^[a] ⟨x, hx⟩, o₀)⟩ := by
    rw [hu]; exact posShift_iterate_inr W.m W.h a j0 ⟨x, hx⟩ o₀
  have hun : ¬ W.toNativeCMWord.mark (W.toNativeCMWord.g^[a] u.1) := by
    rw [hgu]
    change ¬ (W.bZ' j0 ((finShift (W.h j0))^[a] ⟨x, hx⟩).1 = 1 ↔ o₀ = false)
    rw [hval]
    exact hrun'
  have hv : (W.toNativeCMWord.partner a u).1 = Sum.inr ⟨j0, (⟨(x + a) % W.h j0, hlt⟩, !o₀)⟩ := by
    rw [W.toNativeCMWord.partner_val_of_mem_exitTimes ⟨by omega, hun⟩, hgu]
    change (Sum.inr ⟨j0, ((finShift (W.h j0))^[a] ⟨x, hx⟩, !o₀)⟩ : TorusPos W.m W.h) = _
    rw [inr_eq_iff]
    exact ⟨hval, rfl⟩
  refine ⟨u, a, ha1, hale, hun, W.eq_single_add_single d u _ _ fun r ↦ ?_⟩
  rw [hu, hv]
  rcases r with ⟨⟨i, y⟩ | ⟨j, y, o⟩, hr⟩
  · rw [W.apply_inl_eq_expI, hoffI i y.1 y.2, ite_eq_right Sum.inl_ne_inr,
      ite_eq_right Sum.inl_ne_inr]
  · by_cases hj : j = j0
    · subst hj
      rw [hsh y o hr]
      simp only [inr_eq_iff]
    · have h0 : d ⟨Sum.inr ⟨j, (y, o)⟩, hr⟩ = 0 := by
        obtain ⟨h1, h2⟩ := W.apply_inr_eq_expS d j y o hr
        cases o
        · rw [(h1 rfl).1, (hoff j hj y.1 y.2).1]
        · rw [(h2 rfl).1, (hoff j hj y.1 y.2).2]
      rw [h0, ite_eq_right (inr_ne_of_ne hj _ _), ite_eq_right (inr_ne_of_ne hj _ _)]

end TorusCMWord

private theorem pairMonomial_injective {p : ℕ} (hp3 : 3 ≤ p) {M : Type} (pr : ℕ → M → M)
    {u₁ u₂ : M} {e₁ e₂ : ℕ} (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂)
    (h : Finsupp.single u₁ (p ^ e₁) + Finsupp.single (pr e₁ u₁) 1 =
      Finsupp.single u₂ (p ^ e₂) + Finsupp.single (pr e₂ u₂) 1) :
    u₁ = u₂ ∧ e₁ = e₂ := by
  have hp2 : 2 ≤ p := by omega
  have hpow₁ : 3 ≤ p ^ e₁ := hp3.trans (Nat.le_self_pow (by omega) p)
  have hpow₂ : 3 ≤ p ^ e₂ := hp3.trans (Nat.le_self_pow (by omega) p)
  have hdeg : p ^ e₁ + 1 = p ^ e₂ + 1 := by
    have hd := congrArg Finsupp.degree h
    simp only [map_add, Finsupp.degree_single] at hd
    exact hd
  have he : e₁ = e₂ := Nat.pow_right_injective hp2 (show p ^ e₁ = p ^ e₂ by omega)
  subst he
  refine ⟨?_, rfl⟩
  by_contra hne
  have hv := DFunLike.congr_fun h u₁
  have hv0 : (Finsupp.single u₂ (p ^ e₁)) u₁ = 0 := Finsupp.single_eq_of_ne hne
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, hv0, zero_add] at hv
  have hle : (Finsupp.single (pr e₁ u₂) 1) u₁ ≤ 1 := by
    rw [Finsupp.single_apply]; split_ifs <;> omega
  omega

/-- **Complete named native formal-parameter inputs over the finite-field Teichmüller torus
(`physical-sharpness-inputs.md` §§2–4, `erh-11` E-11147):**
takes ONLY the residue fields `(kI, kS)`, a prime-to-`p` finite group `Γ` surjecting onto the
similitude torus `IsTorus kI kS W.m`, a uniformizer root `ϖ` (`p - 1 ∣ N`, `‖ϖ‖ ^ N = p⁻¹`),
unit scale coefficients `cc`, and the **three irreducible geometric inputs**:
1. the formal-parameter frame `Fc` and `[p]`-multiplication non-linear part
   `Nl_j = -X_{predMark j} ^ (p ^ predExp j) + p • N'_j` (`hN'`, `hNN'`, `hNeq`, `hu_eq`);
2. the `[p]`-multiplication quotient `U = D ^ p + p • H₀` (`hu`, `hpow`, `hFmul`);
3. the logarithmic similitude law `hFsim`.

**Neither `hquad`, nor `hradius`, nor `ht_norm`, nor the exponential chart `Y`, nor
`HasPatternForm`, nor `h_rate` is assumed** — all six are proved from these native inputs. -/
structure NativeTorusFormalParamInputs (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (W : TorusCMWord ι κ) (u : MvPowerSeries (W.toNativeCMWord.Mark × Unit) ℂ_[p]) where
  kI : ι → Type
  [instFieldI : ∀ i, Field (kI i)]
  [instFintypeI : ∀ i, Fintype (kI i)]
  [instAlgI : ∀ i, Algebra (ZMod p) (kI i)]
  hcardI : ∀ i, Fintype.card (kI i) = p ^ (2 * W.m i)
  kS : κ → Type
  [instFieldS : ∀ j, Field (kS j)]
  [instFintypeS : ∀ j, Fintype (kS j)]
  [instAlgS : ∀ j, Algebra (ZMod p) (kS j)]
  hcardS : ∀ j, Fintype.card (kS j) = p ^ W.h j
  τI : ∀ i, (kI i)ˣ →* ℂ_[p]ˣ
  τS : ∀ j, (kS j)ˣ →* ℂ_[p]ˣ
  τP : (ZMod p)ˣ →* ℂ_[p]ˣ
  hinjI : ∀ i, Function.Injective (τI i)
  hinjS : ∀ j, Function.Injective (τS j)
  hinjP : Function.Injective τP
  hcompI : ∀ i (r : (ZMod p)ˣ),
    τI i (Units.map (algebraMap (ZMod p) (kI i) : ZMod p →* kI i) r) = τP r
  hcompS : ∀ j (r : (ZMod p)ˣ),
    τS j (Units.map (algebraMap (ZMod p) (kS j) : ZMod p →* kS j) r) = τP r
  Γ : Type
  [instGroupΓ : Group Γ]
  [instFintypeΓ : Fintype Γ]
  π : Γ →* (∀ i, (kI i)ˣ) × (∀ j, (kS j)ˣ × (kS j)ˣ) × (ZMod p)ˣ
  hπ : ∀ γ, IsTorus kI kS W.m γ → ∃ g, π g = γ
  hcard : (Nat.card Γ).Coprime p
  ϖ : valRingCp p
  N : ℕ
  hN : (p - 1) ∣ N
  hϖ_norm : ‖(ϖ : ℂ_[p])‖ ^ N = (p : ℝ)⁻¹
  a : W.toNativeCMWord.Mark → ℕ
  ha : ∀ r, (a r : ℚ) = N * markRadius p W.m W.h W.b W.bZ W.b' W.bZ' (W.markEquiv r)
  cc : W.toNativeCMWord.Mark → valRingCp p
  hcc_unit : ∀ r, ‖(cc r : ℂ_[p])‖ = 1
  Fc : MvPowerSeries W.toNativeCMWord.Mark ℂ_[p]
  hFc1 : constantCoeff Fc = 1
  Nl : W.toNativeCMWord.Mark → MvPowerSeries W.toNativeCMWord.Mark (valRingCp p)
  N' : W.toNativeCMWord.Mark → MvPowerSeries W.toNativeCMWord.Mark (valRingCp p)
  hN' : ∀ j (e : W.toNativeCMWord.Mark →₀ ℕ), e.degree < 2 → coeff e (N' j) = 0
  hNN' : ∀ j, Nl j = -X (W.toNativeCMWord.predMark j) ^ p ^ W.toNativeCMWord.predExp j +
    (p : valRingCp p) • N' j
  hNeq : ∀ γ j,
    let wI : ι → ℕ → Γ →* ℂ_[p]ˣ := fun i t ↦
      { toFun := fun g ↦ τI i ((π g).1 i) ^ p ^ t
        map_one' := by simp
        map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
    let wS : κ → ℕ → Γ →* ℂ_[p]ˣ := fun j t ↦
      { toFun := fun g ↦ τS j ((π g).2.1 j).1 ^ p ^ t
        map_one' := by simp
        map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
    let wS' : κ → ℕ → Γ →* ℂ_[p]ˣ := fun j t ↦
      { toFun := fun g ↦ τS j ((π g).2.1 j).2 ^ p ^ t
        map_one' := by simp
        map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
    rescale (fun i : W.toNativeCMWord.Mark ↦
        (markData W.bZ' wI wS wS' (W.markEquiv i) γ : ℂ_[p])) (seriesToCp (Nl j)) =
      (markData W.bZ' wI wS wS' (W.markEquiv j) γ : ℂ_[p]) • seriesToCp (Nl j)
  hu_eq : ∀ Yc : W.toNativeCMWord.Mark → MvPowerSeries W.toNativeCMWord.Mark ℂ_[p],
    (∀ j, constantCoeff (Yc j) = 0) →
    (∀ j (d : W.toNativeCMWord.Mark →₀ ℕ), d.degree ≤ 1 →
      coeff d (Yc j) = coeff d (X j : MvPowerSeries W.toNativeCMWord.Mark ℂ_[p])) →
    (∀ j, rescale (fun _ ↦ (p : ℂ_[p])) (Yc j) =
      (p : ℂ_[p]) • (Yc j + (seriesToCp (Nl j)).subst Yc)) →
    u.rescale (fun x : W.toNativeCMWord.Mark × Unit ↦ ((cc x.1 * ϖ ^ a x.1 : valRingCp p) : ℂ_[p])) =
      rename (prodUnitEquiv W.toNativeCMWord.Mark) (Fc.subst Yc)
  U : (MvPowerSeries W.toNativeCMWord.Mark (valRingCp p))ˣ
  D : MvPowerSeries W.toNativeCMWord.Mark (valRingCp p)
  H₀ : MvPowerSeries W.toNativeCMWord.Mark (valRingCp p)
  hu : constantCoeff (U : MvPowerSeries W.toNativeCMWord.Mark (valRingCp p)) = 1
  hpow : (U : MvPowerSeries W.toNativeCMWord.Mark (valRingCp p)) = D ^ p + (p : valRingCp p) • H₀
  hFmul : (rescale (fun _ ↦ (p : ℂ_[p])) Fc).subst (fun j ↦ seriesToCp (X j + Nl j)) =
    Fc ^ p ^ 2 *
      rescale (fun i : W.toNativeCMWord.Mark ↦ ((cc i * ϖ ^ a i : valRingCp p) : ℂ_[p]))
        (seriesToCp (U : MvPowerSeries W.toNativeCMWord.Mark (valRingCp p)))
  hFsim : ∀ γ : Γ,
    let wI : ι → ℕ → Γ →* ℂ_[p]ˣ := fun i t ↦
      { toFun := fun g ↦ τI i ((π g).1 i) ^ p ^ t
        map_one' := by simp
        map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
    let wS : κ → ℕ → Γ →* ℂ_[p]ˣ := fun j t ↦
      { toFun := fun g ↦ τS j ((π g).2.1 j).1 ^ p ^ t
        map_one' := by simp
        map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
    let wS' : κ → ℕ → Γ →* ℂ_[p]ˣ := fun j t ↦
      { toFun := fun g ↦ τS j ((π g).2.1 j).2 ^ p ^ t
        map_one' := by simp
        map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
    ∃ V : MvPowerSeries W.toNativeCMWord.Mark (valRingCp p), constantCoeff V = 1 ∧
      rescale (fun i : W.toNativeCMWord.Mark ↦
          (markData W.bZ' wI wS wS' (W.markEquiv i) γ : ℂ_[p])) (mvLogOf Fc) =
        (τP (π γ).2.2 : ℂ_[p]) • mvLogOf Fc + mvLogOf (seriesToCp V)

attribute [instance] NativeTorusFormalParamInputs.instFieldI NativeTorusFormalParamInputs.instFintypeI
  NativeTorusFormalParamInputs.instAlgI NativeTorusFormalParamInputs.instFieldS
  NativeTorusFormalParamInputs.instFintypeS NativeTorusFormalParamInputs.instAlgS
  NativeTorusFormalParamInputs.instGroupΓ NativeTorusFormalParamInputs.instFintypeΓ

private theorem NativeTorusFormalParamInputs.exists_toFormalParamInputs {p : ℕ} [hp : Fact p.Prime]
    {hp3 : 3 ≤ p} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {W : TorusCMWord ι κ} {u : MvPowerSeries (W.toNativeCMWord.Mark × Unit) ℂ_[p]}
    (T_in : NativeTorusFormalParamInputs p hp3 W u) :
    ∃ N : NativeFormalParamInputs p W.toNativeCMWord u,
      N.t = fun τ ↦ T_in.cc τ * T_in.ϖ ^ T_in.a τ := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hN_pos : 0 < T_in.N := by
    by_contra h0
    have hN0 : T_in.N = 0 := by omega
    have h1 := T_in.hϖ_norm
    rw [hN0, pow_zero] at h1
    have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
    linarith [inv_lt_one_of_one_lt₀ hp1]
  have hϖ₀ : T_in.ϖ ≠ 0 := by
    intro h0
    have h1 := T_in.hϖ_norm
    rw [h0, ZeroMemClass.coe_zero, norm_zero, zero_pow hN_pos.ne'] at h1
    exact (inv_pos.2 hp_pos).ne h1
  have hϖ_dvd : (p : valRingCp p) ∣ T_in.ϖ ^ T_in.N := by
    rw [valRingCp.dvd_iff_norm_le]
    have h1 : ‖((T_in.ϖ ^ T_in.N : valRingCp p) : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
      simpa [norm_pow] using T_in.hϖ_norm
    have h2 : ‖((p : valRingCp p) : ℂ_[p])‖ = (p : ℝ)⁻¹ := norm_p_eq_inv (p := p) (F := ℂ_[p])
    rw [h1, h2]
  let wI : ι → ℕ → T_in.Γ →* ℂ_[p]ˣ := fun i t ↦
    { toFun := fun g ↦ T_in.τI i ((T_in.π g).1 i) ^ p ^ t
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
  let wS : κ → ℕ → T_in.Γ →* ℂ_[p]ˣ := fun j t ↦
    { toFun := fun g ↦ T_in.τS j ((T_in.π g).2.1 j).1 ^ p ^ t
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
  let wS' : κ → ℕ → T_in.Γ →* ℂ_[p]ˣ := fun j t ↦
    { toFun := fun g ↦ T_in.τS j ((T_in.π g).2.1 j).2 ^ p ^ t
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp [mul_pow] }
  let ν : T_in.Γ →* ℂ_[p]ˣ :=
    { toFun := fun g ↦ T_in.τP (T_in.π g).2.2
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp }
  have hνp : ν ^ p = ν := by
    refine MonoidHom.ext fun g ↦ ?_
    have h1 : (T_in.π g).2.2 ^ p = (T_in.π g).2.2 := by
      calc (T_in.π g).2.2 ^ p = (T_in.π g).2.2 ^ (p - 1) * (T_in.π g).2.2 := by
            rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
        _ = (T_in.π g).2.2 := by rw [ZMod.units_pow_card_sub_one_eq_one, one_mul]
    change T_in.τP (T_in.π g).2.2 ^ p = T_in.τP (T_in.π g).2.2
    rw [← map_pow, h1]
  let w : W.toNativeCMWord.Mark → T_in.Γ →* ℂ_[p]ˣ :=
    fun r ↦ markData W.bZ' wI wS wS' (W.markEquiv r)
  have hcondOf : ∀ d : W.toNativeCMWord.Mark →₀ ℕ, monomialCharacter w d = ν →
      CharConditions p W.bZ' (Finsupp.equivMapDomain W.markEquiv d) := by
    intro d hd
    refine torus_character_conditions_hom T_in.kI T_in.kS W.m W.hm W.h T_in.hcardI T_in.hcardS
      T_in.τI T_in.τS T_in.τP T_in.hinjI T_in.hinjS T_in.hinjP T_in.hcompI T_in.hcompS
      T_in.π T_in.hπ _ _ _ wI wS wS' ν (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ ↦ rfl) ?_
    rw [← prod_markData W.bZ' wI wS wS' (Finsupp.equivMapDomain W.markEquiv d),
      Finsupp.prod_equivMapDomain]
    exact hd
  let L : ℕ := ∑ i, W.m i + ∑ j, W.h j
  let T : Finset (W.toNativeCMWord.Mark × ℕ) :=
    (Finset.univ ×ˢ Finset.Icc 1 L).filter
      (fun x ↦ ¬ W.toNativeCMWord.mark (W.toNativeCMWord.g^[x.2] x.1.1))
  have hinj : Set.InjOn (fun i : W.toNativeCMWord.Mark × ℕ ↦
      Finsupp.single i.1 (p ^ i.2) + Finsupp.single (W.toNativeCMWord.partner i.2 i.1) 1) T := by
    intro i hi i' hi' heq
    have h1 : 1 ≤ i.2 := (Finset.mem_Icc.1 (Finset.mem_product.1 (Finset.mem_filter.1 hi).1).2).1
    have h1' : 1 ≤ i'.2 := (Finset.mem_Icc.1 (Finset.mem_product.1 (Finset.mem_filter.1 hi').1).2).1
    obtain ⟨hu_eq, he_eq⟩ := pairMonomial_injective hp3 W.toNativeCMWord.partner h1 h1' heq
    exact Prod.ext hu_eq he_eq
  have ht_norm : ∀ τ : W.toNativeCMWord.Mark,
      ‖((T_in.cc τ * T_in.ϖ ^ T_in.a τ : valRingCp p) : ℂ_[p])‖ =
        (p : ℝ) ^ (-W.toNativeCMWord.radius p τ) := by
    intro τ
    have hϖ_pos : 0 < ‖(T_in.ϖ : ℂ_[p])‖ := norm_pos_iff.2 (fun h ↦ hϖ₀ (Subtype.ext h))
    have hϖ_eq : ‖(T_in.ϖ : ℂ_[p])‖ = (p : ℝ) ^ (-(1 / (T_in.N : ℝ))) := by
      have hN_ne : (T_in.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
      have h1 : ‖(T_in.ϖ : ℂ_[p])‖ = (‖(T_in.ϖ : ℂ_[p])‖ ^ T_in.N) ^ (1 / (T_in.N : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hϖ_pos.le, mul_one_div_cancel hN_ne, Real.rpow_one]
      rw [h1, T_in.hϖ_norm, Real.rpow_neg hp_pos.le, ← Real.inv_rpow hp_pos.le]
    have ha_real : (T_in.a τ : ℝ) = (T_in.N : ℝ) * W.toNativeCMWord.radius p τ := by
      have hq := congrArg (Rat.cast (K := ℝ)) (T_in.ha τ)
      rw [Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, W.markRadius_eq_radius τ] at hq
      exact hq
    have hN_ne : (T_in.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
    change ‖(T_in.cc τ : ℂ_[p]) * (T_in.ϖ : ℂ_[p]) ^ T_in.a τ‖ = _
    rw [norm_mul, T_in.hcc_unit τ, one_mul, norm_pow, hϖ_eq, ← Real.rpow_natCast,
      ← Real.rpow_mul hp_pos.le, ha_real]
    congr 1
    field_simp [hN_ne]
  refine ⟨
    { Γ := T_in.Γ
      instGroupΓ := T_in.instGroupΓ
      instFintypeΓ := T_in.instFintypeΓ
      hcard := T_in.hcard
      w := w
      ν := ν
      hν := hνp
      s := T_in.ϖ ^ (T_in.N / (p - 1))
      hs₀ := pow_ne_zero _ hϖ₀
      hs := by rw [← pow_mul, Nat.div_mul_cancel T_in.hN]; exact hϖ_dvd
      t := fun r ↦ T_in.cc r * T_in.ϖ ^ T_in.a r
      ht_norm := ht_norm
      Fc := T_in.Fc
      hFc1 := T_in.hFc1
      Nl := T_in.Nl
      N' := T_in.N'
      hN' := T_in.hN'
      hNN' := T_in.hNN'
      hNeq := T_in.hNeq
      hu_eq := T_in.hu_eq
      U := T_in.U
      D := T_in.D
      H₀ := T_in.H₀
      hu := T_in.hu
      hpow := T_in.hpow
      hFmul := T_in.hFmul
      hFsim := T_in.hFsim
      hquad := fun _ _ d hd2 hchar ↦ by
        have hdeg : (Finsupp.equivMapDomain W.markEquiv d).degree = d.degree := by
          rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
          simp only [Finsupp.equivMapDomain_apply]
          exact Equiv.sum_comp W.markEquiv.symm (fun r ↦ d r)
        exact absurd (hdeg.trans hd2) (degree_ne_two_of_charConditions hp3 W.hm W.hh W.b W.hbZ W.hb
          W.hbc W.b' W.bZ' W.hbZ' W.hb' _ (hcondOf d hchar))
      I := W.toNativeCMWord.Mark × ℕ
      T := T
      src := Prod.fst
      dst := fun x ↦ W.toNativeCMWord.partner x.2 x.1
      exp := Prod.snd
      hexp := fun _ hi ↦ (Finset.mem_Icc.1 (Finset.mem_product.1 (Finset.mem_filter.1 hi).1).2).1
      hdst := fun i hi ↦ W.toNativeCMWord.partner_val_of_mem_exitTimes
        ⟨by have := (Finset.mem_Icc.1 (Finset.mem_product.1 (Finset.mem_filter.1 hi).1).2).1; omega,
          (Finset.mem_filter.1 hi).2⟩
      hinj := hinj
      hradius := fun d hd _ ↦ by
        obtain ⟨Z, hZ, hwt, hZ0⟩ := exists_weight_eq_of_charConditions hp3 W.hm W.hh W.b W.hbZ W.hb
          W.hbc W.b' W.bZ' W.hbZ' W.hb' (Finsupp.equivMapDomain W.markEquiv d) (hcondOf d hd)
        obtain ⟨bb, hbb, hdvd⟩ := exists_prod_eq_mul_of_weight (by omega) T_in.ϖ T_in.hN hϖ_dvd
          (markRadius p W.m W.h W.b W.bZ W.b' W.bZ') (fun s ↦ T_in.a (W.markEquiv.symm s))
          (fun s ↦ by rw [T_in.ha, Equiv.apply_symm_apply]) (fun s ↦ T_in.cc (W.markEquiv.symm s))
          (Finsupp.equivMapDomain W.markEquiv d) hZ hwt
        rw [Finsupp.prod_equivMapDomain] at hbb
        simp only [Equiv.symm_apply_apply] at hbb
        refine ⟨bb, hbb, fun hnot ↦ hdvd fun h0 ↦ hnot ?_⟩
        obtain ⟨u0, e0, he1, heL, hun, hd_eq⟩ := (hZ0 h0).elim
          (W.exists_pair_of_isInertCoupling d) (W.exists_pair_of_isSplitCoupling d)
        have hmem : (u0, e0) ∈ T := Finset.mem_filter.2
          ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2 ⟨he1, heL⟩⟩, hun⟩
        rw [hd_eq]
        convert Finset.mem_image_of_mem
          (fun i : W.toNativeCMWord.Mark × ℕ ↦
            Finsupp.single i.1 (p ^ i.2) + Finsupp.single (W.toNativeCMWord.partner i.2 i.1) 1)
          hmem }, rfl⟩

/-- Discharges `hquad`, `hradius`, and `ht_norm` completely from the finite-field Teichmüller torus
`IsTorus kI kS W.m` and `CarryWeight`, converting `ERH.NativeTorusFormalParamInputs` into
`ERH.NativeFormalParamInputs`. -/
noncomputable def NativeTorusFormalParamInputs.toFormalParamInputs {p : ℕ} [hp : Fact p.Prime]
    {hp3 : 3 ≤ p} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {W : TorusCMWord ι κ} {u : MvPowerSeries (W.toNativeCMWord.Mark × Unit) ℂ_[p]}
    (T_in : NativeTorusFormalParamInputs p hp3 W u) :
    NativeFormalParamInputs p W.toNativeCMWord u :=
  T_in.exists_toFormalParamInputs.choose

/-- **Complete PR `#1258` Discharge Theorem (finite-field Teichmüller torus formal-parameter
inputs):** discharges `ERH.PatternCountContract W.toNativeCMWord.exitTimes W.toNativeCMWord.partner 1 ℱ`
directly from ONLY the three irreducible geometric inputs (`Nl`, `U = D ^ p + p • H₀`, `hFsim`) +
the finite-field similitude torus (`IsTorus kI kS W.m`) + `erh-17`'s `TranslatedCommonFrame`
(ZERO `hquad`, ZERO `hradius`, ZERO `ht_norm`, ZERO `Y`, ZERO `HasPatternForm`, ZERO `h_rate`). -/
theorem patternCountContract_of_torusFormalParameters {p : ℕ} [Fact p.Prime] {hp3 : 3 ≤ p}
    {ι κ n' n : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype n'] [Fintype n] {W : TorusCMWord ι κ}
    {u : MvPowerSeries (W.toNativeCMWord.Mark × Unit) ℂ_[p]}
    {ℱ : Set (MvPowerSeries (W.toNativeCMWord.Mark × n' × n) ℂ_[p])}
    (T_in : NativeTorusFormalParamInputs p hp3 W u)
    (C : TranslatedCommonFrame p u
      (fun τ : W.toNativeCMWord.Mark ↦ ((T_in.cc τ * T_in.ϖ ^ T_in.a τ : valRingCp p) : ℂ_[p])) ℱ) :
    ERH.PatternCountContract W.toNativeCMWord.exitTimes W.toNativeCMWord.partner 1 ℱ := by
  have ht : T_in.toFormalParamInputs.t = fun τ ↦ T_in.cc τ * T_in.ϖ ^ T_in.a τ :=
    T_in.exists_toFormalParamInputs.choose_spec
  exact patternCountContract_of_formalParameters T_in.toFormalParamInputs (by rwa [ht])

end TorusDischarge

end ERH
