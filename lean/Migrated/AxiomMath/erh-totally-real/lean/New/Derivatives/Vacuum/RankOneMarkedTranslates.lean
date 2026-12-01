import New.Derivatives.Vacuum.GlobalMarkedTranslates

/-! # Rank-one factors of the marked translated vacuum

A finite translation acts coordinate by coordinate on the normalized standard
vacuum. Taking Taylor series along complex lines identifies the factors as
series in disjoint sets of variables, one for each matrix cell of an edge.
-/

noncomputable section

namespace New

open NumberField Space Parameters Fintype Finset MvPowerSeries

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} (V : Space E n ε)

/-- At a purely archimedean argument, the finite translation contributes no mixed phase. -/
private lemma rho_finVec_realVec (x : n → 𝔸f E) (f : 𝒮 V) (z : InfinitePlace E × n → ℂ) :
    V.ϱ (finVec x) f (realVec z) = f (realVec z + finVec x) := by
  have hfin : (finVec x : n → 𝔸 E) = (adelicSum E ε).equiv (0, x) :=
    funext fun _ ↦ Prod.ext (mul_zero _).symm rfl
  rw [V.rho_apply, hfin, ← adelicSum_real_eq_realVec ε, Heisenberg.OrthogonalSum.beta_equiv]
  simp

/-- At every point, the translated theta function of the normalized vacuum factors into
the rank-one translated theta functions with one normalization scalar per coordinate. -/
theorem entireTheta_rho_finVec_vacuum_prod [V.IsStd] (a : ℂ) (x : n → 𝔸f E)
    (z : InfinitePlace E × n → ℂ) :
    entireTheta (V.ϱ (finVec x) (a ^ card n • V.vacElem)) z =
      ∏ i : n, entireTheta ((stdSpace E Unit).ϱ (finVec (fun _ : Unit ↦ x i))
        (a • (stdSpace E Unit).vacElem)) (fun q ↦ z (q.1, i)) := by
  have hv (u : n → 𝔸 E) :
      V.vacElem u = ∏ i : n, (stdSpace E Unit).vacElem (fun _ : Unit ↦ u i) := by
    simp [vacElem_apply_eq_prod_lineTheta, IsStd.signs_eq_one V, IsStd.point_eq_one,
      vecAtPoint, signedSpace]
  have hg : Fock.realVac z =
      ∏ i : n, Fock.realVac (fun q : InfinitePlace E × Unit ↦ z (q.1, i)) := by
    simp only [Fock.realVac, ← Complex.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib,
      dotProduct, Fintype.sum_prod_type_right, Fintype.sum_unique]
    rfl
  simp only [entireTheta, rho_finVec_realVec, Space.smul_apply, hg, hv _]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rfl

private def lineRestriction {X : Type} [Fintype X] (v : X → ℂ) :
    MvPowerSeries X ℂ →+* PowerSeries ℂ :=
  (rename fun _ ↦ ()).toRingHom.comp (rescale v)

private lemma lineRestriction_eq_subst {X : Type} [Fintype X] (v : X → ℂ)
    (F : MvPowerSeries X ℂ) :
    lineRestriction v F = F.subst fun i ↦ v i • (PowerSeries.X : PowerSeries ℂ) := by
  simp [lineRestriction, PowerSeries.X, subst_comp_subst_apply, rename_eq_subst,
    rescale_eq_subst, subst_smul, subst_X, hasSubst_of_constantCoeff_zero]

private lemma lineRestriction_rename {X Y : Type} [Fintype X] [Fintype Y] (e : X → Y)
    (v : Y → ℂ) (F : MvPowerSeries X ℂ) :
    lineRestriction v (rename e F) = lineRestriction (v ∘ e) F := by
  rw [lineRestriction_eq_subst, lineRestriction_eq_subst, rename_eq_subst,
    subst_comp_subst_apply (.X_comp _) (hasSubst_of_constantCoeff_zero fun _ ↦ by simp [PowerSeries.X])]
  congr 1
  funext x
  exact subst_X (hasSubst_of_constantCoeff_zero fun _ ↦ by simp [PowerSeries.X]) (e x)

private lemma lineRestriction_jet {U : Space E n 1} {f : 𝒮 U} (hf : f ∈ U.finitePart)
    (c : InfinitePlace E → ℂ) (v : InfinitePlace E × n → ℂ) :
    lineRestriction v (U.jetSeriesPi c f) =
      taylorAtZero fun t : ℂ ↦ entireTheta f (fun q ↦ c q.1 * (t * v q)) := by
  simp [taylor_line_eq_subst_jetSeriesPi hf, lineRestriction_eq_subst, linearSeries, PowerSeries.X]

/-- The complete marked jet of a translated normalized vacuum is the product of the
rank-one jets in their respective coordinates. The profile can vary over the CM type. -/
theorem jetSeriesPi_rho_finVec_vacuum_prod [V.IsStd] (a : ℂ) (c : InfinitePlace E → ℂ)
    (x : n → 𝔸f E) :
    V.jetSeriesPi c (V.ϱ (finVec x) (a ^ card n • V.vacElem)) =
      ∏ i : n, rename (fun q : InfinitePlace E × Unit ↦ (q.1, i))
        ((stdSpace E Unit).jetSeriesPi c
          ((stdSpace E Unit).ϱ (finVec (fun _ : Unit ↦ x i)) (a • (stdSpace E Unit).vacElem))) := by
  have hε : ε = 1 := IsStd.signs_eq_one V
  subst hε
  let V₁ := stdSpace E Unit
  let f (i : n) := V₁.ϱ (finVec (fun _ : Unit ↦ x i)) (a • V₁.vacElem)
  have hf (i : n) : f i ∈ V₁.finitePart :=
    V₁.rho_finVec_mem_finitePart _ (V₁.finitePart.smul_mem _ V₁.vacElem_mem_finitePart)
  have hF := V.rho_finVec_mem_finitePart x (V.finitePart.smul_mem (a ^ card n) V.vacElem_mem_finitePart)
  refine mvPowerSeries_eq_of_forall_line fun v ↦ ?_
  change lineRestriction v _ = lineRestriction v _
  rw [map_prod, lineRestriction_jet hF]
  let g (i : n) (t : ℂ) := entireTheta (f i) (fun q ↦ c q.1 * (t * v (q.1, i)))
  have hg (i : n) : Differentiable ℂ (g i) :=
    (differentiable_entireTheta rfl (projReal_eq_self_of_mem_finitePart (hf i))).comp
      (differentiable_pi.2 fun q ↦ (differentiable_id.mul_const _).const_mul _)
  simp_rw [entireTheta_rho_finVec_vacuum_prod]
  change taylorAtZero (fun t ↦ ∏ i, g i t) = _
  have hprod := taylorAtZero_prod_comp_mul hg (fun _ ↦ 1) univ
  simp only [one_mul, one_smul, PowerSeries.X_subst] at hprod
  rw [hprod]
  exact prod_congr rfl fun i _ ↦
    (lineRestriction_rename _ v _ |>.trans (lineRestriction_jet (hf i) c _)).symm

/-- One column of the array of variables carries the variables of a rank-one space. -/
private def cellEmbedding {X I : Type} (i : I) : X × Unit ↪ X × I :=
  ⟨fun q ↦ (q.1, i), fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 rfl⟩

private lemma restrict_cell_sum {X I : Type} [Fintype I] (α : I → X × Unit →₀ ℕ)
    (x : X) (i : I) :
    (∑ j, (α j).embDomain (cellEmbedding j)) (x, i) = α i (x, ()) := by
  classical
  rw [Finsupp.finsetSum_apply, sum_eq_single_of_mem i (mem_univ i)]
  · exact Finsupp.embDomain_apply_self (cellEmbedding i) (α i) (x, ())
  · intro j _ hji
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨u, hu⟩
    exact hji (congrArg Prod.snd hu)

/-- A monomial differential on independent cells acts on the product by the
product of the corresponding rank-one monomial derivatives, including the factorials. -/
private theorem jet_monomial_cells {X I : Type} [Fintype X] [Fintype I]
    (α : X × I →₀ ℕ) (F : I → MvPowerSeries (X × Unit) ℂ) :
    jet ℂ (MvPolynomial.monomial α 1) (∏ i, rename (cellEmbedding i) (F i)) =
      ∏ i, jet ℂ (MvPolynomial.monomial
        (α.comapDomain (cellEmbedding i) (cellEmbedding i).injective.injOn) 1) (F i) := by
  classical
  let a (i : I) := α.comapDomain (cellEmbedding i) (cellEmbedding i).injective.injOn
  have hs : ∑ i, (a i).embDomain (cellEmbedding i) = α := by
    ext ⟨x, i⟩
    exact (restrict_cell_sum a x i).trans rfl
  let β₀ : I →₀ X × I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (a i).embDomain (cellEmbedding i)
  have hmem : β₀ ∈ finsuppAntidiag univ α := by simp [β₀, hs]
  have hcoeff : coeff α (∏ i, rename (cellEmbedding i) (F i)) = ∏ i, coeff (a i) (F i) := by
    rw [coeff_prod, sum_eq_single_of_mem β₀ hmem]
    · simp [β₀, coeff_embDomain_rename]
    intro β hβ hne
    by_contra hmul
    have h_range (i : I) : β i ∈ Set.range (Finsupp.mapDomain (cellEmbedding i)) :=
      by_contra fun hi ↦ hmul (prod_eq_zero (mem_univ i) (coeff_rename_eq_zero _ _ hi))
    choose d hd using h_range
    have he : ∑ i, (d i).embDomain (cellEmbedding i) = α := by
      simpa [Finsupp.embDomain_eq_mapDomain, hd] using (mem_finsuppAntidiag.1 hβ).1
    have hd' (i : I) : d i = a i := by
      ext ⟨x, ⟨⟩⟩
      exact (restrict_cell_sum d x i).symm.trans (congrFun (congrArg DFunLike.coe he) (x, i))
    exact hne (Finsupp.ext fun i ↦ by simp [β₀, ← hd, hd', Finsupp.embDomain_eq_mapDomain])
  simp only [jet_monomial, one_mul, hcoeff, Finset.prod_mul_distrib]
  congr 1
  simp [Finsupp.prod_fintype, Fintype.prod_prod_type_right, cellEmbedding]
  rfl

namespace Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
  {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε)

private lemma norm_jet_finHeisenbergOp_eq_rho (t : P.Φ s → ℂ) (x : n → 𝔸f (P.E s))
    (f : 𝒮 V) (α : P.Φ s × n →₀ ℕ) :
    ‖ιₚ (jet ℂ (MvPolynomial.monomial α 1) (V.jetSeriesPi t (V.finHeisenbergOp x f)))‖ =
      ‖ιₚ (jet ℂ (MvPolynomial.monomial α 1) (V.jetSeriesPi t (V.ϱ (finVec x) f)))‖ := by
  obtain ⟨c, hc, hop⟩ := V.exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho x
  have hphase : ‖ιₚ c‖ = 1 := (ιₚ.isOfFinOrder hc).norm_eq_one
  simp only [hop, _root_.smul_apply, map_smul, smul_eq_mul, map_mul, norm_mul, hphase, one_mul]

variable [V.IsStd]

/-- Rank-one marked derivative integrality at the given reading, level and profile
supplies every standard rank, for the same translates and the same derivative integer. -/
theorem integralMarkedTranslateDerivatives_of_rankOne
    {t : P.Φ s → ℂ} {δ : 𝓞 (P.E s)} {D : ℕ}
    (h₁ : IntegralMarkedTranslateDerivatives (p := p) (stdSpace (P.E s) Unit) t δ D) :
    IntegralMarkedTranslateDerivatives (p := p) V t δ D := by
  intro x hx α
  rw [norm_jet_finHeisenbergOp_eq_rho, intVacuum, jetSeriesPi_rho_finVec_vacuum_prod]
  change ‖ιₚ (jet ℂ (MvPolynomial.monomial α 1) (∏ i, rename (cellEmbedding i) _))‖ ≤ 1
  rw [jet_monomial_cells, map_prod, norm_prod]
  refine prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  let d := α.comapDomain (cellEmbedding i) (cellEmbedding i).injective.injOn
  have hi := h₁ (fun _ : Unit ↦ x i) (fun _ w hw ↦ hx i w hw) d
  rw [norm_jet_finHeisenbergOp_eq_rho] at hi
  simpa only [intVacuum, Fintype.card_unique, pow_one] using hi

/-- One rank-one rational frame supplier at the given level and reading controls the
marked derivatives on every standard space, with one vacuum scalar per coordinate. -/
theorem integralMarkedTranslateDerivatives_of_rankOneRationalFrames
    {t : P.Φ s → ℂ} {δ : 𝓞 (P.E s)} {D : ℕ}
    (hframe : RationalMarkedFramesAt (p := p) (stdSpace (P.E s) Unit) t δ D) :
    IntegralMarkedTranslateDerivatives (p := p) V t δ D :=
  integralMarkedTranslateDerivatives_of_rankOne V
    (integralMarkedTranslateDerivatives_of_rationalFrames _ hframe)

/-- **Rank-one → all-rank standard-data jet integrality at any derivative clearer `D : ℕ` and
any per-place source profile `s₀` (`erh-22` `#1670` + `erh-23` `#1736`):**
Reduces the full all-rank, all-polynomial `HasStandardDataIntegrality`-style rescaled jet bound
(for `D = P.markedDiscrClearer` at all primes, or `D = P.d` when `p ∤ discr k`) to rank-one
`IntegralMarkedTranslateDerivatives (stdSpace (P.E s) Unit) s₀ (algebraMap δF) D`. -/
theorem norm_jet_rescale_le_one_of_rankOne
    {s₀ : P.Φ s → ℂ} {δF : 𝓞 P.F} {D : ℕ}
    (h₁ : IntegralMarkedTranslateDerivatives (p := p) (stdSpace (P.E s) Unit) s₀
      (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δF) D)
    {f : 𝒮 V} (hf : f ∈ standardData (p := p) V (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δF))
    (Q : MvPolynomial (P.Φ s × n) embValRing) :
    ‖jet ℂ_[p] (Q.map (ιₚ.comp embValRing.subtype))
      (MvPowerSeries.rescale (fun _ : P.Φ s × n ↦ (D : ℂ_[p]))
        ((V.jetSeriesPi (fun τ ↦ Φ τ (star (algebraMap P.F (P.E s) (δF : P.F))) * s₀ τ) f).map ιₚ))‖ ≤ 1 := by
  have hscale :
      markedDerivativeScale s₀ (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δF) D =
      fun τ ↦ (D : ℂ) * (Φ τ (star (algebraMap P.F (P.E s) (δF : P.F))) * s₀ τ) := by
    ext τ
    exact mul_assoc _ _ _
  have hseries :
      MvPowerSeries.rescale (fun _ : P.Φ s × n ↦ (D : ℂ_[p]))
        ((V.jetSeriesPi (fun τ ↦ Φ τ (star (algebraMap P.F (P.E s) (δF : P.F))) * s₀ τ) f).map ιₚ) =
      ((V.jetSeriesPi (markedDerivativeScale s₀ (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δF) D) f).map ιₚ).rescale
        (fun _ : P.Φ s × n ↦ (1 : ℂ_[p])) := by
    rw [hscale, V.jetSeriesPi_mul_eq_rescale (fun _ ↦ (D : ℂ)), map_rescale]
    change _ = rescale (1 : P.Φ s × n → ℂ_[p]) _
    rw [rescale_one, RingHom.id_apply]
    congr 1
    ext _
    simp only [Function.comp_def, map_natCast]
  rw [hseries]
  exact crudeJetIntegralityAtPlace V (integralMarkedTranslateDerivatives_of_rankOne V h₁) hf
    (u := fun _ ↦ (1 : ℂ_[p])) (fun _ ↦ by simp) (φ := ιₚ.comp embValRing.subtype)
    (fun a ↦ a.property) Q

/-- **Rank-one `P.markedDiscrClearer` → literal `P.d`-rescaled `HasStandardDataIntegrality` at
every prime `p ∤ discr k` (including `p = P.d`, and every prime when `k = ℚ`):**
Since `P.markedDiscrClearer = P.d * q` with `p.Coprime q` (`‖(q : ℂ_[p])‖ = 1`), rescaling by the
`p`-adic unit `(q : ℂ_[p])⁻¹` inside `crudeJetIntegralityAtPlace` immediately yields the literal
`P.d`-rescaled bound on EVERY standard space `V` of arbitrary rank `n`. -/
theorem norm_jet_rescale_d_le_one_of_rankOne_of_not_dvd_discr
    {s₀ : P.Φ s → ℂ} {δF : 𝓞 P.F}
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr k)
    (h₁ : IntegralMarkedTranslateDerivatives (p := p) (stdSpace (P.E s) Unit) s₀
      (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δF) P.markedDiscrClearer)
    {f : 𝒮 V} (hf : f ∈ standardData (p := p) V (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δF))
    (Q : MvPolynomial (P.Φ s × n) embValRing) :
    ‖jet ℂ_[p] (Q.map (ιₚ.comp embValRing.subtype))
      (MvPowerSeries.rescale (fun _ : P.Φ s × n ↦ (P.d : ℂ_[p]))
        ((V.jetSeriesPi (fun τ ↦ Φ τ (star (algebraMap P.F (P.E s) (δF : P.F))) * s₀ τ) f).map ιₚ))‖ ≤ 1 := by
  obtain ⟨q, hq, hq_dvd⟩ := P.exists_markedDiscrClearer_eq_d_mul_dvd_discr
  have hcop : p.Coprime q :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.2 fun hdvd ↦ hp_discr (Int.natCast_dvd.2 (hdvd.trans hq_dvd))
  have hq_norm : ‖(q : ℂ_[p])‖ = 1 := hcop.norm_natCast_eq_one ℂ_[p]
  have hq_ne : (q : ℂ_[p]) ≠ 0 := norm_ne_zero_iff.1 (hq_norm.trans_ne one_ne_zero)
  have hscale :
      markedDerivativeScale s₀ (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δF) P.markedDiscrClearer =
      fun τ ↦ ((P.d : ℂ) * (q : ℂ)) * (Φ τ (star (algebraMap P.F (P.E s) (δF : P.F))) * s₀ τ) := by
    ext τ
    change (P.markedDiscrClearer : ℂ) * Φ τ (star (algebraMap P.F (P.E s) (δF : P.F))) * s₀ τ = _
    rw [hq, Nat.cast_mul, mul_assoc]
  have hseries :
      MvPowerSeries.rescale (fun _ : P.Φ s × n ↦ (P.d : ℂ_[p]))
        ((V.jetSeriesPi (fun τ ↦ Φ τ (star (algebraMap P.F (P.E s) (δF : P.F))) * s₀ τ) f).map ιₚ) =
      ((V.jetSeriesPi (markedDerivativeScale s₀ (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δF)
          P.markedDiscrClearer) f).map ιₚ).rescale (fun _ : P.Φ s × n ↦ (q : ℂ_[p])⁻¹) := by
    rw [hscale, V.jetSeriesPi_mul_eq_rescale (fun _ ↦ ((P.d : ℂ) * (q : ℂ))), map_rescale,
      rescale_rescale]
    refine congrArg (fun a ↦ MvPowerSeries.rescale a _) (funext fun _ ↦ ?_)
    simp only [Pi.mul_apply, Function.comp_def, map_mul, map_natCast]
    field_simp [hq_ne]
  rw [hseries]
  exact crudeJetIntegralityAtPlace V (integralMarkedTranslateDerivatives_of_rankOne V h₁) hf
    (u := fun _ ↦ (q : ℂ_[p])⁻¹) (fun _ ↦ by simp [hq_norm]) (φ := ιₚ.comp embValRing.subtype)
    (fun a ↦ a.property) Q

/-- Native per-place rank-one marked derivative integrality directly from
`P.HasStandardDataIntegrality S` at `P.markedDiscrClearer` (callers:
`DefiniteKernelSize.hasModKernelIntegrality_of_hasStandardDataIntegrality`,
`SpanningForms.liftDenominator_smul_lastPathEdgeDatum_mem_raises`, and
`SpanningForms.exists_span_short_lifts_eq_top`). -/
lemma integralMarkedTranslateDerivatives_of_hasStandardDataIntegrality
    {S : P.SourceProfile} (h_div : P.HasStandardDataIntegrality S) {N : ℕ} (hN : N ≠ 0) :
    IntegralMarkedTranslateDerivatives (p := p) (stdSpace (P.E s) Unit)
      (S.val s) (N : NumberField.RingOfIntegers (P.E s)) P.markedDiscrClearer := by
  intro x hx α
  let W := stdSpace (P.E s) Unit
  let δF : NumberField.RingOfIntegers P.F := (N : NumberField.RingOfIntegers P.F)
  have hδF : δF ≠ 0 := Nat.cast_ne_zero.2 hN
  have hf : W.finHeisenbergOp x (P.intVacuum W) ∈
      P.standardData (p := p) W (algebraMap (NumberField.RingOfIntegers P.F)
        (NumberField.RingOfIntegers (P.E s)) δF) := by
    refine Submodule.subset_span ⟨x, ?_, rfl⟩
    simpa only [δF, map_natCast] using hx
  have hδ_coe : (δF : P.F) = (N : P.F) := by simp [δF]
  have hscale :
      markedDerivativeScale (S.val s) (N : NumberField.RingOfIntegers (P.E s))
        P.markedDiscrClearer =
      fun τ ↦ (P.markedDiscrClearer : ℂ) *
        (Φ τ (star (algebraMap P.F (P.E s) (δF : P.F))) * S.val s τ) := by
    ext τ
    simp only [markedDerivativeScale, hδ_coe, map_natCast, star_natCast]
    ring
  have hseries :
      (W.jetSeriesPi (markedDerivativeScale (S.val s)
        (N : NumberField.RingOfIntegers (P.E s)) P.markedDiscrClearer)
          (W.finHeisenbergOp x (P.intVacuum W))).map ιₚ =
      MvPowerSeries.rescale (fun _ : P.Φ s × Unit ↦ (P.markedDiscrClearer : ℂ_[p]))
        ((W.jetSeriesPi (fun τ ↦ Φ τ (star (algebraMap P.F (P.E s) (δF : P.F))) * S.val s τ)
          (W.finHeisenbergOp x (P.intVacuum W))).map ιₚ) := by
    rw [hscale, W.jetSeriesPi_mul_eq_rescale (fun _ ↦ (P.markedDiscrClearer : ℂ)), map_rescale]
    simp only [Function.comp_def, map_natCast]
  rw [New.map_jet, hseries]
  have h0 := h_div.norm_jet_rescale_of_F_le_one (p := p) (V := W) hδF hf
    (MvPolynomial.monomial α (1 : embValRing))
  simpa only [MvPolynomial.map_monomial, map_one] using h0

end Parameters

end New
