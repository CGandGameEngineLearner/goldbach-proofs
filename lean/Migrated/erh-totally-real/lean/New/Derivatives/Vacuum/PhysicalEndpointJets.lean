import New.Derivatives.Sharpness.OneCurve
import New.Derivatives.Vacuum.PhysicalSplitUnit
import New.Derivatives.Vacuum.MarkedOneLevel
import New.Derivatives.Vacuum.RankOneMarkedTranslates
import New.Derivatives.Divisibility.PatternCountObjects

/-! # Derivatives of sections represented on the physical upper chart -/

noncomputable section

namespace New

open NumberField Finset Fintype Space MvPowerSeries

/-- An integral formal function of smooth coordinates may be multiplied into the
given frame in every differential order. Only a polynomial of degree at most the
order of the jet is needed, so the smooth ring need not be complete. -/
theorem IntegralFrameFactorization.norm_jet_mul_subst_le_one
    {p : ℕ} [Fact p.Prime] {I X : Type} [Fintype I] [Fintype X]
    {U : MvPowerSeries X ℂ_[p]} (A : IntegralFrameFactorization U)
    {T : I → MvPowerSeries X ℂ_[p]} (h₀ : ∀ i, constantCoeff (T i) = 0)
    (hT : ∀ i, T i ∈ A.smooth) (H : MvPowerSeries I (valRingCp p)) (α : X →₀ ℕ) :
    ‖jet ℂ_[p] (MvPolynomial.monomial α 1) (U * (seriesToCp H).subst T)‖ ≤ 1 := by
  classical
  obtain ⟨m, _, hm⟩ := exists_monomial_max_norm_coeff (hasSubst_of_constantCoeff_zero h₀) U α
  let V := ∏ i, T i ^ m i
  have hV : V ∈ A.smooth := A.smooth.prod_mem fun i _ ↦ A.smooth.pow_mem (hT i) _
  let A' : IntegralFrameFactorization (V * U) :=
    { A with
      factor := V * A.factor
      factor_mem := A.smooth.mul_mem hV A.factor_mem
      eq_mul := (congrArg (V * ·) A.eq_mul).trans (mul_left_comm _ _ _) }
  have hb := A'.norm_jet_le_one (φ := (valRingCp p).subtype) (fun a ↦ a.property)
    (MvPolynomial.monomial α 1)
  rw [MvPolynomial.map_monomial, map_one, jet_monomial, one_mul, norm_mul] at hb
  rw [jet_monomial, one_mul, norm_mul, mul_comm U]
  exact (mul_le_mul_of_nonneg_left (hm H) (norm_nonneg _)).trans hb

namespace Parameters

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
  {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- One fixed frame for the upper chart and its coordinate germs works for
all rank-one translates integral at the reading. Neither the differential ring
nor the frame factorization depends on the translating point. -/
def _root_.ERH.ThetaModel.upperRankOneFrame (M : ERH.ThetaModel P s) : Prop :=
  let e := fun τ : P.Φ s ↦ (τ, ())
  let ι := ιₚ.comp M.K.val.toRingHom
  ∃ A : IntegralFrameFactorization (rename e (M.U.map ι)),
    ∀ τ : P.Φ s, rename e ((M.X τ).map ι) ∈ A.smooth

/-- All derivatives of the actual section at an integral translate on the good
upper chart. There is no split-prime or degree restriction. Any integral
marked contraction of the chart, including a cleared adjoint, is allowed. -/
theorem norm_jet_rho_of_upperRankOneFrame (M : ERH.ThetaModel P s)
    (hframe : M.upperRankOneFrame (p := p)) (ha : ‖ιₚ (P.vacuumScale s / M.a)‖ ≤ 1)
    (hq : ¬ p ∣ P.q₁ s) (hd : p ≠ P.d) (hk : ¬ (p : ℤ) ∣ NumberField.discr k)
    {x : Unit → 𝔸f (P.E s)}
    (hx : x ∈ integralAfter (1 : 𝓞 (P.E s)) (fun w ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal))
    (u : P.Φ s → ℂ) (hu : ∀ τ, ‖ιₚ (u τ)‖ ≤ 1) (α : P.Φ s × Unit →₀ ℕ) :
    let W := stdSpace (P.E s) Unit
    ‖ιₚ (jet ℂ (MvPolynomial.monomial α 1) (W.jetSeriesPi (fun τ ↦ u τ * M.s_upper τ)
      (W.ϱ (finVec x) (P.intVacuum W))))‖ ≤ 1 := by
  let W := stdSpace (P.E s) Unit
  let e := fun τ : P.Φ s ↦ (τ, ())
  let j := ιₚ.comp M.K.val.toRingHom
  let T (z : P.Φ s × Unit) := rename e ((M.X z.1).map j)
  obtain ⟨A,hT⟩ := hframe
  have h₀ (z) : constantCoeff (T z) = 0 := by simp [T, M.hX₀]
  obtain ⟨H, heq⟩ := M.upper W (δ := 1) (M := 1) one_ne_zero (by simp)
    (Fact.out : p.Prime).not_dvd_one hq hd hk (x := x) (fun i w hw ↦ by simpa using hx i w hw)
  have hchart := A.norm_jet_mul_subst_le_one h₀ (fun z ↦ hT z.1) H α
  simp only [Fintype.card_unique, pow_one, star_one, map_one, one_mul, Fintype.prod_unique] at heq
  have hraw : ‖ιₚ (jet ℂ (MvPolynomial.monomial α 1)
      (M.a • W.jetSeriesPi M.s_upper (W.finHeisenbergOp x W.vacElem)))‖ ≤ 1 := by
    rw [New.map_jet, MvPolynomial.map_monomial, map_one]
    rw [heq]
    exact hchart
  have hw : ‖ιₚ (α.prod fun z j ↦ u z.1 ^ j)‖ ≤ 1 := by
    rw [Finsupp.prod, map_prod, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun z _ ↦ by
      rw [map_pow, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hu z.1)
  have hv : P.vacuumScale s = (P.vacuumScale s / M.a) * M.a := (div_mul_cancel₀ _ M.ha_ne).symm
  obtain ⟨c,hc,hop⟩ := W.exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho x
  have hc' : ‖ιₚ c‖ = 1 := (ιₚ.isOfFinOrder hc).norm_eq_one
  simp only [hop, _root_.smul_apply, map_smul, smul_eq_mul, map_mul, norm_mul, hc', one_mul] at hraw
  change ‖ιₚ (jet ℂ _ (W.jetSeriesPi _ _))‖ ≤ 1
  rw [W.jetSeriesPi_mul_eq_rescale, jet_monomial, one_mul, coeff_rescale, mul_left_comm,
    intVacuum, Fintype.card_unique, pow_one, hv, map_smul, map_smul, coeff_smul]
  simp only [map_mul, norm_mul, jet_monomial, one_mul] at hraw ⊢
  calc _ = ‖ιₚ (α.prod fun z j ↦ u z.1 ^ j)‖ * (‖ιₚ (P.vacuumScale s / M.a)‖ *
        (‖ιₚ M.a‖ * (‖ιₚ (α.prod fun _ j ↦ (j.factorial : ℂ))‖ *
          ‖ιₚ (coeff α (W.jetSeriesPi M.s_upper (W.ϱ (finVec x) W.vacElem)))‖))) := by ring
    _ ≤ 1 := (mul_le_of_le_one_left (by positivity) hw).trans ((mul_le_of_le_one_left (by positivity) ha).trans hraw)

/-- The differential ring for an ordinary chart is the pullback of its integral
formal functions. Its unit frame and each coordinate belong to this ring. -/
theorem _root_.ERH.ThetaModel.upperRankOneFrame_of_ordinaryFrameChart
    (M : ERH.ThetaModel P s)
    {B : AlgebraicGeometry.Scheme.{0}} {C₀ : ERH.VacuumDescent.CubicalFibreModel B}
    (A : ERH.VacuumDescent.OrdinaryFrameChart C₀ (M.U.map (ιₚ.comp M.K.val.toRingHom))
      (fun j ↦ (M.X j).map (ιₚ.comp M.K.val.toRingHom))) (hp2 : p ≠ 2) :
    M.upperRankOneFrame (p := p) := by
  classical
  let e := fun j : P.Φ s ↦ (j, ())
  let T (j : P.Φ s) := (M.X j).map (ιₚ.comp M.K.val.toRingHom)
  let hs := hasSubst_of_constantCoeff_zero A.centered
  let pull := (rename (R := ℂ_[p]) e).toRingHom.comp ((substAlgHom hs).toRingHom.comp (seriesToCp (p := p)))
  have hpull (F) : pull F = rename e ((seriesToCp F).subst T) := by
    simp [pull, T]
  have hrename (i : P.Φ s × Unit) (G : MvPowerSeries (P.Φ s) ℂ_[p]) :
      pderiv i (rename e G) = rename e (pderiv i.1 G) := by
    have h (j : P.Φ s) : pderiv i (MvPowerSeries.X (e j) : MvPowerSeries _ ℂ_[p]) =
        if j = i.1 then 1 else 0 := by
      rcases i with ⟨i, ⟨⟩⟩
      simp [e, pderiv_X, Pi.single_apply]
    simp [rename_eq_subst, New.pderiv_subst (.X_comp _), h]
  have hd (G) (hg : G ∈ pull.range) (i : P.Φ s × Unit) : pderiv i G ∈ pull.range := by
    obtain ⟨F,rfl⟩ := hg
    refine ⟨∑ j, pderiv j F * A.vectorField i.1 j, ?_⟩
    rw [hpull, hpull]
    rw [hrename, New.pderiv_subst hs]
    simp only [map_sum, map_mul, ← coe_substAlgHom hs, seriesToCp, New.map_pderiv,
      T, A.deriv_coord]
  have hv (G) (hg : G ∈ pull.range) : ‖constantCoeff G‖ ≤ 1 := by
    obtain ⟨F,rfl⟩ := hg
    rw [hpull]
    have hT : ∀ j, constantCoeff (T j) = 0 := A.centered
    have hz := constantCoeff_subst_eq_zero hs hT
      (f := seriesToCp F - C (constantCoeff (seriesToCp F))) (by simp)
    rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom, subst_C, map_sub, constantCoeff_C,
      sub_eq_zero] at hz
    rw [constantCoeff_rename, hz]
    exact (constantCoeff F).property
  obtain ⟨F, _, hF⟩ := A.exists_integral_frame hp2
  have hf : rename e (M.U.map (ιₚ.comp M.K.val.toRingHom)) ∈ pull.range :=
    ⟨F, by rw [hpull, A.pullback, hF]⟩
  refine ⟨{
    smooth := pull.range
    eval_integral := hv
    deriv_mem := hd
    frame := 1
    factor := _
    logGradient := 0
    factor_mem := hf
    eq_mul := (one_mul _).symm
    frame_integral := by simp
    gradient_integral := by simp
    frame_deriv := by simp
    hessian_mem := by simp }, ?_⟩
  intro j
  exact ⟨MvPowerSeries.X j, by
    rw [hpull, seriesToCp, map_X, subst_X hs]⟩

/-- The exact marked derivative input on the physical section in every rank and
order at a good ordinary reading prime to the level. The norm of the level
is the absolute ideal norm in the stage field. -/
theorem integralMarkedTranslateDerivatives_of_ordinaryFrameChart (M : ERH.ThetaModel P s)
    {B : AlgebraicGeometry.Scheme.{0}} {C₀ : ERH.VacuumDescent.CubicalFibreModel B}
    (A : ERH.VacuumDescent.OrdinaryFrameChart C₀ (M.U.map (ιₚ.comp M.K.val.toRingHom))
      (fun j ↦ (M.X j).map (ιₚ.comp M.K.val.toRingHom)))
    (ha : ‖ιₚ (P.vacuumScale s / M.a)‖ ≤ 1) (hq : ¬ p ∣ P.q₁ s) (hd : p ≠ P.d)
    (δ : 𝓞 (P.E s)) (hδ : p.Coprime (Ideal.span {δ}).absNorm)
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε)
    [V.IsStd] (C : ℕ) : IntegralMarkedTranslateDerivatives (p := p) V M.s_upper δ C := by
  let W := stdSpace (P.E s) Unit
  apply integralMarkedTranslateDerivatives_of_rankOne V
  intro x hx α
  have hx₁ : x ∈ integralAfter (1 : 𝓞 (P.E s)) (fun w ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal) := by
    intro i w hw
    have hnot : δ ∉ w.asIdeal := by
      intro h
      exact w.isPrime.notMem_of_isCoprime_of_mem hδ.cast hw
        ((Ideal.span_singleton_le_iff_mem _).mpr h (Ideal.absNorm_mem (Ideal.span {δ})))
    have hv : w.valuation (P.E s) (δ : P.E s) = 1 := w.valuation_eq_one_iff_notMem.mpr hnot
    simpa [map_mul, hv] using hx i w hw
  let u (τ : P.Φ s) := (C : ℂ) * Φ τ (star (δ : P.E s))
  have hu (τ) : ‖ιₚ (u τ)‖ ≤ 1 := by
    simp only [u, map_mul, map_natCast, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans
      (norm_ringOfIntegers_le (ιₚ.comp (Φ τ)) (star δ))
  have hp3 := ERH.three_le_of_not_dvd_q₁ P hq
  have bound := norm_jet_rho_of_upperRankOneFrame M (M.upperRankOneFrame_of_ordinaryFrameChart A (by omega))
    ha hq hd (ERH.not_dvd_discr_of_not_dvd_q₁ P hq) hx₁ u hu α
  obtain ⟨c,hc,e⟩ := W.exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho x
  change ‖ιₚ (jet ℂ (MvPolynomial.monomial α 1) (W.jetSeriesPi _ (W.finHeisenbergOp x _)))‖ ≤ 1
  have hc₁ : ‖ιₚ c‖ = 1 := (ιₚ.isOfFinOrder hc).norm_eq_one
  rw [e, _root_.smul_apply, map_smul, map_smul, smul_eq_mul, map_mul, norm_mul, hc₁, one_mul]
  exact bound

/-- The endpoint polynomial inequality at the same integer and marked adjoint as
the translated physical derivatives. The coefficient ring is the consumer’s embValRing. -/
theorem norm_jet_rescale_of_markedDerivatives {t : P.Φ s → ℂ} {D : ℕ}
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {V : Space (P.E s) n ε} [V.IsStd]
    {δ : 𝓞 P.F} (hbound : IntegralMarkedTranslateDerivatives (p := p) V t (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) D)
    {f : 𝒮 V} (hf : f ∈ standardData (p := p) V (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ))
    (Q : MvPolynomial (P.Φ s × n) embValRing) :
    ‖jet ℂ_[p] (Q.map (ιₚ.comp embValRing.subtype))
      (rescale (fun _ : P.Φ s × n ↦ (D : ℂ_[p]))
        ((V.jetSeriesPi (fun τ ↦ Φ τ (star (algebraMap P.F (P.E s) (δ : P.F))) *
          t τ) f).map ιₚ))‖ ≤ 1 := by
  let δ' := algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ
  have hcoe : (δ' : P.E s) = algebraMap P.F (P.E s) (δ : P.F) := by
    simp only [δ', RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
  have ht : markedDerivativeScale t δ' D =
      fun τ ↦ (D : ℂ) * (Φ τ (star (algebraMap P.F (P.E s) (δ : P.F))) * t τ) := by
    ext τ
    simp only [markedDerivativeScale, hcoe, mul_assoc]
  have h := crudeJetIntegralityAtPlace V
    hbound hf
    (u := 1) (by simp) (φ := ιₚ.comp embValRing.subtype) (fun a ↦ a.property) Q
  change ‖jet _ _ (rescale 1 ((V.jetSeriesPi (markedDerivativeScale t δ' D) f).map ιₚ))‖ ≤ 1 at h
  simpa only [rescale_one, RingHom.id_apply, ht, V.jetSeriesPi_mul_eq_rescale, map_rescale,
    Function.comp_def, map_natCast] using h


open MarkedFrame

/-- Multiplying the translating level by an integral element which is a unit
above p preserves the lattice of permitted translates; its marked adjoint
contracts every tested jet. The clearing integer stays fixed. -/
theorem integralMarkedTranslateDerivatives_mul_localUnit
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε)
    {t : P.Φ s → ℂ} {D : ℕ} {δ u : 𝓞 (P.E s)} (hu : IsCoprime (p : 𝓞 (P.E s)) u)
    (hδ : IntegralMarkedTranslateDerivatives (p := p) V t δ D) :
    IntegralMarkedTranslateDerivatives (p := p) V t (u * δ) D := by
  intro x hx α
  have hlat : x ∈ integralAfter δ (fun w ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal) := by
    intro i w hw
    have hv : w.valuation (P.E s) (algebraMap (𝓞 (P.E s)) (P.E s) u) = 1 :=
      w.valuation_eq_one_iff_notMem.mpr (w.isPrime.notMem_of_isCoprime_of_mem hu hw)
    simpa [map_mul, mul_assoc, hv, RingOfIntegers.coe_eq_algebraMap] using hx i w hw
  have ht : markedDerivativeScale t (u * δ) D =
      fun τ ↦ Φ τ (star (u : P.E s)) * markedDerivativeScale t δ D τ := by
    funext τ
    simp [markedDerivativeScale, mul_comm, mul_left_comm]
  have hs := hδ x hlat α
  rw [ht, V.jetSeriesPi_mul_eq_rescale, jet_monomial, one_mul, coeff_rescale, mul_left_comm,
    map_mul, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
  · simpa only [jet_monomial, one_mul] using hs
  rw [Finsupp.prod, map_prod, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun z _ ↦ by
    rw [map_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_ringOfIntegers_le (ιₚ.comp (Φ z.1)) (star u))

/-- Geometric inputs at one reading and level for the native marked endpoint.
The second case uses a representative of the level up to a local unit. -/
def _root_.ERH.ThetaModel.HasMarkedEndpointSections (M : ERH.ThetaModel P s)
    (δ : 𝓞 (P.E s)) : Prop :=
  (¬ p ∣ P.q₁ s ∧ p ≠ P.d ∧ p.Coprime (Ideal.span {δ}).absNorm ∧
    ∃ C₀ : ERH.VacuumDescent.CubicalFibreModel (AlgebraicGeometry.Spec (CommRingCat.of (𝓞 M.K))),
      Nonempty (ERH.VacuumDescent.OrdinaryFrameChart C₀ (M.U.map (ιₚ.comp M.K.val.toRingHom))
        (fun j ↦ (M.X j).map (ιₚ.comp M.K.val.toRingHom)))) ∨
  ∃ (u η : 𝓞 (P.E s)), δ = u * η ∧ IsCoprime (p : 𝓞 (P.E s)) u ∧
    ∃ (frame : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ)
      (A : SmoothChart p (P.Φ s × Unit)),
      Nonempty (Comparisons P s p (fun z : P.Φ s × Unit ↦ Φ z.1) frame) ∧
      HasSmoothMarkedTranslates (stdSpace (P.E s) Unit) M.s_upper η frame A

/-- At an inert unramified prime, each nonzero integral level is a rational
prime power times an element invertible above that prime. The equality takes
place in the ring of integers of the original field. -/
theorem exists_localUnit_mul_primePower {K : Type} [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] (hI : (Ideal.span {(p : 𝓞 K)}).IsMaximal)
    (δ : 𝓞 K) (hδ : δ ≠ 0) :
    ∃ (n : ℕ) (u : 𝓞 K), δ = u * (p : 𝓞 K) ^ n ∧ IsCoprime (p : 𝓞 K) u := by
  let I := Ideal.span {(p : 𝓞 K)}
  have hp' : Prime (p : 𝓞 K) := (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.out.ne_zero)).mp hI.isPrime
  obtain ⟨n,u,hu,e⟩ := WfDvdMonoid.max_power_factor hδ hp'.irreducible
  refine ⟨n,u,e.trans (mul_comm _ _), ?_⟩
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra h
  have eq := hI.eq_of_le h le_sup_left
  exact hu (Ideal.mem_span_singleton.mp <|
    eq ▸ (le_sup_right : Ideal.span {u} ≤ I ⊔ Ideal.span {u}) (Ideal.subset_span (by simp)))

open AlgebraicGeometry CategoryTheory in
/-- Physical multiplication-by-N models supply the actual endpoint charts
also at readings dividing N, and for CM levels differing locally from N by a
unit. Only the unshifted section of the cleared line is used. -/
theorem _root_.ERH.ThetaModel.hasMarkedEndpointSections_of_cleared_models
    (M : ERH.ThetaModel P s) {δ u : 𝓞 (P.E s)} {N : ℕ}
    (e : δ = u * N) (hu : IsCoprime (p : 𝓞 (P.E s)) u) (hN : N ≠ 0)
    {O κ : Type} [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    (U : Uniformisation A (P.Φ s × Unit → ℂ)) {L : LineBundle A.left κ}
    (hΛ : U.lattice = realLattice (P.E s) Unit) (hpar : L.picClass.ParallelogramLaw)
    {f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ}
    (G : Comparisons P s p (fun z : P.Φ s × Unit ↦ Φ z.1) f)
    {ι Y : ℕ → Type} [∀ q, Fintype (Y q)]
    (hmodels : ∀ m, p.Coprime m → ∃ b, p.Coprime b ∧
      Nonempty (ClearedThetaChart (stdSpace (P.E s) Unit) (P.intVacuum (stdSpace (P.E s) Unit))
        U L (b * m * N) M.s_upper f (ι (b * m * N)) (Y (b * m * N)))) :
    M.HasMarkedEndpointSections (p := p) δ :=
  Or.inr ⟨u,N,e,hu,f,SmoothChart.maximal p _,⟨G⟩,
    hasSmoothMarkedTranslates_of_cleared_models _ U hΛ hpar hN hmodels⟩

/-- At an inert prime of the primitive CM field, integral models at the
ordinary integer powers of p cover every nonzero CM level, even when the
reading divides its norm. The stage above the primitive field may split. -/
theorem _root_.ERH.ThetaModel.hasMarkedEndpointSections_of_inert
    (M : ERH.ThetaModel P s) (hpF : (Ideal.span {(p : 𝓞 P.F)}).IsMaximal)
    (δ : 𝓞 P.F) (hδ : δ ≠ 0)
    (hpow : ∀ n : ℕ, ∃ (f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ)
      (A : SmoothChart p (P.Φ s × Unit)),
      Nonempty (Comparisons P s p (fun z : P.Φ s × Unit ↦ Φ z.1) f) ∧
      HasSmoothMarkedTranslates (stdSpace (P.E s) Unit) M.s_upper ((p : 𝓞 (P.E s)) ^ n) f A) :
    M.HasMarkedEndpointSections (p := p) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) := by
  obtain ⟨n,u,e,hu⟩ := exists_localUnit_mul_primePower p hpF δ hδ
  let ι := algebraMap (𝓞 P.F) (𝓞 (P.E s))
  obtain ⟨f,A,G,hsec⟩ := hpow n
  refine Or.inr ⟨ι u, (p : 𝓞 (P.E s)) ^ n, ?_, ?_, f,A,G,hsec⟩
  · simpa only [map_mul, map_pow, map_natCast] using congrArg ι e
  · simpa only [map_natCast] using hu.map ι

open AlgebraicGeometry CategoryTheory in
/-- At any reading, one centered presentation supplies all levels equal
to an integer times a semilocal unit, including integers divisible by p. -/
theorem _root_.ERH.ThetaModel.hasMarkedEndpointSections_of_pointedChart
    (M : ERH.ThetaModel P s)
    {O κ ι Y : Type} [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (P.Φ s × Unit → ℂ)} {L : LineBundle A.left κ} {q : ℕ} [Fintype Y]
    {f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ}
    (C : ClearedThetaChart (stdSpace (P.E s) Unit) (P.intVacuum (stdSpace (P.E s) Unit))
      U L q M.s_upper f ι Y)
    (hc : CenteredAtIdentity C.point.complexPoint) (hi : CenteredAtIdentity C.point.integralPoint)
    (hΛ : U.lattice = realLattice (P.E s) Unit) (hpar : L.picClass.ParallelogramLaw)
    (hq : p.Coprime q) (G : Comparisons P s p (fun z : P.Φ s × Unit ↦ Φ z.1) f)
    {N : ℕ} (hN : N ≠ 0) {u : 𝓞 (P.E s)} (hu : IsCoprime (p : 𝓞 (P.E s)) u) :
    M.HasMarkedEndpointSections (p := p) (u * N) :=
  Or.inr ⟨u,N,rfl,hu,f,SmoothChart.maximal p _,⟨G⟩,
    hasSmoothMarkedTranslates_of_one_level _ C hc hi hΛ hpar hq hN⟩

open AlgebraicGeometry CategoryTheory in
/-- On a primitive CM field with p inert, one centered presentation of the
rank-one physical vacuum and its frame comparisons supply every nonzero CM
level at this reading, without imposing any coprimality on that level. -/
theorem _root_.ERH.ThetaModel.hasMarkedEndpointSections_of_inertPointedChart
    (M : ERH.ThetaModel P s) (hpF : (Ideal.span {(p : 𝓞 P.F)}).IsMaximal)
    {O κ ι Y : Type} [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (P.Φ s × Unit → ℂ)} {L : LineBundle A.left κ} {q : ℕ} [Fintype Y]
    {f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ}
    (C : ClearedThetaChart (stdSpace (P.E s) Unit) (P.intVacuum (stdSpace (P.E s) Unit))
      U L q M.s_upper f ι Y)
    (hc : CenteredAtIdentity C.point.complexPoint) (hi : CenteredAtIdentity C.point.integralPoint)
    (hΛ : U.lattice = realLattice (P.E s) Unit) (hpar : L.picClass.ParallelogramLaw)
    (hq : p.Coprime q) (G : Comparisons P s p (fun z : P.Φ s × Unit ↦ Φ z.1) f)
    (δ : 𝓞 P.F) (hδ : δ ≠ 0) :
    M.HasMarkedEndpointSections (p := p) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) := by
  apply M.hasMarkedEndpointSections_of_inert hpF δ hδ
  intro n
  refine ⟨f,SmoothChart.maximal p _,⟨G⟩,?_⟩
  simpa only [Nat.cast_pow] using hasSmoothMarkedTranslates_of_one_level _ C hc hi hΛ hpar hq
    (pow_ne_zero n (Fact.out : p.Prime).ne_zero)

/-- The native integer polynomial bound demanded by the marked endpoint on an
arbitrary integral level. At a good ordinary prime-to-level reading the cubical
chart suffices. At other readings one uses the comparisons on the frame and
the smooth coordinates of its sections, after discarding a semilocal unit. -/
theorem norm_jet_rescale_markedDiscrClearer_of_physicalSections
    (M : ERH.ThetaModel P s) (ha : ‖ιₚ (P.vacuumScale s / M.a)‖ ≤ 1)
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {V : Space (P.E s) n ε} [V.IsStd]
    {δ : 𝓞 P.F}
    (geom : M.HasMarkedEndpointSections (p := p) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ))
    {f : 𝒮 V} (hf : f ∈ standardData (p := p) V (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ))
    (Q : MvPolynomial (P.Φ s × n) embValRing) :
    ‖jet ℂ_[p] (Q.map (ιₚ.comp embValRing.subtype))
      (rescale (fun _ : P.Φ s × n ↦ (P.markedDiscrClearer : ℂ_[p]))
        ((V.jetSeriesPi (fun τ ↦ Φ τ (star (algebraMap P.F (P.E s) (δ : P.F))) *
          M.s_upper τ) f).map ιₚ))‖ ≤ 1 := by
  apply norm_jet_rescale_of_markedDerivatives _ hf Q
  rcases geom with ⟨hq,hd,hδ,_,⟨A⟩⟩ | ⟨u,η,heq,hu,frame,A,⟨G⟩,hsec⟩
  · exact integralMarkedTranslateDerivatives_of_ordinaryFrameChart M A ha hq hd _ hδ V _
  · rw [heq]
    apply integralMarkedTranslateDerivatives_of_rankOne V
    exact integralMarkedTranslateDerivatives_mul_localUnit _ hu
      (integralMarkedTranslateDerivatives_of_comparisons _ G A hsec)

/-- The family of polynomial estimates that occupies the sole integrality field
of the marked endpoint. Its profile, integer, coefficient ring and order of
arguments match the endpoint caller. The unit normalization follows from the
integral vacuum and the primitive readings on these same physical models. -/
theorem _root_.ERH.ThetaModel.norm_jet_rescale_markedDiscrClearer
    (M : ∀ s : ℕ, ERH.ThetaModel P s) (hv : P.HasIntegralVacuum)
    (hprim : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (M s).F_vac 0)‖ = 1)
    (hgeo : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p] (δ : 𝓞 P.F), δ ≠ 0 →
      (M s).HasMarkedEndpointSections (p := p) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ))
    {s : ℕ} {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space (P.E s) n ε} [V.IsStd] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {δ : 𝓞 P.F} (hδ : δ ≠ 0)
    {f : 𝒮 V} (hf : f ∈ standardData (p := p) V (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ))
    (Q : MvPolynomial (P.Φ s × n) embValRing) :
    ‖jet ℂ_[p] (Q.map (ιₚ.comp embValRing.subtype))
      (rescale (fun _ : P.Φ s × n ↦ (P.markedDiscrClearer : ℂ_[p]))
        ((V.jetSeriesPi (fun τ ↦ Φ τ (star (algebraMap P.F (P.E s) (δ : P.F))) *
          (ERH.ThetaModel.sourceProfile M).val s τ) f).map ιₚ))‖ ≤ 1 :=
  norm_jet_rescale_markedDiscrClearer_of_physicalSections (M s)
    (ERH.norm_vacuumScale_div_thetaModel_a_eq_one P (M s) hv (hprim s p)).le
    (hgeo s p δ hδ) hf Q

end Parameters
end New
