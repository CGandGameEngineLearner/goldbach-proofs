import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.ArithmeticCondition

open MvPolynomial
noncomputable section
namespace Arithmetic.WittCoordinateVanishing

variable {σ φ K : Type} [Field K] (f : φ ↪ σ)

abbrev FractionRingSubalgebraOpensCarrier (f : φ ↪ σ) (K : Type) [Field K] : Type :=
  FractionRing (MvPolynomial {s : σ // s ∉ Set.range f} K)

def mvPolynomialInProof_215 : MvPolynomial σ K →ₐ[K] MvPolynomial φ (FractionRingSubalgebraOpensCarrier f K) :=
  open Classical in aeval fun s => if h : s ∈ Set.range f then X (Classical.choose h)
    else C (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) _ (X ⟨s, h⟩))

theorem mvPolynomialInProof_597 (v : φ) : mvPolynomialInProof_215 f (K := K) (X (f v)) = X v := by
  have h : f v ∈ Set.range f := ⟨v, rfl⟩
  rw [mvPolynomialInProof_215, aeval_X, dite_eq_left h]
  exact congrArg X (f.injective (Classical.choose_spec h))

private theorem mvPolynomialInProof_570 {s : σ} (h : s ∉ Set.range f) :
    mvPolynomialInProof_215 f (K := K) (X s) = C (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) _ (X ⟨s, h⟩)) := by
  rw [mvPolynomialInProof_215, aeval_X, dite_eq_right h]

private theorem algebraMapIdentity_196 (r : K) :
    algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (FractionRingSubalgebraOpensCarrier f K) (C r) =
      algebraMap K (FractionRingSubalgebraOpensCarrier f K) r := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial {s : σ // s ∉ Set.range f} K) (FractionRingSubalgebraOpensCarrier f K),
    MvPolynomial.algebraMap_eq]

private def mvPolynomialRange :
    MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial {s : σ // s ∉ Set.range f} K) :=
  open Classical in aeval fun s => if h : s ∈ Set.range f then X (Classical.choose h) else C (X ⟨s, h⟩)

private def mvPolynomialRange_2 :
    MvPolynomial φ (MvPolynomial {s : σ // s ∉ Set.range f} K) →+* MvPolynomial σ K :=
  eval₂Hom (rename Subtype.val).toRingHom fun v => X (f v)

private theorem pIdentity_43 (p : MvPolynomial σ K) : mvPolynomialRange_2 f (mvPolynomialRange f p) = p := by
  have key : (mvPolynomialRange_2 f).comp (mvPolynomialRange f (K := K)).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mvPolynomialRange, mvPolynomialRange_2, MvPolynomial.algebraMap_eq]
    · intro s
      by_cases h : s ∈ Set.range f
      · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          mvPolynomialRange, aeval_X, dite_eq_left h, mvPolynomialRange_2, eval₂Hom_X', RingHom.id_apply]
        exact congrArg X (Classical.choose_spec h)
      · simp [mvPolynomialRange, aeval_X, dite_eq_right h, mvPolynomialRange_2]
  exact DFunLike.congr_fun key p

private theorem mvPolynomialIdentity_222 (p : MvPolynomial σ K) :
    mvPolynomialInProof_215 f p = MvPolynomial.map (algebraMap _ (FractionRingSubalgebraOpensCarrier f K)) (mvPolynomialRange f p) := by
  have key : (mvPolynomialInProof_215 f (K := K)).toRingHom =
      (MvPolynomial.map (algebraMap _ (FractionRingSubalgebraOpensCarrier f K))).comp (mvPolynomialRange f (K := K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [MvPolynomial.algebraMap_eq, algebraMapIdentity_196]
    · intro s
      by_cases h : s ∈ Set.range f
      · simp [mvPolynomialInProof_215, mvPolynomialRange, aeval_X, dite_eq_left h]
      · simp [mvPolynomialInProof_215, mvPolynomialRange, aeval_X, dite_eq_right h]
  exact DFunLike.congr_fun key p

theorem injectiveMvPolynomial_4 : Function.Injective (mvPolynomialInProof_215 f (K := K)) := by
  intro p q h
  rw [mvPolynomialIdentity_222, mvPolynomialIdentity_222] at h
  have h' := MvPolynomial.map_injective _
    (IsFractionRing.injective (MvPolynomial {s : σ // s ∉ Set.range f} K) (FractionRingSubalgebraOpensCarrier f K)) h
  rw [← pIdentity_43 f p, ← pIdentity_43 f q, h']

private theorem mvPolynomialEqAlgebraMap_19 (q : MvPolynomial {s : σ // s ∉ Set.range f} K) :
    mvPolynomialInProof_215 f (rename Subtype.val q) = C (algebraMap _ (FractionRingSubalgebraOpensCarrier f K) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialInProof_215, MvPolynomial.algebraMap_eq, algebraMapIdentity_196]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, hp, rename_X, mvPolynomialInProof_570 f s.2]

theorem isUnitMvPolynomial {R : MvPolynomial σ K} (hR : R ≠ 0) (hs : R ∈ supported K (Set.range f)ᶜ) :
    IsUnit (mvPolynomialInProof_215 f R) := by
  rw [supported_eq_range_rename] at hs
  obtain ⟨q, rfl⟩ : ∃ q : MvPolynomial {s : σ // s ∉ Set.range f} K, rename Subtype.val q = R :=
    (AlgHom.mem_range _).mp hs
  have hq : q ≠ 0 := by
    rintro rfl
    exact hR (map_zero _)
  have h0 : algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (FractionRingSubalgebraOpensCarrier f K) q ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (FractionRingSubalgebraOpensCarrier f K))]
    exact (IsFractionRing.injective _ _).ne hq
  rw [mvPolynomialEqAlgebraMap_19 f q]
  exact (isUnit_iff_ne_zero.mpr h0).map C

def mvPolynomialInProof_316 (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) :
    MvPolynomial φ (FractionRingSubalgebraOpensCarrier f K) →ₐ[FractionRingSubalgebraOpensCarrier f K] MvPolynomial φ (MvPolynomial φ (FractionRingSubalgebraOpensCarrier f K)) :=
  aeval fun v => MvPolynomial.map (mvPolynomialInProof_215 f (K := K)).toRingHom (τ (X (f v)))

theorem mvPolynomialIdentity_90 (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (hτ : ∀ v ∉ Set.range f, τ (X v) = C (X v)) (Q : MvPolynomial σ K) :
    mvPolynomialInProof_316 f τ (mvPolynomialInProof_215 f Q) = MvPolynomial.map (mvPolynomialInProof_215 f (K := K)).toRingHom (τ Q) := by
  have key : (mvPolynomialInProof_316 f τ).toRingHom.comp (mvPolynomialInProof_215 f (K := K)).toRingHom =
      (MvPolynomial.map (mvPolynomialInProof_215 f (K := K)).toRingHom).comp τ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hr : (C r : MvPolynomial σ K) = algebraMap K _ r := rfl
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hr,
        AlgHom.commutes]
      simp [MvPolynomial.algebraMap_eq, mvPolynomialInProof_316, mvPolynomialInProof_215]
    · intro s
      by_cases h : s ∈ Set.range f
      · obtain ⟨v, rfl⟩ := h
        simp [mvPolynomialInProof_597, mvPolynomialInProof_316]
      · simp [mvPolynomialInProof_570 f h, mvPolynomialInProof_316, hτ s h, MvPolynomial.algebraMap_eq]
  exact DFunLike.congr_fun key Q

def mvPolynomialPolynomial_9 : MvPolynomial φ (Polynomial (MvPolynomial σ K)) →+* MvPolynomial φ (Polynomial (MvPolynomial φ (FractionRingSubalgebraOpensCarrier f K))) :=
  MvPolynomial.map (Polynomial.mapRingHom (mvPolynomialInProof_215 f (K := K)).toRingHom)

private theorem polynomialIdentity_103 {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (b : Polynomial B) :
    ∃ d ∈ D.map (Polynomial.C : A →+* Polynomial A), ∃ a,
      Polynomial.mapRingHom g a = Polynomial.mapRingHom g d * b := by
  induction b using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | monomial n c =>
    obtain ⟨d, hd, a, ha⟩ := h c
    refine ⟨Polynomial.C d, ⟨d, hd, rfl⟩, Polynomial.monomial n a, ?_⟩
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.map_C, ha,
      Polynomial.C_mul_monomial]

private theorem mvPolynomialIdentity_232 {ι A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (b : MvPolynomial ι B) :
    ∃ d ∈ D.map (C : A →+* MvPolynomial ι A), ∃ a, MvPolynomial.map g a = MvPolynomial.map g d * b := by
  induction b using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | monomial u c =>
    obtain ⟨d, hd, a, ha⟩ := h c
    refine ⟨C d, ⟨d, hd, rfl⟩, monomial u a, ?_⟩
    simp only [MvPolynomial.map_monomial, MvPolynomial.map_C, ha, C_mul_monomial]

private theorem idealEqMul {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (G : Set A) {y : B}
    (hy : y ∈ Ideal.span (g '' G)) : ∃ d ∈ D, ∃ x ∈ Ideal.span G, g x = g d * y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨1, D.one_mem, x, Ideal.subset_span hx, by simp⟩
  | zero => exact ⟨1, D.one_mem, 0, Ideal.zero_mem _, by simp⟩
  | add y₁ y₂ _ _ h₁ h₂ =>
    obtain ⟨d₁, hd₁, x₁, hx₁, e₁⟩ := h₁
    obtain ⟨d₂, hd₂, x₂, hx₂, e₂⟩ := h₂
    refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, d₂ * x₁ + d₁ * x₂,
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx₁) (Ideal.mul_mem_left _ _ hx₂), ?_⟩
    simp only [map_add, map_mul, e₁, e₂]
    ring
  | smul c y _ hy' =>
    obtain ⟨d₁, hd₁, x₁, e₁⟩ := h c
    obtain ⟨d₂, hd₂, x₂, hx₂, e₂⟩ := hy'
    refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, x₁ * x₂, Ideal.mul_mem_left _ _ hx₂, ?_⟩
    simp only [map_mul, e₁, e₂, smul_eq_mul]
    ring

private abbrev submonoidMvPolynomial_2 (f : φ ↪ σ) (K : Type) [Field K] : Submonoid (MvPolynomial σ K) :=
  (nonZeroDivisors (MvPolynomial {s : σ // s ∉ Set.range f} K)).map (rename Subtype.val)

private theorem existsMvPolynomial_15 (y : MvPolynomial φ (FractionRingSubalgebraOpensCarrier f K)) :
    ∃ d ∈ submonoidMvPolynomial_2 f K, ∃ x, (mvPolynomialInProof_215 f (K := K)).toRingHom x = (mvPolynomialInProof_215 f (K := K)).toRingHom d * y := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  induction y using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨n, d⟩, e⟩ := IsLocalization.surj (R := MvPolynomial {s : σ // s ∉ Set.range f} K)
      (nonZeroDivisors (MvPolynomial {s : σ // s ∉ Set.range f} K)) a
    refine ⟨rename Subtype.val (d : MvPolynomial {s : σ // s ∉ Set.range f} K), ⟨d, d.2, rfl⟩,
      rename Subtype.val n, ?_⟩
    rw [mvPolynomialEqAlgebraMap_19, mvPolynomialEqAlgebraMap_19, ← e, map_mul, mul_comm]
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | mul_X p v hp =>
    obtain ⟨d, hd, a, ha⟩ := hp
    exact ⟨d, hd, a * X (f v), by rw [map_mul, ha, mvPolynomialInProof_597, mul_assoc]⟩

theorem leadingCoeffDistinct (G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))))
    (p : Polynomial (MvPolynomial φ (FractionRingSubalgebraOpensCarrier f K))) (hp : p.Monic)
    (hmem : (C p : MvPolynomial φ (Polynomial (MvPolynomial φ (FractionRingSubalgebraOpensCarrier f K)))) ∈ Ideal.span (mvPolynomialPolynomial_9 f '' G)) :
    ∃ M : Polynomial (MvPolynomial σ K), M.leadingCoeff ≠ 0 ∧ M.leadingCoeff ∈ supported K (Set.range f)ᶜ ∧
      (C M : MvPolynomial φ (Polynomial (MvPolynomial σ K))) ∈ Ideal.span G := by
  obtain ⟨d, hd, x, hx, e⟩ := idealEqMul (mvPolynomialPolynomial_9 f) _
    (mvPolynomialIdentity_232 _ _ (polynomialIdentity_103 _ _ (existsMvPolynomial_15 f))) G hmem
  obtain ⟨d₁, ⟨d₀, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩ := hd
  set t := mvPolynomialInProof_215 f (K := K) (rename Subtype.val q)
  have hlift : ∀ M : Polynomial (MvPolynomial σ K),
      mvPolynomialPolynomial_9 f (C M) = C (M.map (mvPolynomialInProof_215 f (K := K)).toRingHom) := by
    intro M
    simp [mvPolynomialPolynomial_9]
  have hd : mvPolynomialPolynomial_9 f (C (Polynomial.C (rename Subtype.val q))) = C (Polynomial.C t) := by
    rw [hlift, Polynomial.map_C]
    rfl
  rw [hd, ← map_mul] at e
  set M := x.coeff 0
  have hAevalEqRange : x = C M := by
    apply MvPolynomial.map_injective (Polynomial.mapRingHom (mvPolynomialInProof_215 f (K := K)).toRingHom)
      (Polynomial.map_injective _ (injectiveMvPolynomial_4 f))
    change mvPolynomialPolynomial_9 f x = mvPolynomialPolynomial_9 f (C M)
    rw [hlift, e]
    congr 1
    have h0 := congrArg (fun y => y.coeff 0) e
    simp only [mvPolynomialPolynomial_9, MvPolynomial.coeff_map] at h0
    simp at h0
    exact h0.symm
  have hToRingHomEqPolynomial : M.map (mvPolynomialInProof_215 f (K := K)).toRingHom = Polynomial.C t * p := by
    have := e
    rw [hAevalEqRange, hlift] at this
    exact C_injective _ _ this
  have hlc : M.leadingCoeff = rename Subtype.val q := by
    apply injectiveMvPolynomial_4 f
    have h1 := Polynomial.leadingCoeff_map_of_injective (injectiveMvPolynomial_4 f (K := K)) M
    rw [hToRingHomEqPolynomial, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hp.leadingCoeff, mul_one] at h1
    exact h1.symm
  refine ⟨M, ?_, ?_, hAevalEqRange ▸ hx⟩
  · rw [hlc]
    exact fun h0 => nonZeroDivisors.ne_zero hq
      (rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm))
  · rw [hlc, supported_eq_range_rename]
    exact (AlgHom.mem_range _).mpr ⟨q, rfl⟩

end Arithmetic.WittCoordinateVanishing
