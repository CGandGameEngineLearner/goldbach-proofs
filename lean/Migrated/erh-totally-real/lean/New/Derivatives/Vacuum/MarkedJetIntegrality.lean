import New.Derivatives.Vacuum.Divisibility

/-! # Crude integrality at the marked tangent scales

The coefficient input is equation (3) of erh-23's translated-section theorem,
on single translates of the chosen integral vacuum. It includes the multi-index
factorial. The adjoint of the translating denominator is evaluated separately at
each CM embedding. A local change of variables takes place after reading this
marked series and may have coefficients in the whole valuation ring of ℂ_p.
-/

noncomputable section

namespace New

open MvPowerSeries

/-- Local differential equations for a translated section in a scaled marked chart.
The smooth factor belongs to a differential ring with integral values at the origin.
Only the Hessians of the frame are required to belong to that ring. -/
structure IntegralFrameFactorization {p : ℕ} [Fact p.Prime] {X : Type}
    (F : MvPowerSeries X ℂ_[p]) where
  smooth : Subring (MvPowerSeries X ℂ_[p])
  eval_integral : ∀ H ∈ smooth, ‖constantCoeff H‖ ≤ 1
  deriv_mem : ∀ H ∈ smooth, ∀ i, pderiv i H ∈ smooth
  frame : MvPowerSeries X ℂ_[p]
  factor : MvPowerSeries X ℂ_[p]
  logGradient : X → MvPowerSeries X ℂ_[p]
  factor_mem : factor ∈ smooth
  eq_mul : F = frame * factor
  frame_integral : ‖constantCoeff frame‖ ≤ 1
  gradient_integral : ∀ i, ‖constantCoeff (logGradient i)‖ ≤ 1
  frame_deriv : ∀ i, pderiv i frame = frame * logGradient i
  hessian_mem : ∀ i j, pderiv j (logGradient i) ∈ smooth

/-- The frame equation and the cleared log Hessians imply integral derivatives in
every order by the product rule, including at 2. The section may vanish at the origin. -/
theorem IntegralFrameFactorization.norm_jet_le_one {p : ℕ} [Fact p.Prime] {X : Type}
    {F : MvPowerSeries X ℂ_[p]} (A : IntegralFrameFactorization F)
    {R : Type} [CommRing R] {φ : R →+* ℂ_[p]} (hφ : ∀ a, ‖φ a‖ ≤ 1)
    (Q : MvPolynomial X R) : ‖jet ℂ_[p] (Q.map φ) F‖ ≤ 1 := by
  let G : Set (MvPowerSeries X ℂ_[p]) :=
    (A.smooth : Set _) ∪ ({A.frame} ∪ Set.range A.logGradient)
  let T := Subring.closure G
  have hs {H} (h : H ∈ A.smooth) : H ∈ T := Subring.subset_closure (.inl h)
  have hf : A.frame ∈ T := Subring.subset_closure (.inr (.inl rfl))
  have hg (i) : A.logGradient i ∈ T := Subring.subset_closure (.inr (.inr ⟨i, rfl⟩))
  have hc : T ≤ (valRingCp p).comap constantCoeff := by
    apply Subring.closure_le.mpr
    rintro H (h | h | ⟨i, rfl⟩)
    · exact A.eval_integral H h
    · obtain rfl : H = A.frame := h
      exact A.frame_integral
    · exact A.gradient_integral i
  have hd (H) (hH : H ∈ T) (i : X) : pderiv i H ∈ T := by
    induction hH using Subring.closure_induction with
    | mem H h =>
      rcases h with h | h | ⟨j, rfl⟩
      · exact hs (A.deriv_mem H h i)
      · obtain rfl : H = A.frame := h
        rw [A.frame_deriv]
        exact T.mul_mem hf (hg i)
      · exact hs (A.hessian_mem j i)
    | zero => simp
    | one => simp
    | add _ _ _ _ h h' => simpa only [map_add] using T.add_mem h h'
    | neg _ _ h => simpa only [map_neg] using T.neg_mem h
    | mul H H' hH hH' h h' =>
      rw [Derivation.leibniz]
      exact T.add_mem (T.mul_mem hH h') (T.mul_mem hH' h)
  exact norm_jet_le_one_of_pderiv_mem (fun _ h ↦ hc h) hd hφ Q
    (A.eq_mul.symm ▸ T.mul_mem hf (hs A.factor_mem))

end New

namespace New.Parameters

open NumberField MvPowerSeries

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
  {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε)

/-- Embedding-by-embedding adjoint pullback in the marked tangent directions. -/
def markedDerivativeScale (t : P.Φ s → ℂ) (δ : 𝓞 (P.E s)) (D : ℕ) (τ : P.Φ s) : ℂ :=
  D * Φ τ (star (δ : P.E s)) * t τ

/-- The monomial derivative estimate (3) on a single translated section, in the
native coordinates with the adjoint and the derivative integer already included. -/
def IntegralMarkedTranslateDerivatives (t : P.Φ s → ℂ) (δ : 𝓞 (P.E s)) (D : ℕ) : Prop :=
  ∀ x ∈ integralAfter δ (fun w ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal),
    ∀ α : P.Φ s × n →₀ ℕ,
      ‖ιₚ (jet ℂ (MvPolynomial.monomial α 1)
        (V.jetSeriesPi (markedDerivativeScale t δ D) (V.finHeisenbergOp x (intVacuum V))))‖ ≤ 1

/-- The translated-section factorization in (2), with its cleared log Hessians,
supplies the monomial estimate (3) on precisely the generators of standard data. -/
theorem integralMarkedTranslateDerivatives_of_frame {t : P.Φ s → ℂ} {δ : 𝓞 (P.E s)} {D : ℕ}
    (hframe : ∀ x ∈ integralAfter δ (fun w ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal),
      Nonempty (IntegralFrameFactorization
        ((V.jetSeriesPi (markedDerivativeScale t δ D) (V.finHeisenbergOp x (intVacuum V))).map ιₚ))) :
    IntegralMarkedTranslateDerivatives (p := p) V t δ D := by
  intro x hx α
  obtain ⟨A⟩ := hframe x hx
  rw [New.map_jet, MvPolynomial.map_monomial, map_one]
  simpa only [MvPolynomial.map_monomial, map_one] using
    A.norm_jet_le_one (φ := (valRingCp p).subtype) (fun a ↦ a.property)
      (MvPolynomial.monomial α 1)

/-- An integral polynomial differential symbol on the full standard module at a finite
reading has integral value after any placewise integral contraction. This includes the
inverse-unit change of axes in A1.1 and the degree-zero vacuum reading. -/
theorem crudeJetIntegralityAtPlace {t : P.Φ s → ℂ} {δ : 𝓞 (P.E s)} {D : ℕ}
    (hA1 : IntegralMarkedTranslateDerivatives (p := p) V t δ D)
    {f : 𝒮 V} (hf : f ∈ standardData (p := p) V δ)
    {u : P.Φ s → ℂ_[p]} (hu : ∀ τ, ‖u τ‖ ≤ 1)
    {R : Type} [CommRing R] {φ : R →+* ℂ_[p]} (hφ : ∀ a, ‖φ a‖ ≤ 1)
    (Q : MvPolynomial (P.Φ s × n) R) :
    ‖jet ℂ_[p] (Q.map φ) (((V.jetSeriesPi (markedDerivativeScale t δ D) f).map ιₚ).rescale
      (fun z : P.Φ s × n ↦ u z.1))‖ ≤ 1 := by
  classical
  let J := V.jetSeriesPi (markedDerivativeScale t δ D)
  have hmon (α : P.Φ s × n →₀ ℕ) :
      ‖ιₚ (jet ℂ (MvPolynomial.monomial α 1) (J f))‖ ≤ 1 := by
    let L := (jet ℂ (MvPolynomial.monomial α 1)).comp J
    change ‖ιₚ (L f)‖ ≤ 1
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨x, hx, rfl⟩ := hg
      exact hA1 x hx α
    | zero => simp
    | add g g' _ _ hg hg' =>
      rw [map_add, map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hg hg')
    | smul c g _ hg =>
      change ‖ιₚ (L ((c : ℂ) • g))‖ ≤ 1
      rw [map_smul, smul_eq_mul, map_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) c.property).trans hg
  change ‖jet ℂ_[p] (Q.map φ) (((J f).map ιₚ).rescale _)‖ ≤ 1
  induction Q using MvPolynomial.induction_on' with
  | monomial α a =>
    have hbase := hmon α
    rw [New.map_jet, MvPolynomial.map_monomial, map_one, jet_monomial, one_mul] at hbase
    have hw : ‖α.prod (fun z j ↦ u z.1 ^ j)‖ ≤ 1 := by
      rw [Finsupp.prod, norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun z _ ↦
        (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) (hu z.1))
    rw [MvPolynomial.map_monomial, jet_monomial, coeff_rescale,
      show φ a * _ * (_ * _) = φ a * α.prod (fun z j ↦ u z.1 ^ j) *
        ((α.prod fun _ j ↦ (j.factorial : ℂ_[p])) * ((J f).map ιₚ).coeff α) by ring,
      norm_mul, norm_mul]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hbase).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hw).trans (hφ a))
  | add Q Q' hQ hQ' =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hQ hQ')

end New.Parameters
