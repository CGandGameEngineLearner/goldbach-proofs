import New.Derivatives.Vacuum.RelativeThetaUpper

/-!
# The Jacobian of the coordinate series of the tower

The coordinate series `T.towerCoord s t τ` of `RelativeThetaUpper.lean` have an invertible linear
part as soon as the coordinates `T.Y` of the host have one and the profile `t` vanishes nowhere:
this is the hypothesis `hJ` (field `hX_lin`) of `ERH.ThetaModel.ofPrimitiveOrdinaryCharts` for
these series. The last section gives the series over a number field and the caller
`ERH.ThetaModel.ofHostFrame`, whose arguments are the frame of the host, its integrality, the
ordinary charts and `level`.

The linear part of `towerCoord` at the place with index `(ρ₀, j₀)` in the variable `τ'` is
`J (ρ₀, row τ') * t τ' * conj (Φ τ' ζ) ^ j₀`, with `J` the linear part of `Y`. Every row of places
has `[P.E s : P.F]` elements with distinct values `Φ τ' ζ` (`card_row`), so a vector in the left
kernel gives, on each row, a polynomial of degree `< [P.E s : P.F]` with that many roots.
-/

open NumberField ComplexConjugate

noncomputable section

namespace New.Parameters

open MvPowerSeries Finset

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- The coefficient of a variable in a series at linear forms. -/
lemma coeff_single_subst_linearSeries {R X : Type} [Fintype R] [Fintype X] [DecidableEq X]
    (M : R → X → ℂ) (F : MvPowerSeries R ℂ) (x : X) :
    coeff (Finsupp.single x 1) (F.subst fun ρ : R ↦ linearSeries (M ρ)) =
      ∑ ρ : R, M ρ x * coeff (Finsupp.single ρ 1) F := by
  classical
  have h := jet_subst_linearSeries (M : Matrix R X ℂ) (MvPolynomial.X x) F
  have h_mon : linSubst (M : Matrix R X ℂ) (MvPolynomial.X x) =
      ∑ ρ : R, M ρ x • (MvPolynomial.X ρ : MvPolynomial R ℂ) := by
    simp [linSubst]
  rw [h_mon, map_sum, LinearMap.sum_apply] at h
  simp only [map_smul, LinearMap.smul_apply, MvPolynomial.X, jet_monomial, smul_eq_mul] at h
  simpa using h

section Rows

variable (P : Parameters k) (s : ℕ)

/-- The places of `P.E s` in a row are at most `[P.E s : P.F]`. -/
lemma card_row_le (ρ : InfinitePlace k) :
    (univ.filter fun τ : P.Φ s ↦ P.placeRow s τ = ρ).card ≤ Module.finrank P.F (P.E s) := by
  classical
  have hζ : IsPrimitiveRoot (P.ζ s) (P.q₁ s) := isPrimitiveRoot_zeta
  set m : Polynomial P.F := minpoly P.F (P.ζ s) with hm
  have hm_monic : m.Monic := minpoly.monic (IsIntegral.of_finite P.F (P.ζ s))
  have h_deg : m.natDegree = Module.finrank P.F (P.E s) := by
    rw [← hζ.powerBasis_dim P.F, PowerBasis.finrank]
  set q : Polynomial ℂ := m.map (P.hostEmb ρ) with hq
  have hq_ne : q ≠ 0 := (hm_monic.map (P.hostEmb ρ)).ne_zero
  have hq_deg : q.natDegree = Module.finrank P.F (P.E s) := by
    rw [hq, hm_monic.natDegree_map, h_deg]
  have h_root (τ : P.Φ s) (hτ : P.placeRow s τ = ρ) : Φ τ (P.ζ s) ∈ q.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot, hq,
      Polynomial.eval_map]
    have h_comp : P.hostEmb ρ = (Φ τ).comp (algebraMap P.F (P.E s)) :=
      RingHom.ext fun x ↦ by rw [RingHom.comp_apply, P.phi_algebraMap_F s τ x, hτ]
    rw [h_comp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  calc (univ.filter fun τ : P.Φ s ↦ P.placeRow s τ = ρ).card
      ≤ q.roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun τ ↦ Φ τ (P.ζ s))
          (fun τ hτ ↦ h_root τ (Finset.mem_filter.1 hτ).2) fun τ hτ σ hσ h ↦ ?_
        exact eq_of_phi_eq_of_isPrimitiveRoot hζ
          ((Finset.mem_filter.1 hτ).2.trans (Finset.mem_filter.1 hσ).2.symm) h
    _ ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := Polynomial.card_roots' q
    _ = Module.finrank P.F (P.E s) := hq_deg

/-- Every row of places of `P.E s` has exactly `[P.E s : P.F]` elements. -/
lemma card_row (ρ : InfinitePlace k) :
    (univ.filter fun τ : P.Φ s ↦ P.placeRow s τ = ρ).card = Module.finrank P.F (P.E s) := by
  classical
  have h_sum : ∑ ρ' : InfinitePlace k,
      (univ.filter fun τ : P.Φ s ↦ P.placeRow s τ = ρ').card =
      ∑ _ρ' : InfinitePlace k, Module.finrank P.F (P.E s) := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := P.placeRow s) (fun _ _ ↦ Finset.mem_univ _),
      Finset.card_univ, P.card_Phi_eq s, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact (Finset.sum_eq_sum_iff_of_le fun ρ' _ ↦ P.card_row_le s ρ').1 h_sum ρ (Finset.mem_univ ρ)

end Rows

section Jacobian

variable {P : Parameters k} {s : ℕ}

/-- The linear part of the coordinate series of the tower. -/
lemma coeff_single_towerCoord (T : ERH.HostTheta P) (t : P.Φ s → ℂ) (τ₀ τ' : P.Φ s) :
    coeff (Finsupp.single τ' 1) (T.towerCoord s t τ₀) =
      t τ' * conj (Φ τ' (P.ζ s)) ^ (P.towerIndex s τ₀).2.val *
        coeff (Finsupp.single (P.placeRow s τ') 1) (T.Y (P.towerIndex s τ₀).1) := by
  classical
  rw [ERH.HostTheta.towerCoord, coeff_single_subst_linearSeries]
  simp only [rowForm, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_pow]

/-- **The Jacobian of the coordinate series of the tower does not vanish** if the Jacobian of the
coordinates of the host does not vanish and the profile vanishes nowhere. -/
theorem det_linearPart_towerCoord_ne_zero (T : ERH.HostTheta P) (t : P.Φ s → ℂ)
    (ht : ∀ τ : P.Φ s, t τ ≠ 0)
    (hJ : (Matrix.of fun ρ ρ' : InfinitePlace k ↦
      coeff (Finsupp.single ρ' 1) (T.Y ρ)).det ≠ 0) :
    (Matrix.of fun τ τ' : P.Φ s ↦
      coeff (Finsupp.single τ' 1) (T.towerCoord s t τ)).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  refine hv_ne ?_
  set d : ℕ := Module.finrank P.F (P.E s) with hd
  let e := P.towerIndex s
  let J : Matrix (InfinitePlace k) (InfinitePlace k) ℂ :=
    Matrix.of fun ρ ρ' : InfinitePlace k ↦ coeff (Finsupp.single ρ' 1) (T.Y ρ)
  let c : InfinitePlace k → Fin d → ℂ := fun ρ₀ j ↦ v (e.symm (ρ₀, j))
  let b : InfinitePlace k → Fin d → ℂ := fun ρ j ↦ ∑ ρ₀ : InfinitePlace k, c ρ₀ j * J ρ₀ ρ
  let z : P.Φ s → ℂ := fun τ' ↦ conj (Φ τ' (P.ζ s))
  -- The relation of the left kernel at the place `τ'`.
  have h_rel (τ' : P.Φ s) : ∑ j : Fin d, b (P.placeRow s τ') j * z τ' ^ j.val = 0 := by
    have h1 := congrFun hv τ'
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply,
      coeff_single_towerCoord] at h1
    have h2 : ∑ τ₀ : P.Φ s, v τ₀ * (t τ' * z τ' ^ (e τ₀).2.val *
        J (e τ₀).1 (P.placeRow s τ')) = 0 := h1
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type] at h2
    simp only [Equiv.apply_symm_apply] at h2
    have h3 : t τ' * ∑ j : Fin d, b (P.placeRow s τ') j * z τ' ^ j.val = 0 := by
      rw [← h2, Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [b, c, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ρ₀ _ ↦ by ring
    exact (mul_eq_zero.1 h3).resolve_left (ht τ')
  -- On each row the polynomial with coefficients `b ρ` has `d` distinct roots.
  have hb (ρ : InfinitePlace k) (j : Fin d) : b ρ j = 0 := by
    let Q : Polynomial ℂ := ∑ i : Fin d, Polynomial.C (b ρ i) * Polynomial.X ^ i.val
    have hz_inj : Set.InjOn z (univ.filter fun τ : P.Φ s ↦ P.placeRow s τ = ρ : Finset (P.Φ s)) := by
      intro τ hτ σ hσ h
      have h' : Φ τ (P.ζ s) = Φ σ (P.ζ s) := (starRingEnd ℂ).injective h
      exact eq_of_phi_eq_of_isPrimitiveRoot isPrimitiveRoot_zeta
        ((Finset.mem_filter.1 hτ).2.trans (Finset.mem_filter.1 hσ).2.symm) h'
    have h_card : ((univ.filter fun τ : P.Φ s ↦ P.placeRow s τ = ρ).image z).card = d := by
      rw [Finset.card_image_of_injOn hz_inj, P.card_row s ρ]
    have hQ : Q = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q
        ((univ.filter fun τ : P.Φ s ↦ P.placeRow s τ = ρ).image z) (fun x hx ↦ ?_) ?_
      · obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.1 hx
        have h := h_rel τ'
        rw [(Finset.mem_filter.1 hτ').2] at h
        change Polynomial.evalRingHom (z τ') Q = 0
        simp only [Q, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
          Polynomial.eval_X]
        exact h
      · rw [h_card]
        have hd_pos : 0 < d := Module.finrank_pos
        by_cases hQ0 : Q = 0
        · rw [hQ0, Polynomial.natDegree_zero]
          exact hd_pos
        · exact (Polynomial.natDegree_lt_iff_degree_lt hQ0).2 (Polynomial.degree_sum_fin_lt _)
    have h_coeff := congrArg (Polynomial.lcoeff ℂ j.val) hQ
    simp only [Q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_zero] at h_coeff
    simpa [Fin.val_inj] using h_coeff
  -- Hence the vector is zero.
  have hc (j : Fin d) : (fun ρ₀ ↦ c ρ₀ j) = 0 := by
    refine Matrix.eq_zero_of_vecMul_eq_zero hJ ?_
    funext ρ
    simpa [Matrix.vecMul, dotProduct, b, J] using hb ρ j
  funext τ₀
  have h := congrFun (hc (e τ₀).2) (e τ₀).1
  simpa [c] using h

/-- The hypothesis `hJ` (field `hX_lin`) for coordinate series over a number field `K` that descend
the coordinate series of the tower. -/
theorem isUnit_det_linearPart_of_towerCoord (T : ERH.HostTheta P) (t : P.Φ s → ℂ)
    (ht : ∀ τ : P.Φ s, t τ ≠ 0)
    (hJ : (Matrix.of fun ρ ρ' : InfinitePlace k ↦
      coeff (Finsupp.single ρ' 1) (T.Y ρ)).det ≠ 0)
    (K : IntermediateField ℚ ℂ) (X : P.Φ s → MvPowerSeries (P.Φ s) K)
    (hX : ∀ τ : P.Φ s, (X τ).map K.val.toRingHom = T.towerCoord s t τ) :
    IsUnit (Matrix.of fun i j : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single j 1) (X i)).det := by
  classical
  rw [isUnit_iff_ne_zero]
  intro h0
  refine det_linearPart_towerCoord_ne_zero T t ht hJ ?_
  have h_map : (Matrix.of fun τ τ' : P.Φ s ↦
      coeff (Finsupp.single τ' 1) (T.towerCoord s t τ)) =
      (Matrix.of fun i j : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single j 1) (X i)).map
        K.val.toRingHom := by
    ext τ τ'
    simp [← hX]
  rw [h_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]

end Jacobian

/-! ## The series of the tower over a number field, and the caller on base data -/

section Over

open Complex

variable {P : Parameters k} {s : ℕ}

/-- The values of the forms of the powers of `ζ` lie in a subfield `K` of `ℂ` that contains the
profile and the conjugates of the `Φ τ (ζ ^ j)`. -/
lemma rowForm_mem (K : IntermediateField ℚ ℂ) {a : P.Φ s → ℂ} (ha : ∀ τ, a τ ∈ K)
    (hζ : ∀ (τ : P.Φ s) (j : ℕ), conj (Φ τ (P.ζ s ^ j)) ∈ K) (j : ℕ) (ρ : InfinitePlace k)
    (τ : P.Φ s) : P.rowForm s a (P.ζ s ^ j) ρ τ ∈ K := by
  unfold rowForm
  split_ifs
  · exact mul_mem (ha τ) (hζ τ j)
  · exact zero_mem _

/-- The unit series of the tower over `K`, from a frame series `U₀` over `K`. -/
def _root_.ERH.HostTheta.towerUnitOver (_T : ERH.HostTheta P) (s : ℕ) (K : IntermediateField ℚ ℂ)
    (U₀ : MvPowerSeries (InfinitePlace k) K) {t : P.Φ s → ℂ} (ht : ∀ τ : P.Φ s, t τ ∈ K)
    (hζ : ∀ (τ : P.Φ s) (j : ℕ), conj (Φ τ (P.ζ s ^ j)) ∈ K) : MvPowerSeries (P.Φ s) K :=
  ∏ j : Fin (P.q₁ s), (U₀.subst fun ρ : InfinitePlace k ↦ linearSeries fun τ : P.Φ s ↦
    (⟨_, rowForm_mem K (fun τ ↦ div_mem (ht τ) (natCast_mem K (P.q₁ s))) hζ j.val ρ τ⟩ : K)) ^
      P.q₁ s

/-- The coordinate series of the tower over `K`, from coordinates `Y₀` over `K`. -/
def _root_.ERH.HostTheta.towerCoordOver (_T : ERH.HostTheta P) (s : ℕ) (K : IntermediateField ℚ ℂ)
    (Y₀ : InfinitePlace k → MvPowerSeries (InfinitePlace k) K) {t : P.Φ s → ℂ}
    (ht : ∀ τ : P.Φ s, t τ ∈ K) (hζ : ∀ (τ : P.Φ s) (j : ℕ), conj (Φ τ (P.ζ s ^ j)) ∈ K)
    (τ₀ : P.Φ s) : MvPowerSeries (P.Φ s) K :=
  (Y₀ (P.towerIndex s τ₀).1).subst fun ρ : InfinitePlace k ↦ linearSeries fun τ : P.Φ s ↦
    (⟨_, rowForm_mem K ht hζ (P.towerIndex s τ₀).2.val ρ τ⟩ : K)

private lemma map_subst_linearSeries_over (K : IntermediateField ℚ ℂ)
    (S₀ : MvPowerSeries (InfinitePlace k) K) (c : InfinitePlace k → P.Φ s → ℂ)
    (hc : ∀ ρ τ, c ρ τ ∈ K) :
    (S₀.subst fun ρ : InfinitePlace k ↦ linearSeries fun τ : P.Φ s ↦ (⟨c ρ τ, hc ρ τ⟩ : K)).map
        K.val.toRingHom =
      (S₀.map K.val.toRingHom).subst fun ρ : InfinitePlace k ↦ linearSeries (c ρ) := by
  rw [MvPowerSeries.map_subst
    (hasSubst_of_constantCoeff_zero fun ρ ↦ constantCoeff_linearSeries _)]
  congr 1
  funext ρ
  simp [linearSeries, smul_eq_C_mul]

lemma _root_.ERH.HostTheta.map_towerUnitOver (T : ERH.HostTheta P) (K : IntermediateField ℚ ℂ)
    {U₀ : MvPowerSeries (InfinitePlace k) K} (hU₀ : U₀.map K.val.toRingHom = T.U)
    {t : P.Φ s → ℂ} (ht : ∀ τ : P.Φ s, t τ ∈ K)
    (hζ : ∀ (τ : P.Φ s) (j : ℕ), conj (Φ τ (P.ζ s ^ j)) ∈ K) :
    (T.towerUnitOver s K U₀ ht hζ).map K.val.toRingHom = T.towerUnit s t := by
  rw [ERH.HostTheta.towerUnitOver, ERH.HostTheta.towerUnit, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_pow, map_subst_linearSeries_over, hU₀]

lemma _root_.ERH.HostTheta.map_towerCoordOver (T : ERH.HostTheta P) (K : IntermediateField ℚ ℂ)
    {Y₀ : InfinitePlace k → MvPowerSeries (InfinitePlace k) K}
    (hY₀ : ∀ ρ : InfinitePlace k, (Y₀ ρ).map K.val.toRingHom = T.Y ρ)
    {t : P.Φ s → ℂ} (ht : ∀ τ : P.Φ s, t τ ∈ K)
    (hζ : ∀ (τ : P.Φ s) (j : ℕ), conj (Φ τ (P.ζ s ^ j)) ∈ K) (τ₀ : P.Φ s) :
    (T.towerCoordOver s K Y₀ ht hζ τ₀).map K.val.toRingHom = T.towerCoord s t τ₀ := by
  rw [ERH.HostTheta.towerCoordOver, ERH.HostTheta.towerCoord, map_subst_linearSeries_over, hY₀]

/-- **Caller on base data.** The physical theta model whose unit and coordinate series are the
series of the tower of a frame `T` of the host, over a number field `K` over which the frame is
defined: `ERH.ThetaModel.ofPrimitiveOrdinaryCharts` with `U`, `hU`, `X`, `hX`, `hJ` and `upper`
supplied from `T`. What remains: the ordinary charts of these series, `frame` and `level`. -/
noncomputable def _root_.ERH.ThetaModel.ofHostFrame (T : ERH.HostTheta P)
    (t : P.Φ s → ℂ) (ht : ∀ τ : P.Φ s, t τ ≠ 0)
    (K : IntermediateField ℚ ℂ) [NumberField K] {a : ℂ} (ha : P.IsVacuumScale s a)
    (v : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hv : v ≠ 0)
    (U₀ : MvPowerSeries (InfinitePlace k) K) (hU₀ : U₀.map K.val.toRingHom = T.U)
    (Y₀ : InfinitePlace k → MvPowerSeries (InfinitePlace k) K)
    (hY₀ : ∀ ρ : InfinitePlace k, (Y₀ ρ).map K.val.toRingHom = T.Y ρ)
    (htK : ∀ τ : P.Φ s, t τ ∈ K)
    (hζ : ∀ (τ : P.Φ s) (j : ℕ), conj (Φ τ (P.ζ s ^ j)) ∈ K)
    (hJ₀ : (Matrix.of fun ρ ρ' : InfinitePlace k ↦
      coeff (Finsupp.single ρ' 1) (T.Y ρ)).det ≠ 0)
    (Mc : ERH.VacuumDescent.CubicalFibreModel (AlgebraicGeometry.Spec (CommRingCat.of (𝓞 K))))
    (charts : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      Nonempty (ERH.VacuumDescent.OrdinaryFrameChart Mc
        ((T.towerUnitOver s K U₀ htK hζ).map (ιₚ.comp K.val.toRingHom))
        (fun j ↦ (T.towerCoordOver s K Y₀ htK hζ j).map (ιₚ.comp K.val.toRingHom))))
    (hT : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ p ∣ P.q₁ s → p ≠ P.d →
      ¬ (p : ℤ) ∣ NumberField.discr k → T.IsIntegralAt p) :=
  ERH.ThetaModel.ofHostTheta T t ht K ha v hv
    (T.towerUnitOver s K U₀ htK hζ) (T.map_towerUnitOver K hU₀ htK hζ)
    (T.towerCoordOver s K Y₀ htK hζ) (T.map_towerCoordOver K hY₀ htK hζ)
    (isUnit_det_linearPart_of_towerCoord T t ht hJ₀ K _ (T.map_towerCoordOver K hY₀ htK hζ))
    Mc charts hT

end Over

end New.Parameters
