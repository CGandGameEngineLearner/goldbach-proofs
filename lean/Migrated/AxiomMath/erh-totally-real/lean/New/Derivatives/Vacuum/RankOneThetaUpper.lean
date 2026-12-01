import New.Derivatives.Vacuum.RankOneMarkedTranslates
import New.Derivatives.Vacuum.PhysicalThetaTransport

/-!
# The field `upper` in every rank from rank one

For a CM field `E` with Weil data, a frame series `U`, coordinate series `X` and a scale profile
`c`: if the jet series of the translated vacuum of rank one, by each coordinate `x i` of a finite
translate `x`, is `U ^ M` times an integral power series in `X`, then the jet series of the
vacuum of a standard space of rank `n` translated by `x` is the product over the coordinates of
the copies of `U ^ M`, times an integral power series in the copies of `X`. This is the statement
of the field `upper` of `ERH.ThetaModel` for all standard spaces from its case `n = Unit`.

The proof is the product formula `New.jetSeriesPi_rho_finVec_vacuum_prod` for the jets of the
translated vacuum; the finite Heisenberg operators differ from the translations by roots of
unity, which are units at every `p`-adic place.
-/

open NumberField ComplexConjugate

noncomputable section

namespace New

open MvPowerSeries Space Fintype Finset

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} {p : ℕ} [Fact p.Prime] [PadicPlace p]

omit [Fact p.Prime] in
/-- Reading the coefficients through a ring homomorphism commutes with renaming the variables. -/
private lemma map_rename_series {A B σ τ : Type} [CommRing A] [CommRing B] [Finite σ]
    (φ : A →+* B) (f : σ → τ) (F : MvPowerSeries σ A) :
    (rename f F).map φ = rename f (F.map φ) := by
  have hX : HasSubst (MvPowerSeries.X ∘ f : σ → MvPowerSeries τ A) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  rw [rename_eq_subst, rename_eq_subst, map_subst hX]
  simp only [Function.comp_def, map_X]

/-- **`upper` in rank `n` from rank one.** -/
theorem exists_upper_factorization_of_rankOne (V : Space E n ε) [V.IsStd] (a : ℂ)
    (c : InfinitePlace E → ℂ) (Up : MvPowerSeries (InfinitePlace E) ℂ_[p])
    (Xp : InfinitePlace E → MvPowerSeries (InfinitePlace E) ℂ_[p])
    (hXp : ∀ τ : InfinitePlace E, constantCoeff (Xp τ) = 0) (M : ℕ) (x : n → 𝔸f E)
    (h₁ : ∀ i : n, ∃ H₁ : MvPowerSeries (InfinitePlace E × Unit) (valRingCp p),
      ((a ^ Fintype.card Unit • (stdSpace E Unit).jetSeriesPi c
          ((stdSpace E Unit).finHeisenbergOp (fun _ : Unit ↦ x i)
            (stdSpace E Unit).vacElem)).map ιₚ) =
        (∏ u : Unit, (rename (fun τ ↦ (τ, u)) Up) ^ M) *
          (H₁.map (valRingCp p).subtype).subst
            (fun y : InfinitePlace E × Unit ↦ rename (fun τ' ↦ (τ', y.2)) (Xp y.1))) :
    ∃ H : MvPowerSeries (InfinitePlace E × n) (valRingCp p),
      ((a ^ Fintype.card n • V.jetSeriesPi c (V.finHeisenbergOp x V.vacElem)).map ιₚ) =
        (∏ i : n, (rename (fun τ ↦ (τ, i)) Up) ^ M) *
          (H.map (valRingCp p).subtype).subst
            (fun y : InfinitePlace E × n ↦ rename (fun τ' ↦ (τ', y.2)) (Xp y.1)) := by
  classical
  choose H₁ hH₁ using h₁
  -- The finite Heisenberg operators are translations up to roots of unity.
  obtain ⟨ζ, hζ, hop⟩ := V.exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho x
  choose ζ₁ hζ₁ hop₁ using fun i : n ↦
    (stdSpace E Unit).exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho (fun _ : Unit ↦ x i)
  have hζ_norm : ‖ιₚ ζ‖ = 1 := (ιₚ.isOfFinOrder hζ).norm_eq_one
  have hζ₁_norm (i : n) : ‖ιₚ (ζ₁ i)‖ = 1 := (ιₚ.isOfFinOrder (hζ₁ i)).norm_eq_one
  have hζ₁_ne (i : n) : ιₚ (ζ₁ i) ≠ 0 := norm_pos_iff.1 (by rw [hζ₁_norm]; exact one_pos)
  let X₁ : InfinitePlace E × Unit → MvPowerSeries (InfinitePlace E × Unit) ℂ_[p] :=
    fun y ↦ rename (fun τ' ↦ (τ', y.2)) (Xp y.1)
  let Xn : InfinitePlace E × n → MvPowerSeries (InfinitePlace E × n) ℂ_[p] :=
    fun y ↦ rename (fun τ' ↦ (τ', y.2)) (Xp y.1)
  have hX₁ : HasSubst X₁ := hasSubst_of_constantCoeff_zero fun y ↦ by
    simp only [X₁]
    rw [constantCoeff_rename, hXp]
  have hXn : HasSubst Xn := hasSubst_of_constantCoeff_zero fun y ↦ by
    simp only [Xn]
    rw [constantCoeff_rename, hXp]
  let e (i : n) : InfinitePlace E × Unit → InfinitePlace E × n := fun q ↦ (q.1, i)
  -- The rank-one jets of the translations.
  have h_one (i : n) : ((stdSpace E Unit).jetSeriesPi c ((stdSpace E Unit).ϱ (finVec (fun _ : Unit ↦ x i))
      (a • (stdSpace E Unit).vacElem))).map ιₚ =
      MvPowerSeries.C (ιₚ (ζ₁ i))⁻¹ * ((rename (fun τ ↦ (τ, ())) Up) ^ M *
        (seriesToCp (H₁ i)).subst X₁) := by
    have h := hH₁ i
    rw [Fintype.card_unique, pow_one, Fintype.prod_unique, hop₁ i] at h
    have h2 : (a • (stdSpace E Unit).jetSeriesPi c ((ζ₁ i • (stdSpace E Unit).ϱ (finVec (fun _ : Unit ↦ x i))) (stdSpace E Unit).vacElem)) =
        ζ₁ i • (stdSpace E Unit).jetSeriesPi c ((stdSpace E Unit).ϱ (finVec (fun _ : Unit ↦ x i)) (a • (stdSpace E Unit).vacElem)) := by
      simp only [_root_.smul_apply, map_smul, smul_smul, mul_comm]
    rw [h2, MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.map_C] at h
    rw [← h, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hζ₁_ne i), map_one, one_mul]
  -- Renaming the variables of the rank-one factor to the `i`-th coordinate.
  have h_ren (i : n) : rename (e i) ((rename (fun τ ↦ (τ, ())) Up) ^ M *
      (seriesToCp (H₁ i)).subst X₁) =
      (rename (fun τ ↦ (τ, i)) Up) ^ M * (seriesToCp (rename (e i) (H₁ i))).subst Xn := by
    have h_map : seriesToCp (rename (e i) (H₁ i)) = rename (e i) (seriesToCp (H₁ i)) :=
      map_rename_series _ (e i) (H₁ i)
    have h_e : HasSubst (MvPowerSeries.X ∘ e i :
        InfinitePlace E × Unit → MvPowerSeries (InfinitePlace E × n) ℂ_[p]) := .X_comp _
    rw [map_mul, map_pow, h_map]
    congr 1
    · congr 1
      rw [rename_eq_subst, rename_eq_subst, rename_eq_subst,
        subst_comp_subst_apply (.X_comp _) h_e]
      congr 1
      funext τ
      rw [Function.comp_apply, subst_X h_e]
      rfl
    · rw [rename_eq_subst (e i) ((seriesToCp (H₁ i)).subst X₁),
        subst_comp_subst_apply hX₁ h_e, rename_eq_subst (e i) (seriesToCp (H₁ i)),
        subst_comp_subst_apply h_e hXn]
      congr 1
      funext y
      rw [Function.comp_apply, subst_X hXn]
      simp only [X₁, Xn, e]
      rw [rename_eq_subst, subst_comp_subst_apply (.X_comp _) h_e, rename_eq_subst]
      congr 1
      funext τ'
      rw [Function.comp_apply, subst_X h_e]
      rfl
  -- The scalar: a unit of the ring of integers of `ℂ_[p]`.
  let u : valRingCp p := ⟨ιₚ ζ * ∏ i : n, (ιₚ (ζ₁ i))⁻¹, by
    change ‖ιₚ ζ * ∏ i : n, (ιₚ (ζ₁ i))⁻¹‖ ≤ 1
    rw [norm_mul, norm_prod, hζ_norm, one_mul]
    exact Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ by
      rw [norm_inv, hζ₁_norm, inv_one]⟩
  refine ⟨MvPowerSeries.C u * ∏ i : n, rename (e i) (H₁ i), ?_⟩
  have h_lhs : a ^ Fintype.card n • V.jetSeriesPi c (V.finHeisenbergOp x V.vacElem) =
      ζ • V.jetSeriesPi c (V.ϱ (finVec x) (a ^ Fintype.card n • V.vacElem)) := by
    rw [hop]
    simp only [_root_.smul_apply, map_smul, smul_smul, mul_comm]
  rw [h_lhs, jetSeriesPi_rho_finVec_vacuum_prod, MvPowerSeries.smul_eq_C_mul, map_mul,
    MvPowerSeries.map_C, map_prod]
  have h_factor (i : n) : (rename (fun q : InfinitePlace E × Unit ↦ (q.1, i))
      ((stdSpace E Unit).jetSeriesPi c ((stdSpace E Unit).ϱ (finVec (fun _ : Unit ↦ x i)) (a • (stdSpace E Unit).vacElem)))).map ιₚ =
      MvPowerSeries.C (ιₚ (ζ₁ i))⁻¹ * ((rename (fun τ ↦ (τ, i)) Up) ^ M *
        (seriesToCp (rename (e i) (H₁ i))).subst Xn) := by
    have h_comm : (rename (fun q : InfinitePlace E × Unit ↦ (q.1, i))
        ((stdSpace E Unit).jetSeriesPi c ((stdSpace E Unit).ϱ (finVec (fun _ : Unit ↦ x i)) (a • (stdSpace E Unit).vacElem)))).map ιₚ =
        rename (e i) (((stdSpace E Unit).jetSeriesPi c ((stdSpace E Unit).ϱ (finVec (fun _ : Unit ↦ x i))
          (a • (stdSpace E Unit).vacElem))).map ιₚ) :=
      map_rename_series _ (e i) _
    rw [h_comm, h_one, map_mul, h_ren]
    congr 1
    rw [rename_eq_subst, subst_C]
  simp only [h_factor, Finset.prod_mul_distrib]
  have h_sub : (seriesToCp (MvPowerSeries.C u * ∏ i : n, rename (e i) (H₁ i))).subst Xn =
      MvPowerSeries.C (ιₚ ζ * ∏ i : n, (ιₚ (ζ₁ i))⁻¹) *
        ∏ i : n, (seriesToCp (rename (e i) (H₁ i))).subst Xn := by
    have hC : seriesToCp (MvPowerSeries.C u : MvPowerSeries (InfinitePlace E × n) (valRingCp p)) =
        MvPowerSeries.C (ιₚ ζ * ∏ i : n, (ιₚ (ζ₁ i))⁻¹) := by
      rw [seriesToCp, map_C]
      rfl
    rw [map_mul, map_prod, hC, ← coe_substAlgHom hXn, map_mul, map_prod, coe_substAlgHom,
      subst_C]
  change _ = _ * (seriesToCp (MvPowerSeries.C u * ∏ i : n, rename (e i) (H₁ i))).subst Xn
  rw [h_sub, map_mul, map_prod]
  ring

end New
