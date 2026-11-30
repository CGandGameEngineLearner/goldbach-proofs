import New.Derivatives.Vacuum.ThetaModelSplitPrimes
import New.Derivatives.Vacuum.RankOneThetaUpper
import New.Derivatives.Vacuum.RelativeThetaJacobian

/-!
# The physical theta model with its field `frame` supplied

`ERH.ThetaModel.ofPrimitiveOrdinaryCharts` (`IntegralVacuum.lean`) constructs the physical theta
model at a primitive vacuum from the ordinary charts of a cubical fibre model, and takes the fields
`frame`, `upper` and `level` as arguments. Here the argument `frame` is supplied:

* clause (i), in every rank, from its case of rank one
  (`New.Parameters.exists_jetSeriesPi_vacElem_of_rank_one`);
* clause (iii) from the argument `upper`, the field `split_unit` given by the ordinary charts, and
  arbitrarily large primes that split completely in `P.E s`
  (`New.Parameters.isAlgebraic_coeff_finHeisenbergOp_of_upper`,
  `New.Parameters.exists_gt_prime_splitsCompletely_E`);
* clause (ii) is the hypothesis that the coefficient field contains the two-torsion readings; by
  `New.Parameters.exists_numberField_twoTorsion_readings` every number field lies in one that
  does.

## Main statement

* `ERH.ThetaModel.ofRankOneFrame`: the model, from the rank-one case of clause (i), the
  two-torsion readings, `upper` and `level`.
-/

noncomputable section

open NumberField ComplexConjugate

namespace New.Parameters

open Complex Fintype MvPowerSeries Space CMLattice Submodule ERH.VacuumDescent

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} (K : IntermediateField ℚ ℂ) [NumberField K]
  {a : ℂ} (ha : P.IsVacuumScale s a) (s_upper : P.Φ s → ℂ) (hs_upper : ∀ i, s_upper i ≠ 0)
  (v : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hv : v ≠ 0)
  (U : MvPowerSeries (P.Φ s) K) (hU : MvPowerSeries.constantCoeff U ≠ 0)
  (X : P.Φ s → MvPowerSeries (P.Φ s) K)
  (hX₀ : ∀ i, MvPowerSeries.constantCoeff (X i) = 0)
  (hJ : IsUnit (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (X i)).det)
  (M : ERH.VacuumDescent.CubicalFibreModel (AlgebraicGeometry.Spec (CommRingCat.of (𝓞 K))))
  (charts : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
    Nonempty (ERH.VacuumDescent.OrdinaryFrameChart M (U.map (ιₚ.comp K.val.toRingHom))
      (fun j ↦ (X j).map (ιₚ.comp K.val.toRingHom))))
  (frame_one : ∃ F₁ : MvPowerSeries (P.Φ s × Unit) K, F₁.map K.val.toRingHom =
    a • (stdSpace (P.E s) Unit).jetSeriesPi s_upper (stdSpace (P.E s) Unit).vacElem)
  (frame_two : ∀ γ₂ : Unit → P.E s, (2 : ℕ) • γ₂ ∈ idealLattice (P.E s) Unit →
    ratShift γ₂
      (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0 ∈ K)
  (upper :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space (P.E s) n ε) [V.IsStd] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {δ : 𝓞 P.F} {M : ℕ}, M ≠ 0 → δ * star δ = (M : 𝓞 P.F) →
    ¬ p ∣ M → ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k →
    ∀ {x : n → 𝔸f (P.E s)},
      (∀ (i : n) (w : FinPlace (P.E s)), ↑p ∈ w.asIdeal →
        Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s))
          (algebraMap P.F (P.E s) (δ : P.F)) * x i)) ≤ 1) →
      ∃ H : MvPowerSeries (P.Φ s × n) (valRingCp p),
        ((a ^ Fintype.card n • V.jetSeriesPi
            (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_upper τ)
            (V.finHeisenbergOp x V.vacElem)).map ιₚ) =
          (∏ i : n, (MvPowerSeries.rename (fun τ ↦ (τ, i))
            (U.map (ιₚ.comp K.val.toRingHom))) ^ M) *
          (H.map (valRingCp p).subtype).subst
            (fun y : P.Φ s × n ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2))
              ((X y.1).map (ιₚ.comp K.val.toRingHom))))
  (level :
    ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ →
    (p = p₀ ∨ p = p₁) →
    SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
    β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
    Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
    ∀ (𝔪 : Modulus (P.E s)),
      𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
      ∀ (D : ℕ), 3 * D + 2 ≤ min p₀ p₁ →
      ∀ (c_v : ℂ_[p]),
        (∀ x : K, x ∈ v → ‖ιₚ (K.val x)‖ ≤ ‖c_v‖) →
        (∃ x : K, x ∈ v ∧ ‖ιₚ (K.val x)‖ = ‖c_v‖) →
        let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
        let c_ratio : ℂ_[p] := c_v / ιₚ D_β
        let f_pow : MvPowerSeries (P.Φ s × Fin 12 × Unit) ℂ_[p] :=
          ∏ b : Fin 12, MvPowerSeries.rename (fun τ ↦ (τ, b, ()))
            ((U.map (ιₚ.comp K.val.toRingHom)) ^ (p₀ * p₁))
        let X_12 : P.Φ s × Fin 12 × Unit → MvPowerSeries (P.Φ s × Fin 12 × Unit) ℂ_[p] :=
          fun y ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ()))
            ((X y.1).map (ιₚ.comp K.val.toRingHom))
        Submodule.span (valRingCp p)
          (Set.range fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
            JetModuleCriterion.jetTrunc D
              (((a ^ 12 • ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
                  (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
                  (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12))
                    𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ))) =
        Submodule.map
          ((LinearMap.lsmul ℂ_[p] (JetModuleCriterion.JetSpace (P.Φ s × Fin 12 × Unit) D ℂ_[p])
            (c_ratio ^ 12)).restrictScalars (valRingCp p))
          (JetModuleCriterion.jetFrameLattice (R := valRingCp p) D f_pow (T := X_12)
            (fun y ↦ by
              change MvPowerSeries.constantCoeff
                (MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ()))
                  ((X y.1).map (ιₚ.comp K.val.toRingHom))) = 0
              rw [MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map, hX₀, map_zero])))

/-- **The physical theta model with its field `frame` supplied.** The constructor
`ERH.ThetaModel.ofPrimitiveOrdinaryCharts` applied to the field `frame` built from the rank-one
case of clause (i) (`frame_one`), the two-torsion readings in the coefficient field (`frame_two`)
and, for clause (iii), the argument `upper` with the field `split_unit` of the ordinary charts at
a large prime that splits completely in `P.E s`. -/
def _root_.ERH.ThetaModel.ofRankOneFrame : ERH.ThetaModel P s :=
  ERH.ThetaModel.ofPrimitiveOrdinaryCharts K ha s_upper hs_upper v hv U hU X hX₀ hJ M charts
    ⟨fun V _ ↦ exists_jetSeriesPi_vacElem_of_rank_one V s_upper a K frame_one, frame_two,
      fun V _ x α ↦ isAlgebraic_coeff_finHeisenbergOp_of_upper P s K a s_upper U X hX₀ upper
        (fun {p} _ _ hspl ↦ (charts p hspl).elim fun A ↦ A.splitUnitAt _ U X
          (ERH.VacuumDescent.ne_two_of_splitsCompletely P s hspl))
        (P.exists_gt_prime_splitsCompletely_E s) V x α⟩
    upper level

/-- **Pure rank-one constructor of `ERH.ThetaModel P s`:** reduces BOTH `frame` (via
`ERH.ThetaModel.ofRankOneFrame`) AND all-rank `upper` (via `New.exists_upper_factorization_of_rankOne`)
to their rank-one (`n = Unit`) cases, together with ordinary charts (`split_unit`), primitive
vacuum scale (`torsion_readings`), and `level`. -/
def _root_.ERH.ThetaModel.ofRankOne
    (upper_one :
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
      {δ : 𝓞 P.F} {M : ℕ}, M ≠ 0 → δ * star δ = (M : 𝓞 P.F) →
      ¬ p ∣ M → ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k →
      ∀ {x : Unit → 𝔸f (P.E s)},
        (∀ (i : Unit) (w : FinPlace (P.E s)), ↑p ∈ w.asIdeal →
          Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s))
            (algebraMap P.F (P.E s) (δ : P.F)) * x i)) ≤ 1) →
        ∃ H : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
          ((a ^ Fintype.card Unit • (stdSpace (P.E s) Unit).jetSeriesPi
              (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_upper τ)
              ((stdSpace (P.E s) Unit).finHeisenbergOp x (stdSpace (P.E s) Unit).vacElem)).map ιₚ) =
            (∏ u : Unit, (MvPowerSeries.rename (fun τ ↦ (τ, u))
              (U.map (ιₚ.comp K.val.toRingHom))) ^ M) *
            (H.map (valRingCp p).subtype).subst
              (fun y : P.Φ s × Unit ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2))
                ((X y.1).map (ιₚ.comp K.val.toRingHom)))) :
    ERH.ThetaModel P s :=
  ERH.ThetaModel.ofRankOneFrame K ha s_upper hs_upper v hv U hU X hX₀ hJ M charts frame_one frame_two
    (fun {n} _ _ {ε} V _ {p} _ _ {δ} {M_deg} hM hδM hpM hpq₁ hpd hpdisc {x} hx ↦
      New.exists_upper_factorization_of_rankOne V a
        (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_upper τ)
        (U.map (ιₚ.comp K.val.toRingHom))
        (fun τ ↦ (X τ).map (ιₚ.comp K.val.toRingHom))
        (fun τ ↦ by rw [MvPowerSeries.constantCoeff_map, hX₀, map_zero])
        M_deg x (fun i ↦ upper_one hM hδM hpM hpq₁ hpd hpdisc (fun _ w hw ↦ hx i w hw)))
    level

/-- **Unified host-frame + rank-one constructor of `ERH.ThetaModel P s`:** composes
`ERH.ThetaModel.ofHostFrame` (`RelativeThetaJacobian.lean`) with `ERH.ThetaModel.ofRankOneFrame`
(`ThetaModelOfRankOneFrame.lean`) and `ERH.ThetaModel.ofPrimitiveOrdinaryCharts`, discharging
`U, hU, X, hX, hJ, split_unit, torsion_readings, upper`, AND all-rank/algebraicity `frame`
simultaneously from ONE host frame `T : ERH.HostTheta P` over `K`, rank-1 `frame_one`,
`frame_two`, ordinary charts at split primes, primitive vacuum scale `ha`, and `level`. -/
def _root_.ERH.ThetaModel.ofHostFrameAndRankOne (T : ERH.HostTheta P)
    (t : P.Φ s → ℂ) (ht : ∀ τ : P.Φ s, t τ ≠ 0)
    (U₀ : MvPowerSeries (InfinitePlace k) K) (hU₀ : U₀.map K.val.toRingHom = T.U)
    (Y₀ : InfinitePlace k → MvPowerSeries (InfinitePlace k) K)
    (hY₀ : ∀ ρ : InfinitePlace k, (Y₀ ρ).map K.val.toRingHom = T.Y ρ)
    (htK : ∀ τ : P.Φ s, t τ ∈ K)
    (hζ : ∀ (τ : P.Φ s) (j : ℕ), conj (Φ τ (P.ζ s ^ j)) ∈ K)
    (hJ₀ : (Matrix.of fun ρ ρ' : InfinitePlace k ↦
      MvPowerSeries.coeff (Finsupp.single ρ' 1) (T.Y ρ)).det ≠ 0)
    (charts' : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      Nonempty (ERH.VacuumDescent.OrdinaryFrameChart M
        ((T.towerUnitOver s K U₀ htK hζ).map (ιₚ.comp K.val.toRingHom))
        (fun j ↦ (T.towerCoordOver s K Y₀ htK hζ j).map (ιₚ.comp K.val.toRingHom))))
    (hT : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ p ∣ P.q₁ s → p ≠ P.d →
      ¬ (p : ℤ) ∣ NumberField.discr k → T.IsIntegralAt p)
    (frame_one' : ∃ F₁ : MvPowerSeries (P.Φ s × Unit) K, F₁.map K.val.toRingHom =
      a • (stdSpace (P.E s) Unit).jetSeriesPi (fun τ ↦ t τ * T.σ (P.placeRow s τ))
        (stdSpace (P.E s) Unit).vacElem)
    (frame_two' : ∀ γ₂ : Unit → P.E s, (2 : ℕ) • γ₂ ∈ idealLattice (P.E s) Unit →
      ratShift γ₂
        (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0 ∈ K)
    (level' :
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
      {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ →
      (p = p₀ ∨ p = p₁) →
      SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
      β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
      Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
      ∀ (𝔪 : Modulus (P.E s)),
        𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
        ∀ (D : ℕ), 3 * D + 2 ≤ min p₀ p₁ →
        ∀ (c_v : ℂ_[p]),
          (∀ x : K, x ∈ v → ‖ιₚ (K.val x)‖ ≤ ‖c_v‖) →
          (∃ x : K, x ∈ v ∧ ‖ιₚ (K.val x)‖ = ‖c_v‖) →
          let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
          let c_ratio : ℂ_[p] := c_v / ιₚ D_β
          let f_pow : MvPowerSeries (P.Φ s × Fin 12 × Unit) ℂ_[p] :=
            ∏ b : Fin 12, MvPowerSeries.rename (fun τ ↦ (τ, b, ()))
              (((T.towerUnitOver s K U₀ htK hζ).map (ιₚ.comp K.val.toRingHom)) ^ (p₀ * p₁))
          let X_12 : P.Φ s × Fin 12 × Unit → MvPowerSeries (P.Φ s × Fin 12 × Unit) ℂ_[p] :=
            fun y ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ()))
              (((T.towerCoordOver s K Y₀ htK hζ y.1).map (ιₚ.comp K.val.toRingHom)))
          Submodule.span (valRingCp p)
            (Set.range fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
              JetModuleCriterion.jetTrunc D
                (((a ^ 12 • ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
                    (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (t τ * T.σ (P.placeRow s τ)))
                    (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12))
                      𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ))) =
          Submodule.map
            ((LinearMap.lsmul ℂ_[p] (JetModuleCriterion.JetSpace (P.Φ s × Fin 12 × Unit) D ℂ_[p])
              (c_ratio ^ 12)).restrictScalars (valRingCp p))
            (JetModuleCriterion.jetFrameLattice (R := valRingCp p) D f_pow (T := X_12)
              (fun y ↦ by
                have hX0 : ∀ i, MvPowerSeries.constantCoeff (T.towerCoordOver s K Y₀ htK hζ i) = 0 :=
                  fun i ↦ K.val.toRingHom.injective (by
                    rw [← MvPowerSeries.constantCoeff_map, map_zero,
                      T.map_towerCoordOver K hY₀ htK hζ i]
                    exact T.constantCoeff_towerCoord s t i)
                change MvPowerSeries.constantCoeff
                  (MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ()))
                    ((T.towerCoordOver s K Y₀ htK hζ y.1).map (ιₚ.comp K.val.toRingHom))) = 0
                rw [MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map,
                  hX0, map_zero]))) :
    ERH.ThetaModel P s :=
  let U_K := T.towerUnitOver s K U₀ htK hζ
  let X_K := T.towerCoordOver s K Y₀ htK hζ
  have hU_map : U_K.map K.val.toRingHom = T.towerUnit s t := T.map_towerUnitOver K hU₀ htK hζ
  have hX_map : ∀ τ, (X_K τ).map K.val.toRingHom = T.towerCoord s t τ :=
    T.map_towerCoordOver K hY₀ htK hζ
  have hX0 : ∀ τ, MvPowerSeries.constantCoeff (X_K τ) = 0 := fun τ ↦
    K.val.toRingHom.injective (by
      rw [← MvPowerSeries.constantCoeff_map, map_zero, hX_map τ]
      exact T.constantCoeff_towerCoord s t τ)
  ERH.ThetaModel.ofHostFrame T t ht K ha v hv U₀ hU₀ Y₀ hY₀ htK hζ hJ₀ M charts' hT
    ⟨fun V _ ↦ exists_jetSeriesPi_vacElem_of_rank_one V (fun τ ↦ t τ * T.σ (P.placeRow s τ))
        a K frame_one',
      frame_two',
      fun V _ x α ↦ isAlgebraic_coeff_finHeisenbergOp_of_upper P s K a
        (fun τ ↦ t τ * T.σ (P.placeRow s τ)) U_K X_K hX0
        (fun {n} _ _ {ε} V' _ {p} _ _ {δ} {M_deg} hM hδM hpM hpq₁ hpd hpdisc {x'} hx' ↦
          T.thetaModel_upper t K (fun p' _ _ x'' ↦ ha.norm_le_one p' x'')
            U_K hU_map X_K hX_map hT V' hM hδM hpM hpq₁ hpd hpdisc hx')
        (fun {p} _ _ hspl ↦ (charts' p hspl).elim fun A ↦ A.splitUnitAt _ U_K X_K
          (ERH.VacuumDescent.ne_two_of_splitsCompletely P s hspl))
        (P.exists_gt_prime_splitsCompletely_E s) V x α⟩
    level'

end New.Parameters
