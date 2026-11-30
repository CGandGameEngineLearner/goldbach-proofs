import New.Derivatives.Divisibility.PatternCountObjects
import New.Derivatives.Sharpness.GeometricSuppliers
import New.Derivatives.Vacuum.PrimitiveSectionContent

/-! # Section content and vacuum normalization on the common physical theta model -/

noncomputable section

namespace ERH.GeometricSuppliers

open AlgebraicGeometry NumberField New ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Pointwise

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}

/-- Test the content of the model on the geometric section after integral base
extension. Any integral ideal dividing that section and representing the model
content must be the unit ideal if all degree-one reductions survive. -/
theorem thetaModel_v_eq_one_of_cubicalContent {s : ℕ} (TM : ThetaModel P s)
    {L : Type} [Field L] (σ : L →+* ℂ)
    (φ : 𝓞 TM.K →+* 𝓞 L) (he : ∀ x, σ (φ x : L) = TM.K.val (x : TM.K))
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))) (S : M.line.H0 (𝓞 L))
    (I : Ideal (𝓞 TM.K)) (hI : TM.v = I)
    (content : S ∈ I.map φ • (⊤ : Submodule (𝓞 L) (M.line.H0 (𝓞 L))))
    (nonzero : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      reducedPowerSection (σ := σ) (M := M) (p := p) (N := 1) S.prop.1 ≠ 0) :
    TM.v = 1 := by
  have top := ideal_eq_top_of_unit_coeff TM.K.val.toRingHom I (fun p _ _ ↦
    exists_unit_content_coeff TM.K.val.toRingHom σ φ he M S I content p (nonzero p))
  simpa [top] using hI

/-- The same nonvanishing geometric reduction gives a unit in the coefficient
ideal and a unit evaluation on the physical vacuum. The latter uses the
prime-to-characteristic division grid in degree two or three. -/
theorem primitiveInputs_of_cubicalContent {s : ℕ} (TM : ThetaModel P s)
    (h_vac : P.HasIntegralVacuum) {L : Type} [Field L] (σ : L →+* ℂ)
    (φ : 𝓞 TM.K →+* 𝓞 L) (he : ∀ x, σ (φ x : L) = TM.K.val (x : TM.K))
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))) (S : M.line.H0 (𝓞 L))
    (I : Ideal (𝓞 TM.K)) (hI : TM.v = I)
    (content : S ∈ I.map φ • (⊤ : Submodule (𝓞 L) (M.line.H0 (𝓞 L))))
    (law : Pic.ParallelogramLaw (A := M.group) M.line.picClass)
    (nonzero : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      reducedPowerSection (σ := σ) (M := M) (p := p) (N := 1) S.prop.1 ≠ 0)
    (chart : M.TorsionCharts (E := P.E s) σ TM.F_vac S.val)
    (theta : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      Nonempty (chart.ReducedThetaStructure p (if p = 2 then 3 else 2))) :
    IsPrimitiveSection TM ∧ ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ‖(ιₚ (P.vacuumScale s / TM.a) : ℂ_[p])‖ = 1 := by
  refine ⟨isPrimitiveSection_of_v_eq_one
    (thetaModel_v_eq_one_of_cubicalContent TM σ φ he M S I hI content nonzero), ?_⟩
  have unit := unit_reading P s TM.a S.prop.1 chart rfl (fun p _ _ ↦
    (theta p).map fun T ↦ T.ofNonzeroReduction S.prop.1 law (by split <;> decide) (nonzero p))
  exact fun p _ _ ↦ ERH.norm_vacuumScale_div_thetaModel_a_eq_one P TM h_vac (unit p)

/-- Read the section ideal and the rational unit reading on a signed chart
representing the given model. The two comparisons identify geometric objects;
the degree-one tests determine their local content. -/
theorem primitiveSection_and_readings_of_signedSection {s : ℕ} (TM : ThetaModel P s)
    {L : Type} [Field L] (σ : L →+* ℂ) (φ : 𝓞 TM.K →+* 𝓞 L)
    (he : ∀ x, σ (φ x : L) = TM.K.val (x : TM.K))
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))) (S : M.line.H0 (𝓞 L))
    (chart : SignedCharts σ M (P.E s)) (hI : TM.v = descendedSectionContent φ S)
    (hF : chart.sectionFunction S.val = TM.F_vac)
    (nonzero : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      reducedPowerSection (σ := σ) (M := M) (p := p) (N := 1) S.prop.1 ≠ 0)
    (actions : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      Nonempty ((chart.torsionCharts S.prop.1).ResidueAction p (if p = 2 then 3 else 2))) :
    IsPrimitiveSection TM ∧ ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ TM.F_vac 0)‖ = 1 := by
  refine ⟨isPrimitiveSection_of_v_eq_one ?_,
    unit_reading P s TM.a S.prop.1 (chart.torsionCharts S.prop.1) hF actions⟩
  simpa [descendedSectionContent_eq_top TM.K.val.toRingHom σ φ he M S nonzero] using hI

/-- The scalar of the signed physical section is determined by that very section.
At two the reduced action on the cube detects nonvanishing; thus no separate
nonzero complex section is needed to apply rank-one theta uniqueness. -/
def cubicalVacuumScalar {s : ℕ} {L : Type} [Field L] {σ : L →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))} (S : M.line.H0 (𝓞 L))
    (chart : SignedCharts σ M (P.E s))
    (law : Pic.ParallelogramLaw (A := M.group) M.line.picClass)
    (nonzero : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      reducedPowerSection (σ := σ) (M := M) (p := p) (N := 1) S.prop.1 ≠ 0)
    (theta : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      Nonempty ((chart.torsionCharts S.prop.1).ReducedThetaStructure p (if p = 2 then 3 else 2))) :
    {a : ℂ // a ≠ 0 ∧ a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem =
      chart.sectionFunction S.val} := by
  let : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  let : PadicPlace 2 := ⟨complexToCp (exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
    (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl 2)) (algebraMap ℚ ℂ).injective
    (algebraMap ℚ (PadicAlgCl 2)).injective).choose⟩
  have hn : chart.sectionFunction S.val ≠ 0 := by
    intro hz
    have A := (theta 2).some.ofNonzeroReduction S.prop.1 law (by decide) (nonzero 2)
    obtain ⟨γ, -, hγ⟩ := A.exists_unit_ratShift (by decide) S.prop.1
    change ‖ιₚ (ratShift γ (chart.sectionFunction S.val) 0)‖ = 1 at hγ
    simp [hz] at hγ
  have hex := (existsUnique_vacuumScalar_of_isThetaFunction hn (chart.isThetaFunction S.prop.1)).exists
  exact ⟨hex.choose, hex.choose_spec⟩

section

variable {s : ℕ}
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) (S : M.line.H0 (𝓞 K))
    (chart : SignedCharts K.val.toRingHom M (P.E s))
    (nonzero : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      reducedPowerSection (σ := K.val.toRingHom) (M := M) (p := p) (N := 1) S.prop.1 ≠ 0)
    (a : {c : ℂ // c ≠ 0 ∧ c • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem =
      chart.sectionFunction S.val})
    (units : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ γ : Unit → P.E s,
      ‖ιₚ (ratShift γ (chart.sectionFunction S.val) 0)‖ = 1)
    (t : P.Φ s → ℂ) (ht : ∀ i, t i ≠ 0)
    (U : MvPowerSeries (P.Φ s) K) (hU : MvPowerSeries.constantCoeff U ≠ 0)
    (X : P.Φ s → MvPowerSeries (P.Φ s) K) (hX : ∀ i, MvPowerSeries.constantCoeff (X i) = 0)
    (hJ : IsUnit (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (X i)).det)

/-- Read the normalized section when its prescribed series satisfy the split-prime coefficient bounds. -/
def ofSplitUnitSectionReadings
    (splitUnit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ERH.SplitUnitAt (ιₚ.comp K.val.toRingHom) U X) :=
  let I := descendedSectionContent (RingHom.id (𝓞 K)) S
  have hI : I = ⊤ := descendedSectionContent_eq_top K.val.toRingHom K.val.toRingHom
    (RingHom.id _) (fun _ ↦ rfl) M S nonzero
  have hv : (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 1 := by simp [hI]
  fun frame upper level ↦
    let TM : ThetaModel P s :=
      { K := K, a := a.val, ha_ne := a.prop.1, s_upper := t, hs_upper_ne := ht
        v := I, hv_ne := hv ▸ one_ne_zero, U := U, hU₀ := hU, X := X, hX₀ := hX, hX_lin := hJ
        frame := frame, upper := upper, level := level
        torsion_readings := torsion_readings P s a.val S.prop.1 (chart.torsionCharts S.prop.1) a.prop.2.symm
        split_unit := fun {p} _ _ hs ↦ splitUnit p hs }
    (⟨TM, isPrimitiveSection_of_v_eq_one (TM := TM) hv, fun h_vac p _ _ ↦
      ERH.norm_vacuumScale_div_thetaModel_a_eq_one P TM h_vac
        (by
          change ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (a.val •
            (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ = 1
          rw [a.prop.2]
          exact units p)⟩ :
      { TM : ThetaModel P s // IsPrimitiveSection TM ∧
        ∀ (_ : P.HasIntegralVacuum) (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖(ιₚ (P.vacuumScale s / TM.a) : ℂ_[p])‖ = 1 })

/-- Construct the ordinary model from the normalized scalar and unit readings of its
integral section. -/
def ofOrdinarySectionReadings
    (ordinary : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      Nonempty (OrdinaryFrameChart M (U.map (ιₚ.comp K.val.toRingHom))
        (fun j ↦ (X j).map (ιₚ.comp K.val.toRingHom)))) :=
  ofSplitUnitSectionReadings K M S chart nonzero a units t ht U hU X hX hJ
    (fun p _ _ hs ↦ (ordinary p hs).elim fun chart ↦ chart.splitUnitAt _ U X (ne_two_of_splitsCompletely P s hs))

end

/-- Build the ordinary model with the analytic scalar and the integral content of
the same section. The model retains its frame, upper and full level obligations
on those specific values. Its local primitive-section and vacuum-ratio proofs
are returned for the lower-witness caller. -/
def ofOrdinaryCubicalSection {s : ℕ}
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) (S : M.line.H0 (𝓞 K))
    (chart : SignedCharts K.val.toRingHom M (P.E s))
    (law : Pic.ParallelogramLaw (A := M.group) M.line.picClass)
    (nonzero : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      reducedPowerSection (σ := K.val.toRingHom) (M := M) (p := p) (N := 1) S.prop.1 ≠ 0)
    (theta : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      Nonempty ((chart.torsionCharts S.prop.1).ReducedThetaStructure p (if p = 2 then 3 else 2)))
    (t : P.Φ s → ℂ) (ht : ∀ i, t i ≠ 0)
    (U : MvPowerSeries (P.Φ s) K) (hU : MvPowerSeries.constantCoeff U ≠ 0)
    (X : P.Φ s → MvPowerSeries (P.Φ s) K) (hX : ∀ i, MvPowerSeries.constantCoeff (X i) = 0)
    (hJ : IsUnit (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (X i)).det)
    (ordinary : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      Nonempty (OrdinaryFrameChart M (U.map (ιₚ.comp K.val.toRingHom))
        (fun j ↦ (X j).map (ιₚ.comp K.val.toRingHom)))) :=
  ofOrdinarySectionReadings K M S chart nonzero (cubicalVacuumScalar S chart law nonzero theta)
    (fun p _ _ ↦ by
      obtain ⟨γ, _, h⟩ := ((theta p).some.ofNonzeroReduction S.prop.1 law (by split <;> decide) (nonzero p)).exists_unit_ratShift
        (by split <;> decide) S.prop.1
      exact ⟨γ, h⟩) t ht U hU X hX hJ ordinary

/-- Apply the lower-witness supplier to the family built from the physical
sections. Its frame, upper and level inputs, the two local suppliers and the
source agreement are all indexed by this constructed family. -/
theorem exists_lowerWitness_of_primitiveOrdinaryModel (h_vac : P.HasIntegralVacuum)
    (K : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (K s)]
    (M : ∀ s, CubicalFibreModel (Spec (CommRingCat.of (𝓞 (K s)))))
    (S : ∀ s, (M s).line.H0 (𝓞 (K s)))
    (chart : ∀ s, SignedCharts (K s).val.toRingHom (M s) (P.E s))
    (law : ∀ s, (M s).line.picClass.ParallelogramLaw)
    (nonzero : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      reducedPowerSection (σ := (K s).val.toRingHom) (M := M s) (p := p) (N := 1)
        (S s).prop.1 ≠ 0)
    (theta : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      Nonempty (((chart s).torsionCharts (S s).prop.1).ReducedThetaStructure p
        (if p = 2 then 3 else 2)))
    (t : ∀ s, P.Φ s → ℂ) (ht : ∀ s i, t s i ≠ 0)
    (U : ∀ s, MvPowerSeries (P.Φ s) (K s)) (hU : ∀ s, MvPowerSeries.constantCoeff (U s) ≠ 0)
    (X : ∀ s, P.Φ s → MvPowerSeries (P.Φ s) (K s))
    (hX : ∀ s i, MvPowerSeries.constantCoeff (X s i) = 0)
    (hJ : ∀ s, IsUnit (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (X s i)).det)
    (ordinary : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      Nonempty (OrdinaryFrameChart (M s) ((U s).map (ιₚ.comp (K s).val.toRingHom))
        (fun j ↦ (X s j).map (ιₚ.comp (K s).val.toRingHom))))
    (frame : ∀ _ : ℕ, _) (upper : ∀ _ : ℕ, _) (level : ∀ _ : ℕ, _) :
    let TM (s : ℕ) := (ofOrdinaryCubicalSection (K s) (M s) (S s) (chart s)
      (law s) (nonzero s) (theta s) (t s) (ht s) (U s) (hU s) (X s) (hX s) (hJ s)
      (ordinary s) (frame s) (@upper s) (@level s)).val
    FixedMarginalFiniteJetImage TM → AllDataH1LocalFormalModuleBound TM →
    ∀ (D : Data P), D.src = ThetaModel.sourceProfile TM → ∀ (l : D.Φ → ℕ),
    (∀ τ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (t : ℂ)
      (a_t : (F →ₐ[ℚ] ℂ) → ℝ) (h : New.FinPlace F → ℝ),
      t ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ,
        ‖σ t‖ ≤ Real.exp (a_t (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)) ∧
      (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
        2 * New.avgOverComplexEmbs F a_t +
            2 * ∑ p ∈ T, New.avgOverPrimesAbove F p h * Real.log (p : ℝ) ≤
          ∑ τ : D.Φ, D.primeSum (D.weight τ) τ + 2 * (D.errorUnit / (D.m * D.k) / D.logB)) ∧
      ∀ 𝔪 : New.Modulus D.E, 𝔪.ideal = .span {D.piM} →
        ∀ ι : New.PrimePadicIso,
          ∃ (α : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
            (∀ τ : D.Φ, ∑ b : Fin 12, α (τ, b, ()) = l τ) ∧
            ((ι.prime : ℕ) : ℝ) ^ (-h (ι.placeBelow F)) ≤
              ‖ι.iso
                (P.vacuumScale D.towerExp ^ 12 / t *
                  ((∏ τ : D.Φ, ((l τ).factorial : ℂ)) /
                    α.prod fun _ k ↦ (k.factorial : ℂ)) *
                  (∏ τ : D.Φ, D.periodProfile τ ^ l τ) *
                  New.modKernel (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 1 1 𝔪
                    (Pi.single y₀ 1) (.monomial α 1) (1, 1) 1)‖ := by
  let stage (s : ℕ) := ofOrdinaryCubicalSection (K s) (M s) (S s) (chart s)
    (law s) (nonzero s) (theta s) (t s) (ht s) (U s) (hU s) (X s) (hX s) (hJ s)
    (ordinary s) (frame s) (@upper s) (@level s)
  exact exists_lowerWitness_of_thetaModel_suppliers (fun s ↦ (stage s).val)
    (fun s ↦ (stage s).prop.2 h_vac) (fun s ↦ (stage s).prop.1)

end ERH.GeometricSuppliers
