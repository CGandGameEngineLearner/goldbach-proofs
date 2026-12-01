import New.Derivatives.Sharpness.GeometricSuppliers
import New.Derivatives.Vacuum.PhysicalSplitUnit

/-! # Primitive marked tangents at a completely split prime

At a split physical stage each pair of marked embeddings is separated by a unit on
some integral CM endomorphism. This lets us choose simultaneous dual test vectors
for the quotient-dual marked tangents, starting with their individual primitive lifts.
-/

noncomputable section

open New NumberField MvPowerSeries

namespace ERH.GeometricSuppliers

variable {E : Type} [Field E] [CMType E] {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]

/-- The marked action on the local integer ring at the chosen embedding. -/
def integralMark (τ : InfinitePlace E) : 𝓞 E →+* valRingCp p :=
  (((ιₚ.comp (Φ τ)).comp (algebraMap (𝓞 E) E))).codRestrict _ fun x ↦
    norm_ringOfIntegers_le (ιₚ.comp (Φ τ)) x

private lemma placeOfMark_injective (hspl : SplitsCompletely E p) :
    Function.Injective fun τ : InfinitePlace E ↦ placeOfEmb (ιₚ.comp (Φ τ)) := by
  classical
  let F := galoisClosureC E
  let e (τ : InfinitePlace E) : E →ₐ[ℚ] PadicAlgCl p :=
    (padicEmbOfPlace F).comp (toGaloisClosureC E (Φ τ))
  have he (τ : InfinitePlace E) (x : E) :
      algebraMap (PadicAlgCl p) ℂ_[p] (e τ x) = ιₚ (Φ τ x) :=
    algebraMap_padicEmbOfPlace F (toGaloisClosureC E (Φ τ) x)
  have hplace (τ : InfinitePlace E) : placeOfEmb (e τ).toRingHom = placeOfEmb (ιₚ.comp (Φ τ)) := by
    ext x
    rw [mem_placeOfEmb, mem_placeOfEmb]
    change ‖e τ (x : E)‖ < 1 ↔ ‖ιₚ (Φ τ (x : E))‖ < 1
    rw [← norm_algebraMap' ℂ_[p] (e τ (x : E)), he]
  intro i j hij
  let w := placeOfEmb (ιₚ.comp (Φ i))
  have hw : (p : 𝓞 E) ∈ w.asIdeal := natCast_mem_placeOfEmb _
  have hcard := card_filter_placeOfEmb_eq_localDeg E ((mem_finPlacesAbove_iff hp.out).2 hw)
  rw [hspl.localDeg_eq_one hw] at hcard
  have eqEmb : e i = e j := Finset.card_le_one_iff.mp hcard.le
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hplace i⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hplace j).trans hij.symm⟩)
  have hφ : Φ i = Φ j := RingHom.ext fun x ↦ ιₚ.injective <| by rw [← he, eqEmb, he]
  simpa only [mk_Φ] using congrArg InfinitePlace.mk hφ

/-- Two distinct marked embeddings of the same completely split field differ by a unit
on an algebraic integer. The integer may depend on the pair of marks. -/
theorem exists_isUnit_sub_integralMark (hspl : SplitsCompletely E p)
    {i j : InfinitePlace E} (hij : i ≠ j) :
    ∃ a : 𝓞 E, IsUnit (integralMark (p := p) i a - integralMark (p := p) j a) := by
  let w := fun τ : InfinitePlace E ↦ placeOfEmb (ιₚ.comp (Φ τ))
  have hne : (w j).asIdeal ≠ (w i).asIdeal := fun h ↦
    hij ((placeOfMark_injective hspl (IsDedekindDomain.HeightOneSpectrum.ext h)).symm)
  have hnot : ¬ (w j).asIdeal ≤ (w i).asIdeal := fun h ↦
    hne ((w j).isMaximal.eq_of_le (w i).isPrime.ne_top h)
  obtain ⟨a, hj, hi⟩ := Set.not_subset.mp hnot
  have hu : IsUnit (integralMark (p := p) i a) := isUnit_integer_iff_norm_eq_one.mpr <|
    (norm_ringOfIntegers_le (ιₚ.comp (Φ i)) a).eq_of_not_lt fun h ↦ hi ((mem_placeOfEmb _ a).mpr h)
  have hn : ¬ IsUnit (integralMark (p := p) j a) := fun h ↦
    ((mem_placeOfEmb _ a).mp hj).ne (isUnit_integer_iff_norm_eq_one.mp h)
  refine ⟨a, ?_⟩
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add
    (show IsUnit ((integralMark (p := p) i a - integralMark (p := p) j a) + integralMark (p := p) j a)
      by simpa using hu)).resolve_right hn

/-- The primitive lifts on a family of separated eigenspaces produce dual tests for
the whole family over the integer ring. -/
private theorem exists_dual_tests {R O M I : Type*} [CommRing R] [IsDomain R] [CommRing O]
    [AddCommGroup M] [Module R M] [Module O M] [SMulCommClass R O M] [Fintype I]
    {emb : I → (O →+* R)} (Q : QuotientDualMarkedTangents R O M I emb)
    (hsep : ∀ i j, i ≠ j → ∃ a : O, IsUnit (emb i a - emb j a)) (i : I) :
    ∃ m : M, (Q.markedTangent i : Module.Dual R M) m = 1 ∧
      ∀ j ≠ i, (Q.markedTangent j : Module.Dual R M) m = 0 := by
  classical
  let D (j : I) : Module.Dual R M := Q.markedTangent j
  suffices ∀ s : Finset I, ∃ m : M, D i m = 1 ∧ ∀ j ∈ s, j ≠ i → D j m = 0 by
    obtain ⟨m, hi, hj⟩ := this Finset.univ
    exact ⟨m, hi, fun j ↦ hj j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Q.lift i, Q.markedTangent_apply_lift i, by simp⟩
  | insert j s _ ih =>
    obtain ⟨m, hm, hzero⟩ := ih
    by_cases hji : j = i
    · subst j
      exact ⟨m, hm, fun k hk hki ↦ hzero k ((Finset.mem_insert.mp hk).resolve_left hki) hki⟩
    obtain ⟨a, u, hu⟩ := hsep i j (Ne.symm hji)
    let z := (↑u⁻¹ : R) • (a • m - emb j a • m)
    have eval (k : I) : D k z = (↑u⁻¹ : R) * ((emb k a - emb j a) * D k m) := by
      dsimp only [z]
      rw [LinearMap.map_smul, map_sub,
        show D k (a • m) = emb k a * D k m from (Q.markedTangent k).property a m,
        LinearMap.map_smul, smul_eq_mul, smul_eq_mul, sub_mul]
    refine ⟨z, by rw [eval, hm, mul_one, ← hu, Units.inv_mul], ?_⟩
    intro k hks hki
    rw [eval]
    rcases Finset.mem_insert.mp hks with rfl | hk
    · simp
    · simp [hzero k hk hki]

/-- On the physical marks the quotient-dual generators form a full tangent basis at a
completely split prime. Its determinant is computed in an arbitrary smooth cotangent basis. -/
theorem QuotientDualMarkedTangents.tangentBasis_of_splitsCompletely
    {M : Type*} [AddCommGroup M] [Module (valRingCp p) M] [Module (𝓞 E) M]
    [SMulCommClass (valRingCp p) (𝓞 E) M]
    (Q : QuotientDualMarkedTangents (valRingCp p) (𝓞 E) M (InfinitePlace E) (integralMark (p := p)))
    (b : Module.Basis (InfinitePlace E) (valRingCp p) M) (hspl : SplitsCompletely E p) :
    IsUnit (Matrix.of fun j i ↦ (Q.markedTangent i : Module.Dual (valRingCp p) M) (b j)) := by
  classical
  choose m hm hz using exists_dual_tests Q (fun _ _ hij ↦ exists_isUnit_sub_integralMark hspl hij)
  let L := Matrix.of fun i j ↦ b.repr (m i) j
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply Matrix.isUnit_det_of_left_inverse (B := L)
  refine Matrix.ext fun i k ↦ ?_
  have h := congrArg (Q.markedTangent k : Module.Dual (valRingCp p) M) (b.sum_repr (m i))
  simp only [map_sum, map_smul, smul_eq_mul] at h
  rw [Matrix.mul_apply]
  change (∑ j, b.repr (m i) j * (Q.markedTangent k : Module.Dual (valRingCp p) M) (b j)) = _
  rw [h, Matrix.one_apply]
  split_ifs with hik
  · subst k; exact hm i
  · exact hz i k (Ne.symm hik)

/-- Construct the ordinary chart used by `ThetaModel.ofPrimitiveOrdinaryCharts` from the
physical quotient-dual marks. The invariant derivations are read on the smooth parameters.
Only their values at the origin need to be identified with the physical cotangent pairing. -/
def _root_.ERH.VacuumDescent.OrdinaryFrameChart.ofQuotientDualMarkedTangents
    {B : AlgebraicGeometry.Scheme.{0}} (model : ERH.VacuumDescent.CubicalFibreModel B)
    {M : Type*} [AddCommGroup M] [Module (valRingCp p) M] [Module (𝓞 E) M]
    [SMulCommClass (valRingCp p) (𝓞 E) M]
    (Q : QuotientDualMarkedTangents (valRingCp p) (𝓞 E) M (InfinitePlace E) (integralMark (p := p)))
    (b : Module.Basis (InfinitePlace E) (valRingCp p) M) (hspl : SplitsCompletely E p)
    (D : InfinitePlace E → Derivation (valRingCp p)
      (MvPowerSeries (InfinitePlace E) (valRingCp p)) (MvPowerSeries (InfinitePlace E) (valRingCp p)))
    (hpair : ∀ i j, constantCoeff (D i (MvPowerSeries.X j)) =
      (Q.markedTangent i : Module.Dual (valRingCp p) M) (b j))
    (U : MvPowerSeries (InfinitePlace E) ℂ_[p]) (T : InfinitePlace E → MvPowerSeries (InfinitePlace E) ℂ_[p])
    (hT : ∀ j, constantCoeff (T j) = 0)
    (hD : ∀ i j, pderiv i (T j) = (seriesToCp (D i (MvPowerSeries.X j))).subst T) :=
  fun F hF hU add hadd poincare hP pt opens lands hQ ↦
    { centered := hT, vectorField := fun i j ↦ D i (MvPowerSeries.X j), deriv_coord := hD,
      tangentBasis := by simpa only [hpair] using Q.tangentBasis_of_splitsCompletely b hspl
      frame := F, frame_zero := hF, pullback := hU, addLaw := add, add_zero := hadd,
      poincare := poincare, addition := hP, formalPoint := pt, charts := opens,
      lands := lands, doubling := hQ : ERH.VacuumDescent.OrdinaryFrameChart model U T }

end ERH.GeometricSuppliers
