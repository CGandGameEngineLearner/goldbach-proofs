import New.Derivatives.Sharpness.LevelPrimeJetImage
import New.Derivatives.Vacuum.CubicalFibreEvaluation

/-! # Split-prime Taylor coefficients of the physical theta frame

The marked invariant vector fields are integral in smooth formal parameters. Pulling them
back along the Lie exponential makes them ordinary partial derivatives. In total degree
below the residue characteristic, the coefficient recovered by one differentiation has a
unit denominator.
-/

noncomputable section

namespace ERH.VacuumDescent

open New MvPowerSeries NumberField

variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The four split-prime conditions on a Hermitian frame and its marked coordinates
at one coefficient embedding. They can be proved before a vacuum section is chosen. -/
abbrev _root_.ERH.SplitUnitAt {σ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R]
    {p : ℕ} [Fact p.Prime] (ι : R →+* ℂ_[p])
    (U : MvPowerSeries σ R) (X : σ → MvPowerSeries σ R) : Prop :=
  ‖ι (MvPowerSeries.constantCoeff U)‖ = 1 ∧
  (∀ α : σ →₀ ℕ, α.degree < p → ‖ι (MvPowerSeries.coeff α U)‖ ≤ 1) ∧
  (∀ (τ : σ) (α : σ →₀ ℕ), α.degree < p → ‖ι (MvPowerSeries.coeff α (X τ))‖ ≤ 1) ∧
  ‖ι (Matrix.of fun τ τ' : σ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1) (X τ)).det‖ = 1

omit [Fintype σ] in
/-- A family of series closed under the marked derivatives, whose evaluations at the origin
are integral, has integral Taylor coefficients in degrees below the residue characteristic. -/
theorem norm_coeff_le_one_of_pderiv_closed (S : Set (MvPowerSeries σ ℂ_[p]))
    (h₀ : ∀ F ∈ S, ‖constantCoeff F‖ ≤ 1)
    (hderiv : ∀ F ∈ S, ∀ i, pderiv i F ∈ S) (α : σ →₀ ℕ) (hα : α.degree < p) :
    ∀ F ∈ S, ‖coeff α F‖ ≤ 1 := by
  induction hn : α.degree using Nat.strong_induction_on generalizing α with
  | ind n ih =>
    intro F hF
    by_cases hz : α = 0
    · subst α
      simpa only [coeff_zero_eq_constantCoeff_apply] using h₀ F hF
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hz
    have hpos : 1 ≤ α i := Nat.pos_of_ne_zero (by simpa using hi)
    let β : σ →₀ ℕ := α - Finsupp.single i 1
    have heq : α = β + Finsupp.single i 1 := by
      ext j
      by_cases hji : j = i
      · subst j
        simp [β, Nat.sub_add_cancel hpos]
      · simp [β, hji]
    have hdeg := congrArg Finsupp.degree heq
    rw [map_add, Finsupp.degree_single] at hdeg
    have h := ih β.degree (by omega) β (by omega) rfl (pderiv i F) (hderiv F hF i)
    have hi_lt : β i + 1 < p := lt_of_le_of_lt (Nat.succ_le_succ (Finsupp.le_degree i β)) (by omega)
    have hunit := (hp.out.coprime_iff_not_dvd.2
      (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hi_lt)).norm_natCast_eq_one ℂ_[p]
    rw [coeff_pderiv, ← heq, norm_mul, ← Nat.cast_add_one, hunit, mul_one] at h
    exact h

omit [DecidableEq σ] in
/-- Evaluation at zero commutes with substitution of centered coordinates. -/
lemma constantCoeff_subst_at_origin {R : Type*} [CommRing R]
    {κ : Type*} {T : σ → MvPowerSeries κ R} (hT : ∀ j, constantCoeff (T j) = 0)
    (F : MvPowerSeries σ R) : constantCoeff (F.subst T) = constantCoeff F := by
  have hs := hasSubst_of_constantCoeff_zero hT
  have hz := constantCoeff_subst_eq_zero hs hT (f := F - C (constantCoeff F)) (by simp)
  rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at hz
  exact hz

/-- Taylor pullback of integral functions in smooth parameters. The vector field matrix
`V i j` expresses the `i`th marked invariant derivative of the `j`th parameter. -/
theorem norm_coeff_subst_le_one_of_integral_vectorFields
    (T : σ → MvPowerSeries σ ℂ_[p]) (hT : ∀ j, constantCoeff (T j) = 0)
    (V : σ → σ → MvPowerSeries σ (valRingCp p))
    (hV : ∀ i j, pderiv i (T j) = (seriesToCp (V i j)).subst T)
    (F : MvPowerSeries σ (valRingCp p)) (α : σ →₀ ℕ) (hα : α.degree < p) :
    ‖coeff α ((seriesToCp F).subst T)‖ ≤ 1 := by
  let S := Set.range fun G : MvPowerSeries σ (valRingCp p) ↦ (seriesToCp G).subst T
  have hsubst := hasSubst_of_constantCoeff_zero hT
  refine norm_coeff_le_one_of_pderiv_closed S ?_ ?_ α hα _ ⟨F, rfl⟩
  · rintro _ ⟨G, rfl⟩
    rw [constantCoeff_subst_at_origin hT]
    exact (constantCoeff G).2
  · rintro _ ⟨G, rfl⟩ i
    refine ⟨∑ j, pderiv j G * V i j, ?_⟩
    rw [New.pderiv_subst hsubst]
    simp only [map_sum, map_mul, ← coe_substAlgHom hsubst, New.seriesToCp, New.map_pderiv, hV]

open AlgebraicGeometry CategoryTheory

/-- Read the rigidified doubling frame in a chart over the integral formal power series
ring. Dividing by its constant unit gives the representative whose value at zero is one. -/
def CubicalFibreModel.normalizedDoubling {B : Scheme.{0}} (M : CubicalFibreModel B)
    (t : Spec (CommRingCat.of (MvPowerSeries σ (valRingCp p))) ⟶ M.X)
    (ij : (Fin (2 ^ 2) → M.chart) × M.chart)
    (ht : New.LandsIn t (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens ij)) :
    MvPowerSeries σ (valRingCp p) :=
  let Q := M.frame 2 ij _ t
  let u := ((M.cubical 2).2 ij _ t ht).map constantCoeff
  C (↑u.unit⁻¹ : valRingCp p) * Q

omit [Fintype σ] [DecidableEq σ] in
private lemma constantCoeff_normalizedDoubling {B : Scheme.{0}} (M : CubicalFibreModel B)
    (t : Spec (CommRingCat.of (MvPowerSeries σ (valRingCp p))) ⟶ M.X)
    (ij : (Fin (2 ^ 2) → M.chart) × M.chart) (ht) :
    constantCoeff (M.normalizedDoubling t ij ht) = 1 := by
  simp only [CubicalFibreModel.normalizedDoubling, map_mul, constantCoeff_C]
  exact Units.inv_mul _

/-- The local data for comparing a fixed physical Hermitian frame with the cubical line:
the invariant vector fields in integral parameters, their tangent basis, and the
Poincaré and doubling identities in those parameters. The same tuple `T` pulls the
frame back to the marked Lie coordinates. -/
structure OrdinaryFrameChart {B : Scheme.{0}} (M : CubicalFibreModel B)
    (U : MvPowerSeries σ ℂ_[p]) (T : σ → MvPowerSeries σ ℂ_[p]) where
  centered : ∀ j, constantCoeff (T j) = 0
  vectorField : σ → σ → MvPowerSeries σ (valRingCp p)
  deriv_coord : ∀ i j, pderiv i (T j) = (seriesToCp (vectorField i j)).subst T
  tangentBasis : IsUnit (Matrix.of fun j i ↦ constantCoeff (vectorField i j))
  frame : MvPowerSeries σ ℂ_[p]
  frame_zero : constantCoeff frame = 1
  pullback : U = frame.subst T
  addLaw : σ → MvPowerSeries (σ ⊕ σ) ℂ_[p]
  add_zero : ∀ i, constantCoeff (addLaw i) = 0
  poincare : MvPowerSeries (σ ⊕ σ) (valRingCp p)
  addition : frame.subst addLaw = rename Sum.inl frame * rename Sum.inr frame * seriesToCp poincare
  formalPoint : Spec (CommRingCat.of (MvPowerSeries σ (valRingCp p))) ⟶ M.X
  charts : (Fin (2 ^ 2) → M.chart) × M.chart
  lands : New.LandsIn formalPoint
    (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens charts)
  doubling : frame.subst (fun i ↦ (addLaw i).subst (Sum.elim MvPowerSeries.X MvPowerSeries.X)) =
    frame ^ 4 * seriesToCp (M.normalizedDoubling formalPoint charts lands)

/-- Pullback along a centered chart preserves rigidification at the origin. The
coefficient is exactly one, hence can be read through a different embedding. -/
theorem OrdinaryFrameChart.map_constantCoeff_eq_one {B : Scheme.{0}} {M : CubicalFibreModel B}
    {R : Type} [CommRing R] (ι : R →+* ℂ_[p]) (U : MvPowerSeries σ R)
    {T : σ → MvPowerSeries σ ℂ_[p]} (A : OrdinaryFrameChart M (U.map ι) T) :
    ι (constantCoeff U) = 1 := by
  rw [← constantCoeff_map, A.pullback, constantCoeff_subst_at_origin A.centered, A.frame_zero]

/-- The rigidified addition and doubling laws make the frame an integral unit in the
smooth parameters, before its pullback along the marked exponential. -/
theorem OrdinaryFrameChart.exists_integral_frame {B : Scheme.{0}} {M : CubicalFibreModel B}
    {U : MvPowerSeries σ ℂ_[p]} {T : σ → MvPowerSeries σ ℂ_[p]}
    (A : OrdinaryFrameChart M U T) (hp2 : p ≠ 2) :
    ∃ F : MvPowerSeries σ (valRingCp p), IsUnit F ∧ A.frame = seriesToCp F := by
  have hP := congrArg constantCoeff A.addition
  rw [constantCoeff_subst_at_origin A.add_zero, map_mul, map_mul, constantCoeff_rename,
    constantCoeff_rename, A.frame_zero, one_mul, one_mul] at hP
  have hP0 : constantCoeff A.poincare = 1 := Subtype.ext hP.symm
  have htwo : IsUnit (2 : valRingCp p) := isUnit_integer_iff_norm_eq_one.mpr <| by
    change ‖(2 : ℂ_[p])‖ = 1
    simpa using (hp.out.coprime_iff_not_dvd.2 (fun h ↦ hp2
      ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h))).norm_natCast_eq_one ℂ_[p]
  exact LevelPrimeJetImage.isUnit_series_of_poincare_and_cubical_unit
    htwo A.frame_zero A.add_zero hP0 A.addition
    (constantCoeff_normalizedDoubling M _ _ A.lands) A.doubling

/-- At an odd prime the two rigidified multiplication identities recover the integral
Hermitian frame. Differentiating the pullback recovers both the coordinate coefficients
through degree `p - 1` and the marked Jacobian. -/
theorem OrdinaryFrameChart.splitUnitAt {B : Scheme.{0}} {M : CubicalFibreModel B}
    {R : Type} [CommRing R] (ι : R →+* ℂ_[p]) (U : MvPowerSeries σ R)
    (X : σ → MvPowerSeries σ R) (A : OrdinaryFrameChart M (U.map ι) (fun j ↦ (X j).map ι))
    (hp2 : p ≠ 2) : ERH.SplitUnitAt ι U X := by
  let T := fun j ↦ (X j).map ι
  have hT : ∀ j, constantCoeff (T j) = 0 := A.centered
  obtain ⟨F, _, hF⟩ := A.exists_integral_frame hp2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [A.map_constantCoeff_eq_one ι U, norm_one]
  · intro α hα
    rw [← coeff_map, A.pullback, hF]
    exact norm_coeff_subst_le_one_of_integral_vectorFields T hT _ A.deriv_coord F α hα
  · intro j α hα
    have h := norm_coeff_subst_le_one_of_integral_vectorFields T hT _ A.deriv_coord
      (MvPowerSeries.X j) α hα
    simpa only [seriesToCp, map_X, subst_X (hasSubst_of_constantCoeff_zero hT), T, coeff_map] using h
  · let J := Matrix.of fun j i ↦ constantCoeff (A.vectorField i j)
    have hentry (j i : σ) :
        ι (coeff (Finsupp.single i 1) (X j)) = ((J j i : valRingCp p) : ℂ_[p]) := by
      have h := congrArg (coeff 0) (A.deriv_coord i j)
      rw [coeff_pderiv, zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero,
        zero_add, mul_one, coeff_zero_eq_constantCoeff_apply, constantCoeff_subst_at_origin hT] at h
      change ι (coeff (Finsupp.single i 1) (X j)) =
        (valRingCp p).subtype (constantCoeff (A.vectorField i j))
      rw [coeff_map, seriesToCp, constantCoeff_map] at h
      exact h
    have hJ : ι.mapMatrix (Matrix.of fun j i ↦ coeff (Finsupp.single i 1) (X j)) =
        (valRingCp p).subtype.mapMatrix J := Matrix.ext hentry
    rw [RingHom.map_det, hJ, ← RingHom.map_det]
    exact isUnit_integer_iff_norm_eq_one.mp ((Matrix.isUnit_iff_isUnit_det J).mp A.tangentBasis)

/-- A completely split prime in a physical stage is odd: the stage contains `i`,
so `2 = i(1-i)²` would have ramification index at least two. -/
theorem ne_two_of_splitsCompletely {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) [PadicPlace p] (hspl : SplitsCompletely (P.E s) p) : p ≠ 2 := by
  rintro rfl
  let w : FinPlace (P.E s) := placeOfEmb (ιₚ.comp (Φ (P.basePlaceE s)))
  have hw : (2 : 𝓞 (P.E s)) ∈ w.asIdeal := natCast_mem_placeOfEmb (p := 2) _
  obtain ⟨i, hi, _⟩ := HasPrimitiveRoot5040.exists_mul_self_eq_neg_one (E := P.E s)
  have hs : (1 - i) ^ 2 = -2 * i := by linear_combination hi
  have hm : 1 - i ∈ w.asIdeal := w.isPrime.mem_of_pow_mem 2 (hs ▸ w.asIdeal.mul_mem_right i (neg_mem hw))
  apply hspl.notMem_sq hw
  have heq : (2 : 𝓞 (P.E s)) = i * (1 - i) ^ 2 := by rw [hs]; linear_combination 2 * hi
  change (2 : 𝓞 (P.E s)) ∈ w.asIdeal ^ 2
  rw [heq]
  exact (w.asIdeal ^ 2).mul_mem_left i (Ideal.pow_mem_pow hm 2)

end ERH.VacuumDescent
