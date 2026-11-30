import DedekindZetaZeroFree.LFunctions.Hecke.CompletedRayZetaRegularization
import DedekindZetaZeroFree.LFunctions.Hecke.ReciprocalGammaFactorStripBounds
import DedekindZetaZeroFree.LFunctions.Hecke.Growth.FunctionalEquationRemainder
import DedekindZetaZeroFree.Analysis.PhragmenLindelof.PolynomialBoundaryBounds
import DedekindZetaZeroFree.Adeles.Lattices.TraceIdealDuality
import DedekindZetaZeroFree.Theta.Unfolding.ParityOrbitSlabMellin
import DedekindZetaZeroFree.Theta.Unfolding.ParitySlabAbsoluteSummability
import DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterDescent
import New.Reduction.Zeros.HeckeLogDeriv

/-!
# Polynomial vertical-strip convexity for Hecke L-functions over every number field

Using the completed ray-class zeta regularization from `DedekindZetaZeroFree`, this file proves
for **every** number field `k`:

* `New.norm_entireRayHeckeL_le_poly_uniform`: modulus-uniform polynomial vertical-strip growth
  `‖L w‖ ≤ ((m.absNorm : ℝ) + 3 + |w.im|) ^ A₀` on `-1 / 10 ≤ w.re ≤ 4` (covering the entire
  critical strip `[0, 1]` and beyond) for every `IsEntireRayHeckeL k η L`, derived via
  Phragmén–Lindelöf (`norm_le_on_closed_strip_of_polynomial_boundary`) from the functional equation
  of `RayTheta.Pδ`, dual-lattice Mellin unfolding, and the reflected Gamma-ratio bounds of
  `HeckeLogDeriv.lean`.
* `New.norm_entireNormHeckeL_le_poly_uniform` & `New.norm_entireNormHeckeL_le_poly`: the
  specialisation to `normRayClassChar k χ`.
-/

noncomputable section

open Complex Real Set Filter Topology MeasureTheory Metric DirichletCharacter NumberField
open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
open scoped Classical ComplexConjugate nonZeroDivisors

namespace New

private lemma conjugate_invol {k : Type} [Field k] (σ : k →+* ℂ) :
    ComplexEmbedding.conjugate (ComplexEmbedding.conjugate σ) = σ := by
  ext x
  simp [ComplexEmbedding.conjugate]

/-! ### Section 2: Dual-lattice bijection, `U_m`-action, and orbit summability -/

section DualUnfolding

variable {K : Type} [Field K] [NumberField K]

/-- Nonzero elements of the trace-dual fractional ideal `(D.a * D.m)^*` of `D : RayCoset.Data K`. -/
private abbrev DualElem (D : RayCoset.Data K) : Type :=
  {α : K // α ∈ (Theta.traceDualIdealUnit K (RayCoset.productIdealUnit D) :
      FractionalIdeal (𝓞 K)⁰ K) ∧ α ≠ 0}

/-- Embedding of `DualElem D` into `Theta.dualLattice (RayCoset.normalizedLattice D)`. -/
private def dualEmbed (D : RayCoset.Data K) (α : DualElem D) :
    mixedEmbedding.euclidean.mixedSpace K :=
  (RayCoset.normalizationScale D)⁻¹ • Theta.traceConjugation K (Theta.traceEmbedding K α.1)

private lemma dualEmbed_injective (D : RayCoset.Data K) :
    Function.Injective (dualEmbed D) := by
  intro α β h
  have h1 := (smul_right_injective _ (inv_ne_zero (RayCoset.normalizationScale_pos D).ne')).eq_iff.1 h
  have h2 := (Theta.traceConjugation K).injective h1
  apply Subtype.ext
  apply mixedEmbedding_injective K
  simpa [Theta.traceEmbedding] using congrArg (Theta.traceToMixed K) h2

private lemma dualEmbed_ne_zero (D : RayCoset.Data K) (α : DualElem D) :
    dualEmbed D α ≠ 0 := by
  intro h
  have h1 : Theta.traceConjugation K (Theta.traceEmbedding K α.1) = 0 := by
    have := congrArg (RayCoset.normalizationScale D • ·) h
    simpa [dualEmbed, smul_smul, (RayCoset.normalizationScale_pos D).ne'] using this
  have h2 : Theta.traceEmbedding K α.1 = 0 := (Theta.traceConjugation K).map_eq_zero_iff.1 h1
  have h3 : mixedEmbedding K α.1 = 0 := by
    simpa [Theta.traceEmbedding] using congrArg (Theta.traceToMixed K) h2
  exact α.2.2 (mixedEmbedding_injective K (h3.trans (map_zero _).symm))

private lemma dualEmbed_mem_dualLattice (D : RayCoset.Data K) (α : DualElem D) :
    dualEmbed D α ∈ Theta.dualLattice (RayCoset.normalizedLattice D) := by
  let := RayCoset.normalizedLattice_discrete D
  let := RayCoset.normalizedLattice_isZLattice D
  rw [Theta.mem_dualLattice_iff]
  rintro ⟨v, hv⟩
  have hx_mem : (RayCoset.scaleEquiv D).symm v ∈
      Theta.traceIdealLattice K (RayCoset.productIdealUnit D) := by
    rw [RayCoset.normalizedLattice_eq_comap] at hv
    exact hv
  have hy_mem : Theta.traceConjugation K (Theta.traceEmbedding K α.1) ∈
      Theta.dualLattice (Theta.traceIdealLattice K (RayCoset.productIdealUnit D)) := by
    rw [Theta.dualLattice_traceIdealLattice]
    exact Submodule.mem_map.2 ⟨Theta.traceEmbedding K α.1,
      (Theta.traceEmbedding_mem_traceIdealLattice K _).2 α.2.1, rfl⟩
  obtain ⟨n, hn⟩ := (Theta.mem_dualLattice_iff _ _).1 hy_mem ⟨_, hx_mem⟩
  refine ⟨n, ?_⟩
  have hscale : (RayCoset.scaleEquiv D).symm v = (RayCoset.normalizationScale D)⁻¹ • v := rfl
  rw [dualEmbed, real_inner_smul_left, ← real_inner_smul_right, ← hscale]
  exact hn

/-- Bijection between `DualElem D` and nonzero points of
`Theta.dualLattice (RayCoset.normalizedLattice D)`. -/
private def dualLatticeEquiv (D : RayCoset.Data K) :
    DualElem D ≃
      {lam : Theta.dualLattice (RayCoset.normalizedLattice D) //
        (lam : mixedEmbedding.euclidean.mixedSpace K) ≠ 0} :=
  Equiv.ofBijective
    (fun α ↦ ⟨⟨dualEmbed D α, dualEmbed_mem_dualLattice D α⟩, dualEmbed_ne_zero D α⟩)
    ⟨fun α β h ↦ dualEmbed_injective D (by simpa using congrArg (fun x ↦ (x.1 : _)) h),
     by
      rintro ⟨⟨lam, hlam_mem⟩, hlam_ne⟩
      have hrlam_mem : RayCoset.normalizationScale D • lam ∈
          Theta.dualLattice (Theta.traceIdealLattice K (RayCoset.productIdealUnit D)) := by
        rw [Theta.mem_dualLattice_iff]
        intro y
        have hxy : RayCoset.normalizationScale D • y.1 ∈ RayCoset.normalizedLattice D := by
          rw [RayCoset.normalizedLattice_eq_comap]
          change (RayCoset.scaleEquiv D).symm (RayCoset.scaleEquiv D y.1) ∈
            Theta.traceIdealLattice K (RayCoset.productIdealUnit D)
          rw [ContinuousLinearEquiv.symm_apply_apply]
          exact y.2
        obtain ⟨n, hn⟩ := (Theta.mem_dualLattice_iff _ _).1 hlam_mem ⟨_, hxy⟩
        refine ⟨n, ?_⟩
        rw [real_inner_smul_left, ← real_inner_smul_right]
        exact hn
      rw [Theta.dualLattice_traceIdealLattice] at hrlam_mem
      obtain ⟨v, hv_mem, hv_eq⟩ := Submodule.mem_map.1 hrlam_mem
      obtain ⟨α, hα_mem, rfl⟩ := Theta.exists_traceEmbedding_eq_of_mem_traceIdealLattice K _ hv_mem
      have hα_ne : α ≠ 0 := by
        intro h0
        subst h0
        have hzero : RayCoset.normalizationScale D • lam = 0 := by
          simpa [Theta.traceEmbedding] using hv_eq.symm
        exact hlam_ne ((smul_eq_zero.1 hzero).resolve_left (RayCoset.normalizationScale_pos D).ne')
      refine ⟨⟨α, hα_mem, hα_ne⟩, Subtype.ext (Subtype.ext ?_)⟩
      change (RayCoset.normalizationScale D)⁻¹ •
        Theta.traceConjugation K (Theta.traceEmbedding K α) = lam
      have hv' : Theta.traceConjugation K (Theta.traceEmbedding K α) =
          RayCoset.normalizationScale D • lam := hv_eq
      rw [hv', smul_smul, inv_mul_cancel₀ (RayCoset.normalizationScale_pos D).ne', one_smul]⟩

/-- Action of `u : RayCoset.U K D.m` on `DualElem D` by multiplication by `u⁻¹`. -/
private def dualSmul (D : RayCoset.Data K) (u : RayCoset.U K D.m) (α : DualElem D) : DualElem D :=
  ⟨(((u⁻¹ : RayCoset.U K D.m) : (𝓞 K)ˣ) : 𝓞 K) * α.1,
    by
      have hsmul := ((Theta.traceDualIdealUnit K (RayCoset.productIdealUnit D) :
        FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).smul_mem
        (((u⁻¹ : RayCoset.U K D.m) : (𝓞 K)ˣ) : 𝓞 K) α.2.1
      simpa [Algebra.smul_def] using hsmul,
    mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.2 (Units.ne_zero _)) α.2.2⟩

private instance dualMulAction (D : RayCoset.Data K) :
    MulAction (RayCoset.U K D.m) (DualElem D) where
  smul := dualSmul D
  one_smul α := Subtype.ext (by
    change ((((1⁻¹ : RayCoset.U K D.m) : (𝓞 K)ˣ) : 𝓞 K) : K) * α.1 = α.1
    simp)
  mul_smul u v α := Subtype.ext (by
    change (((( (u * v)⁻¹ : RayCoset.U K D.m) : (𝓞 K)ˣ) : 𝓞 K) : K) * α.1 =
      ((((u⁻¹ : RayCoset.U K D.m) : (𝓞 K)ˣ) : 𝓞 K) : K) *
        (((((v⁻¹ : RayCoset.U K D.m) : (𝓞 K)ˣ) : 𝓞 K) : K) * α.1)
    simp only [mul_inv_rev, Subgroup.coe_mul, Units.val_mul, map_mul]
    ring)

private lemma dualSmul_val (D : RayCoset.Data K) (u : RayCoset.U K D.m) (α : DualElem D) :
    (u • α).1 = ((((u⁻¹ : RayCoset.U K D.m) : (𝓞 K)ˣ) : 𝓞 K) : K) * α.1 := rfl

private lemma dualPhase_smul (D : RayCoset.Data K) (u : RayCoset.U K D.m) (α : DualElem D) :
    Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
      (inner ℝ (dualEmbed D (u • α)) (RayCoset.normalizedBasepoint D) : ℂ)) =
    Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
      (inner ℝ (dualEmbed D α) (RayCoset.normalizedBasepoint D) : ℂ)) := by
  have hinner (β : DualElem D) :
      inner ℝ (dualEmbed D β) (RayCoset.normalizedBasepoint D) =
        Algebra.trace ℚ K ((D.b : K) * β.1) := by
    rw [dualEmbed, RayCoset.normalizedBasepoint, RayCoset.normalizedEmbedding_apply,
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      inv_mul_cancel₀ (RayCoset.normalizationScale_pos D).ne', one_mul, real_inner_comm,
      Theta.inner_traceEmbedding_traceConjugation]
  have hdiff : ∃ n : ℤ,
      inner ℝ (dualEmbed D (u • α)) (RayCoset.normalizedBasepoint D) -
        inner ℝ (dualEmbed D α) (RayCoset.normalizedBasepoint D) = (n : ℝ) := by
    rw [hinner (u • α), hinner α]
    let uinv : 𝓞 K := (((u⁻¹ : RayCoset.U K D.m) : (𝓞 K)ˣ) : 𝓞 K)
    have huinv_sub : uinv - 1 ∈ D.m := (u⁻¹).2.1
    have hmem_am : D.b * (uinv - 1) ∈ D.a * D.m := Ideal.mul_mem_mul D.basepoint_mem huinv_sub
    have hlat : Theta.traceEmbedding K ((D.b * (uinv - 1) : 𝓞 K) : K) ∈
        Theta.traceIdealLattice K (RayCoset.productIdealUnit D) := by
      rw [Theta.traceEmbedding_mem_traceIdealLattice, RayCoset.productIdealUnit,
        FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
      exact ⟨D.b * (uinv - 1), hmem_am, rfl⟩
    have hy_mem : Theta.traceConjugation K (Theta.traceEmbedding K α.1) ∈
        Theta.dualLattice (Theta.traceIdealLattice K (RayCoset.productIdealUnit D)) := by
      rw [Theta.dualLattice_traceIdealLattice]
      exact Submodule.mem_map.2 ⟨Theta.traceEmbedding K α.1,
        (Theta.traceEmbedding_mem_traceIdealLattice K _).2 α.2.1, rfl⟩
    obtain ⟨n, hn⟩ := (Theta.mem_dualLattice_iff _ _).1 hy_mem ⟨_, hlat⟩
    refine ⟨n, ?_⟩
    rw [real_inner_comm, Theta.inner_traceEmbedding_traceConjugation] at hn
    have halg : (D.b : K) * (u • α).1 - (D.b : K) * α.1 =
        ((D.b * (uinv - 1) : 𝓞 K) : K) * α.1 := by
      change (D.b : K) * ((uinv : K) * α.1) - (D.b : K) * α.1 = _
      push_cast
      ring
    rw [← Rat.cast_sub, ← map_sub, halg]
    exact hn
  obtain ⟨n, hn⟩ := hdiff
  have heq : inner ℝ (dualEmbed D (u • α)) (RayCoset.normalizedBasepoint D) =
      inner ℝ (dualEmbed D α) (RayCoset.normalizedBasepoint D) + (n : ℝ) := by linarith
  rw [heq]
  push_cast
  rw [mul_add, Complex.exp_add]
  have h2pi : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) = 1 := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I n
  rw [h2pi, mul_one]

private lemma traceToMixed_traceConjugation_fst (x : mixedEmbedding.euclidean.mixedSpace K)
    (v : RayCoset.RealPlaces K) :
    (Theta.traceToMixed K (Theta.traceConjugation K x)).1 v = (Theta.traceToMixed K x).1 v := rfl

private lemma traceToMixed_traceConjugation_snd (x : mixedEmbedding.euclidean.mixedSpace K)
    (v : {w : InfinitePlace K // w.IsComplex}) :
    (Theta.traceToMixed K (Theta.traceConjugation K x)).2 v =
      conj ((Theta.traceToMixed K x).2 v) := by
  change (Real.sqrt 2)⁻¹ • conj ((WithLp.ofLp x).2 v) =
    conj ((Real.sqrt 2)⁻¹ • (WithLp.ofLp x).2 v)
  rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]

private lemma dualEmbed_real_coord (D : RayCoset.Data K) (α : DualElem D)
    (v : RayCoset.RealPlaces K) :
    (Theta.traceToMixed K (dualEmbed D α)).1 v =
      (RayCoset.normalizationScale D)⁻¹ * RayCoset.realEmbedding K v α.1 := by
  rw [dualEmbed, map_smul, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
    traceToMixed_traceConjugation_fst]
  simp only [Theta.traceEmbedding, ContinuousLinearEquiv.apply_symm_apply,
    mixedEmbedding.mixedEmbedding_apply_isReal, RayCoset.realEmbedding]

private lemma dualEmbed_complex_coord (D : RayCoset.Data K) (α : DualElem D)
    (v : {w : InfinitePlace K // w.IsComplex}) :
    (Theta.traceToMixed K (dualEmbed D α)).2 v =
      (RayCoset.normalizationScale D)⁻¹ • conj (v.1.embedding α.1) := by
  rw [dualEmbed, map_smul, Prod.smul_snd, Pi.smul_apply,
    traceToMixed_traceConjugation_snd]
  simp only [Theta.traceEmbedding, ContinuousLinearEquiv.apply_symm_apply,
    mixedEmbedding.mixedEmbedding_apply_isComplex]

private lemma dualEmbed_real_ne_zero (D : RayCoset.Data K) (α : DualElem D)
    (v : RayCoset.RealPlaces K) :
    (Theta.traceToMixed K (dualEmbed D α)).1 v ≠ 0 := by
  rw [dualEmbed_real_coord]
  exact mul_ne_zero (inv_ne_zero (RayCoset.normalizationScale_pos D).ne')
    ((map_ne_zero _).2 α.2.2)

private lemma dualEmbed_complex_ne_zero (D : RayCoset.Data K) (α : DualElem D)
    (v : {w : InfinitePlace K // w.IsComplex}) :
    (Theta.traceToMixed K (dualEmbed D α)).2 v ≠ 0 := by
  rw [dualEmbed_complex_coord]
  exact smul_ne_zero (inv_ne_zero (RayCoset.normalizationScale_pos D).ne')
    (star_ne_zero.2 ((map_ne_zero _).2 α.2.2))

private lemma NInfty_dualEmbed (D : RayCoset.Data K) (α : DualElem D) :
    RayParity.«N∞» K (dualEmbed D α) =
      (Ideal.absNorm D.a : ℝ) * |(Algebra.norm ℚ α.1 : ℝ)| := by
  rw [RayParity.NInfty_eq_prod]
  have hr_pos : 0 < RayCoset.normalizationScale D := RayCoset.normalizationScale_pos D
  have hpow : (RayCoset.normalizationScale D)⁻¹ ^ Module.finrank ℚ K = (Ideal.absNorm D.a : ℝ) := by
    have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by
      exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
    have ha : 0 < (Ideal.absNorm D.a : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 D.ideal_ne_bot)
    rw [RayCoset.normalizationScale, ← Real.rpow_neg ha.le, neg_neg, ← Real.rpow_natCast,
      ← Real.rpow_mul ha.le, inv_mul_cancel₀ hn, Real.rpow_one]
  have h1 : (∏ v : RayCoset.RealPlaces K, |(Theta.traceToMixed K (dualEmbed D α)).1 v|) =
      (RayCoset.normalizationScale D)⁻¹ ^ InfinitePlace.nrRealPlaces K *
        ∏ v : RayCoset.RealPlaces K, |RayCoset.realEmbedding K v α.1| := by
    simp_rw [dualEmbed_real_coord, abs_mul, abs_of_pos (inv_pos.2 hr_pos), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ]
  have h2 : (∏ v : {w : InfinitePlace K // w.IsComplex},
      ‖(Theta.traceToMixed K (dualEmbed D α)).2 v‖ ^ 2) =
      (RayCoset.normalizationScale D)⁻¹ ^ (2 * InfinitePlace.nrComplexPlaces K) *
        ∏ v : {w : InfinitePlace K // w.IsComplex}, ‖v.1.embedding α.1‖ ^ 2 := by
    simp_rw [dualEmbed_complex_coord, norm_smul, Real.norm_of_nonneg (inv_pos.2 hr_pos).le,
      Complex.norm_conj, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← pow_mul]
  have hnorm_prod : (∏ v : RayCoset.RealPlaces K, |RayCoset.realEmbedding K v α.1|) *
      (∏ v : {w : InfinitePlace K // w.IsComplex}, ‖v.1.embedding α.1‖ ^ 2) =
      |(Algebra.norm ℚ α.1 : ℝ)| := by
    have h := RayParity.NInfty_eq_prod K (Theta.traceEmbedding K α.1)
    have hL : RayParity.«N∞» K (Theta.traceEmbedding K α.1) = |(Algebra.norm ℚ α.1 : ℝ)| := by
      rw [RayParity.«N∞», Theta.traceEmbedding, ContinuousLinearEquiv.apply_symm_apply,
        mixedEmbedding.norm_eq_norm, Rat.cast_abs]
    rw [hL] at h
    rw [h]
    refine congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun v _ ↦ by
        simp [Theta.traceEmbedding, mixedEmbedding.mixedEmbedding_apply_isReal,
          RayCoset.realEmbedding])
      (Finset.prod_congr rfl fun v _ ↦ by
        simp [Theta.traceEmbedding, mixedEmbedding.mixedEmbedding_apply_isComplex])
  rw [h1, h2]
  calc (RayCoset.normalizationScale D)⁻¹ ^ InfinitePlace.nrRealPlaces K *
        (∏ v : RayCoset.RealPlaces K, |RayCoset.realEmbedding K v α.1|) *
        ((RayCoset.normalizationScale D)⁻¹ ^ (2 * InfinitePlace.nrComplexPlaces K) *
          ∏ v : {w : InfinitePlace K // w.IsComplex}, ‖v.1.embedding α.1‖ ^ 2)
      = (RayCoset.normalizationScale D)⁻¹ ^
          (InfinitePlace.nrRealPlaces K + 2 * InfinitePlace.nrComplexPlaces K) *
          ((∏ v : RayCoset.RealPlaces K, |RayCoset.realEmbedding K v α.1|) *
            ∏ v : {w : InfinitePlace K // w.IsComplex}, ‖v.1.embedding α.1‖ ^ 2) := by
          rw [pow_add]; ring
    _ = (Ideal.absNorm D.a : ℝ) * |(Algebra.norm ℚ α.1 : ℝ)| := by
          rw [InfinitePlace.card_add_two_mul_card_eq_rank, hpow, hnorm_prod]

private lemma norm_sq_mixedSpace (z : mixedEmbedding.euclidean.mixedSpace K) :
    ‖z‖ ^ 2 = (∑ v : RayCoset.RealPlaces K, ‖(Theta.traceToMixed K z).1 v‖ ^ 2) +
      ∑ v : {w : InfinitePlace K // w.IsComplex},
        2 * ‖(Theta.traceToMixed K z).2 v‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h_unscale : (Theta.traceToMixed K z).2 v =
      (Real.sqrt 2)⁻¹ • ((WithLp.snd z).ofLp v) := rfl
  rw [h_unscale, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
    Real.sq_sqrt zero_le_two]
  ring

private lemma gδ_Q_dualEmbed_smul (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K))
    (α : DualElem D) (u : RayCoset.U K D.m) (q : InfinitePlace K → ℝ) :
    RayParity.gδ K δ (RayParity.Q K q (dualEmbed D (u • α))) =
      RayParity.gδ K δ (RayParity.Q K (fun v ↦ q v * (RayCoset.absEmbedding D.m u v)⁻¹)
        (dualEmbed D α)) := by
  have huinv_mul : (((u⁻¹ : RayCoset.U K D.m) : (𝓞 K)ˣ) : 𝓞 K) * (u.1 : 𝓞 K) = 1 :=
    Units.inv_mul u.1
  have huinv_real (v : RayCoset.RealPlaces K) :
      RayCoset.realEmbedding K v ((((u⁻¹ : RayCoset.U K D.m) : (𝓞 K)ˣ) : 𝓞 K) : K) =
        (RayCoset.absEmbedding D.m u v.1)⁻¹ := by
    have hprod : RayCoset.realEmbedding K v ((((u⁻¹ : RayCoset.U K D.m) : (𝓞 K)ˣ) : 𝓞 K) : K) *
        RayCoset.realEmbedding K v ((u.1 : 𝓞 K) : K) = 1 := by
      rw [← map_mul, ← map_mul, huinv_mul, map_one, map_one]
    have habs_eq : RayCoset.absEmbedding D.m u v.1 =
        RayCoset.realEmbedding K v ((u.1 : 𝓞 K) : K) := by
      change v.1 ((u.1 : 𝓞 K) : K) = _
      rw [← InfinitePlace.norm_embedding_of_isReal v.2, Real.norm_eq_abs]
      exact abs_of_pos (u.2.2 (RayCoset.realEmbedding K v))
    rw [habs_eq]
    exact eq_inv_of_mul_eq_one_left hprod
  have huinv_cx (v : {w : InfinitePlace K // w.IsComplex}) :
      ‖v.1.embedding ((((u⁻¹ : RayCoset.U K D.m) : (𝓞 K)ˣ) : 𝓞 K) : K)‖ =
        (RayCoset.absEmbedding D.m u v.1)⁻¹ := by
    have hprod : v.1.embedding ((((u⁻¹ : RayCoset.U K D.m) : (𝓞 K)ˣ) : 𝓞 K) : K) *
        v.1.embedding ((u.1 : 𝓞 K) : K) = 1 := by
      rw [← map_mul, ← map_mul, huinv_mul, map_one, map_one]
    have hn : ‖v.1.embedding ((((u⁻¹ : RayCoset.U K D.m) : (𝓞 K)ˣ) : 𝓞 K) : K)‖ *
        RayCoset.absEmbedding D.m u v.1 = 1 := by
      change ‖v.1.embedding _‖ * v.1 ((u.1 : 𝓞 K) : K) = 1
      rw [← InfinitePlace.norm_embedding_eq, ← norm_mul, hprod, norm_one]
    exact eq_inv_of_mul_eq_one_left hn
  have hQ_real (q' : InfinitePlace K → ℝ) (β : DualElem D) (v : RayCoset.RealPlaces K) :
      (Theta.traceToMixed K (RayParity.Q K q' (dualEmbed D β))).1 v =
        q' v.1 * ((RayCoset.normalizationScale D)⁻¹ * RayCoset.realEmbedding K v β.1) := by
    simp only [RayParity.Q, ContinuousLinearEquiv.apply_symm_apply,
      mixedEmbedding.mixedSpaceOfRealSpace_apply, Prod.fst_mul, Pi.mul_apply, dualEmbed_real_coord]
  have hQ_cx (q' : InfinitePlace K → ℝ) (β : DualElem D) (v : {w : InfinitePlace K // w.IsComplex}) :
      ‖(Theta.traceToMixed K (RayParity.Q K q' (dualEmbed D β))).2 v‖ ^ 2 =
        (RayCoset.normalizationScale D)⁻¹ ^ 2 * (q' v.1 * ‖v.1.embedding β.1‖) ^ 2 := by
    have h1 : (Theta.traceToMixed K (RayParity.Q K q' (dualEmbed D β))).2 v =
        (q' v.1 : ℂ) * ((RayCoset.normalizationScale D)⁻¹ • conj (v.1.embedding β.1)) := by
      simp only [RayParity.Q, ContinuousLinearEquiv.apply_symm_apply,
        mixedEmbedding.mixedSpaceOfRealSpace_apply, Prod.snd_mul, Pi.mul_apply,
        dualEmbed_complex_coord]
    rw [h1, norm_mul, Complex.norm_real, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      Complex.norm_conj, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have hprod_eq :
      (∏ v ∈ δ, (Theta.traceRealCoordinateCLM K v (RayParity.Q K q (dualEmbed D (u • α))) : ℂ)) =
      (∏ v ∈ δ, (Theta.traceRealCoordinateCLM K v
        (RayParity.Q K (fun v ↦ q v * (RayCoset.absEmbedding D.m u v)⁻¹) (dualEmbed D α)) : ℂ)) := by
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    congr 1
    rw [RayParity.traceRealCoordinateCLM_eq_traceToMixed,
      RayParity.traceRealCoordinateCLM_eq_traceToMixed, hQ_real, hQ_real, dualSmul_val, map_mul,
      huinv_real]
    ring
  have hnorm_eq :
      ‖RayParity.Q K q (dualEmbed D (u • α))‖ ^ 2 =
      ‖RayParity.Q K (fun v ↦ q v * (RayCoset.absEmbedding D.m u v)⁻¹) (dualEmbed D α)‖ ^ 2 := by
    rw [norm_sq_mixedSpace, norm_sq_mixedSpace]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hQ_real, hQ_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, dualSmul_val,
        map_mul, huinv_real]
      ring
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hQ_cx, hQ_cx, dualSmul_val, map_mul, norm_mul, huinv_cx]
      ring
  have hnorm_eq' :
      ‖RayParity.Q K q (dualEmbed D (u • α))‖ =
      ‖RayParity.Q K (fun v ↦ q v * (RayCoset.absEmbedding D.m u v)⁻¹) (dualEmbed D α)‖ := by
    nlinarith [norm_nonneg (RayParity.Q K q (dualEmbed D (u • α))),
      norm_nonneg (RayParity.Q K (fun v ↦ q v * (RayCoset.absEmbedding D.m u v)⁻¹) (dualEmbed D α))]
  rw [RayParity.gδ, RayParity.gδ, hprod_eq, Theta.latticeGaussian, Theta.latticeGaussian, hnorm_eq']

private abbrev DualOrbit (D : RayCoset.Data K) : Type :=
  Quotient (MulAction.orbitRel (RayCoset.U K D.m) (DualElem D))

private lemma dual_smul_injective (D : RayCoset.Data K) (α : DualElem D) :
    Function.Injective (fun u : RayCoset.U K D.m ↦ u • α) := by
  intro u v h
  have h1 : (((u⁻¹ : RayCoset.U K D.m) : (𝓞 K)ˣ) : K) * α.1 =
      (((v⁻¹ : RayCoset.U K D.m) : (𝓞 K)ˣ) : K) * α.1 := congrArg Subtype.val h
  have h2 := mul_right_cancel₀ α.2.2 h1
  have h3 : (u⁻¹ : RayCoset.U K D.m) = v⁻¹ :=
    Subtype.ext (Units.ext (RingOfIntegers.coe_injective h2))
  exact inv_injective h3

private def dualOrbitProductEquiv (D : RayCoset.Data K) :
    DualOrbit D × RayCoset.U K D.m ≃ DualElem D :=
  Equiv.ofBijective (fun p ↦ p.2 • Quotient.out p.1)
    ⟨by
      rintro ⟨x₁, u₁⟩ ⟨x₂, u₂⟩ h
      dsimp only at h
      have hrel : MulAction.orbitRel (RayCoset.U K D.m) (DualElem D)
          (Quotient.out x₁) (Quotient.out x₂) :=
        ⟨u₁⁻¹ * u₂, by
          change (u₁⁻¹ * u₂) • Quotient.out x₂ = Quotient.out x₁
          calc (u₁⁻¹ * u₂) • Quotient.out x₂ = u₁⁻¹ • (u₂ • Quotient.out x₂) := mul_smul _ _ _
            _ = u₁⁻¹ • (u₁ • Quotient.out x₁) := by rw [← h]
            _ = Quotient.out x₁ := inv_smul_smul _ _⟩
      have hx : x₁ = x₂ := by
        rw [← Quotient.out_eq x₁, ← Quotient.out_eq x₂]
        exact Quotient.sound hrel
      subst hx
      exact Prod.ext rfl (dual_smul_injective D (Quotient.out x₁) h),
     by
      intro α
      let x : DualOrbit D := Quotient.mk _ α
      have hrel : MulAction.orbitRel (RayCoset.U K D.m) (DualElem D) α (Quotient.out x) :=
        Quotient.exact (Quotient.out_eq x).symm
      obtain ⟨u, hu⟩ := hrel
      exact ⟨(x, u), hu⟩⟩

/-! ### Section 2b: Modulus-uniform bounds on unit index, log-domain volume, residue, and ray class number -/

private lemma card_quotient_U_le (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    Nat.card ((𝓞 K)ˣ ⧸ RayCoset.U K m) ≤ 2 ^ InfinitePlace.nrRealPlaces K * m.absNorm := by
  have : Finite (𝓞 K ⧸ m) := Ideal.finiteQuotientOfFreeOfNeBot m hm
  have : Finite (𝓞 K ⧸ m)ˣ := Finite.of_injective Units.val Units.val_injective
  have hcard_units : Nat.card (𝓞 K ⧸ m)ˣ ≤ m.absNorm := by
    have h1 : Nat.card (𝓞 K ⧸ m)ˣ ≤ Nat.card (𝓞 K ⧸ m) :=
      Nat.card_le_card_of_injective Units.val Units.val_injective
    rwa [Ideal.absNorm_apply]
  have hcard_signs :
      Nat.card (RayCoset.RealPlaces K → Multiplicative (ZMod 2)) =
        2 ^ InfinitePlace.nrRealPlaces K := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_multiplicative, ZMod.card]
  change Nat.card ((𝓞 K)ˣ ⧸ RayCoset.positiveRayUnits K m) ≤ _
  rw [← RayCoset.rayUnitResidueSign_ker K m]
  have h1 : Nat.card ((𝓞 K)ˣ ⧸ (RayCoset.rayUnitResidueSign K m).ker) =
      Nat.card (RayCoset.rayUnitResidueSign K m).range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (RayCoset.rayUnitResidueSign K m)).toEquiv
  have h2 : Nat.card (RayCoset.rayUnitResidueSign K m).range ≤
      Nat.card ((𝓞 K ⧸ m)ˣ × (RayCoset.RealPlaces K → Multiplicative (ZMod 2))) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [h1]
  calc Nat.card (RayCoset.rayUnitResidueSign K m).range
      ≤ Nat.card ((𝓞 K ⧸ m)ˣ × (RayCoset.RealPlaces K → Multiplicative (ZMod 2))) := h2
    _ = Nat.card (𝓞 K ⧸ m)ˣ * Nat.card (RayCoset.RealPlaces K → Multiplicative (ZMod 2)) :=
        Nat.card_prod _ _
    _ = 2 ^ InfinitePlace.nrRealPlaces K * Nat.card (𝓞 K ⧸ m)ˣ := by rw [hcard_signs, mul_comm]
    _ ≤ 2 ^ InfinitePlace.nrRealPlaces K * m.absNorm := Nat.mul_le_mul_left _ hcard_units

open scoped Pointwise in
private lemma rayUnitDomainVolume_le (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    RayCoset.rayUnitDomainVolume K m hm ≤
      (2 ^ InfinitePlace.nrRealPlaces K * m.absNorm : ℝ) *
        RayCoset.rayUnitDomainVolume K ⊤ top_ne_bot := by
  let μ : Measure (RayCoset.logHyperplane K) := Theta.normalizedLogHaar K
  let G := RayCoset.rayUnitLogLattice K ⊤
  let H := RayCoset.rayUnitLogLattice K m
  have hU_le : RayCoset.U K m ≤ RayCoset.U K ⊤ := fun u hu ↦ ⟨by simp, hu.2⟩
  have hHG : H ≤ G := by
    intro x hx
    obtain ⟨u, rfl⟩ := hx
    exact ⟨⟨u.1, hU_le u.2⟩, rfl⟩
  let Hsub : AddSubgroup G := H.toAddSubgroup.addSubgroupOf G.toAddSubgroup
  have : (RayCoset.U K m).FiniteIndex := RayCoset.positiveRayUnits_finiteIndex K m hm
  have : Finite ((𝓞 K)ˣ ⧸ RayCoset.U K m) :=
    Subgroup.finiteIndex_iff_finite_quotient.1 inferInstance
  let φ : RayCoset.U K ⊤ →* Multiplicative (G ⧸ Hsub) :=
    (QuotientAddGroup.mk' Hsub).toMultiplicative.comp (RayCoset.rayUnitLogMap K ⊤)
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨g, hg⟩ := QuotientAddGroup.mk'_surjective Hsub q.toAdd
    obtain ⟨u, hu⟩ := RayCoset.rayUnitLogMap_surjective (K := K) ⊤ (Multiplicative.ofAdd g)
    refine ⟨u, ?_⟩
    change Multiplicative.ofAdd (QuotientAddGroup.mk' Hsub (RayCoset.rayUnitLogMap K ⊤ u).toAdd) = q
    rw [hu]
    simpa using congrArg Multiplicative.ofAdd hg
  let Usub : Subgroup (RayCoset.U K ⊤) := (RayCoset.U K m).subgroupOf (RayCoset.U K ⊤)
  have hUsub_le : Usub ≤ φ.ker := by
    intro u hu
    rw [MonoidHom.mem_ker]
    change Multiplicative.ofAdd (QuotientAddGroup.mk (s := Hsub)
      (RayCoset.rayUnitLogMap K ⊤ u).toAdd) = 1
    have hmem : (RayCoset.rayUnitLogMap K ⊤ u).toAdd ∈ Hsub := by
      change ((RayCoset.rayUnitLogMap K ⊤ u).toAdd : RayCoset.logHyperplane K) ∈ H
      exact ⟨⟨u.1, hu⟩, rfl⟩
    rw [(QuotientAddGroup.eq_zero_iff _).2 hmem]
    rfl
  have hsurj_q : Function.Surjective (QuotientGroup.lift Usub φ hUsub_le) := by
    intro q
    obtain ⟨u, rfl⟩ := hsurj q
    exact ⟨QuotientGroup.mk u, rfl⟩
  let ι : (RayCoset.U K ⊤ ⧸ Usub) → ((𝓞 K)ˣ ⧸ RayCoset.U K m) :=
    QuotientGroup.lift Usub ((QuotientGroup.mk' (RayCoset.U K m)).comp (RayCoset.U K ⊤).subtype)
      (fun u hu ↦ by
        rw [MonoidHom.mem_ker]
        change QuotientGroup.mk (s := RayCoset.U K m) u.1 = 1
        exact (QuotientGroup.eq_one_iff _).2 hu)
  have hinj : Function.Injective ι := by
    refine Quotient.ind₂ fun u₁ u₂ h ↦ ?_
    change QuotientGroup.mk (s := RayCoset.U K m) u₁.1 =
      QuotientGroup.mk (s := RayCoset.U K m) u₂.1 at h
    rw [QuotientGroup.eq] at h ⊢
    exact h
  have : Finite (RayCoset.U K ⊤ ⧸ Usub) := Finite.of_injective ι hinj
  have : Finite (Multiplicative (G ⧸ Hsub)) := Finite.of_surjective _ hsurj_q
  have : Finite (G ⧸ Hsub) := Finite.of_equiv (Multiplicative (G ⧸ Hsub)) Multiplicative.toAdd
  have hcard_GH : Nat.card (G ⧸ Hsub) ≤ 2 ^ InfinitePlace.nrRealPlaces K * m.absNorm := by
    calc Nat.card (G ⧸ Hsub)
        = Nat.card (Multiplicative (G ⧸ Hsub)) := (Nat.card_congr Multiplicative.ofAdd).symm
      _ ≤ Nat.card (RayCoset.U K ⊤ ⧸ Usub) := Nat.card_le_card_of_surjective _ hsurj_q
      _ ≤ Nat.card ((𝓞 K)ˣ ⧸ RayCoset.U K m) := Nat.card_le_card_of_injective ι hinj
      _ ≤ 2 ^ InfinitePlace.nrRealPlaces K * m.absNorm := card_quotient_U_le K m hm
  have : Fintype (G ⧸ Hsub) := Fintype.ofFinite _
  have : Countable G := RayCoset.countable_rayUnitLogLattice (K := K) ⊤
  have : Countable H := RayCoset.countable_rayUnitLogLattice (K := K) m
  let S_m := RayCoset.rayUnitHalfOpenDomain K m hm
  let S_1 := RayCoset.rayUnitHalfOpenDomain K ⊤ top_ne_bot
  have hSm_meas : MeasurableSet S_m := RayCoset.measurableSet_rayUnitHalfOpenDomain K m hm
  have hS1_meas : MeasurableSet S_1 := RayCoset.measurableSet_rayUnitHalfOpenDomain K ⊤ top_ne_bot
  have hfd_m : IsAddFundamentalDomain H S_m μ :=
    RayCoset.isAddFundamentalDomain_rayUnitHalfOpenDomain K m hm
  have hfd_1 : IsAddFundamentalDomain G S_1 μ :=
    RayCoset.isAddFundamentalDomain_rayUnitHalfOpenDomain K ⊤ top_ne_bot
  choose rep hrep using QuotientAddGroup.mk'_surjective Hsub
  let equivGH : (G ⧸ Hsub) × H ≃ G :=
    Equiv.ofBijective (fun p ↦ rep p.1 + ⟨p.2.1, hHG p.2.2⟩)
      ⟨by
        rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ heq
        have hq : q₁ = q₂ := by
          have hsub : -rep q₁ + rep q₂ ∈ Hsub := by
            change ((-rep q₁ + rep q₂ : G) : RayCoset.logHyperplane K) ∈ H
            have hval := congrArg Subtype.val heq
            change (rep q₁ : RayCoset.logHyperplane K) + h₁.1 =
              (rep q₂ : RayCoset.logHyperplane K) + h₂.1 at hval
            have : -(rep q₁ : RayCoset.logHyperplane K) + (rep q₂ : RayCoset.logHyperplane K) =
                h₁.1 - h₂.1 := by
              exact eq_sub_of_add_eq (by rw [add_assoc, ← hval]; abel)
            rw [Submodule.coe_add, Submodule.coe_neg, this]
            exact H.sub_mem h₁.2 h₂.2
          rw [← hrep q₁, ← hrep q₂]
          exact QuotientAddGroup.eq.2 hsub
        subst hq
        exact Prod.ext rfl (Subtype.ext (by
          have hval := congrArg Subtype.val heq
          change (rep q₁ : RayCoset.logHyperplane K) + h₁.1 =
            (rep q₁ : RayCoset.logHyperplane K) + h₂.1 at hval
          exact add_left_cancel hval)),
       by
        intro g
        let q : G ⧸ Hsub := QuotientAddGroup.mk' Hsub g
        have hdiff : -rep q + g ∈ Hsub := QuotientAddGroup.eq.1 (hrep q)
        refine ⟨(q, ⟨(-rep q + g : G).1, hdiff⟩), Subtype.ext ?_⟩
        change (rep q : RayCoset.logHyperplane K) + (-(rep q).1 + g.1) = g.1
        abel⟩
  have hμ_eq : μ S_m = (Fintype.card (G ⧸ Hsub) : ENNReal) * μ S_1 := by
    have h1 : μ S_m = ∑' g : G, μ (S_m ∩ ((g : RayCoset.logHyperplane K) +ᵥ S_1)) := by
      have hsr := hfd_1.sum_restrict
      have happ := congrArg (fun ν : Measure _ ↦ ν S_m) hsr.symm
      rw [Measure.sum_apply _ hSm_meas] at happ
      exact happ.trans (tsum_congr fun g ↦ Measure.restrict_apply hSm_meas)
    rw [h1, ← equivGH.tsum_eq, tsum_prod', tsum_fintype]
    have hrow (q : G ⧸ Hsub) :
        (∑' h : H, μ (S_m ∩ ((equivGH (q, h) : RayCoset.logHyperplane K) +ᵥ S_1))) = μ S_1 := by
      have hshift (h : H) :
          μ (S_m ∩ ((equivGH (q, h) : RayCoset.logHyperplane K) +ᵥ S_1)) =
            μ ((((-h : H) : RayCoset.logHyperplane K) +ᵥ S_m) ∩
              ((rep q : RayCoset.logHyperplane K) +ᵥ S_1)) := by
        have hinv := MeasureTheory.measure_preimage_add μ (h : RayCoset.logHyperplane K)
          (S_m ∩ ((equivGH (q, h) : RayCoset.logHyperplane K) +ᵥ S_1))
        rw [← hinv]
        congr 1
        ext x
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_vadd_set, vadd_eq_add, equivGH,
          Submodule.coe_neg]
        constructor
        · rintro ⟨hx1, y, hy, hxy⟩
          refine ⟨⟨h.1 + x, hx1, by abel⟩, y, hy, ?_⟩
          have : (rep q : RayCoset.logHyperplane K) + h.1 + y = h.1 + x := hxy
          exact add_left_cancel (by rw [← this]; abel)
        · rintro ⟨⟨z, hz, hzx⟩, y, hy, hxy⟩
          refine ⟨by rw [show h.1 + x = z by rw [← hzx]; abel]; exact hz, y, hy, ?_⟩
          change (rep q : RayCoset.logHyperplane K) + h.1 + y = h.1 + x
          rw [← hxy]; abel
      simp_rw [hshift]
      rw [← (Equiv.neg H).tsum_eq]
      have hsr_m := hfd_m.sum_restrict
      have hmeas_q : MeasurableSet ((rep q : RayCoset.logHyperplane K) +ᵥ S_1) :=
        hS1_meas.const_vadd _
      have happ := congrArg (fun ν : Measure _ ↦
        ν ((rep q : RayCoset.logHyperplane K) +ᵥ S_1)) hsr_m
      rw [Measure.sum_apply _ hmeas_q] at happ
      have hsum_eq : (∑' h : H, μ (((h : RayCoset.logHyperplane K) +ᵥ S_m) ∩
          ((rep q : RayCoset.logHyperplane K) +ᵥ S_1))) =
          μ ((rep q : RayCoset.logHyperplane K) +ᵥ S_1) := by
        rw [← happ]
        refine tsum_congr fun h ↦ ?_
        rw [Measure.restrict_apply hmeas_q, Set.inter_comm]
        rfl
      calc (∑' h : H, μ ((((-(-h) : H) : RayCoset.logHyperplane K) +ᵥ S_m) ∩
              ((rep q : RayCoset.logHyperplane K) +ᵥ S_1)))
          = ∑' h : H, μ (((h : RayCoset.logHyperplane K) +ᵥ S_m) ∩
              ((rep q : RayCoset.logHyperplane K) +ᵥ S_1)) := by
            refine tsum_congr fun h ↦ by rw [neg_neg]
        _ = μ ((rep q : RayCoset.logHyperplane K) +ᵥ S_1) := hsum_eq
        _ = μ S_1 := by
            have := MeasureTheory.measure_preimage_add μ (-(rep q : RayCoset.logHyperplane K)) S_1
            rw [← this]
            congr 1
            ext x
            simp only [Set.mem_preimage, Set.mem_vadd_set, vadd_eq_add]
            constructor
            · rintro ⟨y, hy, rfl⟩; simpa [add_assoc] using hy
            · intro hx; exact ⟨-(rep q : RayCoset.logHyperplane K) + x, hx, by abel⟩
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [RayCoset.rayUnitDomainVolume, RayCoset.rayUnitDomainVolume, Measure.real, Measure.real,
    hμ_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Nat.card_eq_fintype_card]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_GH) ENNReal.toReal_nonneg

private lemma norm_residue_le (K : Type) [Field K] [NumberField K] :
    ∃ C_res : ℝ, 0 < C_res ∧ ∀ (m : Ideal (𝓞 K)) (hm : m ≠ ⊥),
      ‖RayCompletedRegularization.residue K m hm‖ ≤ C_res := by
  let V₁ : ℝ := RayCoset.rayUnitDomainVolume K ⊤ top_ne_bot
  let cov₁ : ℝ := ZLattice.covolume (Theta.traceIdealLattice K 1) volume
  have hcov₁_pos : 0 < cov₁ := ZLattice.covolume_pos _ volume
  refine ⟨2 ^ InfinitePlace.nrRealPlaces K * V₁ / cov₁ * ‖RayParity.hδ K ∅ 1‖ + 1, by
      have hV₁ : 0 ≤ V₁ := ENNReal.toReal_nonneg
      positivity,
    fun m hm ↦ ?_⟩
  rw [RayCompletedRegularization.residue, norm_mul, norm_mul, norm_inv, norm_pow,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  have hpref : ((2 : ℝ) ^ InfinitePlace.nrRealPlaces K)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hm_pos : (0 : ℝ) < m.absNorm :=
    by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hm)
  have htors : (1 : ℝ) ≤ RayCoset.rayUnitTorsionCard K m :=
    by exact_mod_cast RayCoset.rayUnitTorsionCard_pos K m
  have hamp_nonneg : 0 ≤ RayCompletedRegularization.amplitude K m hm := by
    rw [RayCompletedRegularization.amplitude]
    exact div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (by positivity) (RayCoset.modulusCovolume_pos m hm).le)
  have hamp_le : RayCompletedRegularization.amplitude K m hm ≤
      2 ^ InfinitePlace.nrRealPlaces K * V₁ / cov₁ := by
    rw [RayCompletedRegularization.amplitude, RayCoset.modulusCovolume]
    calc RayCoset.rayUnitDomainVolume K m hm /
          ((RayCoset.rayUnitTorsionCard K m : ℝ) * ((m.absNorm : ℝ) * cov₁))
        ≤ ((2 ^ InfinitePlace.nrRealPlaces K * m.absNorm : ℝ) * V₁) /
            (1 * ((m.absNorm : ℝ) * cov₁)) :=
          div_le_div₀ (by positivity [show 0 ≤ V₁ from ENNReal.toReal_nonneg])
            (rayUnitDomainVolume_le K m hm) (by positivity)
            (mul_le_mul_of_nonneg_right htors (by positivity))
      _ = 2 ^ InfinitePlace.nrRealPlaces K * V₁ / cov₁ := by
          field_simp [hm_pos.ne', hcov₁_pos.ne']
  rw [abs_of_nonneg hamp_nonneg]
  calc ((2 : ℝ) ^ InfinitePlace.nrRealPlaces K)⁻¹ *
        RayCompletedRegularization.amplitude K m hm * ‖RayParity.hδ K ∅ 1‖
      ≤ 1 * (2 ^ InfinitePlace.nrRealPlaces K * V₁ / cov₁) * ‖RayParity.hδ K ∅ 1‖ := by
        gcongr
    _ ≤ 2 ^ InfinitePlace.nrRealPlaces K * V₁ / cov₁ * ‖RayParity.hδ K ∅ 1‖ + 1 := by linarith

private lemma card_rayIdealClass_le (K : Type) [Field K] [NumberField K] :
    ∃ C_cl : ℝ, 0 < C_cl ∧ ∀ (m : Ideal (𝓞 K)) (hm : m ≠ ⊥),
      (Nat.card (RayIdealClass K m hm) : ℝ) ≤ C_cl * (m.absNorm : ℝ) := by
  refine ⟨(Nat.card (ClassGroup (𝓞 K)) : ℝ) * 2 ^ InfinitePlace.nrRealPlaces K + 1, by positivity,
    fun m hm ↦ ?_⟩
  have : Finite (𝓞 K ⧸ m) := Ideal.finiteQuotientOfFreeOfNeBot m hm
  have : Fintype (RayIdealClass K m hm) := Fintype.ofFinite _
  have : Fintype (ClassGroup (𝓞 K)) := Fintype.ofFinite _
  choose I_rep hI_rep using fun c : RayIdealClass K m hm ↦
    exists_integral_inverse_rayIdealClass K m hm c⁻¹
  have hI_class (c : RayIdealClass K m hm) : rayIdealClass K m hm (I_rep c) = some c := by
    simpa only [inv_inv] using (hI_rep c).2.2
  let toCl : RayIdealClass K m hm → ClassGroup (𝓞 K) := fun c ↦
    ClassGroup.mk0 ⟨I_rep c, mem_nonZeroDivisors_of_ne_zero (hI_rep c).1⟩
  have hfiber (cl : ClassGroup (𝓞 K)) :
      (Finset.univ.filter fun c : RayIdealClass K m hm ↦ toCl c = cl).card ≤
        2 ^ InfinitePlace.nrRealPlaces K * m.absNorm := by
    let S := Finset.univ.filter fun c : RayIdealClass K m hm ↦ toCl c = cl
    by_cases hne : S.Nonempty
    · obtain ⟨c₀, hc₀⟩ := hne
      have hc₀_cl : toCl c₀ = cl := (Finset.mem_filter.1 hc₀).2
      obtain ⟨J₀, hJ₀_ne, hJ₀_cop, hJ₀_cl⟩ := exists_integral_inverse_rayIdealClass K m hm c₀
      have hIJ₀_princ : ∀ c ∈ S, ∃ α : 𝓞 K, α ≠ 0 ∧ Ideal.span {α} = I_rep c * J₀ := by
        intro c hc
        have hc_cl : toCl c = toCl c₀ := (Finset.mem_filter.1 hc).2.trans hc₀_cl.symm
        have hprod_cl : rayIdealClass K m hm (I_rep c₀ * J₀) = some 1 := by
          rw [rayIdealClass_mul, hI_class c₀, hJ₀_cl]
          simp
        have hI₀J₀_ne : I_rep c₀ * J₀ ≠ ⊥ :=
          Ideal.mul_eq_bot.not.2 (not_or.2 ⟨(hI_rep c₀).1, hJ₀_ne⟩)
        have hI₀J₀_cop : I_rep c₀ * J₀ ⊔ m = ⊤ := by
          rw [Ideal.mul_sup_eq_of_coprime_left (hI_rep c₀).2.1, hJ₀_cop]
        have hmem_ray :
            rayIdealFractionalIdeal K (I_rep c₀ * J₀) hI₀J₀_ne ∈
              ClassFieldTheory.rayPrincipalIdealSubgroup (narrowIdealModulus K m hm) := by
          rw [rayIdealClass_eq_some K m hm (I_rep c₀ * J₀) hI₀J₀_ne hI₀J₀_cop] at hprod_cl
          have h1 : QuotientGroup.mk (s := ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo
              (narrowIdealModulus K m hm))
              (rayIdealClassRepresentative K m hm (I_rep c₀ * J₀) hI₀J₀_ne hI₀J₀_cop) = 1 :=
            Option.some.inj hprod_cl
          exact (QuotientGroup.eq_one_iff
            (N := ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo (narrowIdealModulus K m hm))
            _).1 h1
        obtain ⟨x, _, hx_eq⟩ :=
          (ClassFieldTheory.mem_rayPrincipalIdealSubgroup_iff (narrowIdealModulus K m hm) _).1 hmem_ray
        have hcl_c₀J₀ : ClassGroup.mk0 ⟨I_rep c₀ * J₀, mem_nonZeroDivisors_of_ne_zero hI₀J₀_ne⟩ = 1 := by
          rw [ClassGroup.mk0_eq_one_iff]
          have hsp : (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) : FractionalIdeal (𝓞 K)⁰ K) =
              ((I_rep c₀ * J₀ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
            have := congrArg Units.val hx_eq
            simpa [rayIdealFractionalIdeal] using this
          have hx_int : (x : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
            have h1 : (x : K) ∈ FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) :=
              FractionalIdeal.mem_spanSingleton_self _ _
            rw [hsp] at h1
            exact FractionalIdeal.coeIdeal_le_one h1
          obtain ⟨α₀, hα₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).1 hx_int
          refine ⟨α₀, ?_⟩
          apply FractionalIdeal.coeIdeal_injective (K := K)
          change ((I_rep c₀ * J₀ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
            ((Ideal.span {α₀} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
          rw [FractionalIdeal.coeIdeal_span_singleton, hα₀, hsp]
        have hIJ_ne : I_rep c * J₀ ≠ ⊥ := Ideal.mul_eq_bot.not.2 (not_or.2 ⟨(hI_rep c).1, hJ₀_ne⟩)
        have hcl_cJ₀ : ClassGroup.mk0 ⟨I_rep c * J₀, mem_nonZeroDivisors_of_ne_zero hIJ_ne⟩ = 1 := by
          have hmul_eq : (⟨I_rep c * J₀, mem_nonZeroDivisors_of_ne_zero hIJ_ne⟩ : (Ideal (𝓞 K))⁰) =
              ⟨I_rep c, mem_nonZeroDivisors_of_ne_zero (hI_rep c).1⟩ *
                ⟨J₀, mem_nonZeroDivisors_of_ne_zero hJ₀_ne⟩ := rfl
          have hmul_eq₀ : (⟨I_rep c₀ * J₀, mem_nonZeroDivisors_of_ne_zero hI₀J₀_ne⟩ : (Ideal (𝓞 K))⁰) =
              ⟨I_rep c₀, mem_nonZeroDivisors_of_ne_zero (hI_rep c₀).1⟩ *
                ⟨J₀, mem_nonZeroDivisors_of_ne_zero hJ₀_ne⟩ := rfl
          rw [hmul_eq, map_mul, show ClassGroup.mk0 ⟨I_rep c, _⟩ = toCl c from rfl, hc_cl,
            show toCl c₀ = ClassGroup.mk0 ⟨I_rep c₀, _⟩ from rfl, ← map_mul, ← hmul_eq₀, hcl_c₀J₀]
        obtain ⟨α, hα_span⟩ := (ClassGroup.mk0_eq_one_iff _).1 hcl_cJ₀
        have hα_ne : α ≠ 0 := by
          intro h0; subst h0; simp only [Ideal.span_singleton_zero] at hα_span
          exact hIJ_ne hα_span
        exact ⟨α, hα_ne, hα_span.symm⟩
      choose α hα_ne hα_span using fun c : S ↦ hIJ₀_princ c.1 c.2
      let f : S → (𝓞 K ⧸ m) × (RayCoset.RealPlaces K → Bool) := fun c ↦
        (Ideal.Quotient.mk m (α c),
         fun v ↦ decide (0 < RayCoset.realEmbedding K v (α c : K)))
      have hf_inj : Function.Injective f := by
        intro c₁ c₂ heq
        have hmod : α c₁ - α c₂ ∈ m := by
          have h1 : Ideal.Quotient.mk m (α c₁) = Ideal.Quotient.mk m (α c₂) :=
            congrArg Prod.fst heq
          rwa [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at h1
        have hsign (φ : K →+* ℝ) : 0 < φ (α c₁ : K) ↔ 0 < φ (α c₂ : K) := by
          let v : RayCoset.RealPlaces K :=
            ⟨InfinitePlace.mk (Complex.ofRealHom.comp φ), by
              rw [InfinitePlace.isReal_iff]
              rcases InfinitePlace.mk_eq_iff.1
                (InfinitePlace.mk_embedding (InfinitePlace.mk (Complex.ofRealHom.comp φ))) with
                h | h
              · rw [h, ComplexEmbedding.isReal_iff]; ext x; simp [ComplexEmbedding.conjugate]
              · have h1 : ComplexEmbedding.conjugate (Complex.ofRealHom.comp φ) =
                    Complex.ofRealHom.comp φ := by ext x; simp [ComplexEmbedding.conjugate]
                have h2 : (InfinitePlace.mk (Complex.ofRealHom.comp φ)).embedding =
                    Complex.ofRealHom.comp φ := by
                  have := congrArg ComplexEmbedding.conjugate h
                  simpa [conjugate_invol, h1] using this
                rw [h2, ComplexEmbedding.isReal_iff]; exact h1⟩
          have hφ_eq : RayCoset.realEmbedding K v = φ := by
            ext x
            have hcomp : Complex.ofRealHom (RayCoset.realEmbedding K v x) =
                Complex.ofRealHom (φ x) := by
              change ((InfinitePlace.embedding_of_isReal v.2 x : ℝ) : ℂ) = ((φ x : ℝ) : ℂ)
              rw [InfinitePlace.embedding_of_isReal_apply]
              rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding v.1) with h | h
              · exact congrArg (fun g : K →+* ℂ ↦ g x) h
              · have h1 : ComplexEmbedding.conjugate (Complex.ofRealHom.comp φ) =
                    Complex.ofRealHom.comp φ := by ext y; simp [ComplexEmbedding.conjugate]
                have h2 := congrArg ComplexEmbedding.conjugate h
                simp only [conjugate_invol, h1] at h2
                exact congrArg (fun g : K →+* ℂ ↦ g x) h2
            exact Complex.ofReal_injective hcomp
          have hbool : decide (0 < RayCoset.realEmbedding K v (α c₁ : K)) =
              decide (0 < RayCoset.realEmbedding K v (α c₂ : K)) :=
            congrFun (congrArg Prod.snd heq) v
          rw [hφ_eq] at hbool
          simpa only [decide_eq_decide] using hbool
        have hα₂_cop : Ideal.span {α c₂} ⊔ m = ⊤ := by
          rw [hα_span c₂, Ideal.mul_sup_eq_of_coprime_left (hI_rep c₂.1).2.1, hJ₀_cop]
        have hsq_cop : Ideal.span {α c₂ ^ 2} ⊔ m = ⊤ := by
          rw [sq, ← Ideal.span_singleton_mul_span_singleton,
            Ideal.mul_sup_eq_of_coprime_left hα₂_cop, hα₂_cop]
        obtain ⟨u, hu, μ, hμ, hsum1⟩ :=
          Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hsq_cop)
        obtain ⟨γ₀, hγ₀⟩ := Ideal.mem_span_singleton.1 hu
        have hγ₀_cong : γ₀ * α c₂ ^ 2 - 1 ∈ m := by
          have : γ₀ * α c₂ ^ 2 - 1 = -μ := by
            have h1 : α c₂ ^ 2 * γ₀ + μ = 1 := by rw [← hγ₀]; exact hsum1
            linear_combination h1
          rw [this]; exact m.neg_mem hμ
        -- Shift `γ₀` by a positive multiple of `m.absNorm ∈ m` so it is totally positive and nonzero.
        let B : ℝ := ∑ σ : K →+* ℂ, ‖σ (γ₀ : K)‖
        let n : ℕ := Nat.ceil B + 1
        let γ : 𝓞 K := γ₀ + ((n * m.absNorm : ℕ) : 𝓞 K)
        have hγ_re_pos (σ : K →+* ℂ) : 0 < (σ (γ : K)).re := by
          have hm1 : (1 : ℝ) ≤ m.absNorm :=
            by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hm)
          have hB : ‖σ (γ₀ : K)‖ ≤ B :=
            Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ σ)
          have hn : B < (n : ℝ) :=
            lt_of_le_of_lt (Nat.le_ceil B) (by exact_mod_cast Nat.lt_succ_self _)
          have hre : (σ (γ : K)).re = (σ (γ₀ : K)).re + (n : ℝ) * (m.absNorm : ℝ) := by
            simp [γ, map_add, map_natCast]
          rw [hre]
          have hneg : -B ≤ (σ (γ₀ : K)).re := by
            have := (abs_le.1 ((Complex.abs_re_le_norm (σ (γ₀ : K))).trans hB)).1
            linarith
          nlinarith
        have hγ_pos (φ : K →+* ℝ) : 0 < φ (γ : K) := by
          simpa using hγ_re_pos (Complex.ofRealHom.comp φ)
        have hγ_sub : γ - γ₀ ∈ m := by
          have : γ - γ₀ = (n : 𝓞 K) * (m.absNorm : 𝓞 K) := by simp [γ, Nat.cast_mul]
          rw [this]
          exact m.mul_mem_left _ (Ideal.absNorm_mem m)
        have hcong₂ : γ * α c₂ * α c₂ - 1 ∈ m := by
          have : γ * α c₂ * α c₂ - 1 = (γ₀ * α c₂ ^ 2 - 1) + (γ - γ₀) * α c₂ ^ 2 := by ring
          rw [this]
          exact m.add_mem hγ₀_cong (m.mul_mem_right _ hγ_sub)
        have hcong₁ : γ * α c₂ * α c₁ - 1 ∈ m := by
          have : γ * α c₂ * α c₁ - 1 = (γ * α c₂ * α c₂ - 1) + γ * α c₂ * (α c₁ - α c₂) := by ring
          rw [this]
          exact m.add_mem hcong₂ (m.mul_mem_left _ hmod)
        have hpos₂ (φ : K →+* ℝ) : 0 < φ ((γ * α c₂ * α c₂ : 𝓞 K) : K) := by
          simp only [map_mul]
          have hne : φ (α c₂ : K) ≠ 0 := (map_ne_zero _).2 (RingOfIntegers.coe_ne_zero_iff.2 (hα_ne c₂))
          have hsq : 0 < φ (α c₂ : K) * φ (α c₂ : K) := mul_self_pos.2 hne
          rw [mul_assoc]; exact mul_pos (hγ_pos φ) hsq
        have hpos₁ (φ : K →+* ℝ) : 0 < φ ((γ * α c₂ * α c₁ : 𝓞 K) : K) := by
          simp only [map_mul]
          have hne₁ : φ (α c₁ : K) ≠ 0 := (map_ne_zero _).2 (RingOfIntegers.coe_ne_zero_iff.2 (hα_ne c₁))
          have hne₂ : φ (α c₂ : K) ≠ 0 := (map_ne_zero _).2 (RingOfIntegers.coe_ne_zero_iff.2 (hα_ne c₂))
          have hprod : 0 < φ (α c₂ : K) * φ (α c₁ : K) := by
            rcases lt_or_gt_of_ne hne₂ with h2n | h2p
            · have h1n : φ (α c₁ : K) < 0 :=
                lt_of_le_of_ne (not_lt.1 (mt (hsign φ).1 (not_lt.2 h2n.le))) hne₁
              exact mul_pos_of_neg_of_neg h2n h1n
            · exact mul_pos h2p ((hsign φ).2 h2p)
          rw [mul_assoc]; exact mul_pos (hγ_pos φ) hprod
        have hγ_ne : γ ≠ 0 := by
          intro h0
          obtain ⟨σ⟩ := NumberField.Embeddings.instNonemptyRingHom (K := K) (A := ℂ)
          have hpos := hγ_re_pos σ
          simp [h0] at hpos
        have hr₁ := rayIdealClass_span K m hm (γ * α c₂ * α c₁)
          (mul_ne_zero (mul_ne_zero hγ_ne (hα_ne c₂)) (hα_ne c₁)) hcong₁ hpos₁
        have hr₂ := rayIdealClass_span K m hm (γ * α c₂ * α c₂)
          (mul_ne_zero (mul_ne_zero hγ_ne (hα_ne c₂)) (hα_ne c₂)) hcong₂ hpos₂
        rw [← Ideal.span_singleton_mul_span_singleton, rayIdealClass_mul, hα_span c₁,
          rayIdealClass_mul, hI_class c₁.1, hJ₀_cl] at hr₁
        rw [← Ideal.span_singleton_mul_span_singleton, rayIdealClass_mul, hα_span c₂,
          rayIdealClass_mul, hI_class c₂.1, hJ₀_cl] at hr₂
        cases hγc : rayIdealClass K m hm (Ideal.span {γ * α c₂}) with
        | none => rw [hγc] at hr₁; simp at hr₁
        | some d =>
          rw [hγc] at hr₁ hr₂
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hr₁ hr₂
          have heq_mul : d * (c₁.1 * c₀⁻¹) = d * (c₂.1 * c₀⁻¹) := hr₁.trans hr₂.symm
          exact Subtype.ext (mul_right_cancel (mul_left_cancel heq_mul))
      calc S.card = Nat.card S := by rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
        _ ≤ Nat.card ((𝓞 K ⧸ m) × (RayCoset.RealPlaces K → Bool)) :=
            Nat.card_le_card_of_injective f hf_inj
        _ = Nat.card (𝓞 K ⧸ m) * Nat.card (RayCoset.RealPlaces K → Bool) := Nat.card_prod _ _
        _ = m.absNorm * 2 ^ InfinitePlace.nrRealPlaces K := by
            rw [Ideal.absNorm_apply, Nat.card_eq_fintype_card (α := RayCoset.RealPlaces K → Bool),
              Fintype.card_fun, Fintype.card_bool]; rfl
        _ = 2 ^ InfinitePlace.nrRealPlaces K * m.absNorm := mul_comm _ _
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      change S.card ≤ _
      rw [hne]
      simp
  have hsum_card :
      Nat.card (RayIdealClass K m hm) =
        ∑ cl : ClassGroup (𝓞 K),
          (Finset.univ.filter fun c : RayIdealClass K m hm ↦ toCl c = cl).card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    simpa only [Finset.card_eq_sum_ones] using
      (Finset.sum_fiberwise_of_maps_to (g := toCl) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ ↦ (1 : ℕ))).symm
  have hbound_nat :
      Nat.card (RayIdealClass K m hm) ≤
        Nat.card (ClassGroup (𝓞 K)) * (2 ^ InfinitePlace.nrRealPlaces K * m.absNorm) := by
    rw [hsum_card]
    calc ∑ cl : ClassGroup (𝓞 K),
            (Finset.univ.filter fun c : RayIdealClass K m hm ↦ toCl c = cl).card
        ≤ ∑ _cl : ClassGroup (𝓞 K), (2 ^ InfinitePlace.nrRealPlaces K * m.absNorm) :=
          Finset.sum_le_sum fun cl _ ↦ hfiber cl
      _ = Nat.card (ClassGroup (𝓞 K)) * (2 ^ InfinitePlace.nrRealPlaces K * m.absNorm) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hm_nonneg : (0 : ℝ) ≤ m.absNorm := Nat.cast_nonneg _
  calc (Nat.card (RayIdealClass K m hm) : ℝ)
      ≤ ((Nat.card (ClassGroup (𝓞 K)) * (2 ^ InfinitePlace.nrRealPlaces K * m.absNorm) : ℕ) : ℝ) := by
        exact_mod_cast hbound_nat
    _ = ((Nat.card (ClassGroup (𝓞 K)) : ℝ) * 2 ^ InfinitePlace.nrRealPlaces K) * (m.absNorm : ℝ) := by
        push_cast; ring
    _ ≤ ((Nat.card (ClassGroup (𝓞 K)) : ℝ) * 2 ^ InfinitePlace.nrRealPlaces K + 1) * (m.absNorm : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hm_nonneg

private lemma fractionalIdeal_absNorm_spanSingleton (x : K) :
    (FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰ x) : ℝ) =
      |(Algebra.norm ℚ x : ℝ)| := by
  by_cases hx : x = 0
  · subst hx; simp
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (𝓞 K)⁰ x
  have hb_ne : (b.1 : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 (nonZeroDivisors.ne_zero b.2)
  have hmul_id :
      FractionalIdeal.spanSingleton (𝓞 K)⁰ x *
        ((Ideal.span {b.1} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
      ← map_mul (FractionalIdeal.spanSingleton _)]
    exact congrArg (FractionalIdeal.spanSingleton (𝓞 K)⁰) (by simpa [Algebra.smul_def] using hab)
  have hnorm_int (y : 𝓞 K) :
      ((Ideal.span {y} : Ideal (𝓞 K)).absNorm : ℝ) = |(Algebra.norm ℚ (y : K) : ℝ)| := by
    rw [Ideal.absNorm_span_singleton]
    have h1 : (Algebra.norm ℚ (y : K) : ℝ) = (Algebra.norm ℤ y : ℝ) := by
      rw [← Rat.cast_intCast, Algebra.coe_norm_int]
    rw [h1, ← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
  have hN := congrArg (fun F : FractionalIdeal (𝓞 K)⁰ K ↦ (FractionalIdeal.absNorm F : ℝ)) hmul_id
  rw [map_mul, Rat.cast_mul, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm,
    Rat.cast_natCast, Rat.cast_natCast, hnorm_int b.1, hnorm_int a] at hN
  have hN_alg : |(Algebra.norm ℚ x : ℝ)| * |(Algebra.norm ℚ (b.1 : K) : ℝ)| =
      |(Algebra.norm ℚ (a : K) : ℝ)| := by
    rw [← abs_mul, ← Rat.cast_mul, ← map_mul]
    exact congrArg (fun z : K ↦ |(Algebra.norm ℚ z : ℝ)|) (by simpa [Algebra.smul_def] using hab)
  have hb_norm_ne : |(Algebra.norm ℚ (b.1 : K) : ℝ)| ≠ 0 := by
    rw [ne_eq, abs_eq_zero]
    exact_mod_cast (Algebra.norm_eq_zero_iff (R := ℚ) (S := K)).not.2 hb_ne
  exact mul_right_cancel₀ hb_norm_ne (hN.trans hN_alg.symm)

private lemma summable_and_tsum_NInfty_dualOrbit_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    ∃ C_orb : ℝ, 0 < C_orb ∧ ∀ D : RayCoset.Data K,
      Summable (fun x : DualOrbit D ↦
        (RayParity.«N∞» K (dualEmbed D (Quotient.out x))) ^ (-σ)) ∧
      (∑' x : DualOrbit D, (RayParity.«N∞» K (dualEmbed D (Quotient.out x))) ^ (-σ)) ≤
        C_orb * (D.m.absNorm : ℝ) ^ (σ + 1) := by
  obtain ⟨dK, hdK_mem, hdK_mul⟩ :=
    (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)).isFractional
  have hdK_ne : dK ≠ 0 := nonZeroDivisors.ne_zero hdK_mem
  have hdK_norm_pos : (0 : ℝ) < |(Algebra.norm ℚ (dK : K) : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast (Algebra.norm_eq_zero_iff (R := ℚ) (S := K)).not.2
      (RingOfIntegers.coe_ne_zero_iff.2 hdK_ne)
  have hsum_ideal : Summable fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ (I.1.absNorm : ℝ) ^ (-σ) :=
    (summable_absNorm_rpow (K := K) hσ).subtype (fun I : Ideal (𝓞 K) ↦ I ≠ ⊥)
  let Zσ : ℝ := ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, (I.1.absNorm : ℝ) ^ (-σ)
  have hZσ_nonneg : 0 ≤ Zσ := tsum_nonneg fun _ ↦ by positivity
  refine ⟨(2 : ℝ) ^ InfinitePlace.nrRealPlaces K * |(Algebra.norm ℚ (dK : K) : ℝ)| ^ σ * Zσ + 1,
    by positivity, fun D ↦ ?_⟩
  let F_of (α : DualElem D) : FractionalIdeal (𝓞 K)⁰ K :=
    FractionalIdeal.spanSingleton (𝓞 K)⁰ ((dK : K) * α.1) *
      ((D.a * D.m : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
  have hF_le_one (α : DualElem D) : F_of α ≤ 1 := by
    have hα_mem : α.1 ∈ (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) *
        ((RayCoset.productIdealUnit D : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
      rw [← Theta.coe_traceDualIdealUnit_eq_dual_one_mul_inv]
      exact α.2.1
    have hdK_dual : FractionalIdeal.spanSingleton (𝓞 K)⁰ (dK : K) *
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) ≤ 1 := by
      intro z hz
      rw [FractionalIdeal.mem_one_iff]
      refine Submodule.mul_induction_on hz (fun u hu v hv ↦ ?_) (fun _ _ ha hb ↦ ?_)
      · obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 K)⁰).1 hu
        obtain ⟨y, hy⟩ := hdK_mul v hv
        refine ⟨r * y, ?_⟩
        simp only [map_mul, hy, Algebra.smul_def]
        ring
      · obtain ⟨a, ha⟩ := ha
        obtain ⟨b, hb⟩ := hb
        exact ⟨a + b, by rw [map_add, ha, hb]⟩
    have hmul_mono : ∀ {A B C D' : FractionalIdeal (𝓞 K)⁰ K}, A ≤ B → C ≤ D' → A * C ≤ B * D' :=
      fun h1 h2 ↦ Submodule.mul_le.2 fun _ ha _ hc ↦ Submodule.mul_mem_mul (h1 ha) (h2 hc)
    have hspan_le : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((dK : K) * α.1) ≤
        ((RayCoset.productIdealUnit D : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
      rw [map_mul (FractionalIdeal.spanSingleton _)]
      have hα_le : FractionalIdeal.spanSingleton (𝓞 K)⁰ α.1 ≤
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) *
            ((RayCoset.productIdealUnit D : FractionalIdeal (𝓞 K)⁰ K))⁻¹ :=
        FractionalIdeal.spanSingleton_le_iff_mem.2 hα_mem
      calc FractionalIdeal.spanSingleton (𝓞 K)⁰ (dK : K) * FractionalIdeal.spanSingleton (𝓞 K)⁰ α.1
          ≤ FractionalIdeal.spanSingleton (𝓞 K)⁰ (dK : K) *
              ((FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) *
                ((RayCoset.productIdealUnit D : FractionalIdeal (𝓞 K)⁰ K))⁻¹) :=
            hmul_mono le_rfl hα_le
        _ = (FractionalIdeal.spanSingleton (𝓞 K)⁰ (dK : K) *
              (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))) *
              ((RayCoset.productIdealUnit D : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by rw [mul_assoc]
        _ ≤ 1 * ((RayCoset.productIdealUnit D : FractionalIdeal (𝓞 K)⁰ K))⁻¹ :=
            hmul_mono hdK_dual le_rfl
        _ = ((RayCoset.productIdealUnit D : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := one_mul _
    calc F_of α
        ≤ ((RayCoset.productIdealUnit D : FractionalIdeal (𝓞 K)⁰ K))⁻¹ *
            ((D.a * D.m : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :=
          hmul_mono hspan_le le_rfl
      _ = 1 := by
          change ((RayCoset.productIdealUnit D : FractionalIdeal (𝓞 K)⁰ K))⁻¹ *
            (RayCoset.productIdealUnit D : FractionalIdeal (𝓞 K)⁰ K) = 1
          exact inv_mul_cancel₀ (Units.ne_zero _)
  let toIdealElem (α : DualElem D) : Ideal (𝓞 K) :=
    (F_of α : Submodule (𝓞 K) K).comap (Algebra.linearMap (𝓞 K) K)
  have hcoe_toIdealElem (α : DualElem D) :
      ((toIdealElem α : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) = F_of α := by
    ext z
    rw [FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hz
      obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).1 (hF_le_one α hz)
      exact ⟨y, by change (algebraMap (𝓞 K) K) y ∈ F_of α; rwa [hy], hy⟩
  have htoIdealElem_ne (α : DualElem D) : toIdealElem α ≠ ⊥ := by
    intro hbot
    have h0 : F_of α = 0 := by rw [← hcoe_toIdealElem α, hbot, FractionalIdeal.coeIdeal_bot]
    have h1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((dK : K) * α.1) ≠ 0 :=
      FractionalIdeal.spanSingleton_ne_zero_iff.2
        (mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.2 hdK_ne) α.2.2)
    have h2 : ((D.a * D.m : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
      change (RayCoset.productIdealUnit D : FractionalIdeal (𝓞 K)⁰ K) ≠ 0
      exact Units.ne_zero _
    exact mul_ne_zero h1 h2 h0
  let toIdeal : DualOrbit D → {I : Ideal (𝓞 K) // I ≠ ⊥} := fun x ↦
    ⟨toIdealElem (Quotient.out x), htoIdealElem_ne (Quotient.out x)⟩
  have hnorm_eq (x : DualOrbit D) :
      RayParity.«N∞» K (dualEmbed D (Quotient.out x)) =
        (((toIdeal x).1.absNorm : ℝ) / (|(Algebra.norm ℚ (dK : K) : ℝ)| * (D.m.absNorm : ℝ))) := by
    have hN : ((toIdeal x).1.absNorm : ℝ) =
        |(Algebra.norm ℚ (dK : K) : ℝ)| * |(Algebra.norm ℚ (Quotient.out x).1 : ℝ)| *
          (D.a.absNorm : ℝ) * (D.m.absNorm : ℝ) := by
      have h1 : (FractionalIdeal.absNorm
          ((toIdealElem (Quotient.out x) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
          (FractionalIdeal.absNorm (F_of (Quotient.out x)) : ℝ) := by
        rw [hcoe_toIdealElem]
      rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast] at h1
      rw [h1]
      dsimp only [F_of]
      rw [map_mul, Rat.cast_mul, fractionalIdeal_absNorm_spanSingleton, map_mul, Rat.cast_mul,
        abs_mul, FractionalIdeal.coeIdeal_absNorm, map_mul, Nat.cast_mul, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_natCast]
      ring
    have hm_pos : (0 : ℝ) < D.m.absNorm :=
      by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 D.modulus_ne_bot)
    rw [NInfty_dualEmbed, hN]
    field_simp [hdK_norm_pos.ne', hm_pos.ne']
  have : (RayCoset.U K D.m).FiniteIndex :=
    RayCoset.positiveRayUnits_finiteIndex K D.m D.modulus_ne_bot
  have : Finite ((𝓞 K)ˣ ⧸ RayCoset.U K D.m) :=
    Subgroup.finiteIndex_iff_finite_quotient.1 inferInstance
  have hfiber_card (I : {I : Ideal (𝓞 K) // I ≠ ⊥}) :
      (toIdeal ⁻¹' {I}).Finite ∧
        Nat.card (toIdeal ⁻¹' {I}) ≤ Nat.card ((𝓞 K)ˣ ⧸ RayCoset.U K D.m) := by
    by_cases hne : (toIdeal ⁻¹' {I}).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hunit : ∀ x : toIdeal ⁻¹' {I},
          ∃ v : (𝓞 K)ˣ, ((v : 𝓞 K) : K) * (Quotient.out x.1).1 = (Quotient.out x₀).1 := by
        intro x
        have hFeq : F_of (Quotient.out x.1) = F_of (Quotient.out x₀) := by
          rw [← hcoe_toIdealElem, ← hcoe_toIdealElem]
          have h1 : toIdeal x.1 = I := x.2
          have h2 : toIdeal x₀ = I := hx₀
          change ((toIdeal x.1).1 : FractionalIdeal (𝓞 K)⁰ K) =
            ((toIdeal x₀).1 : FractionalIdeal (𝓞 K)⁰ K)
          rw [h1, h2]
        have hsp : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((dK : K) * (Quotient.out x.1).1) =
            FractionalIdeal.spanSingleton (𝓞 K)⁰ ((dK : K) * (Quotient.out x₀).1) := by
          have hprod_ne : ((D.a * D.m : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
            change (RayCoset.productIdealUnit D : FractionalIdeal (𝓞 K)⁰ K) ≠ 0
            exact Units.ne_zero _
          have hinv := congrArg (· * ((D.a * D.m : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹) hFeq
          simp only [F_of, mul_assoc, mul_inv_cancel₀ hprod_ne, mul_one] at hinv
          exact hinv
        have hmem1 : (dK : K) * (Quotient.out x₀).1 ∈
            FractionalIdeal.spanSingleton (𝓞 K)⁰ ((dK : K) * (Quotient.out x.1).1) := by
          rw [hsp]; exact FractionalIdeal.mem_spanSingleton_self _ _
        have hmem2 : (dK : K) * (Quotient.out x.1).1 ∈
            FractionalIdeal.spanSingleton (𝓞 K)⁰ ((dK : K) * (Quotient.out x₀).1) := by
          rw [← hsp]; exact FractionalIdeal.mem_spanSingleton_self _ _
        obtain ⟨r₁, hr₁⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 K)⁰).1 hmem1
        obtain ⟨r₂, hr₂⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 K)⁰).1 hmem2
        have hdK_K : (dK : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hdK_ne
        have hr1_eq : (r₁ : K) * (Quotient.out x.1).1 = (Quotient.out x₀).1 :=
          mul_left_cancel₀ hdK_K (by simpa [Algebra.smul_def, mul_left_comm] using hr₁)
        have hr2_eq : (r₂ : K) * (Quotient.out x₀).1 = (Quotient.out x.1).1 :=
          mul_left_cancel₀ hdK_K (by simpa [Algebra.smul_def, mul_left_comm] using hr₂)
        have hr12 : r₁ * r₂ = 1 := RingOfIntegers.coe_injective (by
          apply mul_right_cancel₀ (Quotient.out x₀).2.2
          rw [map_mul, map_one, one_mul, mul_assoc, hr2_eq, hr1_eq])
        refine ⟨⟨r₁, r₂, hr12, by rw [mul_comm, hr12]⟩, hr1_eq⟩
      choose v hv using hunit
      let f : (toIdeal ⁻¹' {I}) → ((𝓞 K)ˣ ⧸ RayCoset.U K D.m) := fun x ↦ QuotientGroup.mk (v x)
      have hf : Function.Injective f := fun x₁ x₂ hq ↦ by
        rw [QuotientGroup.eq] at hq
        let u : RayCoset.U K D.m := ⟨(v x₂)⁻¹ * v x₁, by
          have hq' := (RayCoset.U K D.m).inv_mem hq
          simpa [mul_inv_rev] using hq'⟩
        have hmul_eq : (u • Quotient.out x₂.1).1 = (Quotient.out x₁.1).1 := by
          have hv1_ne : ((v x₁ : 𝓞 K) : K) ≠ 0 :=
            RingOfIntegers.coe_ne_zero_iff.2 (Units.ne_zero _)
          apply mul_left_cancel₀ hv1_ne
          have h_uinv : ((v x₁ : 𝓞 K) : K) *
              ((((u⁻¹ : RayCoset.U K D.m) : (𝓞 K)ˣ) : 𝓞 K) : K) = ((v x₂ : 𝓞 K) : K) := by
            have : v x₁ * (u⁻¹ : (𝓞 K)ˣ) = v x₂ := by
              change v x₁ * ((v x₂)⁻¹ * v x₁)⁻¹ = v x₂; simp
            exact_mod_cast congrArg (fun w : (𝓞 K)ˣ ↦ (w : 𝓞 K)) this
          rw [dualSmul_val, ← mul_assoc, h_uinv, hv x₂, hv x₁]
        apply Subtype.ext
        rw [← Quotient.out_eq x₁.1, ← Quotient.out_eq x₂.1]
        exact Quotient.sound ⟨u, Subtype.ext hmul_eq⟩
      have : Finite (toIdeal ⁻¹' {I}) := Finite.of_injective f hf
      exact ⟨Set.toFinite _, Nat.card_le_card_of_injective f hf⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact ⟨Set.finite_empty, by simp⟩
  have hm_pos : (0 : ℝ) < D.m.absNorm :=
    by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 D.modulus_ne_bot)
  set c_scale : ℝ := (|(Algebra.norm ℚ (dK : K) : ℝ)| * (D.m.absNorm : ℝ)) ^ σ
  have h_eq (x : DualOrbit D) :
      (RayParity.«N∞» K (dualEmbed D (Quotient.out x))) ^ (-σ) =
        c_scale * ((toIdeal x).1.absNorm : ℝ) ^ (-σ) := by
    rw [hnorm_eq x, Real.div_rpow (by positivity) (by positivity),
      Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), div_inv_eq_mul, mul_comm]
  let M : ℕ := Nat.card ((𝓞 K)ˣ ⧸ RayCoset.U K D.m)
  have hfin_le (s : Finset (DualOrbit D)) :
      ∑ x ∈ s, ((toIdeal x).1.absNorm : ℝ) ^ (-σ) ≤ (M : ℝ) * Zσ := by
    calc ∑ x ∈ s, ((toIdeal x).1.absNorm : ℝ) ^ (-σ)
        = ∑ I ∈ s.image toIdeal, ∑ x ∈ s.filter (fun x ↦ toIdeal x = I),
            ((toIdeal x).1.absNorm : ℝ) ^ (-σ) := (Finset.sum_fiberwise_of_maps_to
            (fun _ hx ↦ Finset.mem_image_of_mem _ hx) _).symm
      _ ≤ ∑ I ∈ s.image toIdeal, (M : ℝ) * (I.1.absNorm : ℝ) ^ (-σ) := by
          refine Finset.sum_le_sum fun I _ ↦ ?_
          have hconst : ∑ x ∈ s.filter (fun x ↦ toIdeal x = I), ((toIdeal x).1.absNorm : ℝ) ^ (-σ) =
              ((s.filter (fun x ↦ toIdeal x = I)).card : ℝ) * (I.1.absNorm : ℝ) ^ (-σ) := by
            rw [Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.1 hx).2]),
              Finset.sum_const, nsmul_eq_mul]
          rw [hconst]
          gcongr
          have hsub : (↑(s.filter fun x ↦ toIdeal x = I) : Set (DualOrbit D)) ⊆ toIdeal ⁻¹' {I} :=
            fun x hx ↦ (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
          have : Finite (toIdeal ⁻¹' {I}) := (hfiber_card I).1.to_subtype
          have hle1 : (s.filter fun x ↦ toIdeal x = I).card ≤ Nat.card (toIdeal ⁻¹' {I}) := by
            rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
            exact Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
          exact_mod_cast hle1.trans (hfiber_card I).2
      _ = (M : ℝ) * ∑ I ∈ s.image toIdeal, (I.1.absNorm : ℝ) ^ (-σ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (M : ℝ) * Zσ :=
          mul_le_mul_of_nonneg_left (hsum_ideal.sum_le_tsum _ fun _ _ ↦ by positivity) (Nat.cast_nonneg _)
  have hsum_toIdeal : Summable fun x : DualOrbit D ↦ ((toIdeal x).1.absNorm : ℝ) ^ (-σ) :=
    summable_of_sum_le (fun _ ↦ by positivity) hfin_le
  have hsum_N : Summable fun x : DualOrbit D ↦
      (RayParity.«N∞» K (dualEmbed D (Quotient.out x))) ^ (-σ) := by
    simp_rw [h_eq]; exact hsum_toIdeal.mul_left c_scale
  refine ⟨hsum_N, ?_⟩
  have htsum_toIdeal : (∑' x : DualOrbit D, ((toIdeal x).1.absNorm : ℝ) ^ (-σ)) ≤ (M : ℝ) * Zσ :=
    hsum_toIdeal.tsum_le_of_sum_le hfin_le
  have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ InfinitePlace.nrRealPlaces K * (D.m.absNorm : ℝ) := by
    exact_mod_cast card_quotient_U_le K D.m D.modulus_ne_bot
  simp_rw [h_eq]
  rw [tsum_mul_left]
  calc c_scale * ∑' x : DualOrbit D, ((toIdeal x).1.absNorm : ℝ) ^ (-σ)
      ≤ c_scale * ((M : ℝ) * Zσ) := mul_le_mul_of_nonneg_left htsum_toIdeal (by positivity)
    _ ≤ (|(Algebra.norm ℚ (dK : K) : ℝ)| ^ σ * (D.m.absNorm : ℝ) ^ σ) *
          (((2 : ℝ) ^ InfinitePlace.nrRealPlaces K * (D.m.absNorm : ℝ)) * Zσ) := by
        rw [show c_scale = |(Algebra.norm ℚ (dK : K) : ℝ)| ^ σ * (D.m.absNorm : ℝ) ^ σ by
          dsimp only [c_scale]; exact Real.mul_rpow (by positivity) hm_pos.le]
        gcongr
    _ = ((2 : ℝ) ^ InfinitePlace.nrRealPlaces K * |(Algebra.norm ℚ (dK : K) : ℝ)| ^ σ * Zσ) *
          (D.m.absNorm : ℝ) ^ (σ + 1) := by
        rw [Real.rpow_add hm_pos, Real.rpow_one]; ring
    _ ≤ ((2 : ℝ) ^ InfinitePlace.nrRealPlaces K * |(Algebra.norm ℚ (dK : K) : ℝ)| ^ σ * Zσ + 1) *
          (D.m.absNorm : ℝ) ^ (σ + 1) := by gcongr; linarith

private lemma summable_NInfty_dualOrbit_rpow (D : RayCoset.Data K) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun x : DualOrbit D ↦
      (RayParity.«N∞» K (dualEmbed D (Quotient.out x))) ^ (-σ) :=
  ((summable_and_tsum_NInfty_dualOrbit_rpow_le (K := K) hσ).choose_spec.2 D).1

/-! ### Section 3: Dual Mellin unfolding for `(RayTheta.Pδ D δ).symm.Λ` on `Re w > 1` -/

private def dualPhase (D : RayCoset.Data K) (α : DualElem D) : ℂ :=
  Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
    (inner ℝ (dualEmbed D α) (RayCoset.normalizedBasepoint D) : ℂ))

private lemma norm_dualPhase (D : RayCoset.Data K) (α : DualElem D) :
    ‖dualPhase D α‖ = 1 := by
  unfold dualPhase
  rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I *
      (inner ℝ (dualEmbed D α) (RayCoset.normalizedBasepoint D) : ℂ) =
      ((2 * Real.pi * inner ℝ (dualEmbed D α) (RayCoset.normalizedBasepoint D) : ℝ) : ℂ) *
        Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private def dualIntegrand (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K))
    (α : DualElem D) (w : ℂ) (th : ℝ × RayCoset.logHyperplane K) : ℂ :=
  (th.1 : ℂ) ^ w * (dualPhase D α *
    RayParity.gδ K δ (RayParity.Q K (RayParity.OrbitSlabMellin.q (th.1, -th.2)) (dualEmbed D α)))

private lemma dualIntegrand_unit_shift_ae (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (α : DualElem D) (w : ℂ) (u : RayCoset.U K D.m) :
    dualIntegrand D δ (u • α) w =ᵐ[RayParity.OrbitSlabMellin.μB D]
      fun th ↦ dualIntegrand D δ α w
        (th.1, th.2 + RayCoset.logAbs K (Additive.ofMul (u : (𝓞 K)ˣ))) := by
  have ht : ∀ᵐ th ∂RayParity.OrbitSlabMellin.μB D, 0 < th.1 :=
    Measure.quasiMeasurePreserving_fst.ae RayParity.ae_positiveHaar_pos
  filter_upwards [ht] with th hth
  unfold dualIntegrand dualPhase
  rw [dualPhase_smul D u α, gδ_Q_dualEmbed_smul D δ α u]
  congr 4
  funext v
  have hu_pos : 0 < RayCoset.absEmbedding D.m u v :=
    v.pos_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 u.1.ne_zero)
  simp only [RayParity.OrbitSlabMellin.q, Submodule.coe_neg, Submodule.coe_add, Pi.neg_apply,
    Pi.add_apply, RayCoset.logAbs_apply]
  rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
  change th.1 ^ (1 / (Module.finrank ℚ K : ℝ)) * (Real.exp (th.2.1 v))⁻¹ *
      (RayCoset.absEmbedding D.m u v)⁻¹ =
    th.1 ^ (1 / (Module.finrank ℚ K : ℝ)) *
      ((Real.exp (th.2.1 v))⁻¹ * (Real.exp (Real.log (RayCoset.absEmbedding D.m u v)))⁻¹)
  rw [Real.exp_log hu_pos, mul_assoc]

private lemma dual_sign_mul_norm_gδ (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K))
    (α : DualElem D) (q : InfinitePlace K → ℝ) (hq : ∀ v, 0 < q v) :
    (∏ v ∈ δ, (Real.sign ((Theta.traceToMixed K (dualEmbed D α)).1 v) : ℂ)) *
      (‖RayParity.gδ K δ (RayParity.Q K q (dualEmbed D α))‖ : ℂ) =
      RayParity.gδ K δ (RayParity.Q K q (dualEmbed D α)) := by
  have hgauss (x : mixedEmbedding.euclidean.mixedSpace K) :
      (‖Theta.latticeGaussian Real.pi x‖ : ℂ) = Theta.latticeGaussian Real.pi x := by
    have he : -(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) := by norm_cast
    rw [Theta.latticeGaussian, he, Complex.norm_exp, Complex.ofReal_re, Complex.ofReal_exp]
  have hsign_abs (r a : ℝ) (hr : 0 < r) : Real.sign a * |r * a| = r * a := by
    rcases lt_trichotomy a 0 with hn | hz | hp
    · rw [Real.sign_of_neg hn, abs_of_neg (mul_neg_of_pos_of_neg hr hn)]; ring
    · simp [hz]
    · rw [Real.sign_of_pos hp, abs_of_pos (mul_pos hr hp), one_mul]
  rw [RayParity.gδ, norm_mul, Complex.ofReal_mul, hgauss, ← mul_assoc]
  congr 1
  rw [norm_prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_mul]
  congr 1
  rw [RayParity.traceRealCoordinateCLM_eq_traceToMixed]
  simp only [RayParity.Q, ContinuousLinearEquiv.apply_symm_apply,
    mixedEmbedding.mixedSpaceOfRealSpace_apply, Prod.fst_mul, Pi.mul_apply]
  exact hsign_abs (q v.1) _ (hq v.1)

private lemma dualIntegrand_full (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K))
    (α : DualElem D) (w : ℂ) (hw : 0 < w.re) :
    let μfull := RayParity.OrbitSlabMellin.μrad.prod (Theta.normalizedLogHaar K)
    Integrable (dualIntegrand D δ α w) μfull ∧
      (∫ th, dualIntegrand D δ α w th ∂μfull) =
        dualPhase D α * (RayParity.κδ K δ w *
          (∏ v ∈ δ, (Real.sign ((Theta.traceToMixed K (dualEmbed D α)).1 v) : ℂ)) *
          (RayParity.«N∞» K (dualEmbed D α) : ℂ) ^ (-w)) ∧
      (∫ th, ‖dualIntegrand D δ α w th‖ ∂μfull) =
        ‖RayParity.κδ K δ (w.re : ℂ)‖ * (RayParity.«N∞» K (dualEmbed D α)) ^ (-w.re) := by
  intro μfull
  let flip : ℝ × RayCoset.logHyperplane K → ℝ × RayCoset.logHyperplane K :=
    fun th ↦ (th.1, -th.2)
  have hmp_flip : MeasurePreserving flip μfull μfull :=
    (MeasurePreserving.id RayParity.OrbitSlabMellin.μrad).prod
      (Measure.measurePreserving_neg (Theta.normalizedLogHaar K))
  have hmp_qflip : MeasurePreserving (RayParity.OrbitSlabMellin.q ∘ flip) μfull (RayParity.μ K) :=
    RayParity.OrbitSlabMellin.measurePreserving_q.comp hmp_flip
  let G (z : ℂ) (q : InfinitePlace K → ℝ) : ℂ :=
    RayParity.gδ K δ (RayParity.Q K q (dualEmbed D α)) * (RayParity.J K q : ℂ) ^ z
  have hG_int (z : ℂ) (hz : 0 < z.re) : Integrable (G z) (RayParity.μ K) :=
    RayParity.integrable_gδ_mellin K δ (dualEmbed D α)
      (dualEmbed_real_ne_zero D α) (dualEmbed_complex_ne_zero D α) z hz
  have hG_val (z : ℂ) (hz : 0 < z.re) :
      (∫ q, G z q ∂RayParity.μ K) =
        RayParity.κδ K δ z *
          (∏ v ∈ δ, (Real.sign ((Theta.traceToMixed K (dualEmbed D α)).1 v) : ℂ)) *
          (RayParity.«N∞» K (dualEmbed D α) : ℂ) ^ (-z) :=
    RayParity.integral_gδ_mellin K δ (dualEmbed D α)
      (dualEmbed_real_ne_zero D α) (dualEmbed_complex_ne_zero D α) z hz
  have hae : dualIntegrand D δ α w =ᵐ[μfull]
      fun th ↦ dualPhase D α * G w ((RayParity.OrbitSlabMellin.q ∘ flip) th) := by
    have ht : ∀ᵐ th ∂μfull, 0 < th.1 :=
      Measure.quasiMeasurePreserving_fst.ae RayParity.ae_positiveHaar_pos
    filter_upwards [ht] with th hth
    simp only [dualIntegrand, G, Function.comp_apply, flip,
      RayParity.OrbitSlabMellin.J_q (th.1, -th.2) hth]
    ring
  have hint_comp : Integrable (fun th ↦ G w ((RayParity.OrbitSlabMellin.q ∘ flip) th)) μfull :=
    hmp_qflip.integrable_comp_of_integrable (hG_int w hw)
  have hint : Integrable (dualIntegrand D δ α w) μfull :=
    (hint_comp.const_mul (dualPhase D α)).congr hae.symm
  have hval : (∫ th, dualIntegrand D δ α w th ∂μfull) =
      dualPhase D α * (RayParity.κδ K δ w *
        (∏ v ∈ δ, (Real.sign ((Theta.traceToMixed K (dualEmbed D α)).1 v) : ℂ)) *
        (RayParity.«N∞» K (dualEmbed D α) : ℂ) ^ (-w)) := by
    have hm := (hG_int w hw).aestronglyMeasurable
    rw [← hmp_qflip.map_eq] at hm
    rw [integral_congr_ae hae, integral_const_mul,
      ← integral_map hmp_qflip.measurable.aemeasurable hm, hmp_qflip.map_eq, hG_val w hw]
  have hnorm_val : (∫ th, ‖dualIntegrand D δ α w th‖ ∂μfull) =
      ‖RayParity.κδ K δ (w.re : ℂ)‖ * (RayParity.«N∞» K (dualEmbed D α)) ^ (-w.re) := by
    have hae_norm : (fun th ↦ ‖dualIntegrand D δ α w th‖) =ᵐ[μfull]
        fun th ↦ ‖G w ((RayParity.OrbitSlabMellin.q ∘ flip) th)‖ := by
      filter_upwards [hae] with th hth
      rw [hth, norm_mul, norm_dualPhase, one_mul]
    have hm_norm := (hG_int w hw).norm.aestronglyMeasurable
    rw [← hmp_qflip.map_eq] at hm_norm
    rw [integral_congr_ae hae_norm,
      ← integral_map hmp_qflip.measurable.aemeasurable hm_norm, hmp_qflip.map_eq]
    have hsign_norm :
        ‖(∏ v ∈ δ, (Real.sign ((Theta.traceToMixed K (dualEmbed D α)).1 v) : ℂ))‖ = 1 := by
      rw [norm_prod]
      refine Finset.prod_eq_one fun v _ ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      rcases lt_or_gt_of_ne (dualEmbed_real_ne_zero D α v) with hn | hp
      · simp [Real.sign_of_neg hn]
      · simp [Real.sign_of_pos hp]
    have hG_norm_ae :
        (fun q ↦ (∏ v ∈ δ, (Real.sign ((Theta.traceToMixed K (dualEmbed D α)).1 v) : ℂ)) *
          (‖G w q‖ : ℂ)) =ᵐ[RayParity.μ K] G (w.re : ℂ) := by
      filter_upwards [RayParity.ae_positiveShape K] with q hq
      have hj : 0 < RayParity.J K q := Finset.prod_pos fun v _ ↦ pow_pos (hq v) _
      simp only [G, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hj, Complex.ofReal_mul,
        Complex.ofReal_cpow hj.le, ← mul_assoc]
      rw [dual_sign_mul_norm_gδ D δ α q hq]
    have he := integral_congr_ae hG_norm_ae
    rw [integral_const_mul,
      integral_complex_ofReal (μ := RayParity.μ K) (f := fun q ↦ ‖G w q‖),
      hG_val (w.re : ℂ) (by simpa using hw)] at he
    have hn := congrArg norm he
    have hNpos : 0 < RayParity.«N∞» K (dualEmbed D α) := by
      rw [NInfty_dualEmbed]
      refine mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 D.ideal_ne_bot)) ?_
      rw [abs_pos]
      exact_mod_cast (Algebra.norm_eq_zero_iff (R := ℚ) (S := K)).not.2 α.2.2
    rw [norm_mul, hsign_norm, one_mul,
      Complex.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _),
      norm_mul, norm_mul, hsign_norm, mul_one,
      Complex.norm_cpow_eq_rpow_re_of_pos hNpos] at hn
    simpa only [Complex.neg_re, Complex.ofReal_re] using hn
  exact ⟨hint, hval, hnorm_val⟩

private lemma l1_integrable_tsum_aux {A I E : Type*} [MeasurableSpace A]
    {μ : Measure A} [Countable I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : I → A → E}
    (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable fun i ↦ ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a ↦ ∑' i, F i a) μ := by
  let G : I → A →₁[μ] E := fun i ↦ (hF_int i).toL1 (F i)
  have hnorm (i : I) : ‖G i‖ = ∫ a, ‖F i a‖ ∂μ := by
    rw [show G i = (hF_int i).toL1 (F i) by rfl,
      Integrable.norm_toL1, integral_norm_eq_lintegral_eNorm (hF_int i).aestronglyMeasurable]
    simp only [edist_zero_right]
  have hG_norm : Summable fun i ↦ ‖G i‖ := hF_sum.congr fun i ↦ (hnorm i).symm
  have hG_enorm : ∑' i, ‖G i‖ₑ ≠ ⊤ := tsum_eNorm_ne_top_iff_summable_norm.2 hG_norm
  have hcoe : (⇑(∑' i, G i) : A → E) =ᵐ[μ] fun a ↦ ∑' i, F i a := by
    filter_upwards [Lp.coeFn_tsum hG_enorm,
      ae_all_iff.2 (fun i ↦ (hF_int i).coeFn_toL1)] with a hsum hterm
    exact hsum.trans (tsum_congr fun i ↦ hterm i)
  exact (L1.integrable_coeFn (∑' i, G i)).congr hcoe

/-- **Dual-lattice Mellin unfolding bound for `(RayTheta.Pδ D δ).symm.Λ` on `Re w = σ > 1`.**
There is a constant `C > 0` depending only on `(D, δ, σ)` (independent of `w.im`) such that
`‖(RayTheta.Pδ D δ).symm.Λ w‖ ≤ C * ‖RayParity.κδ K δ w‖` whenever `w.re = σ`. -/
private lemma norm_Pδ_symm_Λ_le (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K))
    {σ : ℝ} (hσ : 1 < σ) {w : ℂ} (hw_re : w.re = σ) :
    ‖(RayTheta.Pδ D δ).symm.Λ w‖ ≤
      ((RayCoset.modulusCovolume K D.m)⁻¹ *
        ∑' x : DualOrbit D, (RayParity.«N∞» K (dualEmbed D (Quotient.out x))) ^ (-σ)) *
      ‖RayParity.κδ K δ w‖ := by
  let S_orb : ℝ := ∑' x : DualOrbit D,
    (RayParity.«N∞» K (dualEmbed D (Quotient.out x))) ^ (-σ)
  have hcov_pos : 0 < RayCoset.modulusCovolume K D.m :=
    RayCoset.modulusCovolume_pos D.m D.modulus_ne_bot
  have hw_gt1 : 1 < w.re := by linarith
  have hw_pos : 0 < w.re := by linarith
  have : Countable (DualElem D) := by
    let := RayCoset.normalizedLattice_discrete D
    let := RayCoset.normalizedLattice_isZLattice D
    have : Countable (Theta.dualLattice (RayCoset.normalizedLattice D)) :=
      countable_of_Lindelof_of_discrete
    exact Function.Injective.countable (dualLatticeEquiv D).injective
  have hint_elem (α : DualElem D) :
      Integrable (dualIntegrand D δ α w) (RayParity.OrbitSlabMellin.μB D) := by
    have h1 := RayParity.OrbitSlabMellin.ProductUnfolding.integrable_unit_slab D
      (dualIntegrand D δ α w) (dualIntegrand_full D δ α w hw_pos).1 1
    simpa only [one_smul] using h1.congr (dualIntegrand_unit_shift_ae D δ α w 1).symm
  have hsum_unit (α : DualElem D) :
      HasSum (fun u : RayCoset.U K D.m ↦
        ∫ p, dualIntegrand D δ (u • α) w p ∂RayParity.OrbitSlabMellin.μB D)
        ((RayCoset.rayUnitTorsionCard K D.m : ℂ) *
          (dualPhase D α * (RayParity.κδ K δ w *
            (∏ v ∈ δ, (Real.sign ((Theta.traceToMixed K (dualEmbed D α)).1 v) : ℂ)) *
            (RayParity.«N∞» K (dualEmbed D α) : ℂ) ^ (-w)))) := by
    have h := RayParity.OrbitSlabMellin.ProductUnfolding.hasSum_unit_slab D
      (dualIntegrand D δ α w) (dualIntegrand_full D δ α w hw_pos).1
    rw [(dualIntegrand_full D δ α w hw_pos).2.1, nsmul_eq_mul] at h
    exact h.congr_fun fun u ↦ integral_congr_ae (dualIntegrand_unit_shift_ae D δ α w u)
  have hsum_unit_norm (α : DualElem D) :
      HasSum (fun u : RayCoset.U K D.m ↦
        ∫ p, ‖dualIntegrand D δ (u • α) w p‖ ∂RayParity.OrbitSlabMellin.μB D)
        ((RayCoset.rayUnitTorsionCard K D.m : ℝ) *
          (‖RayParity.κδ K δ (w.re : ℂ)‖ * (RayParity.«N∞» K (dualEmbed D α)) ^ (-w.re))) := by
    have h := RayParity.OrbitSlabMellin.ProductUnfolding.hasSum_unit_slab D
      (fun p ↦ ‖dualIntegrand D δ α w p‖) (dualIntegrand_full D δ α w hw_pos).1.norm
    rw [(dualIntegrand_full D δ α w hw_pos).2.2, nsmul_eq_mul] at h
    exact h.congr_fun fun u ↦
      integral_congr_ae ((dualIntegrand_unit_shift_ae D δ α w u).fun_comp norm)
  have hsum_norm_all : Summable fun α : DualElem D ↦
      ∫ p, ‖dualIntegrand D δ α w p‖ ∂RayParity.OrbitSlabMellin.μB D := by
    refine (dualOrbitProductEquiv D).summable_iff.1 ?_
    change Summable fun p : DualOrbit D × RayCoset.U K D.m ↦
      ∫ th, ‖dualIntegrand D δ (p.2 • Quotient.out p.1) w th‖ ∂RayParity.OrbitSlabMellin.μB D
    refine (summable_prod_of_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _).2
      ⟨fun x ↦ (hsum_unit_norm (Quotient.out x)).summable, ?_⟩
    have hrow (x : DualOrbit D) := (hsum_unit_norm (Quotient.out x)).tsum_eq
    refine (((summable_NInfty_dualOrbit_rpow D hw_gt1).mul_left
      ‖RayParity.κδ K δ (w.re : ℂ)‖).mul_left (RayCoset.rayUnitTorsionCard K D.m : ℝ)).congr
      fun x ↦ (hrow x).symm
  have hint_tsum : Integrable (fun p ↦ ∑' α : DualElem D, dualIntegrand D δ α w p)
      (RayParity.OrbitSlabMellin.μB D) :=
    l1_integrable_tsum_aux hint_elem hsum_norm_all
  have htsum_eq :
      (∫ p, ∑' α : DualElem D, dualIntegrand D δ α w p ∂RayParity.OrbitSlabMellin.μB D) =
        ∑' α : DualElem D, ∫ p, dualIntegrand D δ α w p ∂RayParity.OrbitSlabMellin.μB D :=
    (integral_tsum_of_summable_integral_norm hint_elem hsum_norm_all).symm
  have htsum_orb :
      (∑' α : DualElem D, ∫ p, dualIntegrand D δ α w p ∂RayParity.OrbitSlabMellin.μB D) =
        (RayCoset.rayUnitTorsionCard K D.m : ℂ) * RayParity.κδ K δ w *
          ∑' x : DualOrbit D,
            dualPhase D (Quotient.out x) *
              (∏ v ∈ δ, (Real.sign ((Theta.traceToMixed K (dualEmbed D (Quotient.out x))).1 v) : ℂ)) *
              (RayParity.«N∞» K (dualEmbed D (Quotient.out x)) : ℂ) ^ (-w) := by
    have hsum_val : Summable fun α : DualElem D ↦
        ∫ p, dualIntegrand D δ α w p ∂RayParity.OrbitSlabMellin.μB D :=
      hsum_norm_all.of_norm_bounded fun α ↦ norm_integral_le_integral_norm _
    rw [← (dualOrbitProductEquiv D).tsum_eq]
    have hp : Summable fun c : DualOrbit D × RayCoset.U K D.m ↦
        ∫ p, dualIntegrand D δ ((dualOrbitProductEquiv D) c) w p ∂RayParity.OrbitSlabMellin.μB D :=
      (dualOrbitProductEquiv D).summable_iff.2 hsum_val
    rw [hp.tsum_prod]
    change (∑' x : DualOrbit D, ∑' u : RayCoset.U K D.m,
      ∫ p, dualIntegrand D δ (u • Quotient.out x) w p ∂RayParity.OrbitSlabMellin.μB D) = _
    simp_rw [show ∀ x : DualOrbit D,
        (∑' u : RayCoset.U K D.m,
          ∫ p, dualIntegrand D δ (u • Quotient.out x) w p ∂RayParity.OrbitSlabMellin.μB D) =
        (RayCoset.rayUnitTorsionCard K D.m : ℂ) * RayParity.κδ K δ w *
          (dualPhase D (Quotient.out x) *
            (∏ v ∈ δ, (Real.sign ((Theta.traceToMixed K (dualEmbed D (Quotient.out x))).1 v) : ℂ)) *
            (RayParity.«N∞» K (dualEmbed D (Quotient.out x)) : ℂ) ^ (-w)) by
      intro x
      rw [(hsum_unit (Quotient.out x)).tsum_eq]
      ring]
    rw [tsum_mul_left]
  -- Identify `(Pδ D δ).symm.Λ w` with `mellin (gδDual - g0δ) w` and pull `t^w` inside.
  have hΛ_eq_mellin : (RayTheta.Pδ D δ).symm.Λ w =
      mellin (fun t : ℝ ↦ RayTheta.gδDual D δ t - RayTheta.g0δ D δ) w := by
    have hm := ((RayTheta.Pδ D δ).symm.hasMellin (s := w) (by simpa [RayTheta.Pδ_k] using hw_gt1)).2
    simpa [RayTheta.Pδ_g, RayTheta.Pδ_g₀] using hm.symm
  have hmellin_eq :
      mellin (fun t : ℝ ↦ RayTheta.gδDual D δ t - RayTheta.g0δ D δ) w =
        ((RayCoset.rayUnitTorsionCard K D.m : ℂ) * (RayCoset.modulusCovolume K D.m : ℂ))⁻¹ *
          ∫ p, ∑' α : DualElem D, dualIntegrand D δ α w p ∂RayParity.OrbitSlabMellin.μB D := by
    have hconvert :
        (∫ t : ℝ, (t : ℂ) ^ w * (RayTheta.gδDual D δ t - RayTheta.g0δ D δ)
          ∂RayParity.OrbitSlabMellin.μrad) =
        mellin (fun t : ℝ ↦ RayTheta.gδDual D δ t - RayTheta.g0δ D δ) w := by
      rw [RayParity.OrbitSlabMellin.μrad, Theta.positiveRadialHaar,
        integral_withDensity_eq_integral_toReal_smul (by measurability)
          (by filter_upwards with t; exact ENNReal.ofReal_lt_top)]
      unfold mellin
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
      rw [ENNReal.toReal_ofReal (inv_pos.2 ht).le, RCLike.real_smul_eq_coe_mul, smul_eq_mul,
        Complex.cpow_sub w 1 ht0, Complex.cpow_one, div_eq_mul_inv,
        show RCLike.ofReal t⁻¹ = (t : ℂ)⁻¹ from Complex.ofReal_inv t]
      ring
    rw [← hconvert]
    have hae_t : ∀ᵐ t : ℝ ∂RayParity.OrbitSlabMellin.μrad,
        (t : ℂ) ^ w * (RayTheta.gδDual D δ t - RayTheta.g0δ D δ) =
          ((RayCoset.rayUnitTorsionCard K D.m : ℂ) * (RayCoset.modulusCovolume K D.m : ℂ))⁻¹ *
            ∫ h in RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot,
              ∑' α : DualElem D, dualIntegrand D δ α w (t, h) ∂Theta.normalizedLogHaar K := by
      filter_upwards [RayParity.ae_positiveHaar_pos] with t ht
      rw [DedekindZetaZeroFree.rayTheta_gδDual_sub_g0δ K D δ t ht]
      rw [← mul_assoc, mul_comm ((t : ℂ) ^ w), mul_assoc, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
      dsimp only
      rw [← (dualLatticeEquiv D).tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun α ↦ ?_
      have hq_eq : RayTheta.q K t (-h) = RayParity.OrbitSlabMellin.q (t, -h) := by
        funext v; simp [RayTheta.q, RayParity.OrbitSlabMellin.q, one_div]
      have hcoe : ((dualLatticeEquiv D α).1 : mixedEmbedding.euclidean.mixedSpace K) =
          dualEmbed D α := rfl
      rw [hcoe, hq_eq]
      rfl
    rw [integral_congr_ae hae_t, integral_const_mul]
    congr 1
    exact (integral_prod _ hint_tsum).symm
  have hΛ_final : (RayTheta.Pδ D δ).symm.Λ w =
      (RayCoset.modulusCovolume K D.m : ℂ)⁻¹ * RayParity.κδ K δ w *
        ∑' x : DualOrbit D,
          dualPhase D (Quotient.out x) *
            (∏ v ∈ δ, (Real.sign ((Theta.traceToMixed K (dualEmbed D (Quotient.out x))).1 v) : ℂ)) *
            (RayParity.«N∞» K (dualEmbed D (Quotient.out x)) : ℂ) ^ (-w) := by
    rw [hΛ_eq_mellin, hmellin_eq, htsum_eq, htsum_orb]
    have hw_ne : (RayCoset.rayUnitTorsionCard K D.m : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (RayCoset.rayUnitTorsionCard_pos K D.m).ne'
    have hc_ne : (RayCoset.modulusCovolume K D.m : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 hcov_pos.ne'
    field_simp [hw_ne, hc_ne]
  have hsum_bound :
      ‖∑' x : DualOrbit D,
          dualPhase D (Quotient.out x) *
            (∏ v ∈ δ, (Real.sign ((Theta.traceToMixed K (dualEmbed D (Quotient.out x))).1 v) : ℂ)) *
            (RayParity.«N∞» K (dualEmbed D (Quotient.out x)) : ℂ) ^ (-w)‖ ≤ S_orb := by
    refine tsum_of_norm_bounded (summable_NInfty_dualOrbit_rpow D hσ).hasSum fun x ↦ ?_
    have hNpos : 0 < RayParity.«N∞» K (dualEmbed D (Quotient.out x)) := by
      rw [NInfty_dualEmbed]
      refine mul_pos
        (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 D.ideal_ne_bot)) ?_
      rw [abs_pos]
      exact_mod_cast (Algebra.norm_eq_zero_iff (R := ℚ) (S := K)).not.2 (Quotient.out x).2.2
    have hsign_norm :
        ‖(∏ v ∈ δ, (Real.sign ((Theta.traceToMixed K (dualEmbed D (Quotient.out x))).1 v) : ℂ))‖ = 1 := by
      rw [norm_prod]
      refine Finset.prod_eq_one fun v _ ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      rcases lt_or_gt_of_ne (dualEmbed_real_ne_zero D (Quotient.out x) v) with hn | hp
      · simp [Real.sign_of_neg hn]
      · simp [Real.sign_of_pos hp]
    rw [norm_mul, norm_mul, norm_dualPhase, hsign_norm, one_mul, one_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hNpos, Complex.neg_re, hw_re]
  rw [hΛ_final, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hcov_pos.le]
  calc (RayCoset.modulusCovolume K D.m)⁻¹ * ‖RayParity.κδ K δ w‖ *
        ‖∑' x : DualOrbit D,
            dualPhase D (Quotient.out x) *
              (∏ v ∈ δ, (Real.sign ((Theta.traceToMixed K (dualEmbed D (Quotient.out x))).1 v) : ℂ)) *
              (RayParity.«N∞» K (dualEmbed D (Quotient.out x)) : ℂ) ^ (-w)‖
      ≤ (RayCoset.modulusCovolume K D.m)⁻¹ * ‖RayParity.κδ K δ w‖ * S_orb := by gcongr
    _ = ((RayCoset.modulusCovolume K D.m)⁻¹ * S_orb) * ‖RayParity.κδ K δ w‖ := by ring

/-- **Modulus-uniform dual-lattice Mellin bound on `Re w = 11 / 10`:** there is `C_dual > 0`
depending only on `K` (independent of `D`, `δ`, and `w.im`) such that for every `D : RayCoset.Data K`,
`δ`, and `w : ℂ` with `w.re = 11 / 10`,
`‖(RayTheta.Pδ D δ).symm.Λ w‖ ≤ C_dual * (D.m.absNorm : ℝ) ^ 2 * ‖RayParity.κδ K δ w‖`. -/
private lemma norm_Pδ_symm_Λ_le_uniform :
    ∃ C_dual : ℝ, 0 < C_dual ∧
      ∀ (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) (w : ℂ),
        w.re = 11 / 10 →
          ‖(RayTheta.Pδ D δ).symm.Λ w‖ ≤
            C_dual * (D.m.absNorm : ℝ) ^ 2 * ‖RayParity.κδ K δ w‖ := by
  obtain ⟨C_orb, hC_orb, h_orb⟩ :=
    summable_and_tsum_NInfty_dualOrbit_rpow_le (K := K) (σ := 11 / 10) (by norm_num)
  let cov₁ : ℝ := ZLattice.covolume (Theta.traceIdealLattice K 1) volume
  have hcov₁_pos : 0 < cov₁ := ZLattice.covolume_pos _ volume
  refine ⟨C_orb / cov₁ + 1, by positivity, fun D δ w hw ↦ ?_⟩
  have hm_ge1 : (1 : ℝ) ≤ D.m.absNorm :=
    by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 D.modulus_ne_bot)
  have hm_pos : (0 : ℝ) < D.m.absNorm := one_pos.trans_le hm_ge1
  have h_pow : (D.m.absNorm : ℝ) ^ (11 / 10 : ℝ) ≤ (D.m.absNorm : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
  have hS_le := (h_orb D).2
  have hcoeff :
      (RayCoset.modulusCovolume K D.m)⁻¹ *
          (∑' x : DualOrbit D, (RayParity.«N∞» K (dualEmbed D (Quotient.out x))) ^ (-(11 / 10 : ℝ))) ≤
        (C_orb / cov₁ + 1) * (D.m.absNorm : ℝ) ^ 2 := by
    have hcov_eq : RayCoset.modulusCovolume K D.m = (D.m.absNorm : ℝ) * cov₁ := rfl
    rw [hcov_eq]
    calc ((D.m.absNorm : ℝ) * cov₁)⁻¹ *
          (∑' x : DualOrbit D, (RayParity.«N∞» K (dualEmbed D (Quotient.out x))) ^ (-(11 / 10 : ℝ)))
        ≤ ((D.m.absNorm : ℝ) * cov₁)⁻¹ * (C_orb * (D.m.absNorm : ℝ) ^ (11 / 10 + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hS_le (by positivity)
      _ = (C_orb / cov₁) * (D.m.absNorm : ℝ) ^ (11 / 10 : ℝ) := by
          rw [Real.rpow_add hm_pos, Real.rpow_one]
          field_simp [hm_pos.ne', hcov₁_pos.ne']
      _ ≤ (C_orb / cov₁) * (D.m.absNorm : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left h_pow (by positivity)
      _ ≤ (C_orb / cov₁ + 1) * (D.m.absNorm : ℝ) ^ 2 := by gcongr; linarith
  exact (norm_Pδ_symm_Λ_le D δ (σ := 11 / 10) (by norm_num) hw).trans
    (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))

end DualUnfolding

/-! ### Section 4: Polynomial vertical-strip bound for `RayCompletedRegularization.entirePart` -/

section EntirePartConvexity

variable {K : Type} [Field K] [NumberField K]

private lemma entirePart_add_residue_eq (D : RayCoset.Data K) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    RayCompletedRegularization.entirePart D s +
      RayCompletedRegularization.residue K D.m D.modulus_ne_bot / (s - 1) =
    ((2 : ℂ) ^ InfinitePlace.nrRealPlaces K)⁻¹ *
      ∑ δ ∈ (Finset.univ : Finset (RayCoset.RealPlaces K)).powerset,
        RayParity.hδ K δ s * (RayTheta.Pδ D δ).Λ s := by
  let A : ℂ := (RayCompletedRegularization.amplitude K D.m D.modulus_ne_bot : ℂ)
  let B : ℂ := RayTheta.f0δ D ∅
  let T : ℂ := A * entireDividedDifference (RayParity.hδ K ∅) 1 s -
    B * entireDividedDifference (RayParity.hδ K ∅) 0 s +
    (A * RayParity.hδ K ∅ 1) / (s - 1)
  have hchannel (δ : Finset (RayCoset.RealPlaces K)) :
      RayParity.hδ K δ s * (RayTheta.Pδ D δ).Λ s =
        RayParity.hδ K δ s * RayCompletedRegularization.Eδ D δ s +
          if δ = ∅ then T else 0 := by
    have hΛ : (RayTheta.Pδ D δ).Λ s =
        RayCompletedRegularization.Eδ D δ s +
          RayParity.εδ K δ * RayTheta.g0δ D δ / (s - 1) - RayTheta.f0δ D δ / s := by
      simp only [WeakFEPair.Λ, RayCompletedRegularization.Eδ, RayTheta.Pδ_f₀, RayTheta.Pδ_g₀,
        RayTheta.Pδ_k, RayTheta.Pδ_ε, smul_eq_mul, Complex.ofReal_one]
      have hn : (1 : ℂ) - s = -(s - 1) := by ring
      rw [hn, div_neg]; ring
    rw [hΛ]
    by_cases hd : δ = ∅
    · subst δ
      simp only [↓reduceIte, RayParity.εδ, Finset.card_empty, pow_zero, one_mul]
      rw [RayCompletedRegularization.g0δ_empty_eq_amplitude]
      have h := RayGammaPoleRemoval.completed_pole_decomposition
        (RayParity.hδ K ∅) (RayCompletedRegularization.Eδ D ∅)
        (RayParity.hδ_empty_zero K) A B s hs0 hs1
      convert h using 1; dsimp [RayGammaPoleRemoval.completedEntirePart, T, A, B]; ring
    · have hne : δ.Nonempty := Finset.nonempty_iff_ne_empty.2 hd
      rw [RayTheta.g0δ_of_nonempty D δ hne, RayTheta.f0δ_of_nonempty D δ hne]
      simp [hd]
  simp_rw [hchannel, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_powerset, Finset.empty_subset, ↓reduceIte]
  dsimp [RayCompletedRegularization.entirePart, RayCompletedRegularization.residue, T, A, B]
  ring

private lemma norm_hδ_strip_exp_bound (δ : Finset (RayCoset.RealPlaces K)) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ s : ℂ, -1 / 10 ≤ s.re ∧ s.re ≤ 11 / 10 →
        ‖RayParity.hδ K δ s‖ ≤ A * Real.exp (B * |s.im|) := by
  obtain ⟨G₀, hG₀, hG₀_le⟩ := gamma_inverse_strip_exp_bound (-1 / 20) (21 / 20) (by norm_num)
  obtain ⟨GC, hGC, hGC_le⟩ := gammaC_inverse_strip_exp_bound (-1 / 10) (11 / 10) (by norm_num)
  have hGℝ_bound (e : ℝ) (he : e = 0 ∨ e = 1) (s : ℂ) (hs : -1 / 10 ≤ s.re ∧ s.re ≤ 11 / 10) :
      ‖(Complex.Gammaℝ (s + (e : ℂ)))⁻¹‖ ≤
        (Real.pi ^ (21 / 20 : ℝ) * G₀) * Real.exp (Real.pi * |s.im|) := by
    have hre_range : -1 / 20 ≤ ((s + (e : ℂ)) / 2).re ∧ ((s + (e : ℂ)) / 2).re ≤ 21 / 20 := by
      rcases he with rfl | rfl <;> simp <;> constructor <;> linarith [hs.1, hs.2]
    have him : |((s + (e : ℂ)) / 2).im| ≤ |s.im| := by
      simp only [Complex.div_ofNat_im, Complex.add_im, Complex.ofReal_im, add_zero, abs_div,
        Nat.abs_ofNat]
      linarith [abs_nonneg s.im]
    rw [Complex.Gammaℝ_def, mul_inv, norm_mul]
    have hpi : ‖((Real.pi : ℂ) ^ (-(s + (e : ℂ)) / 2))⁻¹‖ ≤ Real.pi ^ (21 / 20 : ℝ) := by
      rw [norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, ← Real.rpow_neg Real.pi_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) ?_
      rcases he with rfl | rfl <;> simp <;> linarith [hs.2]
    have hG := hG₀_le ((s + (e : ℂ)) / 2) hre_range
    calc ‖((Real.pi : ℂ) ^ (-(s + (e : ℂ)) / 2))⁻¹‖ * ‖(Complex.Gamma ((s + (e : ℂ)) / 2))⁻¹‖
        ≤ Real.pi ^ (21 / 20 : ℝ) * (G₀ * Real.exp (Real.pi * |((s + (e : ℂ)) / 2).im|)) :=
          mul_le_mul hpi hG (norm_nonneg _) (by positivity)
      _ ≤ Real.pi ^ (21 / 20 : ℝ) * (G₀ * Real.exp (Real.pi * |s.im|)) := by gcongr
      _ = (Real.pi ^ (21 / 20 : ℝ) * G₀) * Real.exp (Real.pi * |s.im|) := by ring
  let r₁ := InfinitePlace.nrRealPlaces K
  let r₂ := InfinitePlace.nrComplexPlaces K
  let Aℝ := Real.pi ^ (21 / 20 : ℝ) * G₀
  refine ⟨2 ^ r₁ * 4 ^ r₂ * Aℝ ^ r₁ * GC ^ r₂, (r₁ + r₂) * Real.pi, by positivity, by positivity,
    fun s hs ↦ ?_⟩
  rw [RayParity.hδ, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_prod,
    Complex.norm_ofNat, Complex.norm_ofNat]
  have hprodℝ : ∏ v : RayCoset.RealPlaces K,
      ‖(Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0))⁻¹‖ ≤
      Aℝ ^ r₁ * Real.exp ((r₁ : ℝ) * Real.pi * |s.im|) := by
    calc ∏ v : RayCoset.RealPlaces K, ‖(Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0))⁻¹‖
        ≤ ∏ _v : RayCoset.RealPlaces K, (Aℝ * Real.exp (Real.pi * |s.im|)) := by
          gcongr with v _
          split_ifs
          · simpa using hGℝ_bound 1 (Or.inr rfl) s hs
          · simpa using hGℝ_bound 0 (Or.inl rfl) s hs
      _ = (Aℝ * Real.exp (Real.pi * |s.im|)) ^ r₁ := by
          rw [Finset.prod_const, Finset.card_univ]
      _ = Aℝ ^ r₁ * Real.exp ((r₁ : ℝ) * Real.pi * |s.im|) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hpowℂ : ‖(Complex.Gammaℂ s)⁻¹‖ ^ r₂ ≤ GC ^ r₂ * Real.exp ((r₂ : ℝ) * Real.pi * |s.im|) := by
    calc ‖(Complex.Gammaℂ s)⁻¹‖ ^ r₂ ≤ (GC * Real.exp (Real.pi * |s.im|)) ^ r₂ :=
          pow_le_pow_left₀ (norm_nonneg _) (hGC_le s hs) r₂
      _ = GC ^ r₂ * Real.exp ((r₂ : ℝ) * Real.pi * |s.im|) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  calc 2 ^ r₁ * 4 ^ r₂ *
        (∏ v : RayCoset.RealPlaces K, ‖(Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0))⁻¹‖) *
        ‖(Complex.Gammaℂ s)⁻¹‖ ^ r₂
      ≤ 2 ^ r₁ * 4 ^ r₂ * (Aℝ ^ r₁ * Real.exp ((r₁ : ℝ) * Real.pi * |s.im|)) *
          (GC ^ r₂ * Real.exp ((r₂ : ℝ) * Real.pi * |s.im|)) := by gcongr
    _ = 2 ^ r₁ * 4 ^ r₂ * Aℝ ^ r₁ * GC ^ r₂ *
          (Real.exp ((r₁ : ℝ) * Real.pi * |s.im|) * Real.exp ((r₂ : ℝ) * Real.pi * |s.im|)) := by ring
    _ = 2 ^ r₁ * 4 ^ r₂ * Aℝ ^ r₁ * GC ^ r₂ * Real.exp (((r₁ + r₂ : ℝ) * Real.pi) * |s.im|) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma norm_entirePart_strip_growth (D : RayCoset.Data K) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ s : ℂ, -1 / 10 < s.re ∧ s.re < 11 / 10 →
        ‖RayCompletedRegularization.entirePart D s‖ ≤ M * Real.exp (B * (1 + |s.im|) ^ 2) := by
  have hterm (δ : Finset (RayCoset.RealPlaces K)) :
      ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
        ∀ s : ℂ, -1 / 10 < s.re ∧ s.re < 11 / 10 →
          ‖RayParity.hδ K δ s * RayCompletedRegularization.Eδ D δ s‖ ≤
            M * Real.exp (B * (1 + |s.im|) ^ 2) := by
    obtain ⟨Ah, Bh, hAh, hBh, hh⟩ := norm_hδ_strip_exp_bound (K := K) δ
    obtain ⟨A₀, B₀, hA₀, hB₀, htail⟩ := DedekindZetaZeroFree.rayTheta_zeroModeTail K D δ
    have hp_pos : 0 < 2 / (Module.finrank ℚ K : ℝ) :=
      div_pos two_pos (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K))
    obtain ⟨CE, hCE⟩ := Hecke.WeakFEPair.orderOneBound_Λ₀ (RayTheta.Pδ D δ) rfl
      ⟨A₀, B₀, 2 / (Module.finrank ℚ K : ℝ), hA₀.le, hB₀, hp_pos, fun t ht ↦ htail t ht⟩
      1 one_pos
    refine ⟨Ah * max CE 0, Bh + 4, by positivity, by positivity, fun s hs ↦ ?_⟩
    have hn : ‖s‖ ≤ 2 * (1 + |s.im|) := by
      have hre : |s.re| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      nlinarith [Complex.norm_le_abs_re_add_abs_im s, abs_nonneg s.im]
    have hn2 : ‖s‖ ^ (1 + 1 : ℝ) ≤ 4 * (1 + |s.im|) ^ 2 := by
      rw [show (1 + 1 : ℝ) = (2 : ℝ) by norm_num, Real.rpow_two]
      nlinarith [norm_nonneg s, abs_nonneg s.im]
    have ht2 : |s.im| ≤ (1 + |s.im|) ^ 2 := by nlinarith [abs_nonneg s.im]
    calc ‖RayParity.hδ K δ s * RayCompletedRegularization.Eδ D δ s‖
        = ‖RayParity.hδ K δ s‖ * ‖(RayTheta.Pδ D δ).Λ₀ s‖ := norm_mul _ _
      _ ≤ (Ah * Real.exp (Bh * |s.im|)) * (max CE 0 * Real.exp (‖s‖ ^ (1 + 1 : ℝ))) :=
          mul_le_mul (hh s ⟨hs.1.le, hs.2.le⟩)
            ((hCE s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
            (norm_nonneg _) (by positivity)
      _ = (Ah * max CE 0) * Real.exp (Bh * |s.im| + ‖s‖ ^ (1 + 1 : ℝ)) := by
          rw [Real.exp_add]; ring
      _ ≤ (Ah * max CE 0) * Real.exp ((Bh + 4) * (1 + |s.im|) ^ 2) := by
          gcongr; nlinarith [mul_le_mul_of_nonneg_left ht2 hBh]
  have hdivdiff (a : ℂ) :
      ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
        ∀ s : ℂ, -1 / 10 < s.re ∧ s.re < 11 / 10 →
          ‖entireDividedDifference (RayParity.hδ K ∅) a s‖ ≤
            M * Real.exp (B * (1 + |s.im|) ^ 2) := by
    obtain ⟨Ah, Bh, hAh, hBh, hh⟩ := norm_hδ_strip_exp_bound (K := K) ∅
    have hcont : ContinuousOn (entireDividedDifference (RayParity.hδ K ∅) a) (closedBall a (1 / 2)) :=
      (differentiable_entireDividedDifference _ (RayParity.differentiable_hδ K ∅) a).continuous.continuousOn
    obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall a (1 / 2)).exists_bound_of_continuousOn hcont
    refine ⟨max (max C₀ 0) (2 * (Ah + ‖RayParity.hδ K ∅ a‖)), Bh, by positivity, hBh, fun s hs ↦ ?_⟩
    have ht2 : |s.im| ≤ (1 + |s.im|) ^ 2 := by nlinarith [abs_nonneg s.im]
    by_cases hball : s ∈ closedBall a (1 / 2)
    · calc ‖entireDividedDifference (RayParity.hδ K ∅) a s‖ ≤ C₀ := hC₀ s hball
        _ ≤ max (max C₀ 0) (2 * (Ah + ‖RayParity.hδ K ∅ a‖)) :=
            (le_max_left _ _).trans (le_max_left _ _)
        _ ≤ max (max C₀ 0) (2 * (Ah + ‖RayParity.hδ K ∅ a‖)) *
              Real.exp (Bh * (1 + |s.im|) ^ 2) :=
            le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
    · have hge : 1 / 2 ≤ ‖s - a‖ := by
        rw [mem_closedBall_iff_norm, not_le] at hball; exact hball.le
      have hne : s ≠ a := sub_ne_zero.1 (norm_pos_iff.1 (by linarith))
      rw [entireDividedDifference_of_ne _ a s hne, norm_div]
      calc ‖RayParity.hδ K ∅ s - RayParity.hδ K ∅ a‖ / ‖s - a‖
          ≤ (‖RayParity.hδ K ∅ s‖ + ‖RayParity.hδ K ∅ a‖) / (1 / 2) :=
            div_le_div₀ (by positivity) (norm_sub_le _ _) (by norm_num) hge
        _ ≤ 2 * (Ah * Real.exp (Bh * |s.im|) + ‖RayParity.hδ K ∅ a‖ * Real.exp (Bh * |s.im|)) := by
            have h1 := hh s ⟨hs.1.le, hs.2.le⟩
            have h2 : ‖RayParity.hδ K ∅ a‖ ≤ ‖RayParity.hδ K ∅ a‖ * Real.exp (Bh * |s.im|) :=
              le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))
            linarith
        _ = 2 * (Ah + ‖RayParity.hδ K ∅ a‖) * Real.exp (Bh * |s.im|) := by ring
        _ ≤ max (max C₀ 0) (2 * (Ah + ‖RayParity.hδ K ∅ a‖)) *
              Real.exp (Bh * (1 + |s.im|) ^ 2) :=
            mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht2 hBh))
              (Real.exp_pos _).le (by positivity)
  choose M_δ B_δ hM_δ hB_δ hbound_δ using hterm
  obtain ⟨M₁, B₁, hM₁, hB₁, hb₁⟩ := hdivdiff 1
  obtain ⟨M₀, B₀, hM₀, hB₀, hb₀⟩ := hdivdiff 0
  let Pset := (Finset.univ : Finset (RayCoset.RealPlaces K)).powerset
  let Bmax : ℝ := max (max B₁ B₀) (Pset.sup' ⟨∅, Finset.mem_powerset.2 (Finset.empty_subset _)⟩ B_δ)
  have hB_le_δ (δ : Finset (RayCoset.RealPlaces K)) (hδ : δ ∈ Pset) : B_δ δ ≤ Bmax :=
    (Finset.le_sup' B_δ hδ).trans (le_max_right _ _)
  have hBmax_nonneg : 0 ≤ Bmax := (hB₁.trans (le_max_left _ _)).trans (le_max_left _ _)
  let Mtot : ℝ := (∑ δ ∈ Pset, M_δ δ) +
    ‖(RayCompletedRegularization.amplitude K D.m D.modulus_ne_bot : ℂ)‖ * M₁ +
    ‖RayTheta.f0δ D ∅‖ * M₀
  refine ⟨Mtot, Bmax, by
      have : 0 ≤ ∑ δ ∈ Pset, M_δ δ := Finset.sum_nonneg fun δ _ ↦ hM_δ δ
      positivity,
    hBmax_nonneg, fun s hs ↦ ?_⟩
  rw [RayCompletedRegularization.entirePart, norm_mul]
  have hpref : ‖((2 : ℂ) ^ InfinitePlace.nrRealPlaces K)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow, Complex.norm_ofNat]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  refine (mul_le_of_le_one_left (norm_nonneg _) hpref).trans ?_
  have hsum_le :
      ‖∑ δ ∈ Pset, RayParity.hδ K δ s * RayCompletedRegularization.Eδ D δ s‖ ≤
        (∑ δ ∈ Pset, M_δ δ) * Real.exp (Bmax * (1 + |s.im|) ^ 2) := by
    calc ‖∑ δ ∈ Pset, RayParity.hδ K δ s * RayCompletedRegularization.Eδ D δ s‖
        ≤ ∑ δ ∈ Pset, ‖RayParity.hδ K δ s * RayCompletedRegularization.Eδ D δ s‖ :=
          norm_sum_le _ _
      _ ≤ ∑ δ ∈ Pset, M_δ δ * Real.exp (Bmax * (1 + |s.im|) ^ 2) := by
          refine Finset.sum_le_sum fun δ hδ ↦ (hbound_δ δ s hs).trans ?_
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hB_le_δ δ hδ) (sq_nonneg _)))
            (hM_δ δ)
      _ = (∑ δ ∈ Pset, M_δ δ) * Real.exp (Bmax * (1 + |s.im|) ^ 2) := (Finset.sum_mul _ _ _).symm
  have h1_le : ‖(RayCompletedRegularization.amplitude K D.m D.modulus_ne_bot : ℂ) *
      entireDividedDifference (RayParity.hδ K ∅) 1 s‖ ≤
      ‖(RayCompletedRegularization.amplitude K D.m D.modulus_ne_bot : ℂ)‖ * M₁ *
        Real.exp (Bmax * (1 + |s.im|) ^ 2) := by
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hb₁ s hs).trans ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        ((le_max_left B₁ B₀).trans (le_max_left _ _)) (sq_nonneg _))) hM₁
  have h0_le : ‖RayTheta.f0δ D ∅ * entireDividedDifference (RayParity.hδ K ∅) 0 s‖ ≤
      ‖RayTheta.f0δ D ∅‖ * M₀ * Real.exp (Bmax * (1 + |s.im|) ^ 2) := by
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hb₀ s hs).trans ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        ((le_max_right B₁ B₀).trans (le_max_left _ _)) (sq_nonneg _))) hM₀
  calc ‖(∑ δ ∈ Pset, RayParity.hδ K δ s * RayCompletedRegularization.Eδ D δ s) +
          (RayCompletedRegularization.amplitude K D.m D.modulus_ne_bot : ℂ) *
            entireDividedDifference (RayParity.hδ K ∅) 1 s -
          RayTheta.f0δ D ∅ * entireDividedDifference (RayParity.hδ K ∅) 0 s‖
      ≤ ‖(∑ δ ∈ Pset, RayParity.hδ K δ s * RayCompletedRegularization.Eδ D δ s) +
          (RayCompletedRegularization.amplitude K D.m D.modulus_ne_bot : ℂ) *
            entireDividedDifference (RayParity.hδ K ∅) 1 s‖ +
        ‖RayTheta.f0δ D ∅ * entireDividedDifference (RayParity.hδ K ∅) 0 s‖ := norm_sub_le _ _
    _ ≤ ‖∑ δ ∈ Pset, RayParity.hδ K δ s * RayCompletedRegularization.Eδ D δ s‖ +
        ‖(RayCompletedRegularization.amplitude K D.m D.modulus_ne_bot : ℂ) *
          entireDividedDifference (RayParity.hδ K ∅) 1 s‖ +
        ‖RayTheta.f0δ D ∅ * entireDividedDifference (RayParity.hδ K ∅) 0 s‖ := by
          gcongr; exact norm_add_le _ _
    _ ≤ (∑ δ ∈ Pset, M_δ δ) * Real.exp (Bmax * (1 + |s.im|) ^ 2) +
        ‖(RayCompletedRegularization.amplitude K D.m D.modulus_ne_bot : ℂ)‖ * M₁ *
          Real.exp (Bmax * (1 + |s.im|) ^ 2) +
        ‖RayTheta.f0δ D ∅‖ * M₀ * Real.exp (Bmax * (1 + |s.im|) ^ 2) := by linarith
    _ = Mtot * Real.exp (Bmax * (1 + |s.im|) ^ 2) := by dsimp [Mtot]; ring

private lemma norm_entirePart_left_edge :
    ∃ (H : ℝ) (N : ℕ), 0 < H ∧
      ∀ (D : RayCoset.Data K) (s : ℂ), s.re = -1 / 10 →
        ‖RayCompletedRegularization.entirePart D s‖ ≤
          H * (D.m.absNorm : ℝ) ^ 2 * (2 + |s.im|) ^ N := by
  obtain ⟨Cℝ₀, Nℝ₀, hCℝ₀, hGℝ₀⟩ :=
    norm_gammaℝ_div_gammaℝ_le_on_line (δ := 1 / 10) (by norm_num) (e := 0) le_rfl zero_le_one
  obtain ⟨Cℝ₁, Nℝ₁, hCℝ₁, hGℝ₁⟩ :=
    norm_gammaℝ_div_gammaℝ_le_on_line (δ := 1 / 10) (by norm_num) (e := 1) zero_le_one le_rfl
  obtain ⟨Cℂ, Nℂ, hCℂ, hGℂ⟩ :=
    norm_gammaℂ_div_gammaℂ_le_on_line (δ := 1 / 10) (by norm_num)
  obtain ⟨Cd, hCd, hd_le⟩ := norm_Pδ_symm_Λ_le_uniform (K := K)
  obtain ⟨C_res, hC_res, hres_bound⟩ := norm_residue_le K
  let Cℝ := max Cℝ₀ Cℝ₁
  let Nℝ := max Nℝ₀ Nℝ₁
  let r₁ := InfinitePlace.nrRealPlaces K
  let r₂ := InfinitePlace.nrComplexPlaces K
  let Ntot : ℕ := r₁ * Nℝ + r₂ * Nℂ
  let Cterm : ℝ := Cd * (Cℝ ^ r₁ * Cℂ ^ r₂)
  have hterm (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) (s : ℂ)
      (hs : s.re = -1 / 10) :
      ‖RayParity.hδ K δ s * (RayTheta.Pδ D δ).Λ s‖ ≤
        Cterm * (D.m.absNorm : ℝ) ^ 2 * (2 + |s.im|) ^ Ntot := by
    have hfe : (RayTheta.Pδ D δ).Λ s =
        RayParity.εδ K δ * (RayTheta.Pδ D δ).symm.Λ (1 - s) := by
      have h := (RayTheta.Pδ D δ).functional_equation (1 - s)
      simpa [RayTheta.Pδ_k, RayTheta.Pδ_ε, sub_sub_cancel] using h
    have hε_norm : ‖RayParity.εδ K δ‖ = 1 := by
      simp [RayParity.εδ, norm_pow]
    have h1s_re : (1 - s).re = 11 / 10 := by simp [hs]; norm_num
    have hhk :
        RayParity.hδ K δ s * RayParity.κδ K δ (1 - s) =
          (∏ v : RayCoset.RealPlaces K,
            Complex.Gammaℝ (1 - s + if v ∈ δ then (1 : ℂ) else 0) /
              Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0)) *
          (Complex.Gammaℂ (1 - s) / Complex.Gammaℂ s) ^ r₂ := by
      rw [RayParity.hδ, RayParity.κδ]
      have h2ne : ((2 : ℂ) ^ r₁) ≠ 0 := pow_ne_zero _ two_ne_zero
      have h4ne : ((4 : ℂ) ^ r₂) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hprod :
          (∏ v : RayCoset.RealPlaces K,
            (Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0))⁻¹) *
          (∏ v : RayCoset.RealPlaces K,
            Complex.Gammaℝ (1 - s + if v ∈ δ then (1 : ℂ) else 0)) =
          ∏ v : RayCoset.RealPlaces K,
            Complex.Gammaℝ (1 - s + if v ∈ δ then (1 : ℂ) else 0) /
              Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ ↦ by rw [div_eq_inv_mul]
      have hpow :
          ((Complex.Gammaℂ s)⁻¹) ^ r₂ * (Complex.Gammaℂ (1 - s)) ^ r₂ =
          (Complex.Gammaℂ (1 - s) / Complex.Gammaℂ s) ^ r₂ := by
        rw [← mul_pow, div_eq_inv_mul]
      calc (2 : ℂ) ^ r₁ * (4 : ℂ) ^ r₂ *
            (∏ v : RayCoset.RealPlaces K,
              (Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0))⁻¹) *
            ((Complex.Gammaℂ s)⁻¹) ^ r₂ *
            (((2 : ℂ) ^ r₁)⁻¹ * ((4 : ℂ) ^ r₂)⁻¹ *
              (∏ v : RayCoset.RealPlaces K,
                Complex.Gammaℝ (1 - s + if v ∈ δ then (1 : ℂ) else 0)) *
              (Complex.Gammaℂ (1 - s)) ^ r₂)
          = ((2 : ℂ) ^ r₁ * ((2 : ℂ) ^ r₁)⁻¹) * ((4 : ℂ) ^ r₂ * ((4 : ℂ) ^ r₂)⁻¹) *
              ((∏ v : RayCoset.RealPlaces K,
                  (Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0))⁻¹) *
                (∏ v : RayCoset.RealPlaces K,
                  Complex.Gammaℝ (1 - s + if v ∈ δ then (1 : ℂ) else 0))) *
              (((Complex.Gammaℂ s)⁻¹) ^ r₂ * (Complex.Gammaℂ (1 - s)) ^ r₂) := by ring
        _ = _ := by rw [mul_inv_cancel₀ h2ne, mul_inv_cancel₀ h4ne, one_mul, one_mul, hprod, hpow]
    have h12 : 1 + |s.im| ≤ 2 + |s.im| := by linarith
    have h1ge : 1 ≤ 2 + |s.im| := by linarith [abs_nonneg s.im]
    have hs' : s.re = -(1 / 10 : ℝ) := by linarith
    have hhk_le : ‖RayParity.hδ K δ s * RayParity.κδ K δ (1 - s)‖ ≤
        (Cℝ ^ r₁ * Cℂ ^ r₂) * (2 + |s.im|) ^ Ntot := by
      rw [hhk, norm_mul, norm_prod, norm_pow]
      have hℝ : ∏ v : RayCoset.RealPlaces K,
          ‖Complex.Gammaℝ (1 - s + if v ∈ δ then (1 : ℂ) else 0) /
            Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0)‖ ≤
          Cℝ ^ r₁ * (2 + |s.im|) ^ (r₁ * Nℝ) := by
        calc ∏ v : RayCoset.RealPlaces K,
              ‖Complex.Gammaℝ (1 - s + if v ∈ δ then (1 : ℂ) else 0) /
                Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0)‖
            ≤ ∏ _v : RayCoset.RealPlaces K, (Cℝ * (2 + |s.im|) ^ Nℝ) := by
              gcongr with v _
              split_ifs
              · exact (show ‖Complex.Gammaℝ (1 - s + 1) / Complex.Gammaℝ (s + 1)‖ ≤
                    Cℝ₁ * (1 + |s.im|) ^ Nℝ₁ by simpa using hGℝ₁ s hs').trans <|
                  mul_le_mul (le_max_right _ _)
                    ((pow_le_pow_left₀ (by positivity) h12 _).trans
                      (pow_le_pow_right₀ h1ge (le_max_right _ _)))
                    (by positivity) (by positivity)
              · exact (show ‖Complex.Gammaℝ (1 - s + 0) / Complex.Gammaℝ (s + 0)‖ ≤
                    Cℝ₀ * (1 + |s.im|) ^ Nℝ₀ by simpa using hGℝ₀ s hs').trans <|
                  mul_le_mul (le_max_left _ _)
                    ((pow_le_pow_left₀ (by positivity) h12 _).trans
                      (pow_le_pow_right₀ h1ge (le_max_left _ _)))
                    (by positivity) (by positivity)
          _ = (Cℝ * (2 + |s.im|) ^ Nℝ) ^ r₁ := by
              rw [Finset.prod_const, Finset.card_univ]
          _ = Cℝ ^ r₁ * (2 + |s.im|) ^ (r₁ * Nℝ) := by
              rw [mul_pow, ← pow_mul, mul_comm Nℝ r₁]
      have hℂ : ‖Complex.Gammaℂ (1 - s) / Complex.Gammaℂ s‖ ^ r₂ ≤
          Cℂ ^ r₂ * (2 + |s.im|) ^ (r₂ * Nℂ) := by
        calc ‖Complex.Gammaℂ (1 - s) / Complex.Gammaℂ s‖ ^ r₂
            ≤ (Cℂ * (2 + |s.im|) ^ Nℂ) ^ r₂ :=
              pow_le_pow_left₀ (norm_nonneg _)
                ((hGℂ s hs').trans (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) h12 _) hCℂ.le)) r₂
          _ = Cℂ ^ r₂ * (2 + |s.im|) ^ (r₂ * Nℂ) := by
              rw [mul_pow, ← pow_mul, mul_comm Nℂ r₂]
      calc (∏ v : RayCoset.RealPlaces K,
            ‖Complex.Gammaℝ (1 - s + if v ∈ δ then (1 : ℂ) else 0) /
              Complex.Gammaℝ (s + if v ∈ δ then (1 : ℂ) else 0)‖) *
            ‖Complex.Gammaℂ (1 - s) / Complex.Gammaℂ s‖ ^ r₂
          ≤ (Cℝ ^ r₁ * (2 + |s.im|) ^ (r₁ * Nℝ)) * (Cℂ ^ r₂ * (2 + |s.im|) ^ (r₂ * Nℂ)) :=
            mul_le_mul hℝ hℂ (by positivity) (by positivity)
        _ = (Cℝ ^ r₁ * Cℂ ^ r₂) * (2 + |s.im|) ^ Ntot := by
            dsimp only [Ntot]; rw [pow_add]; ring
    calc ‖RayParity.hδ K δ s * (RayTheta.Pδ D δ).Λ s‖
        = ‖RayParity.hδ K δ s * (RayParity.εδ K δ * (RayTheta.Pδ D δ).symm.Λ (1 - s))‖ := by
          rw [hfe]
      _ = ‖RayParity.hδ K δ s‖ * ‖(RayTheta.Pδ D δ).symm.Λ (1 - s)‖ := by
          rw [norm_mul, norm_mul, hε_norm, one_mul]
      _ ≤ ‖RayParity.hδ K δ s‖ * (Cd * (D.m.absNorm : ℝ) ^ 2 * ‖RayParity.κδ K δ (1 - s)‖) :=
          mul_le_mul_of_nonneg_left (hd_le D δ (1 - s) h1s_re) (norm_nonneg _)
      _ = Cd * (D.m.absNorm : ℝ) ^ 2 * ‖RayParity.hδ K δ s * RayParity.κδ K δ (1 - s)‖ := by
          rw [norm_mul]; ring
      _ ≤ Cd * (D.m.absNorm : ℝ) ^ 2 * ((Cℝ ^ r₁ * Cℂ ^ r₂) * (2 + |s.im|) ^ Ntot) :=
          mul_le_mul_of_nonneg_left hhk_le (by positivity)
      _ = Cterm * (D.m.absNorm : ℝ) ^ 2 * (2 + |s.im|) ^ Ntot := by dsimp only [Cterm]; ring
  let Pset := (Finset.univ : Finset (RayCoset.RealPlaces K)).powerset
  refine ⟨(Pset.card : ℝ) * Cterm + C_res + 1, Ntot, by positivity, fun D s hs ↦ ?_⟩
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; norm_num at hs
  have hs1 : s ≠ 1 := by intro h1; rw [h1] at hs; norm_num at hs
  have heq : RayCompletedRegularization.entirePart D s =
      ((2 : ℂ) ^ r₁)⁻¹ * (∑ δ ∈ Pset, RayParity.hδ K δ s * (RayTheta.Pδ D δ).Λ s) -
      RayCompletedRegularization.residue K D.m D.modulus_ne_bot / (s - 1) :=
    eq_sub_of_add_eq (entirePart_add_residue_eq D hs0 hs1)
  have h1ge : 1 ≤ (2 + |s.im|) ^ Ntot := one_le_pow₀ (by linarith [abs_nonneg s.im])
  have hm_ge1 : (1 : ℝ) ≤ (D.m.absNorm : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 D.modulus_ne_bot))
  have hs1_ge : 1 ≤ ‖s - 1‖ := by
    have hre : 1 ≤ |-(s - 1).re| := by rw [sub_re, one_re, hs]; norm_num
    have hre' : |(s - 1).re| ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
    rw [abs_neg] at hre
    linarith
  have hres_le : ‖RayCompletedRegularization.residue K D.m D.modulus_ne_bot / (s - 1)‖ ≤ C_res := by
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hs1_ge).trans (hres_bound D.m D.modulus_ne_bot)
  have hpref : ‖((2 : ℂ) ^ r₁)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow, Complex.norm_ofNat]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  rw [heq]
  calc ‖((2 : ℂ) ^ r₁)⁻¹ * (∑ δ ∈ Pset, RayParity.hδ K δ s * (RayTheta.Pδ D δ).Λ s) -
          RayCompletedRegularization.residue K D.m D.modulus_ne_bot / (s - 1)‖
      ≤ ‖((2 : ℂ) ^ r₁)⁻¹‖ * ‖∑ δ ∈ Pset, RayParity.hδ K δ s * (RayTheta.Pδ D δ).Λ s‖ +
          ‖RayCompletedRegularization.residue K D.m D.modulus_ne_bot / (s - 1)‖ := by
        rw [← norm_mul]; exact norm_sub_le _ _
    _ ≤ 1 * (∑ _δ ∈ Pset, Cterm * (D.m.absNorm : ℝ) ^ 2 * (2 + |s.im|) ^ Ntot) + C_res := by
        refine add_le_add ?_ hres_le
        refine mul_le_mul hpref
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ ↦ hterm D δ s hs))
          (norm_nonneg _) zero_le_one
    _ = ((Pset.card : ℝ) * Cterm) * (D.m.absNorm : ℝ) ^ 2 * (2 + |s.im|) ^ Ntot + C_res := by
        rw [one_mul, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((Pset.card : ℝ) * Cterm) * (D.m.absNorm : ℝ) ^ 2 * (2 + |s.im|) ^ Ntot +
          (C_res + 1) * (D.m.absNorm : ℝ) ^ 2 * (2 + |s.im|) ^ Ntot :=
        add_le_add le_rfl (by
          have h1 : (1 : ℝ) ≤ (D.m.absNorm : ℝ) ^ 2 * (2 + |s.im|) ^ Ntot :=
            one_le_mul_of_one_le_of_one_le hm_ge1 h1ge
          rw [mul_assoc]
          exact (le_add_of_nonneg_right zero_le_one).trans
            (le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ C_res + 1) h1))
    _ = ((Pset.card : ℝ) * Cterm + C_res + 1) * (D.m.absNorm : ℝ) ^ 2 * (2 + |s.im|) ^ Ntot := by
        ring

private lemma norm_entirePart_right_half :
    ∃ C_R : ℝ, 0 < C_R ∧
      ∀ (D : RayCoset.Data K) (c : RayIdealClass K D.m D.modulus_ne_bot),
        rayIdealClass K D.m D.modulus_ne_bot D.a = some c⁻¹ →
        ∀ s : ℂ, 11 / 10 ≤ s.re → ‖RayCompletedRegularization.entirePart D s‖ ≤ C_R := by
  obtain ⟨C_res, hC_res, hres_bound⟩ := norm_residue_le K
  let S_R : ℝ := ∑' I : Ideal (𝓞 K), (I.absNorm : ℝ) ^ (-(11 / 10 : ℝ))
  refine ⟨S_R + 10 * C_res + 1, by
      have : 0 ≤ S_R := tsum_nonneg fun _ ↦ by positivity
      positivity,
    fun D c hc s hs ↦ ?_⟩
  have hsum := RayCompletedRegularization.hasSum D c hc s (by linarith)
  have htsum_eq : RayCompletedRegularization.entirePart D s =
      (∑' I : Ideal (𝓞 K),
        if rayIdealClass K D.m D.modulus_ne_bot I = some c then
          (I.absNorm : ℂ) ^ (-s)
        else 0) - RayCompletedRegularization.residue K D.m D.modulus_ne_bot / (s - 1) :=
    eq_sub_of_add_eq hsum.tsum_eq.symm
  have hser_le :
      ‖∑' I : Ideal (𝓞 K),
        if rayIdealClass K D.m D.modulus_ne_bot I = some c then
          (I.absNorm : ℂ) ^ (-s)
        else 0‖ ≤ S_R := by
    refine tsum_of_norm_bounded
      (summable_absNorm_rpow (K := K) (by norm_num : (1 : ℝ) < 11 / 10)).hasSum fun I ↦ ?_
    split_ifs with hI
    · have hI_ne : I ≠ ⊥ := by
        intro hbot
        have hnone := rayIdealClass_eq_none K D.m D.modulus_ne_bot I (Or.inl hbot)
        rw [hnone] at hI
        exact nomatch hI
      have hNpos : 0 < I.absNorm := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI_ne)
      rw [Complex.norm_natCast_cpow_of_pos hNpos, Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hNpos) (by linarith)
    · rw [norm_zero]; positivity
  have hs1_ge : (1 / 10 : ℝ) ≤ ‖s - 1‖ :=
    (show (1 / 10 : ℝ) ≤ (s - 1).re by simp only [sub_re, one_re]; linarith).trans
      (Complex.re_le_norm _)
  have hres_le : ‖RayCompletedRegularization.residue K D.m D.modulus_ne_bot / (s - 1)‖ ≤
      10 * C_res := by
    rw [norm_div]
    calc ‖RayCompletedRegularization.residue K D.m D.modulus_ne_bot‖ / ‖s - 1‖
        ≤ C_res / (1 / 10) :=
          div_le_div₀ hC_res.le (hres_bound D.m D.modulus_ne_bot) (by norm_num) hs1_ge
      _ = 10 * C_res := by ring
  rw [htsum_eq]
  exact (norm_sub_le _ _).trans (by linarith)

/-- **Modulus-uniform polynomial right-half-plane convexity bound for
`RayCompletedRegularization.entirePart D`** over any number field `K`:
`‖entirePart D s‖ ≤ C * (D.m.absNorm : ℝ) ^ 2 * (2 + |s.im|) ^ N` for all `-1 / 10 ≤ s.re`,
with `C > 0` and `N : ℕ` depending only on `K`. -/
private lemma norm_entirePart_le_poly :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧
      ∀ (D : RayCoset.Data K) (c : RayIdealClass K D.m D.modulus_ne_bot),
        rayIdealClass K D.m D.modulus_ne_bot D.a = some c⁻¹ →
        ∀ s : ℂ, -1 / 10 ≤ s.re →
          ‖RayCompletedRegularization.entirePart D s‖ ≤
            C * (D.m.absNorm : ℝ) ^ 2 * (2 + |s.im|) ^ N := by
  obtain ⟨H_L, N, hHL, hleft⟩ := norm_entirePart_left_edge (K := K)
  obtain ⟨C_R, hCR, hright⟩ := norm_entirePart_right_half (K := K)
  let H₀ := max H_L C_R
  have hH₀_pos : 0 < H₀ := lt_of_lt_of_le hHL (le_max_left _ _)
  refine ⟨6 ^ N * H₀ + C_R, N, by positivity, fun D c hc s hlo ↦ ?_⟩
  have hm_ge1 : (1 : ℝ) ≤ (D.m.absNorm : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 D.modulus_ne_bot))
  have hPL := norm_le_on_closed_strip_of_polynomial_boundary (1 / 10) (by norm_num) (by norm_num)
    N (H₀ * (D.m.absNorm : ℝ) ^ 2) (by positivity) (RayCompletedRegularization.entirePart D)
    (RayCompletedRegularization.differentiable_entirePart D).diffContOnCl
    (by
      obtain ⟨M, B, hM, hB, hgr⟩ := norm_entirePart_strip_growth D
      refine ⟨M, B, hM, hB, fun z hz ↦ hgr z ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩)
    (fun z hz ↦ by
      rcases hz with hL | hR
      · exact (hleft D z (by linarith)).trans <|
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (by positivity)
      · have h1ge : 1 ≤ (2 + |z.im|) ^ N := one_le_pow₀ (by linarith [abs_nonneg z.im])
        exact (hright D c hc z (by linarith)).trans <|
          (le_max_right H_L C_R).trans <|
            (le_mul_of_one_le_right hH₀_pos.le hm_ge1).trans
              (le_mul_of_one_le_right (by positivity) h1ge))
  by_cases hs11 : s.re ≤ 11 / 10
  · have h := hPL s ⟨by linarith, by linarith⟩
    calc ‖RayCompletedRegularization.entirePart D s‖
        ≤ 6 ^ N * (H₀ * (D.m.absNorm : ℝ) ^ 2) * (2 + |s.im|) ^ N := h
      _ = (6 ^ N * H₀) * (D.m.absNorm : ℝ) ^ 2 * (2 + |s.im|) ^ N := by ring
      _ ≤ (6 ^ N * H₀ + C_R) * (D.m.absNorm : ℝ) ^ 2 * (2 + |s.im|) ^ N := by gcongr; linarith
  · push Not at hs11
    have h1ge : 1 ≤ (2 + |s.im|) ^ N := one_le_pow₀ (by linarith [abs_nonneg s.im])
    exact (hright D c hc s hs11.le).trans <|
      (le_add_of_nonneg_left (by positivity : 0 ≤ 6 ^ N * H₀)).trans <|
        (le_mul_of_one_le_right (by positivity) hm_ge1).trans
          (le_mul_of_one_le_right (by positivity) h1ge)

end EntirePartConvexity

/-! ### Section 5: Polynomial vertical-strip growth for `IsEntireRayHeckeL` over any number field -/

section PolyGrowth

/-- **Modulus-uniform polynomial vertical-strip convexity bound for every narrow ray-class Hecke
`L`-function over any number field `k`:** there exists `A₀ : ℕ` (depending only on `k`) such that
for every nonzero modulus `m : Ideal (𝓞 k)`, every `η : RayClassCharacter k m`, every `L` with
`IsEntireRayHeckeL k η L`, and every `w : ℂ` with `-1 / 10 ≤ w.re ≤ 4` (covering the entire
critical strip `[0, 1]` and beyond), `‖L w‖ ≤ ((m.absNorm : ℝ) + 3 + |w.im|) ^ A₀`. -/
theorem norm_entireRayHeckeL_le_poly_uniform (k : Type) [Field k] [NumberField k] :
    ∃ A₀ : ℕ, ∀ (m : Ideal (𝓞 k)) (_ : m ≠ ⊥) (η : RayClassCharacter k m) (L : ℂ → ℂ),
      IsEntireRayHeckeL k η L →
        ∀ w : ℂ, -1 / 10 ≤ w.re → w.re ≤ 4 →
          ‖L w‖ ≤ ((m.absNorm : ℝ) + 3 + |w.im|) ^ A₀ := by
  obtain ⟨C_ep, N, hC_ep, h_ep⟩ := norm_entirePart_le_poly (K := k)
  obtain ⟨C_res, hC_res, h_res⟩ := norm_residue_le k
  obtain ⟨C_cl, hC_cl, h_cl⟩ := card_rayIdealClass_le k
  let C_tot : ℝ := 4 * C_cl * C_ep + C_cl * C_res + 1
  have hC_tot_pos : 0 < C_tot := by positivity
  let K_c : ℕ := Nat.ceil C_tot
  refine ⟨K_c + 3 + (N + 1), fun m hm η L hL w hwlo hwhi ↦ ?_⟩
  obtain ⟨ψ, hψdesc, hψprinc⟩ := rayCharacterDescent k m hm η
  have : Fintype (RayIdealClass k m hm) := Fintype.ofFinite _
  choose a ha using fun c : RayIdealClass k m hm ↦ exists_integral_inverse_rayIdealClass k m hm c
  choose b hb using fun c : RayIdealClass k m hm ↦ exists_ray_congruence_basepoint k m (a c) (ha c).2.1
  let D : RayIdealClass k m hm → RayCoset.Data k := fun c ↦
    { m := m
      modulus_ne_bot := hm
      a := a c
      ideal_ne_bot := (ha c).1
      coprime := (ha c).2.1
      b := b c
      basepoint_mem := (hb c).1
      basepoint_congruent_one := (hb c).2 }
  let res : ℂ := RayCompletedRegularization.residue k m hm
  let F (s : ℂ) : ℂ :=
    (if η.IsPrincipal then s - 1 else 1) *
      (∑ c : RayIdealClass k m hm, ψ c * RayCompletedRegularization.entirePart (D c) s) +
    if η.IsPrincipal then (Fintype.card (RayIdealClass k m hm) : ℂ) * res else 0
  have hF_diff : Differentiable ℂ F := by
    have hsum_diff : Differentiable ℂ
        (fun s ↦ ∑ c : RayIdealClass k m hm, ψ c * RayCompletedRegularization.entirePart (D c) s) := by
      have h := Differentiable.sum (u := (Finset.univ : Finset (RayIdealClass k m hm)))
        (fun c _ ↦ (differentiable_const (ψ c)).mul
          (RayCompletedRegularization.differentiable_entirePart (D c)))
      convert h using 1
      ext s; simp
    have hpref : Differentiable ℂ (fun s : ℂ ↦ if η.IsPrincipal then s - 1 else 1) := by
      split_ifs <;> fun_prop
    exact (hpref.mul hsum_diff).add (differentiable_const _)
  have hL_eq_F_right (s : ℂ) (hs : 1 < s.re) : L s = F s := by
    have hs1 : s - 1 ≠ 0 := ne_zero_of_re_pos (by simp only [sub_re, one_re]; linarith)
    have hpartial (c : RayIdealClass k m hm) :
        HasSum (fun I : Ideal (𝓞 k) ↦
          if rayIdealClass k m hm I = some c then (I.absNorm : ℂ) ^ (-s) else 0)
          (RayCompletedRegularization.entirePart (D c) s + res / (s - 1)) :=
      RayCompletedRegularization.hasSum (D c) c (ha c).2.2 s hs
    have hsum_comb :
        HasSum (fun I : Ideal (𝓞 k) ↦ η I * (I.absNorm : ℂ) ^ (-s))
          ((∑ c : RayIdealClass k m hm, ψ c * RayCompletedRegularization.entirePart (D c) s) +
            (∑ c : RayIdealClass k m hm, ψ c) * (res / (s - 1))) := by
      have hfin := hasSum_sum (s := (Finset.univ : Finset (RayIdealClass k m hm)))
        (fun c _ ↦ (hpartial c).mul_left (ψ c))
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hfin
      refine hfin.congr_fun fun I ↦ ?_
      rw [hψdesc I]
      cases hq : rayIdealClass k m hm I with
      | none => simp
      | some c₀ =>
        simp only [Option.some.injEq, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
    rw [hL.2 s hs, hsum_comb.tsum_eq]
    by_cases hprin : η.IsPrincipal
    · have hψ1 : ψ = 1 := hψprinc.1 hprin
      simp only [F, hprin, ↓reduceIte, hψ1, MonoidHom.one_apply, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      field_simp [hs1]
    · have hψne : ψ ≠ 1 := fun h1 ↦ hprin (hψprinc.2 h1)
      have hsum_zero : ∑ c : RayIdealClass k m hm, ψ c = 0 := by
        obtain ⟨g, hg⟩ : ∃ g : RayIdealClass k m hm, ψ g ≠ 1 := by
          by_contra hall
          push Not at hall
          exact hψne (MonoidHom.ext hall)
        have hshift : ψ g * ∑ c : RayIdealClass k m hm, ψ c = ∑ c : RayIdealClass k m hm, ψ c := by
          rw [Finset.mul_sum]
          simp_rw [← map_mul]
          exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ ↦ rfl
        have : (ψ g - 1) * ∑ c : RayIdealClass k m hm, ψ c = 0 := by linear_combination hshift
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hg)
      simp only [F, hprin, ↓reduceIte, hsum_zero, zero_mul, add_zero, one_mul]
  have hL_eq_F : ∀ s : ℂ, L s = F s := by
    have heqOn : Set.EqOn L F Set.univ :=
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (fun z _ ↦ hL.1.analyticAt z) (fun z _ ↦ hF_diff.analyticAt z)
        isPreconnected_univ (Set.mem_univ (2 : ℂ))
        (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num)) hL_eq_F_right)
    exact fun s ↦ heqOn (Set.mem_univ s)
  have hψ_norm (c : RayIdealClass k m hm) : ‖ψ c‖ = 1 := by
    have hpow : (ψ c) ^ Fintype.card (RayIdealClass k m hm) = 1 := by
      rw [← map_pow, pow_card_eq_one, map_one]
    have hnpow : ‖ψ c‖ ^ Fintype.card (RayIdealClass k m hm) = 1 := by
      rw [← norm_pow, hpow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).1 hnpow
  have hcard_le : (Fintype.card (RayIdealClass k m hm) : ℝ) ≤ C_cl * (m.absNorm : ℝ) := by
    rw [← Nat.card_eq_fintype_card]
    exact h_cl m hm
  have hres_le : ‖res‖ ≤ C_res := h_res m hm
  have hm_ge1 : (1 : ℝ) ≤ (m.absNorm : ℝ) :=
    by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hm)
  have h1ge : 1 ≤ 2 + |w.im| := by linarith [abs_nonneg w.im]
  have hsum_le :
      ‖∑ c : RayIdealClass k m hm, ψ c * RayCompletedRegularization.entirePart (D c) w‖ ≤
        (C_cl * C_ep) * (m.absNorm : ℝ) ^ 3 * (2 + |w.im|) ^ N := by
    calc ‖∑ c : RayIdealClass k m hm, ψ c * RayCompletedRegularization.entirePart (D c) w‖
        ≤ ∑ c : RayIdealClass k m hm, ‖ψ c * RayCompletedRegularization.entirePart (D c) w‖ :=
          norm_sum_le _ _
      _ = ∑ c : RayIdealClass k m hm, ‖RayCompletedRegularization.entirePart (D c) w‖ := by
          simp_rw [norm_mul, hψ_norm, one_mul]
      _ ≤ ∑ _c : RayIdealClass k m hm, C_ep * (m.absNorm : ℝ) ^ 2 * (2 + |w.im|) ^ N :=
          Finset.sum_le_sum fun c _ ↦ h_ep (D c) c (ha c).2.2 w hwlo
      _ = (Fintype.card (RayIdealClass k m hm) : ℝ) *
            (C_ep * (m.absNorm : ℝ) ^ 2 * (2 + |w.im|) ^ N) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (C_cl * (m.absNorm : ℝ)) * (C_ep * (m.absNorm : ℝ) ^ 2 * (2 + |w.im|) ^ N) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (C_cl * C_ep) * (m.absNorm : ℝ) ^ 3 * (2 + |w.im|) ^ N := by ring
  have hpref_le : ‖if η.IsPrincipal then w - 1 else 1‖ ≤ 4 * (2 + |w.im|) := by
    split_ifs
    · have hre : |(w - 1).re| ≤ 3 := by
        rw [sub_re, one_re, abs_le]; constructor <;> linarith
      have him : |(w - 1).im| = |w.im| := by simp
      linarith [Complex.norm_le_abs_re_add_abs_im (w - 1), abs_nonneg w.im]
    · rw [norm_one]; linarith [abs_nonneg w.im]
  have hconst_le : ‖if η.IsPrincipal then
      (Fintype.card (RayIdealClass k m hm) : ℂ) * res else 0‖ ≤
      (C_cl * C_res) * (m.absNorm : ℝ) := by
    split_ifs
    · rw [norm_mul, Complex.norm_natCast]
      calc (Fintype.card (RayIdealClass k m hm) : ℝ) * ‖res‖
          ≤ (C_cl * (m.absNorm : ℝ)) * C_res :=
            mul_le_mul hcard_le hres_le (norm_nonneg _) (by positivity)
        _ = (C_cl * C_res) * (m.absNorm : ℝ) := by ring
    · rw [norm_zero]; positivity
  set X : ℝ := (m.absNorm : ℝ) + 3 + |w.im| with hX_def
  have hX_ge3 : 3 ≤ X := by
    rw [hX_def]; linarith [Nat.cast_nonneg (α := ℝ) m.absNorm, abs_nonneg w.im]
  have hX_ge_m : (m.absNorm : ℝ) ≤ X := by
    rw [hX_def]; linarith [abs_nonneg w.im]
  have hX_ge_im : 2 + |w.im| ≤ X := by
    rw [hX_def]; linarith [Nat.cast_nonneg (α := ℝ) m.absNorm]
  have hC_tot_le : C_tot ≤ X ^ K_c := by
    have hnat_pow : ∀ n : ℕ, (n : ℝ) ≤ (3 : ℝ) ^ n := fun n ↦ by
      induction n with
      | zero => norm_num
      | succ n ih =>
        push_cast
        rw [pow_succ]
        have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        linarith
    exact (Nat.le_ceil C_tot).trans ((hnat_pow K_c).trans (pow_le_pow_left₀ (by norm_num) hX_ge3 K_c))
  have hm_pow_le : (m.absNorm : ℝ) ≤ (m.absNorm : ℝ) ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hm_ge1 (by norm_num : 1 ≤ 3)
  have h1pow : 1 ≤ (2 + |w.im|) ^ (N + 1) := one_le_pow₀ h1ge
  rw [hL_eq_F w]
  dsimp only [F]
  calc ‖(if η.IsPrincipal then w - 1 else 1) *
          (∑ c : RayIdealClass k m hm, ψ c * RayCompletedRegularization.entirePart (D c) w) +
        if η.IsPrincipal then (Fintype.card (RayIdealClass k m hm) : ℂ) * res else 0‖
      ≤ ‖if η.IsPrincipal then w - 1 else 1‖ *
          ‖∑ c : RayIdealClass k m hm, ψ c * RayCompletedRegularization.entirePart (D c) w‖ +
        ‖if η.IsPrincipal then
            (Fintype.card (RayIdealClass k m hm) : ℂ) * res else 0‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ (4 * (2 + |w.im|)) * ((C_cl * C_ep) * (m.absNorm : ℝ) ^ 3 * (2 + |w.im|) ^ N) +
          (C_cl * C_res) * (m.absNorm : ℝ) :=
        add_le_add (mul_le_mul hpref_le hsum_le (norm_nonneg _) (by positivity)) hconst_le
    _ = (4 * C_cl * C_ep) * (m.absNorm : ℝ) ^ 3 * (2 + |w.im|) ^ (N + 1) +
          (C_cl * C_res) * (m.absNorm : ℝ) := by rw [pow_succ']; ring
    _ ≤ (4 * C_cl * C_ep) * (m.absNorm : ℝ) ^ 3 * (2 + |w.im|) ^ (N + 1) +
          (C_cl * C_res + 1) * (m.absNorm : ℝ) ^ 3 * (2 + |w.im|) ^ (N + 1) :=
        add_le_add le_rfl (by
          calc (C_cl * C_res) * (m.absNorm : ℝ)
              ≤ (C_cl * C_res + 1) * (m.absNorm : ℝ) ^ 3 :=
                mul_le_mul (by linarith) hm_pow_le (by positivity) (by positivity)
            _ ≤ (C_cl * C_res + 1) * (m.absNorm : ℝ) ^ 3 * (2 + |w.im|) ^ (N + 1) :=
                le_mul_of_one_le_right (by positivity) h1pow)
    _ = C_tot * (m.absNorm : ℝ) ^ 3 * (2 + |w.im|) ^ (N + 1) := by dsimp only [C_tot]; ring
    _ ≤ X ^ K_c * X ^ 3 * X ^ (N + 1) := by
        refine mul_le_mul (mul_le_mul hC_tot_le (pow_le_pow_left₀ (by positivity) hX_ge_m 3)
          (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity) hX_ge_im (N + 1))
          (by positivity) (by positivity)
    _ = X ^ (K_c + 3 + (N + 1)) := by rw [← pow_add, ← pow_add]

/-- **Modulus-uniform polynomial vertical-strip convexity bound for norm-composed Hecke
`L`-functions over any number field `k`**, directly specialising
`norm_entireRayHeckeL_le_poly_uniform` to `New.normRayClassChar k χ` on `-1 / 10 ≤ w.re ≤ 4`. -/
theorem norm_entireNormHeckeL_le_poly_uniform (k : Type) [Field k] [NumberField k] :
    ∃ A₀ : ℕ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (L : ℂ → ℂ),
      IsEntireRayHeckeL k (normRayClassChar k χ) L →
        ∀ w : ℂ, -1 / 10 ≤ w.re → w.re ≤ 4 →
          ‖L w‖ ≤ ((q : ℝ) ^ Module.finrank ℚ k + 3 + |w.im|) ^ A₀ := by
  obtain ⟨A₀, hA₀⟩ := norm_entireRayHeckeL_le_poly_uniform k
  refine ⟨A₀, fun q _ χ L hL w hwlo hwhi ↦ ?_⟩
  have hm : Ideal.span {(q : 𝓞 k)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.2 (NeZero.ne q)
  have hm_norm : ((Ideal.span {(q : 𝓞 k)}).absNorm : ℝ) = (q : ℝ) ^ Module.finrank ℚ k := by
    have hnat : (Ideal.span {(q : 𝓞 k)}).absNorm = q ^ Module.finrank ℚ k := by
      rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, NumberField.RingOfIntegers.rank k]
      simp
    exact_mod_cast hnat
  simpa only [hm_norm] using hA₀ _ hm (normRayClassChar k χ) L hL w hwlo hwhi

/-- **Polynomial vertical-strip convexity bound for any single `IsEntireRayHeckeL k (normRayClassChar k χ) L`**
over any number field `k` on `-1 / 10 ≤ w.re ≤ 4`, deduced from
`norm_entireNormHeckeL_le_poly_uniform`. -/
theorem norm_entireNormHeckeL_le_poly {k : Type} [Field k] [NumberField k]
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {L : ℂ → ℂ}
    (hL : IsEntireRayHeckeL k (normRayClassChar k χ) L) :
    ∃ (C₀ : ℝ) (A : ℕ), 0 < C₀ ∧
      ∀ w : ℂ, -1 / 10 ≤ w.re → w.re ≤ 4 → ‖L w‖ ≤ C₀ * (2 + |w.im|) ^ A := by
  obtain ⟨A₀, hA₀⟩ := norm_entireNormHeckeL_le_poly_uniform k
  set Q : ℝ := (q : ℝ) ^ Module.finrank ℚ k + 2
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  refine ⟨Q ^ A₀, A₀, by positivity, fun w hwlo hwhi ↦ ?_⟩
  have hle : (q : ℝ) ^ Module.finrank ℚ k + 3 + |w.im| ≤ Q * (2 + |w.im|) := by
    have hq0 : (0 : ℝ) ≤ (q : ℝ) ^ Module.finrank ℚ k := by positivity
    dsimp only [Q]
    nlinarith [abs_nonneg w.im]
  exact (hA₀ q χ L hL w hwlo hwhi).trans <|
    (pow_le_pow_left₀ (by positivity) hle A₀).trans_eq (mul_pow Q _ A₀)

end PolyGrowth

end New

