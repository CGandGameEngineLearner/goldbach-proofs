import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.Arithmetic
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.ProdEqNorm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.DimBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.PowLeMul
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.PrimeSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.SubalgebraMvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.HNeIsHomogeneous
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.FactorizationRadicalPos
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.CoprimeRadicalCondition
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace ExplicitBounds.AbsNormFinrankPosTheory

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem houseLeMax (m : ℤ) (y : F) (k : ℕ) :
    house ((m : F) * y ^ k) ≤ |(m : ℝ)| * max 1 (house y) ^ k := by
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, Int.cast_abs, house_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg y) (le_max_right _ _) k)
    (abs_nonneg _)

private theorem idealLeMax (c : 𝓞 F) :
    ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ max 1 (house (c : F)) ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs,
    ← NormEmbeddingLeHousePowerBasisTheory.prodEqNorm_2,
    ← NormEmbeddingLeHousePowerBasisTheory.cardEqFinrank_6, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ =>
    (norm_embedding_le_house _ σ.toRingHom).trans (le_max_right _ _)

private theorem mulEqHouse (θ : 𝓞 F) (pb : PowerBasis ℚ F) (hpb : pb.gen = θ)
    (n : ℤ) (hn : (n : ℚ) = Algebra.discr ℚ pb.basis) (x : 𝓞 F) (ν : ℤ) (hν : 0 < ν) :
    ∃ s w : 𝓞 F, (n : 𝓞 F) * x = s + (ν : 𝓞 F) * w ∧
      house (s : F) ≤ finrank ℚ F * ((ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F) := by
  have hθ : IsIntegral ℤ (θ : F) := θ.isIntegral_coe
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := pb) (hpb ▸ hθ) x.isIntegral_coe
  rw [hpb, Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hmonImpl : (minpoly ℤ (θ : F)).Monic := minpoly.monic hθ
  set q := p %ₘ minpoly ℤ (θ : F)
  have hdegImpl : q.natDegree < finrank ℚ F := by
    refine (Polynomial.natDegree_modByMonic_lt p hmonImpl (minpoly.ne_one ℤ _)).trans_le ?_
    rw [← hmonImpl.natDegree_map (algebraMap ℤ ℚ),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hθ]
    exact minpoly.natDegree_le _
  have hq : Polynomial.aeval θ q = (n : 𝓞 F) * x := by
    apply RingOfIntegers.ext
    have h : ((Polynomial.aeval θ q : 𝓞 F) : F) = Polynomial.aeval (θ : F) q :=
      (Polynomial.aeval_algebraMap_apply F θ q).symm
    have hp' : Polynomial.aeval (θ : F) p = Algebra.discr ℚ pb.basis • (x : F) := hp
    rw [h, Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ _), hp', ← hn]
    simp [Algebra.smul_def]
  refine ⟨∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i % ν : ℤ) : 𝓞 F) * θ ^ i,
    ∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i / ν : ℤ) : 𝓞 F) * θ ^ i, ?_, ?_⟩
  · rw [← hq, Polynomial.aeval_eq_sum_range' hdegImpl, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← Int.mul_ediv_add_emod (q.coeff i) ν]
    ring
  · push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    calc _ ≤ ∑ _i ∈ Finset.range (finrank ℚ F), (ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F :=
          Finset.sum_le_sum fun i hi => (houseLeMax _ _ _).trans <| by
            have h0 : 0 ≤ q.coeff i % ν := Int.emod_nonneg _ hν.ne'
            gcongr
            · rw [abs_of_nonneg (by exact_mod_cast h0)]
              exact_mod_cast (Int.emod_lt_of_pos _ hν).le
            · exact le_max_left _ _
            · exact (Finset.mem_range.1 hi).le
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem logLeFinrank_31 {x : ℝ}
    (hx : x ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2) :
    Real.log (max 1 x) ≤ (finrank ℚ F + 3) * Arithmetic.modularFormCard.logDiscr F := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hsq : 1 ≤ Real.sqrt |(discr F : ℝ)| := Real.one_le_sqrt.2 hD
  have h2 : (1 : ℝ) ≤ 2 ^ finrank ℚ F := one_le_pow₀ one_le_two
  have hle : max 1 x ≤ 2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)| := by
    rw [pow_add]
    exact max_le (by nlinarith) (by nlinarith)
  have differentiableOnEqExp : Real.log (2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)|) =
      (finrank ℚ F + 2) * Real.log 2 + Real.log |(discr F : ℝ)| / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_sqrt (abs_nonneg _)]
    push_cast
    ring
  have h := (Real.log_le_log (by positivity) hle).trans_eq differentiableOnEqExp
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hLogEqLogNonneg_3 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  unfold Arithmetic.modularFormCard.logDiscr
  nlinarith [mul_le_mul_of_nonneg_left hLogIdentity_3 (by positivity : (0 : ℝ) ≤ finrank ℚ F + 2),
    mul_nonneg hd hLogEqLogNonneg_3]

theorem logDistinct {F : Type} [Field F] [NumberField F] (a c : 𝓞 F) (hc : c ≠ 0) :
    ∃ (s t : 𝓞 F) (M₀ : ℤ), M₀ ≠ 0 ∧ s * a + t * c = M₀ ∧
      Real.log |(M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) +
        arithmeticAbelianHeights_7 (finrank ℚ F) * Arithmetic.modularFormCard.logDiscr F ∧
      Arithmetic.modularFormCard.varLocalHeight s ≤ finrank ℚ F * Arithmetic.modularFormCard.varLocalHeight c + arithmeticAbelianHeights_7 (finrank ℚ F) * Arithmetic.modularFormCard.logDiscr F := by
  obtain ⟨θ, hθ, logHeightInProof_14⟩ := NormEmbeddingLeHousePowerBasisTheory.intermediateFieldEqHouse F
  obtain ⟨pb, hpb⟩ := NormEmbeddingLeHousePowerBasisTheory.genIdentity_12 (θ : F) hθ
  obtain ⟨n, hn⟩ := NormEmbeddingLeHousePowerBasisTheory.discrIdentity_2 pb (hpb ▸ θ.isIntegral_coe)
  set d := finrank ℚ F
  set H := max 1 (house (θ : F))
  have expInProof_149 : 1 ≤ H := le_max_left _ _
  have hnle : |(n : ℝ)| ≤ (2 * H) ^ (2 * (d * d)) := by
    simpa [← pb.finrank] using
      NormEmbeddingLeHousePowerBasisTheory.dimBound_5 pb n hn H expInProof_149 (hpb ▸ le_max_right _ _)
  have hn0Impl : n ≠ 0 := by
    rintro rfl
    exact Algebra.discr_not_zero_of_basis ℚ pb.basis (by rw [← hn, Int.cast_zero])
  have inlInr : Ideal.absNorm (Ideal.span {a, c}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact fun h => hc (by simpa [h] using (Ideal.subset_span (by simp) : c ∈ Ideal.span {a, c}))
  have realInProof_32 : Ideal.absNorm (Ideal.span {c}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  obtain ⟨s₀, t₀, hst⟩ := Ideal.mem_span_pair.1 (Ideal.absNorm_mem (Ideal.span {a, c}))
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {c}))
  obtain ⟨s, w, hMulMemAdjoin, hs⟩ := mulEqHouse θ pb hpb n hn s₀
    (Ideal.absNorm (Ideal.span {c}) : ℤ) (by exact_mod_cast Nat.pos_of_ne_zero realInProof_32)
  push_cast at hMulMemAdjoin hs
  have logInProof_157 : Real.log H ≤ (d + 3) * Arithmetic.modularFormCard.logDiscr F := logLeFinrank_31 logHeightInProof_14
  have hL1Impl : 1 ≤ Arithmetic.modularFormCard.logDiscr F := by
    unfold Arithmetic.modularFormCard.logDiscr
    linarith [Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F) :
      (1 : ℝ) ≤ |(discr F : ℝ)|)]
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hB : (arithmeticAbelianHeights_7 d : ℝ) = 100 * ((d : ℝ) + 1) ^ 3 := by
    simp [arithmeticAbelianHeights_7]
  refine ⟨s, n * t₀ + g * w * a, n * Ideal.absNorm (Ideal.span {a, c}), ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero hn0Impl (by exact_mod_cast inlInr)
  · push_cast
    linear_combination (n : 𝓞 F) * hst - a * hMulMemAdjoin + w * a * hg
  · have hnpos : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn0Impl)
    have hLogLeAdd_2 : Real.log |(n : ℝ)| ≤ 2 * (d * d) * (Real.log 2 + Real.log H) := by
      have := Real.log_le_log hnpos hnle
      rwa [Real.log_pow, Real.log_mul two_ne_zero (by positivity), Nat.cast_mul, Nat.cast_mul,
        Nat.cast_ofNat] at this
    have hA : (0 : ℝ) ≤ 2 * (d * d) := by positivity
    have aevalEqEvalEval : 2 * ((d : ℝ) * d) * (d + 4) ≤ 100 * ((d : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg hd0Impl hd0Impl) hd0Impl, mul_nonneg hd0Impl hd0Impl]
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, Real.log_mul hnpos.ne' (by positivity),
      Nat.abs_cast, hB]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hLogIdentity_3 logInProof_157) hA,
      mul_le_mul_of_nonneg_left hL1Impl hA, mul_le_mul_of_nonneg_right aevalEqEvalEval
          (by linarith : 0 ≤ Arithmetic.modularFormCard.logDiscr F)]
  · have onePoint_30 : (1 : ℝ) ≤ (Ideal.absNorm (Ideal.span {c}) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 realInProof_32
    have hX1 : 1 ≤ (d : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * H ^ d) :=
      one_le_mul_of_one_le_of_one_le hd1Impl (one_le_mul_of_one_le_of_one_le onePoint_30 (one_le_pow₀ expInProof_149))
    have hLogBound_73 : Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) ≤ d * Arithmetic.modularFormCard.varLocalHeight c := by
      rw [Arithmetic.modularFormCard.varLocalHeight, ← Real.log_pow]
      exact Real.log_le_log (by linarith) (idealLeMax c)
    have hLogEqBy := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)
    have aevalEqEvalEval : (d : ℝ) * (d + 4) ≤ 100 * ((d : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg hd0Impl hd0Impl) hd0Impl, mul_nonneg hd0Impl hd0Impl]
    rw [Arithmetic.modularFormCard.varLocalHeight, hB]
    calc Real.log (max 1 (house (s : F)))
        ≤ Real.log ((d : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * H ^ d)) :=
          Real.log_le_log (by positivity) (max_le hX1 hs)
      _ = Real.log d + Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) + d * Real.log H := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow]
          ring
      _ ≤ _ := by
          nlinarith [mul_le_mul_of_nonneg_left logInProof_157 hd0Impl, mul_le_mul_of_nonneg_left hL1Impl hd0Impl,
            mul_le_mul_of_nonneg_right aevalEqEvalEval (by linarith : 0 ≤ Arithmetic.modularFormCard.logDiscr F)]

end ExplicitBounds.AbsNormFinrankPosTheory
