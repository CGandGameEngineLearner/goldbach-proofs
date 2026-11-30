import Lib.Analytic.EntireLFunction
import Lib.Analytic.HeckeHalfPlane
import Lib.ClassField.Global.Chebotarev
import Lib.ClassField.HeckeL.EulerProduct
import New.Targets

/-!
# Intrinsic ray-class and mixed prime-counting error terms and their poles at zeros of L-functions

Let `k` be a number field, `q ≥ 1`, and `η : DedekindZetaZeroFree.RayClassCharacter k m` (`m ≠ ⊥`) a
real-valued ray-class character (in particular `P.quadChar` for the intrinsic CM host `F = k(√−δ)`).
We study:
* `New.vonMangoldtK k n`: the sum of `Λ_k(𝔞)` over nonzero ideals `𝔞` of `𝓞 k` of norm `n`.
* `New.cycloSubfield k q`, `New.cycloRelDeg k q`: the intersection `k ∩ ℚ(ζ_q)` and the relative
  degree `h_q = [k(ζ_q) : k] = φ(q) / [k ∩ ℚ(ζ_q) : ℚ]`.
* `New.lambdaRayResidueClass k η q`, `New.logDerivMeanRay k η q`, `New.primeRemainderRay k η q`:
  the intrinsic ray-class prime weight `λ_{k,η,q}(n) = Λ_k(n) - Re (vonMangoldtRay k η n)` on
  `n ≡ 1 [MOD q]`, its logarithmic-derivative mean `G_{k,η,q}`, and remainder `R_{k,η,q}`, together
  with `New.LSeries_lambdaRayResidueClass_eq_add_logDerivMeanRay`, `New.integral_primeRemainderRay`,
  and `New.isPolar_primeRemainderRay` (`prop:polar`).
* `New.lambdaMixed k η`, `New.logDerivMixed k η`, `New.primeRemainderMixed k η`: the Stage-2 Seam-2
  mixed prime remainder associated to `-ζ'_ℚ/ζ_ℚ + (1/[k:ℚ]) L'_k/L_k(·, η)` with exact value
  `(logDerivMixed k η 1).re = -1 - P.colmezConst` (`New.Parameters.re_logDerivMixed_one_quadChar`).
* `New.isEntireRayHeckeL_normRayClassChar`, `New.LSeriesHasSum_mul_vonMangoldtK`,
  `New.entireNormHeckeL_ne_zero_of_re_gt`: unconditional entire continuation, logarithmic
  derivative series, and `Re s > 31 / 32` nonvanishing for every `L_k(s, normRayClassChar k χ)`.
* `New.Parameters.avgOverPrimesAbove_localWeight_eq_lambdaMixed`,
  `New.Parameters.avgOverPrimesAbove_localWeight_ite_dvd_eq_lambdaRayResidueClass`,
  `New.Parameters.quadChar_not_isPrincipal`, `New.Parameters.not_isPrincipal_mul_quadChar`.

## Relation to the literature

The transform of a weighted prime-ideal sum in a norm residue class is computed by orthogonality of
characters and partial summation. Sources: Davenport, Multiplicative Number Theory; Hecke 1920;
Neukirch 1999.

## Superseded transitional declarations

The former 1-field hypothesis wrapper `structure HeckeNormLAnalytic` (`heckeNormLAnalytic`) and its
six norm-twist-only lemmas (`HeckeNormLAnalytic.LSeriesHasSum_mul_vonMangoldtK`,
`HeckeNormLAnalytic.ne_zero_of_one_lt_re`, `HeckeNormLAnalytic.ne_zero_of_one_le_re`,
`HeckeNormLAnalytic.analyticOrderAt_ne_top`, `HeckeNormLAnalytic.analyticOrderNatAt_eq_zero_iff`,
`HeckeNormLAnalytic.tendsto_sub_mul_logDeriv_analyticOrderNatAt`) are strictly superseded by the
unconditional arbitrary-`RayClassCharacter k m` theorems `New.isEntireRayHeckeL_normRayClassChar`,
`New.exists_entire_rayHeckeL_ne_zero_of_re_gt`, `New.LSeriesHasSum_mul_vonMangoldtK` /
`New.IsEntireRayHeckeL.LSeriesHasSum_vonMangoldtRay`, `New.entireNormHeckeL_ne_zero_of_re_gt` /
`New.entireRayHeckeL_ne_zero_of_re_gt` (`31 / 32 < s.re`),
`New.analyticOrderAt_entireRayHeckeL_ne_top`, `New.analyticOrderNatAt_entireRayHeckeL_eq_zero_iff`,
and `New.tendsto_sub_mul_logDeriv_entireRayHeckeL`. Likewise, `not_isPrincipalNormChar_mul_quadraticChar`,
`entireRayHeckeL_norm_rat_of_ne_one`, `IsEntireRayHeckeL.ne_zero_of_one_lt_re_norm`,
`entireRayHeckeL_mul_normRayClassChar_eq_of_coprime`,
`ERH.entireNormHeckeL_mul_quadraticChar_eq_prod_of_abelian`, and
`lambdaRayResidueClass_le_two_mul_finrank_mul` are strictly superseded by
`New.not_isPrincipal_mul_quadRayClassChar`, `New.entireRayHeckeL_norm_rat`,
`New.entireRayHeckeL_ne_zero_of_re_gt`, `New.isPolar_primeRemainderRay`,
`ERH.entireNormHeckeL_eq_prod_of_abelian`, and `New.lambdaRayResidueClass_le_two_mul_finrank_mul_vonMangoldt`.
-/

noncomputable section

open ArithmeticFunction DirichletCharacter Complex Finset Filter MeasureTheory Nat Real Topology
  vonMangoldt NumberField

namespace New

/-! ### Ideal von Mangoldt weights grouped by norm -/

section VonMangoldtK

open scoped Classical

variable (k : Type) [Field k] [NumberField k]

/-- The ideal von Mangoldt weight of `k` grouped by norm: for `n ≥ 1`, the sum of `log (Nm 𝔮)`
over all prime ideals `𝔮` of `𝓞 k` having a positive power `𝔮^j` of norm `n`. For `k = ℚ` this
equals `ArithmeticFunction.vonMangoldt n` (`New.vonMangoldtK_rat`). -/
def vonMangoldtK (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    ∑ 𝔮 ∈ finPlacesAbove k n.minFac,
      if ∃ j : ℕ, j ≠ 0 ∧ 𝔮.q ^ j = n then Real.log 𝔮.q else 0

@[simp]
lemma vonMangoldtK_zero : vonMangoldtK k 0 = 0 := by simp [vonMangoldtK]

lemma vonMangoldtK_nonneg (n : ℕ) : 0 ≤ vonMangoldtK k n := by
  rw [vonMangoldtK]
  split_ifs
  · exact le_rfl
  · refine sum_nonneg fun 𝔮 _ ↦ ?_
    split_ifs
    · exact log_natCast_nonneg _
    · exact le_rfl

/-- At a prime power `p ^ e` (`p` prime, `e ≥ 1`), `vonMangoldtK k (p ^ e)` equals
`(∑_{𝔮 ∣ p, f(𝔮) ∣ e} f(𝔮)) * log p`. -/
lemma vonMangoldtK_prime_pow {p : ℕ} (hp : p.Prime) {e : ℕ} (he : e ≠ 0) :
    vonMangoldtK k (p ^ e) =
      (∑ 𝔮 ∈ (finPlacesAbove k p).filter (fun 𝔮 ↦ 𝔮.asIdeal.inertiaDeg ℤ ∣ e),
        (𝔮.asIdeal.inertiaDeg ℤ : ℝ)) * Real.log p := by
  have hne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  have hmin : (p ^ e).minFac = p := hp.pow_minFac he
  have : Fact p.Prime := ⟨hp⟩
  rw [vonMangoldtK, ite_eq_right hne, hmin, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun 𝔮 h𝔮 ↦ ?_
  have hmem : (p : 𝓞 k) ∈ 𝔮.asIdeal := (mem_finPlacesAbove_iff hp).1 h𝔮
  have hq_eq : 𝔮.q = p ^ 𝔮.asIdeal.inertiaDeg ℤ := 𝔮.q_eq_pow_inertiaDeg hmem
  have hiff : (∃ j : ℕ, j ≠ 0 ∧ 𝔮.q ^ j = p ^ e) ↔ 𝔮.asIdeal.inertiaDeg ℤ ∣ e := by
    constructor
    · rintro ⟨j, -, hj⟩
      rw [hq_eq, ← pow_mul] at hj
      exact ⟨j, (Nat.pow_right_injective hp.two_le hj).symm⟩
    · rintro ⟨j, hj⟩
      have hj_ne : j ≠ 0 := fun h0 ↦ he (by simpa [h0] using hj)
      exact ⟨j, hj_ne, by rw [hq_eq, ← pow_mul, ← hj]⟩
  by_cases hdvd : 𝔮.asIdeal.inertiaDeg ℤ ∣ e
  · rw [ite_eq_left (hiff.2 hdvd), ite_eq_left hdvd, hq_eq, Nat.cast_pow, Real.log_pow]
  · rw [ite_eq_right (mt hiff.1 hdvd), ite_eq_right hdvd]

/-- If `n` is not a prime power, `vonMangoldtK k n = 0`. -/
lemma vonMangoldtK_eq_zero_of_not_isPrimePow {n : ℕ} (hn : ¬IsPrimePow n) :
    vonMangoldtK k n = 0 := by
  rw [vonMangoldtK]
  split_ifs with h0
  · rfl
  · refine Finset.sum_eq_zero fun 𝔮 h𝔮 ↦ ?_
    split_ifs with hex
    · exfalso
      obtain ⟨j, hj_ne, hj_eq⟩ := hex
      have hn1 : n ≠ 1 := by
        intro h1
        subst h1
        have hlt : 1 < 𝔮.q ^ j := one_lt_pow₀ 𝔮.one_lt_q hj_ne
        omega
      have hp : n.minFac.Prime := Nat.minFac_prime hn1
      have : Fact n.minFac.Prime := ⟨hp⟩
      have hmem : (n.minFac : 𝓞 k) ∈ 𝔮.asIdeal := (mem_finPlacesAbove_iff hp).1 h𝔮
      have hq_eq : 𝔮.q = n.minFac ^ 𝔮.asIdeal.inertiaDeg ℤ := 𝔮.q_eq_pow_inertiaDeg hmem
      rw [hq_eq, ← pow_mul] at hj_eq
      have hf_pos : 0 < 𝔮.asIdeal.inertiaDeg ℤ := 𝔮.asIdeal.inertiaDeg_pos ℤ
      exact hn ⟨n.minFac, 𝔮.asIdeal.inertiaDeg ℤ * j, hp.prime, Nat.mul_pos hf_pos (Nat.pos_of_ne_zero hj_ne), hj_eq⟩
    · rfl

/-- Universal Chebyshev comparison: for every `n : ℕ`, `vonMangoldtK k n ≤ [k : ℚ] * Λ(n)`. -/
lemma vonMangoldtK_le_finrank_mul_vonMangoldt (n : ℕ) :
    vonMangoldtK k n ≤ Module.finrank ℚ k * vonMangoldt n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, e, hp_prime, he_pos, rfl⟩ := hn
    have hp : p.Prime := hp_prime.nat_prime
    rw [vonMangoldtK_prime_pow k hp he_pos.ne', vonMangoldt_apply_pow he_pos.ne',
      vonMangoldt_apply_prime hp]
    gcongr
    have h_le : ∑ 𝔮 ∈ (finPlacesAbove k p).filter (fun 𝔮 ↦ 𝔮.asIdeal.inertiaDeg ℤ ∣ e),
        𝔮.asIdeal.inertiaDeg ℤ ≤ ∑ 𝔮 ∈ finPlacesAbove k p, 𝔮.localDeg := by
      refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
      refine Finset.sum_le_sum fun 𝔮 _ ↦ ?_
      rw [FinPlace.localDeg]
      exact Nat.le_mul_of_pos_left _ (𝔮.asIdeal.ramificationIdx_pos ℤ)
    rw [sum_localDeg_eq_finrank k hp] at h_le
    exact_mod_cast h_le
  · rw [vonMangoldtK_eq_zero_of_not_isPrimePow k hn, vonMangoldt_eq_zero_iff.2 hn, mul_zero]

/-- At `k = ℚ`, `vonMangoldtK ℚ n` is the classical von Mangoldt function `Λ(n)`.
Special to `ℚ`: evaluates the general-`k` prime-ideal weight `vonMangoldtK` at `k = ℚ` (used by
`PrimeSums.lean` on the rational CM host `K = ℚ(√-d)`). -/
@[simp]
lemma vonMangoldtK_rat (n : ℕ) : vonMangoldtK ℚ n = vonMangoldt n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, e, hp_prime, he_pos, rfl⟩ := hn
    have hp : p.Prime := hp_prime.nat_prime
    have h_eq : finPlacesAbove ℚ p = {ratPlace hp} := by
      ext w
      rw [mem_finPlacesAbove_iff hp, Finset.mem_singleton]
      constructor
      · intro hw
        have h_dvd : w.asIdeal ∣ Ideal.span {(p : 𝓞 ℚ)} := Ideal.dvd_span_singleton.2 hw
        exact w.ext ((prime_dvd_prime_iff_eq w.prime (ratPlace hp).prime).mp h_dvd)
      · rintro rfl
        exact Ideal.subset_span rfl
    have h_f : (ratPlace hp).asIdeal.inertiaDeg ℤ = 1 := by
      have : Fact p.Prime := ⟨hp⟩
      have h_pow : p ^ (ratPlace hp).asIdeal.inertiaDeg ℤ = p ^ 1 := by
        rw [pow_one, ← (ratPlace hp).q_eq_pow_inertiaDeg (Ideal.subset_span rfl), q_ratPlace hp]
      exact Nat.pow_right_injective hp.two_le h_pow
    rw [vonMangoldtK_prime_pow ℚ hp he_pos.ne', h_eq,
      Finset.filter_singleton, ite_eq_left (by rw [h_f]; exact one_dvd e),
      Finset.sum_singleton, h_f, Nat.cast_one, one_mul,
      vonMangoldt_apply_pow he_pos.ne', vonMangoldt_apply_prime hp]
  · rw [vonMangoldtK_eq_zero_of_not_isPrimePow ℚ hn, vonMangoldt_eq_zero_iff.2 hn]

/-- The ideal von Mangoldt weight of `k` twisted by an arbitrary narrow ray-class character
`χ : DedekindZetaZeroFree.RayClassCharacter k m`, grouped by norm `n`: for `n ≥ 1`, the sum of
`χ(𝔮)^j * log (Nm 𝔮)` over all prime ideals `𝔮` of `𝓞 k` having `𝔮.q ^ j = n` (`j ≥ 1`). -/
def vonMangoldtRay {m : Ideal (𝓞 k)} (χ : DedekindZetaZeroFree.RayClassCharacter k m) (n : ℕ) : ℂ :=
  if n = 0 then 0 else
    ∑ 𝔮 ∈ finPlacesAbove k n.minFac,
      if ∃ j : ℕ, j ≠ 0 ∧ 𝔮.q ^ j = n then
        (χ 𝔮.asIdeal) ^ (Nat.log 𝔮.q n) * (Real.log 𝔮.q : ℂ)
      else 0

@[simp]
lemma vonMangoldtRay_zero {m : Ideal (𝓞 k)} (χ : DedekindZetaZeroFree.RayClassCharacter k m) :
    vonMangoldtRay k χ 0 = 0 := by simp [vonMangoldtRay]

lemma vonMangoldtRay_eq_zero_of_not_isPrimePow {m : Ideal (𝓞 k)}
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) {n : ℕ} (hn : ¬IsPrimePow n) :
    vonMangoldtRay k χ n = 0 := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [vonMangoldtRay, ite_eq_right hn0]
    refine Finset.sum_eq_zero fun 𝔮 _ ↦ ?_
    rw [ite_eq_right]
    rintro ⟨j, hj, hpow⟩
    apply hn
    obtain ⟨p, e, hp, he, hq⟩ : ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ 𝔮.q = p ^ e := by
      have h_under_prime := Nat.absNorm_under_prime 𝔮.asIdeal
      exact ⟨(𝔮.asIdeal.under ℤ).absNorm, 𝔮.asIdeal.inertiaDeg ℤ, h_under_prime,
        𝔮.asIdeal.inertiaDeg_pos ℤ,
        ((𝔮.asIdeal.under ℤ).absNorm_pow_inertiaDeg 𝔮.asIdeal).symm⟩
    rw [← hpow, hq, ← pow_mul]
    exact hp.isPrimePow.pow (mul_ne_zero he.ne' hj)

lemma norm_vonMangoldtRay_le {m : Ideal (𝓞 k)} {χ : DedekindZetaZeroFree.RayClassCharacter k m}
    (hχ : ∀ v : FinPlace k, ‖χ v.asIdeal‖ ≤ 1) (n : ℕ) :
    ‖vonMangoldtRay k χ n‖ ≤ vonMangoldtK k n := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [vonMangoldtRay, vonMangoldtK, ite_eq_right hn0, ite_eq_right hn0]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun 𝔮 _ ↦ ?_)
    split_ifs
    · rw [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg (mod_cast 𝔮.one_lt_q.le))]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (hχ 𝔮))
        (Real.log_nonneg (mod_cast 𝔮.one_lt_q.le))).trans_eq (one_mul _)
    · simp

lemma vonMangoldtRay_normRayClassChar {q : ℕ} (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    vonMangoldtRay k (normRayClassChar k ψ) n = ψ n * (vonMangoldtK k n : ℂ) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [vonMangoldtRay, vonMangoldtK, ite_eq_right hn0, ite_eq_right hn0,
      Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun 𝔮 _ ↦ ?_
    split_ifs with hex
    · obtain ⟨j, hj, hpow⟩ := hex
      have hlog : Nat.log 𝔮.q n = j := by rw [← hpow, Nat.log_pow 𝔮.one_lt_q]
      rw [hlog, normRayClassChar_apply, ite_eq_right 𝔮.ne_bot, ← map_pow, ← Nat.cast_pow, hpow]
    · simp

lemma vonMangoldtRay_mul_normRayClassChar {q : ℕ} (ψ : DirichletCharacter ℂ q)
    {m : Ideal (𝓞 k)} (η : DedekindZetaZeroFree.RayClassCharacter k m) (n : ℕ) :
    vonMangoldtRay k (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η) n =
      ψ n * vonMangoldtRay k η n := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [vonMangoldtRay, vonMangoldtRay, ite_eq_right hn0, ite_eq_right hn0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun 𝔮 _ ↦ ?_
    split_ifs with hex
    · obtain ⟨j, hj, hpow⟩ := hex
      have hlog : Nat.log 𝔮.q n = j := by rw [← hpow, Nat.log_pow 𝔮.one_lt_q]
      rw [hlog, DedekindZetaZeroFree.LargeSieve.RayOperations.mul_apply,
        normRayClassChar_apply, ite_eq_right 𝔮.ne_bot, mul_pow, ← map_pow, ← Nat.cast_pow, hpow,
        mul_assoc]
    · simp

lemma vonMangoldtRay_im_eq_zero {m : Ideal (𝓞 k)} {η : DedekindZetaZeroFree.RayClassCharacter k m}
    (hη_im : ∀ v : FinPlace k, (η v.asIdeal).im = 0) (n : ℕ) :
    (vonMangoldtRay k η n).im = 0 := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [vonMangoldtRay, ite_eq_right hn0, Complex.im_sum]
    refine Finset.sum_eq_zero fun 𝔮 _ ↦ ?_
    split_ifs
    · have hpow_im : ((η 𝔮.asIdeal) ^ Nat.log 𝔮.q n).im = 0 := by
        have h1 : η 𝔮.asIdeal = ((η 𝔮.asIdeal).re : ℂ) :=
          Complex.ext rfl (by simpa using hη_im 𝔮)
        rw [h1, ← Complex.ofReal_pow, Complex.ofReal_im]
      simp only [Complex.mul_im, hpow_im, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
    · simp

end VonMangoldtK

/-! ### Cyclotomic intersection `k ∩ ℚ(ζ_q)` and relative degree `h_q = [k(ζ_q) : k]` -/

section CycloRelDeg

variable (k : Type) [Field k] [NumberField k]

/-- The intersection `k ∩ ℚ(ζ_q)` inside `k`, independent of the embedding `k →+* Ω` because
`cycloField q` is normal over `ℚ`. -/
def cycloSubfield (q : ℕ) [NeZero q] : IntermediateField ℚ k where
  carrier := {x : k | Ω.fieldEmb k x ∈ cycloField q}
  mul_mem' hx hy := by simpa only [Set.mem_ofPred_eq, map_mul] using mul_mem hx hy
  one_mem' := by simp
  add_mem' hx hy := by simpa only [Set.mem_ofPred_eq, map_add] using add_mem hx hy
  zero_mem' := by simp
  inv_mem' := fun _ hx ↦ by simpa only [Set.mem_ofPred_eq, map_inv₀] using inv_mem hx
  algebraMap_mem' r := by simp [map_ratCast]

lemma cycloSubfield_le_abelianSubfield (q : ℕ) [NeZero q] :
    cycloSubfield k q ≤ abelianSubfield k :=
  fun _ hx ↦ ⟨q, inferInstance, hx⟩

lemma cycloSubfield_eq_abelianSubfield_of_dvd {q : ℕ} [NeZero q] (hq : abelianConductor k ∣ q) :
    cycloSubfield k q = abelianSubfield k :=
  le_antisymm (cycloSubfield_le_abelianSubfield k q) fun _ hx ↦
    map_mem_cycloField_of_abelianConductor_dvd hq (Ω.fieldEmb k) hx

lemma finrank_cycloSubfield_dvd_totient (q : ℕ) [NeZero q] :
    Module.finrank ℚ (cycloSubfield k q) ∣ φ q := by
  let f : cycloSubfield k q →ₐ[ℚ] cycloField q :=
    { toFun x := ⟨Ω.fieldEmb k x.1, x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' _ _ := Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' _ _ := Subtype.ext (map_add _ _ _)
      commutes' r := Subtype.ext (by simp [map_ratCast]) }
  let : Algebra (cycloSubfield k q) (cycloField q) := f.toAlgebra
  have : IsScalarTower ℚ (cycloSubfield k q) (cycloField q) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r ↦ Subtype.ext (by
      change algebraMap ℚ Ω r = Ω.fieldEmb k (algebraMap ℚ k r)
      simp))
  have h_finrank : Module.finrank ℚ (cycloField q) = φ q :=
    IsCyclotomicExtension.finrank (cycloField q) (Polynomial.cyclotomic.irreducible_rat (NeZero.pos q))
  have h_mul := Module.finrank_mul_finrank ℚ (cycloSubfield k q) (cycloField q)
  rw [h_finrank] at h_mul
  exact ⟨Module.finrank (cycloSubfield k q) (cycloField q), h_mul.symm⟩

/-- The relative cyclotomic degree `h_q = [k(ζ_q) : k] = φ(q) / [k ∩ ℚ(ζ_q) : ℚ]`. Equals `φ(q)`
at `k = ℚ` and `1` at `q = 1`. -/
def cycloRelDeg (q : ℕ) [NeZero q] : ℕ :=
  φ q / Module.finrank ℚ (cycloSubfield k q)

lemma finrank_mul_cycloRelDeg (q : ℕ) [NeZero q] :
    Module.finrank ℚ (cycloSubfield k q) * cycloRelDeg k q = φ q :=
  Nat.mul_div_cancel' (finrank_cycloSubfield_dvd_totient k q)

lemma cycloRelDeg_pos (q : ℕ) [NeZero q] : 0 < cycloRelDeg k q := by
  have h_mul := finrank_mul_cycloRelDeg k q
  have h_phi : 0 < φ q := totient_pos.2 (NeZero.pos q)
  exact Nat.pos_of_mul_pos_left (h_mul.symm ▸ h_phi)

instance instNeZeroCycloRelDeg (q : ℕ) [NeZero q] : NeZero (cycloRelDeg k q) :=
  ⟨(cycloRelDeg_pos k q).ne'⟩

/-- Special to `ℚ`: `ℚ ∩ ℚ(ζ_q) = ℚ` (`k = ℚ` evaluation of `cycloSubfield`). -/
@[simp]
lemma cycloSubfield_rat (q : ℕ) [NeZero q] : cycloSubfield ℚ q = ⊤ := by
  ext x
  simp only [IntermediateField.mem_top, iff_true]
  show Ω.fieldEmb ℚ x ∈ cycloField q
  rw [show Ω.fieldEmb ℚ x = algebraMap ℚ Ω x from RingHom.map_rat_algebraMap _ x]
  exact (cycloField q).algebraMap_mem x

/-- Special to `ℚ`: `[ℚ ∩ ℚ(ζ_q) : ℚ] = 1` (`k = ℚ` evaluation of `cycloSubfield`). -/
@[simp]
lemma finrank_cycloSubfield_rat (q : ℕ) [NeZero q] :
    Module.finrank ℚ (cycloSubfield ℚ q) = 1 := by
  have h_mul := Module.finrank_mul_finrank ℚ (cycloSubfield ℚ q) ℚ
  rw [Module.finrank_self] at h_mul
  exact Nat.eq_one_of_mul_eq_one_right h_mul

/-- Special to `ℚ`: `[ℚ(ζ_q) : ℚ] = φ(q)` (`k = ℚ` evaluation of `cycloRelDeg`). -/
@[simp]
lemma cycloRelDeg_rat (q : ℕ) [NeZero q] : cycloRelDeg ℚ q = φ q := by
  simp [cycloRelDeg]

@[simp]
lemma cycloRelDeg_one : cycloRelDeg k 1 = 1 := by
  have h := finrank_mul_cycloRelDeg k 1
  rw [Nat.totient_one] at h
  exact Nat.eq_one_of_mul_eq_one_left h

end CycloRelDeg

/-! ### Cyclotomic norm subgroup `Gal(k(ζ_q)/k) ≤ (ℤ/q)ˣ`, principal character count & twist non-principality -/

section CyclotomicNormSubgroup

open IsCyclotomicExtension IsDedekindDomain

/-- The subgroup `H_q = Gal(k(ζ_q)/k) ≤ (ℤ/q)ˣ`, realised as the image of `Gal(Ω/k)` under
`cyclotomicCharMod Ω q`. Has index `[k ∩ ℚ(ζ_q) : ℚ]`. -/
private def cycloSubgroup (k : Type) [Field k] [NumberField k] (q : ℕ) [NeZero q] :
    Subgroup (ZMod q)ˣ :=
  (_root_.fixingSubgroup Gal(Ω/ℚ)
      ((Ω.fieldEmb k).toRatAlgHom.fieldRange : Set Ω)).map (cyclotomicCharMod Ω q)

private lemma comap_cycloSubgroup_eq (k : Type) [Field k] [NumberField k] (q : ℕ) [NeZero q] :
    (cycloSubgroup k q).comap (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω q) =
      _root_.fixingSubgroup Gal(Ω/ℚ)
        ((((Ω.fieldEmb k).toRatAlgHom.fieldRange ⊓ cycloField q :
          IntermediateField ℚ Ω) : Set Ω)) := by
  let EΩ : IntermediateField ℚ Ω := (Ω.fieldEmb k).toRatAlgHom.fieldRange
  let U : Subgroup Gal(Ω/ℚ) := _root_.fixingSubgroup Gal(Ω/ℚ) (EΩ : Set Ω)
  have h_comap : (cycloSubgroup k q).comap (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω q) =
      U ⊔ cycloGalGroup q := by
    rw [cycloSubgroup, Subgroup.comap_map_eq, sup_comm]
  rw [h_comap]
  have h_open : (U ⊔ cycloGalGroup q).IsOpen :=
    Subgroup.isOpen_mono le_sup_right (isOpen_ker_cyclotomicCharMod (Γ := Gal(Ω/ℚ)) (N := q)).out
  have : Fact (U ⊔ cycloGalGroup q).IsOpen := ⟨h_open⟩
  have h_ff : fixedFieldOf (U ⊔ cycloGalGroup q) = EΩ ⊓ cycloField q := by
    ext x
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · have hxU : x ∈ fixedFieldOf U :=
          fun g ↦ hx ⟨g.1, (le_sup_left : U ≤ U ⊔ cycloGalGroup q) g.2⟩
        rwa [fixedFieldOf_fixingSubgroup] at hxU
      · intro g
        exact hx ⟨g.1, (le_sup_right : cycloGalGroup q ≤ U ⊔ cycloGalGroup q) g.2⟩
    · rintro ⟨hxE, hxC⟩ ⟨g, hg⟩
      have h_le : U ⊔ cycloGalGroup q ≤ MulAction.stabilizer Gal(Ω/ℚ) x := by
        refine sup_le ?_ ?_
        · intro u hu
          exact (_root_.mem_fixingSubgroup_iff Gal(Ω/ℚ)).1 hu x hxE
        · intro u hu
          exact hxC ⟨u, hu⟩
      exact h_le hg
  rw [← h_ff, fixingSubgroup_fixedFieldOf]

private lemma index_cycloSubgroup (k : Type) [Field k] [NumberField k] (q : ℕ) [NeZero q] :
    (cycloSubgroup k q).index = Module.finrank ℚ (cycloSubfield k q) := by
  let EΩ : IntermediateField ℚ Ω := (Ω.fieldEmb k).toRatAlgHom.fieldRange
  let U : Subgroup Gal(Ω/ℚ) := _root_.fixingSubgroup Gal(Ω/ℚ) (EΩ : Set Ω)
  have h_open : (U ⊔ cycloGalGroup q).IsOpen :=
    Subgroup.isOpen_mono le_sup_right (isOpen_ker_cyclotomicCharMod (Γ := Gal(Ω/ℚ)) (N := q)).out
  have h_comap_eq : (cycloSubgroup k q).comap (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω q) =
      _root_.fixingSubgroup Gal(Ω/ℚ) ((EΩ ⊓ cycloField q : IntermediateField ℚ Ω) : Set Ω) :=
    comap_cycloSubgroup_eq k q
  have h_closed : IsClosed ((_root_.fixingSubgroup Gal(Ω/ℚ)
      ((EΩ ⊓ cycloField q : IntermediateField ℚ Ω) : Set Ω)) : Set Gal(Ω/ℚ)) := by
    rw [← h_comap_eq]
    have h_eq : (cycloSubgroup k q).comap (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω q) =
        U ⊔ cycloGalGroup q := by
      rw [cycloSubgroup, Subgroup.comap_map_eq, sup_comm]
    rw [h_eq]
    exact (U ⊔ cycloGalGroup q).isClosed_of_isOpen h_open
  have : IsClosed ((_root_.fixingSubgroup Gal(Ω/ℚ)
      ((EΩ ⊓ cycloField q : IntermediateField ℚ Ω) : Set Ω)) : Set Gal(Ω/ℚ)) := h_closed
  have h_idx : (cycloSubgroup k q).index =
      ((cycloSubgroup k q).comap (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω q)).index :=
    (Subgroup.index_comap_of_surjective _ (cyclotomicCharMod_surjective q)).symm
  rw [h_idx, h_comap_eq, ← finrank_fixedFieldOf, fixedFieldOf_fixingSubgroup]
  let e : cycloSubfield k q ≃ₐ[ℚ] (EΩ ⊓ cycloField q : IntermediateField ℚ Ω) :=
    { toFun x := ⟨Ω.fieldEmb k x.1, ⟨x.1, rfl⟩, x.2⟩
      invFun y := ⟨(AlgEquiv.ofInjectiveField (Ω.fieldEmb k).toRatAlgHom).symm ⟨y.1, y.2.1⟩, by
        have h_val : Ω.fieldEmb k
            ((AlgEquiv.ofInjectiveField (Ω.fieldEmb k).toRatAlgHom).symm ⟨y.1, y.2.1⟩) = y.1 :=
          congrArg Subtype.val
            ((AlgEquiv.ofInjectiveField (Ω.fieldEmb k).toRatAlgHom).apply_symm_apply ⟨y.1, y.2.1⟩)
        change Ω.fieldEmb k _ ∈ cycloField q
        rw [h_val]
        exact y.2.2⟩
      left_inv x := by
        ext
        have h1 : (AlgEquiv.ofInjectiveField (Ω.fieldEmb k).toRatAlgHom) x.1 =
            ⟨Ω.fieldEmb k x.1, ⟨x.1, rfl⟩⟩ := rfl
        have := (AlgEquiv.ofInjectiveField (Ω.fieldEmb k).toRatAlgHom).symm_apply_apply x.1
        simpa [h1] using this
      right_inv y := by
        ext
        change Ω.fieldEmb k ((AlgEquiv.ofInjectiveField (Ω.fieldEmb k).toRatAlgHom).symm
            ⟨y.1, y.2.1⟩) = y.1
        exact congrArg Subtype.val
          ((AlgEquiv.ofInjectiveField (Ω.fieldEmb k).toRatAlgHom).apply_symm_apply ⟨y.1, y.2.1⟩)
      map_mul' x y := by ext; simp
      map_add' x y := by ext; simp
      commutes' r := by ext; simp [map_ratCast] }
  exact e.toLinearEquiv.finrank_eq.symm

private lemma natCast_mem_cycloSubgroup_of_finPlace {k : Type} [Field k] [NumberField k] {q : ℕ}
    [NeZero q] (v : FinPlace k) (h_cop : q.Coprime v.q) :
    ZMod.unitOfCoprime v.q h_cop.symm ∈ cycloSubgroup k q := by
  let ι₀ : k →ₐ[ℚ] Ω := (Ω.fieldEmb k).toRatAlgHom
  let E' : IntermediateField ℚ Ω := ι₀.fieldRange
  have : FiniteDimensional ℚ E' := (AlgEquiv.ofInjectiveField ι₀).toLinearEquiv.finiteDimensional
  let U : Subgroup Gal(Ω/ℚ) := _root_.fixingSubgroup Gal(Ω/ℚ) (E' : Set Ω)
  have : Fact U.IsOpen := ⟨E'.fixingSubgroup_isOpen⟩
  let L' : IntermediateField ℚ Ω := fixedFieldOf U
  have hL'_eq : L' = E' := fixedFieldOf_fixingSubgroup E'
  let eEquiv : k ≃ₐ[ℚ] L' :=
    (AlgEquiv.ofInjectiveField ι₀).trans (IntermediateField.equivOfEq hL'_eq.symm)
  have : FiniteDimensional ℚ L' := eEquiv.toLinearEquiv.finiteDimensional
  have : NumberField L' := {}
  let ringEquiv : 𝓞 k ≃+* 𝓞 L' := NumberField.RingOfIntegers.mapRingEquiv eEquiv.toRingEquiv
  let w'Ideal : Ideal (𝓞 L') := v.asIdeal.comap ringEquiv.symm.toRingHom
  have hw'_ne_bot : w'Ideal ≠ ⊥ := by
    intro h_bot
    apply v.ne_bot
    have h_eq : v.asIdeal = w'Ideal.comap ringEquiv.toRingHom := by
      ext y; simp [w'Ideal]
    rw [h_eq, h_bot]
    exact Ideal.comap_bot_of_injective ringEquiv.toRingHom ringEquiv.injective
  let w' : FinPlace L' := ⟨w'Ideal, Ideal.IsPrime.comap ringEquiv.symm.toRingHom, hw'_ne_bot⟩
  have hw'_map : v.asIdeal.map ringEquiv.toRingHom = w'.asIdeal := by
    ext y
    change y ∈ Ideal.map ringEquiv.toRingHom v.asIdeal ↔ ringEquiv.symm y ∈ v.asIdeal
    constructor
    · intro hy
      obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ ringEquiv.surjective).1 hy
      simpa using ha
    · intro hy
      exact (Ideal.mem_map_iff_of_surjective _ ringEquiv.surjective).2
        ⟨ringEquiv.symm y, hy, by simp⟩
  have hq_w' : w'.q = v.q := by
    have h_card : Nat.card (𝓞 k ⧸ v.asIdeal) = Nat.card (𝓞 L' ⧸ w'.asIdeal) :=
      Nat.card_congr (Ideal.quotientEquiv v.asIdeal w'.asIdeal ringEquiv hw'_map.symm).toEquiv
    rw [FinPlace.q, FinPlace.q, Ideal.absNorm_apply, Ideal.absNorm_apply,
      Submodule.cardQuot_apply, Submodule.cardQuot_apply, h_card]
  let A : ClosurePlace := placeOver w'
  have hw' : IsPlaceOver A w' := w'.isPlaceOver_placeOver
  obtain ⟨frob, hfrob⟩ : ∃ frob : U, IsFrob A w'.q frob := hw'.exists_isFrob U
  have hAq_le : A q ≤ 1 := by
    rw [A.valuation_le_one_iff]
    exact natCast_mem A q
  have hAq_not_lt : ¬A q < 1 := by
    intro h_lt
    have hq_mem : (q : 𝓞 L') ∈ w'.asIdeal := hw'.valuation_natCast_lt_one_iff.1 h_lt
    have h_dvd : w'.asIdeal ∣ Ideal.span {(q : 𝓞 L')} :=
      Ideal.dvd_span_singleton.2 hq_mem
    have h_norm_dvd : w'.q ∣ (Ideal.span {(q : 𝓞 L')}).absNorm :=
      map_dvd Ideal.absNorm h_dvd
    have h_span_norm : (Ideal.span {(q : 𝓞 L')}).absNorm = q ^ Module.finrank ℚ L' := by
      have h_eq : (q : 𝓞 L') = algebraMap ℤ (𝓞 L') (q : ℤ) := by simp
      rw [h_eq, Ideal.absNorm_span_singleton, Algebra.norm_algebraMap, RingOfIntegers.rank]
      simp [Int.natAbs_pow]
    rw [hq_w', h_span_norm] at h_norm_dvd
    have h_cop_pow : (q ^ Module.finrank ℚ L').Coprime v.q := h_cop.pow_left _
    have h_one : v.q = 1 := Nat.eq_one_of_dvd_coprimes h_cop_pow h_norm_dvd dvd_rfl
    exact v.one_lt_q.ne' h_one
  have hAq : A q = 1 := le_antisymm hAq_le (not_lt.1 hAq_not_lt)
  have hfrob_frob : IsFrob A v.q frob.1 := by
    rw [← hq_w']
    exact hfrob
  have h_char : cyclotomicCharMod Ω q frob.1 = ZMod.unitOfCoprime v.q h_cop.symm := by
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime]
    exact hfrob_frob.cyclotomicCharMod_eq hAq
  rw [cycloSubgroup, Subgroup.mem_map]
  exact ⟨frob.1, frob.2, h_char⟩

private lemma absNorm_mem_cycloSubgroup {k : Type} [Field k] [NumberField k] {q : ℕ} [NeZero q]
    (I : Ideal (𝓞 k)) (hI : I ≠ ⊥) (h_cop : q.Coprime I.absNorm) :
    ZMod.unitOfCoprime I.absNorm h_cop.symm ∈ cycloSubgroup k q := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ u hu =>
    have hu1 : u = 1 := (Ideal.isUnit_iff.1 hu).trans Ideal.one_eq_top.symm
    subst hu1
    have h1 : ZMod.unitOfCoprime (1 : Ideal (𝓞 k)).absNorm h_cop.symm = 1 := by
      apply Units.ext
      simp [ZMod.coe_unitOfCoprime, Ideal.one_eq_top]
    rw [h1]
    exact (cycloSubgroup k q).one_mem
  | h₃ J P hJ_ne hP ih =>
    have hP_ne_bot : P ≠ ⊥ := hP.ne_zero
    have hP_prime : P.IsPrime := Ideal.isPrime_of_prime hP
    let v : FinPlace k := ⟨P, hP_prime, hP_ne_bot⟩
    have h_mul : (P * J).absNorm = v.q * J.absNorm := map_mul Ideal.absNorm P J
    have h_cop_v : q.Coprime v.q := (Nat.coprime_mul_iff_right.1 (h_mul ▸ h_cop)).1
    have h_cop_J : q.Coprime J.absNorm := (Nat.coprime_mul_iff_right.1 (h_mul ▸ h_cop)).2
    have h_unit_eq : ZMod.unitOfCoprime (P * J).absNorm h_cop.symm =
        ZMod.unitOfCoprime v.q h_cop_v.symm *
          ZMod.unitOfCoprime J.absNorm h_cop_J.symm := by
      apply Units.ext
      simp [ZMod.coe_unitOfCoprime, h_mul]
    rw [h_unit_eq]
    exact (cycloSubgroup k q).mul_mem (natCast_mem_cycloSubgroup_of_finPlace v h_cop_v)
      (ih hJ_ne h_cop_J)

/-- By Chebotarev's theorem (`New.chebotarev`), every unit `u ∈ cycloSubgroup k q` is realised as
the norm modulo `q` of a degree-one prime ideal `v : FinPlace k` coprime to `q`. -/
private lemma exists_finPlace_unitOfCoprime_eq_of_mem_cycloSubgroup {k : Type} [Field k]
    [NumberField k] {q : ℕ} [NeZero q] {u : (ZMod q)ˣ} (hu : u ∈ cycloSubgroup k q) :
    ∃ (v : FinPlace k) (h_cop : q.Coprime v.q), ZMod.unitOfCoprime v.q h_cop.symm = u := by
  let ι₀ : k →ₐ[ℚ] Ω := (Ω.fieldEmb k).toRatAlgHom
  let E' : IntermediateField ℚ Ω := ι₀.fieldRange
  have : FiniteDimensional ℚ E' := (AlgEquiv.ofInjectiveField ι₀).toLinearEquiv.finiteDimensional
  have : NumberField E' := {}
  let eEquiv : k ≃ₐ[ℚ] E' := AlgEquiv.ofInjectiveField ι₀
  obtain ⟨g₀, hg₀_fix, hg₀_u⟩ := Subgroup.mem_map.1 hu
  let gE : Gal(Ω/E') :=
    { g₀ with
      commutes' := fun x ↦ (_root_.mem_fixingSubgroup_iff Gal(Ω/ℚ)).1 hg₀_fix x.1 x.2 }
  let W : Set Gal(Ω/E') := {h : Gal(Ω/E') | cyclotomicCharMod Ω q h = u}
  have hW_ne : W.Nonempty := ⟨gE, hg₀_u⟩
  have hW_open : IsOpen W := by
    have hker : ((cyclotomicCharMod (Γ := Gal(Ω/E')) Ω q).ker : Set Gal(Ω/E')).Nonempty :=
      ⟨1, one_mem _⟩
    have h_open_ker : (cyclotomicCharMod (Γ := Gal(Ω/E')) Ω q).ker.IsOpen :=
      (isOpen_ker_cyclotomicCharMod (Γ := Gal(Ω/E')) (N := q)).out
    have h_eq : W = (fun h : Gal(Ω/E') ↦ gE * h) ''
        ((cyclotomicCharMod (Γ := Gal(Ω/E')) Ω q).ker : Set Gal(Ω/E')) := by
      ext h
      constructor
      · intro hh
        refine ⟨gE⁻¹ * h, ?_, by simp⟩
        change cyclotomicCharMod Ω q (gE⁻¹ * h) = 1
        rw [map_mul, map_inv, show cyclotomicCharMod Ω q gE = u from hg₀_u, hh, inv_mul_cancel]
      · rintro ⟨x, hx, rfl⟩
        change cyclotomicCharMod Ω q (gE * x) = u
        rw [map_mul, show cyclotomicCharMod Ω q gE = u from hg₀_u,
          show cyclotomicCharMod Ω q x = 1 from hx, mul_one]
    rw [h_eq]
    exact (Homeomorph.mulLeft gE).isOpenMap _ h_open_ker
  let S : Set (FinPlace E') := {w : FinPlace E' | (q : 𝓞 E') ∈ w.asIdeal}
  have hS_fin : S.Finite := by
    classical
    let T : Finset (FinPlace E') := q.primeFactors.biUnion fun p ↦ finPlacesAbove E' p
    refine T.finite_toSet.subset fun w hw ↦ ?_
    have h_dvd : w.asIdeal ∣ Ideal.span {(q : 𝓞 E')} := Ideal.dvd_span_singleton.2 hw
    have h_norm_dvd : w.q ∣ (Ideal.span {(q : 𝓞 E')}).absNorm := map_dvd Ideal.absNorm h_dvd
    have h_span_norm : (Ideal.span {(q : 𝓞 E')}).absNorm = q ^ Module.finrank ℚ E' := by
      have h_eq : (q : 𝓞 E') = algebraMap ℤ (𝓞 E') (q : ℤ) := by simp
      rw [h_eq, Ideal.absNorm_span_singleton, Algebra.norm_algebraMap, RingOfIntegers.rank]
      simp [Int.natAbs_pow]
    rw [h_span_norm] at h_norm_dvd
    let p : ℕ := w.q.minFac
    have hp : p.Prime := Nat.minFac_prime w.one_lt_q.ne'
    have hp_dvd_wq : p ∣ w.q := Nat.minFac_dvd w.q
    have hp_dvd_q : p ∣ q := hp.dvd_of_dvd_pow (hp_dvd_wq.trans h_norm_dvd)
    have hp_mem : (p : 𝓞 E') ∈ w.asIdeal := by
      have h_under : (w.asIdeal.under ℤ).absNorm = p := by
        have h_p_under : (w.asIdeal.under ℤ).absNorm.Prime := Nat.absNorm_under_prime w.asIdeal
        have h_pow : (w.asIdeal.under ℤ).absNorm ^ w.asIdeal.inertiaDeg ℤ = w.q :=
          (w.asIdeal.under ℤ).absNorm_pow_inertiaDeg w.asIdeal
        have h_dvd_p : p ∣ (w.asIdeal.under ℤ).absNorm :=
          hp.dvd_of_dvd_pow (h_pow ▸ hp_dvd_wq)
        exact ((Nat.prime_dvd_prime_iff_eq hp h_p_under).1 h_dvd_p).symm
      have h_p_mem_under : (p : ℤ) ∈ w.asIdeal.under ℤ := by
        rw [← h_under]; exact (w.asIdeal.under ℤ).absNorm_mem
      simpa [Ideal.mem_under] using h_p_mem_under
    dsimp only [T]
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨p, Nat.mem_primeFactors.2 ⟨hp, hp_dvd_q, NeZero.ne q⟩,
      (mem_finPlacesAbove_iff hp).2 hp_mem⟩
  obtain ⟨w, hw_notS, hw_prime, A, hAw, σ, hσW, hσ_frob, -⟩ :=
    New.chebotarev hW_open hW_ne hS_fin
  have hAq_le : A q ≤ 1 := (A.valuation_le_one_iff _).2 (natCast_mem A q)
  have hAq_not_lt : ¬A q < 1 := fun h_lt ↦ hw_notS (hAw.valuation_natCast_lt_one_iff.1 h_lt)
  have hAq : A q = 1 := le_antisymm hAq_le (not_lt.1 hAq_not_lt)
  have h_cop_w : q.Coprime w.q := by
    refine (hw_prime.coprime_iff_not_dvd.2 fun h_dvd ↦ hw_notS ?_).symm
    have h_wq_mem : (w.q : 𝓞 E') ∈ w.asIdeal := w.asIdeal.absNorm_mem
    obtain ⟨c, hc⟩ := h_dvd
    have h_cast : (q : 𝓞 E') = (w.q : 𝓞 E') * (c : 𝓞 E') := by exact_mod_cast hc
    change (q : 𝓞 E') ∈ w.asIdeal
    rw [h_cast]
    exact w.asIdeal.mul_mem_right _ h_wq_mem
  have h_char_w : ZMod.unitOfCoprime w.q h_cop_w.symm = u := by
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime, ← hσ_frob.cyclotomicCharMod_eq hAq]
    exact congrArg Units.val hσW
  -- Transport `w` back from `E'` to `k` via `eEquiv : k ≃ₐ[ℚ] E'`.
  let ringEquiv : 𝓞 k ≃+* 𝓞 E' := NumberField.RingOfIntegers.mapRingEquiv eEquiv.toRingEquiv
  let vIdeal : Ideal (𝓞 k) := w.asIdeal.comap ringEquiv.toRingHom
  have hv_ne_bot : vIdeal ≠ ⊥ := by
    intro h_bot
    apply w.ne_bot
    have h_eq : w.asIdeal = vIdeal.comap ringEquiv.symm.toRingHom := by
      ext y
      change y ∈ w.asIdeal ↔ ringEquiv (ringEquiv.symm y) ∈ w.asIdeal
      simp
    rw [h_eq, h_bot]
    exact Ideal.comap_bot_of_injective ringEquiv.symm.toRingHom ringEquiv.symm.injective
  let v : FinPlace k := ⟨vIdeal, Ideal.IsPrime.comap ringEquiv.toRingHom, hv_ne_bot⟩
  have hv_map : v.asIdeal.map ringEquiv.toRingHom = w.asIdeal :=
    Ideal.map_comap_of_surjective ringEquiv.toRingHom ringEquiv.surjective w.asIdeal
  have hq_v : v.q = w.q := by
    have h_card : Nat.card (𝓞 k ⧸ v.asIdeal) = Nat.card (𝓞 E' ⧸ w.asIdeal) :=
      Nat.card_congr (Ideal.quotientEquiv v.asIdeal w.asIdeal ringEquiv hv_map.symm).toEquiv
    rw [FinPlace.q, FinPlace.q, Ideal.absNorm_apply, Ideal.absNorm_apply,
      Submodule.cardQuot_apply, Submodule.cardQuot_apply, h_card]
  exact ⟨v, hq_v ▸ h_cop_w, Units.ext (by
    rw [ZMod.coe_unitOfCoprime, hq_v, ← ZMod.coe_unitOfCoprime w.q h_cop_w.symm, h_char_w])⟩

private lemma isPrincipalNormChar_iff_forall_mem_cycloSubgroup {k : Type} [Field k] [NumberField k]
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (normRayClassChar k χ).IsPrincipal ↔ ∀ u ∈ cycloSubgroup k q, χ u = 1 := by
  rw [normRayClassChar_isPrincipal_iff]
  constructor
  · intro h u hu
    obtain ⟨v, h_cop, rfl⟩ := exists_finPlace_unitOfCoprime_eq_of_mem_cycloSubgroup hu
    simpa [ZMod.coe_unitOfCoprime] using h v.asIdeal v.ne_bot h_cop
  · intro h I hI h_cop
    have h_mem := absNorm_mem_cycloSubgroup I hI h_cop
    simpa [ZMod.coe_unitOfCoprime] using h _ h_mem

open scoped Classical in
/-- Exactly `[k ∩ ℚ(ζ_q) : ℚ]` Dirichlet characters modulo `q` pull back to the principal Hecke
character on norms from `k` (proved unconditionally via Chebotarev + Pontryagin duality). -/
lemma card_isPrincipalNormChar_eq (k : Type) [Field k] [NumberField k] (q : ℕ) [NeZero q] :
    #(Finset.univ.filter fun χ : DirichletCharacter ℂ q ↦ (normRayClassChar k χ).IsPrincipal) =
      Module.finrank ℚ (cycloSubfield k q) := by
  let H : Subgroup (ZMod q)ˣ := cycloSubgroup k q
  let Q := (ZMod q)ˣ ⧸ H
  let e : {χ : DirichletCharacter ℂ q // (normRayClassChar k χ).IsPrincipal} ≃ (Q →* ℂˣ) :=
    { toFun χ :=
        QuotientGroup.lift H (MulChar.equivToUnitHom χ.1) fun u hu ↦ by
          apply Units.ext
          change χ.1 u = 1
          exact (isPrincipalNormChar_iff_forall_mem_cycloSubgroup χ.1).1 χ.2 u hu
      invFun f :=
        ⟨MulChar.equivToUnitHom.symm (f.comp (QuotientGroup.mk' H)), by
          rw [isPrincipalNormChar_iff_forall_mem_cycloSubgroup]
          intro u hu
          have h1 : MulChar.equivToUnitHom (MulChar.equivToUnitHom.symm
              (f.comp (QuotientGroup.mk' H))) u = 1 := by
            rw [Equiv.apply_symm_apply]
            change f (QuotientGroup.mk u) = 1
            rw [(QuotientGroup.eq_one_iff u).2 hu, map_one]
          exact congrArg Units.val h1⟩
      left_inv χ := by
        apply Subtype.ext
        apply MulChar.equivToUnitHom.injective
        rw [Equiv.apply_symm_apply]
        ext u
        rfl
      right_inv f := by
        ext u
        change (MulChar.equivToUnitHom (MulChar.equivToUnitHom.symm
          (f.comp (QuotientGroup.mk' H))) u : ℂ) = (f (QuotientGroup.mk u) : ℂ)
        rw [Equiv.apply_symm_apply]
        rfl }
  have h_card_sub :
      #(Finset.univ.filter fun χ : DirichletCharacter ℂ q ↦ (normRayClassChar k χ).IsPrincipal) =
      Nat.card {χ : DirichletCharacter ℂ q // (normRayClassChar k χ).IsPrincipal} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h_card_sub, Nat.card_congr e, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  exact index_cycloSubgroup k q

end CyclotomicNormSubgroup

/-! ### `k = ℚ` identification of `New.entireRayHeckeL ℚ (New.normRayClassChar ℚ χ)` -/

section EntireNormHeckeL

open scoped Classical

private lemma ideal_rat_eq_span_absNorm (I : Ideal (𝓞 ℚ)) :
    I = Ideal.span {(I.absNorm : 𝓞 ℚ)} := by
  have h_surj : Function.Surjective (algebraMap ℤ (𝓞 ℚ)) := fun x ↦ by
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (z : ℚ) = (x : ℚ) :=
      IsIntegrallyClosed.isIntegral_iff.1 (RingOfIntegers.isIntegral_coe x)
    exact ⟨z, Subtype.ext hz⟩
  let J : Ideal ℤ := I.comap (algebraMap ℤ (𝓞 ℚ))
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal J
  set m : ℕ := a.natAbs
  have hJ : J = Ideal.span {(m : ℤ)} := by
    rw [ha, Ideal.span_singleton_eq_span_singleton]
    exact Int.associated_natAbs a
  have hI_eq : I = Ideal.span {(m : 𝓞 ℚ)} := by
    apply le_antisymm
    · intro x hx
      obtain ⟨z, rfl⟩ := h_surj x
      have hz : z ∈ J := hx
      rw [hJ, Ideal.mem_span_singleton] at hz
      obtain ⟨c, rfl⟩ := hz
      rw [Ideal.mem_span_singleton]
      exact ⟨algebraMap ℤ (𝓞 ℚ) c, by simp⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have hm : (m : ℤ) ∈ J := by rw [hJ]; exact Ideal.subset_span rfl
      simpa [J, Ideal.mem_comap] using hm
  have hm_eq : I.absNorm = m := by
    rw [hI_eq]
    simp [↓Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  rw [hm_eq, hI_eq]

private def idealRatEquivPNat : {I : Ideal (𝓞 ℚ) // I ≠ ⊥} ≃ ℕ+ where
  toFun I := ⟨I.1.absNorm, Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 I.2)⟩
  invFun n := ⟨Ideal.span {(n.1 : 𝓞 ℚ)}, by
    intro h_bot
    have h0 : (n.1 : ℕ) = 0 := by
      simpa [absNorm_span_natCast_rat] using congrArg Ideal.absNorm h_bot
    exact n.2.ne' h0⟩
  left_inv I := Subtype.ext (ideal_rat_eq_span_absNorm I.1).symm
  right_inv n := Subtype.ext (absNorm_span_natCast_rat n.1)

/-- Special to `ℚ`: over `k = ℚ` every positive integer is the norm of a unique ideal of `𝓞 ℚ`, so
`normRayClassChar ℚ χ` is principal iff `χ = 1` (used to identify `entireRayHeckeL ℚ` with
`DirichletCharacter.LFunction` in `OneSidedBound.grh`). -/
lemma normRayClassChar_rat_isPrincipal_iff {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    (normRayClassChar ℚ χ).IsPrincipal ↔ χ = 1 := by
  rw [normRayClassChar_isPrincipal_iff]
  constructor
  · intro h
    ext a
    set n : ℕ := a.val.val + m
    have hn_pos : 0 < n := Nat.add_pos_right _ (NeZero.pos m)
    have hn_eq : (n : ZMod m) = (a : ZMod m) := by simp [n, ZMod.natCast_self]
    have hcop : m.Coprime n := by
      have hu : IsUnit (n : ZMod m) := by rw [hn_eq]; exact a.isUnit
      exact ((ZMod.isUnit_iff_coprime n m).1 hu).symm
    have hne : Ideal.span {(n : 𝓞 ℚ)} ≠ ⊥ := by
      intro h_bot
      have h0 : n = 0 := by
        simpa [absNorm_span_natCast_rat] using congrArg Ideal.absNorm h_bot
      omega
    have h1 := h (Ideal.span {(n : 𝓞 ℚ)}) hne (by rwa [absNorm_span_natCast_rat])
    rw [absNorm_span_natCast_rat, hn_eq] at h1
    simpa [MulChar.one_apply a.isUnit] using h1
  · rintro rfl I _ hcop
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime I.absNorm m).2 hcop.symm)

/-- Special to `ℚ`: identifies the completed ray-class L-function `entireRayHeckeL ℚ` of
`normRayClassChar ℚ χ` with Mathlib's `DirichletCharacter.LFunction` / `LFunctionTrivChar₁` (used to
extract `New.grh` from `ERH.main ℚ` and in `re_logDerivMixed_one`). -/
lemma isEntireRayHeckeL_norm_rat {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    IsEntireRayHeckeL ℚ (normRayClassChar ℚ χ)
      (if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ m else χ.LFunction) := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · split_ifs with hχ
    · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ m
    · exact DirichletCharacter.differentiable_LFunction hχ
  · rw [tsum_rayClassChar_eq_tsum_ne_bot]
    have h_sum : ∑' I : {I : Ideal (𝓞 ℚ) // I ≠ ⊥},
        normRayClassChar ℚ χ I.1 * (I.1.absNorm : ℂ) ^ (-s) =
        LSeries (fun n : ℕ ↦ χ n) s := by
      rw [← Equiv.tsum_eq idealRatEquivPNat.symm]
      have h_pnat : ∑' n : ℕ+, LSeries.term (fun n : ℕ ↦ χ n) s n = LSeries (fun n : ℕ ↦ χ n) s := by
        rw [LSeries, tsum_pnat_eq_tsum_of_eq_zero (LSeries.term_zero _ _)]
      rw [← h_pnat]
      refine tsum_congr fun n ↦ ?_
      change normRayClassChar ℚ χ (idealRatEquivPNat.symm n).1 *
          ((idealRatEquivPNat.symm n).1.absNorm : ℂ) ^ (-s) =
        LSeries.term (fun m : ℕ ↦ χ m) s n
      rw [normRayClassChar_apply, ite_eq_right (idealRatEquivPNat.symm n).2]
      change χ (Ideal.absNorm (Ideal.span {(n.1 : 𝓞 ℚ)})) *
          (Ideal.absNorm (Ideal.span {(n.1 : 𝓞 ℚ)}) : ℂ) ^ (-s) =
        LSeries.term (fun m : ℕ ↦ χ m) s n
      rw [absNorm_span_natCast_rat, LSeries.term_of_ne_zero n.ne_zero, cpow_neg, div_eq_mul_inv]
      rfl
    rw [h_sum, ← χ.LFunction_eq_LSeries hs, normRayClassChar_rat_isPrincipal_iff]
    split_ifs with hχ
    · subst hχ
      have hs1 : s ≠ 1 := ne_of_apply_ne re hs.ne'
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
    · rw [one_mul]

/-- Special to `ℚ`: `entireRayHeckeL ℚ (normRayClassChar ℚ χ)` equals `χ.LFunction` (or
`LFunctionTrivChar₁ m` for `χ = 1`), bridging `ERH.main ℚ` to `New.grh`. -/
@[simp]
lemma entireRayHeckeL_norm_rat {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    entireRayHeckeL ℚ (normRayClassChar ℚ χ) =
      if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ m else χ.LFunction :=
  entireRayHeckeL_eq_of_isEntireRayHeckeL (isEntireRayHeckeL_norm_rat χ)

/-! ### Complex Euler product and logarithmic derivative of `New.IsEntireRayHeckeL` -/

private lemma norm_neg_mul_cpow_le_rpow_complex {k : Type} [Field k] [NumberField k]
    {a : FinPlace k → ℂ} (ha : ∀ v : FinPlace k, ‖a v‖ ≤ 1) {σ : ℝ} {s : ℂ} (hσs : σ ≤ s.re)
    (v : FinPlace k) :
    ‖-(a v * (v.q : ℂ) ^ (-s))‖ ≤ (v.q : ℝ) ^ (-σ) := by
  rw [norm_neg, norm_mul, Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans v.one_lt_q), neg_re]
  calc ‖a v‖ * (v.q : ℝ) ^ (-s.re)
      ≤ 1 * (v.q : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right (ha v) (by positivity)
    _ = (v.q : ℝ) ^ (-s.re) := one_mul _
    _ ≤ (v.q : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_exponent_le (mod_cast v.one_lt_q.le) (neg_le_neg hσs)

private lemma norm_log_one_add_neg_mul_cpow_le_complex {k : Type} [Field k] [NumberField k]
    {a : FinPlace k → ℂ} (ha : ∀ v : FinPlace k, ‖a v‖ ≤ 1) {σ : ℝ} {s : ℂ} (hσ : 1 ≤ σ)
    (hσs : σ ≤ s.re) (v : FinPlace k) :
    ‖Complex.log (1 + -(a v * (v.q : ℂ) ^ (-s)))‖ ≤ 2 * (v.q : ℝ) ^ (-σ) := by
  set w : ℂ := -(a v * (v.q : ℂ) ^ (-s))
  have h_le : ‖w‖ ≤ (v.q : ℝ) ^ (-σ) := norm_neg_mul_cpow_le_rpow_complex ha hσs v
  have h_inv : ‖w‖ ≤ (v.q : ℝ)⁻¹ := h_le.trans <| by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (mod_cast v.one_lt_q.le) (neg_le_neg hσ)
  have h_half : ‖w‖ ≤ 1 / 2 := by
    rw [one_div]
    exact h_inv.trans (inv_anti₀ two_pos (mod_cast v.one_lt_q))
  calc ‖Complex.log (1 + w)‖ ≤ 2 * ‖w‖ := by
        linarith [Complex.norm_log_one_add_half_le_self h_half, norm_nonneg w]
    _ ≤ 2 * (v.q : ℝ) ^ (-σ) := mul_le_mul_of_nonneg_left h_le zero_le_two

private lemma one_add_neg_mul_cpow_mem_slitPlane_complex {k : Type} [Field k] [NumberField k]
    {a : FinPlace k → ℂ} (ha : ∀ v : FinPlace k, ‖a v‖ ≤ 1) {s : ℂ} (hs : 1 ≤ s.re)
    (v : FinPlace k) :
    1 + -(a v * (v.q : ℂ) ^ (-s)) ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.2
  left
  have h_lt : ‖-(a v * (v.q : ℂ) ^ (-s))‖ < 1 := by
    calc ‖-(a v * (v.q : ℂ) ^ (-s))‖
        ≤ (v.q : ℝ) ^ (-1 : ℝ) := norm_neg_mul_cpow_le_rpow_complex ha hs v
      _ = (v.q : ℝ)⁻¹ := Real.rpow_neg_one _
      _ < 1 := inv_lt_one_of_one_lt₀ (mod_cast v.one_lt_q)
  have h_re : -(‖-(a v * (v.q : ℂ) ^ (-s))‖) ≤ (-(a v * (v.q : ℂ) ^ (-s))).re :=
    neg_le_of_abs_le (Complex.abs_re_le_norm _)
  simp only [add_re, one_re]
  linarith

private lemma hasDerivAt_neg_tsum_log_euler {k : Type} [Field k] [NumberField k]
    {a : FinPlace k → ℂ} (ha : ∀ v : FinPlace k, ‖a v‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt
      (fun z : ℂ ↦ -∑' v : FinPlace k, Complex.log (1 + -(a v * (v.q : ℂ) ^ (-z))))
      (-∑' v : FinPlace k, a v * Real.log v.q * (v.q : ℂ) ^ (-s) / (1 - a v * (v.q : ℂ) ^ (-s)))
      s := by
  obtain ⟨σ, hσ, hσs⟩ : ∃ σ : ℝ, 1 < σ ∧ σ < s.re := exists_between hs
  let U : Set ℂ := {z : ℂ | σ < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s ∈ U := hσs
  let u (v : FinPlace k) (z : ℂ) : ℂ := Complex.log (1 + -(a v * (v.q : ℂ) ^ (-z)))
  let u' (v : FinPlace k) (z : ℂ) : ℂ :=
    a v * Real.log v.q * (v.q : ℂ) ^ (-z) / (1 - a v * (v.q : ℂ) ^ (-z))
  have hu_deriv (v : FinPlace k) (z : ℂ) (hz : z ∈ U) : HasDerivAt (u v) (u' v z) z := by
    have hq_pos : (0 : ℝ) < v.q := zero_lt_one.trans (mod_cast v.one_lt_q)
    have hq_ne : (v.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_one.trans v.one_lt_q).ne'
    have h_cpow : HasDerivAt (fun w : ℂ ↦ (v.q : ℂ) ^ (-w))
        ((v.q : ℂ) ^ (-z) * Complex.log (v.q : ℂ) * (-1)) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ -w) (-1) z := (hasDerivAt_id z).neg
      exact h1.const_cpow (Or.inl hq_ne)
    have h_inner : HasDerivAt (fun w : ℂ ↦ 1 + -(a v * (v.q : ℂ) ^ (-w)))
        (a v * Real.log v.q * (v.q : ℂ) ^ (-z)) z := by
      have h2 := ((h_cpow.const_mul (a v)).neg).const_add (1 : ℂ)
      convert h2 using 1
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hq_pos.le]
      ring
    have h_slit : 1 + -(a v * (v.q : ℂ) ^ (-z)) ∈ Complex.slitPlane :=
      one_add_neg_mul_cpow_mem_slitPlane_complex ha (hσ.le.trans hz.le) v
    simpa [u, u', sub_eq_add_neg] using h_inner.clog h_slit
  have h_sum_u : Summable fun v : FinPlace k ↦ 2 * (v.q : ℝ) ^ (-σ) :=
    ((summable_absNorm_rpow hσ).comp_injective IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).mul_left _
  have h_unif : TendstoUniformlyOn
      (fun (F : Finset (FinPlace k)) (z : ℂ) ↦ ∑ v ∈ F, u v z)
      (fun z : ℂ ↦ ∑' v : FinPlace k, u v z) atTop U := by
    refine tendstoUniformlyOn_tsum h_sum_u fun v z hz ↦ ?_
    exact norm_log_one_add_neg_mul_cpow_le_complex ha hσ.le hz.le v
  have h_loc_unif := h_unif.tendstoLocallyUniformlyOn
  have h_diff_F (F : Finset (FinPlace k)) : DifferentiableOn ℂ (fun z : ℂ ↦ ∑ v ∈ F, u v z) U :=
    fun z hz ↦ (DifferentiableAt.fun_sum fun v _ ↦ (hu_deriv v z hz).differentiableAt).differentiableWithinAt
  have h_diff_tsum : DifferentiableAt ℂ (fun z : ℂ ↦ ∑' v : FinPlace k, u v z) s :=
    (h_loc_unif.differentiableOn (Eventually.of_forall h_diff_F) hU_open).differentiableAt
      (hU_open.mem_nhds hsU)
  have h_deriv_lim :
      Tendsto (fun F : Finset (FinPlace k) ↦ deriv (fun z : ℂ ↦ ∑ v ∈ F, u v z) s) atTop
        (𝓝 (deriv (fun z : ℂ ↦ ∑' v : FinPlace k, u v z) s)) :=
    (h_loc_unif.deriv (Eventually.of_forall h_diff_F) hU_open).tendsto_at hsU
  have h_deriv_F (F : Finset (FinPlace k)) :
      deriv (fun z : ℂ ↦ ∑ v ∈ F, u v z) s = ∑ v ∈ F, u' v s :=
    (HasDerivAt.fun_sum fun v _ ↦ hu_deriv v s hsU).deriv
  have h_u'_summable : Summable (fun v : FinPlace k ↦ u' v s) := by
    set ε : ℝ := (s.re - 1) / 2 with hε_def
    have hε_pos : 0 < ε := by rw [hε_def]; linarith
    have h_gt : 1 < s.re - ε := by rw [hε_def]; linarith
    have h_dom : Summable fun v : FinPlace k ↦ (2 / ε) * (v.q : ℝ) ^ (-(s.re - ε)) :=
      ((summable_absNorm_rpow h_gt).comp_injective
        IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).mul_left _
    refine h_dom.of_norm_bounded fun v ↦ ?_
    have hq_nat_pos : 0 < v.q := zero_lt_one.trans v.one_lt_q
    have hq_pos : (0 : ℝ) < v.q := mod_cast hq_nat_pos
    have h_den : (1 / 2 : ℝ) ≤ ‖1 - a v * (v.q : ℂ) ^ (-s)‖ := by
      have h_le : ‖a v * (v.q : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
        simpa [norm_neg, one_div] using
          (norm_neg_mul_cpow_le_rpow_complex ha hs.le v).trans
            ((Real.rpow_neg_one _).le.trans (inv_anti₀ two_pos (mod_cast v.one_lt_q)))
      have h_sub := norm_sub_norm_le (1 : ℂ) (a v * (v.q : ℂ) ^ (-s))
      simp only [norm_one] at h_sub
      linarith
    have h_log_le : Real.log v.q ≤ (v.q : ℝ) ^ ε / ε := by
      have h1 : ε * Real.log v.q ≤ Real.exp (ε * Real.log v.q) :=
        (lt_add_one _).le.trans (Real.add_one_le_exp _)
      rw [mul_comm, ← Real.rpow_def_of_pos hq_pos] at h1
      exact (le_div_iff₀ hε_pos).2 h1
    have h_num : ‖a v * Real.log v.q * (v.q : ℂ) ^ (-s)‖ ≤
        ((v.q : ℝ) ^ ε / ε) * (v.q : ℝ) ^ (-s.re) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (log_natCast_nonneg _),
        Complex.norm_natCast_cpow_of_pos hq_nat_pos, neg_re]
      calc ‖a v‖ * Real.log v.q * (v.q : ℝ) ^ (-s.re)
          ≤ 1 * ((v.q : ℝ) ^ ε / ε) * (v.q : ℝ) ^ (-s.re) := by
            gcongr
            · exact ha v
        _ = ((v.q : ℝ) ^ ε / ε) * (v.q : ℝ) ^ (-s.re) := by ring
    calc ‖u' v s‖ = ‖a v * Real.log v.q * (v.q : ℂ) ^ (-s)‖ / ‖1 - a v * (v.q : ℂ) ^ (-s)‖ :=
          norm_div _ _
      _ ≤ ((v.q : ℝ) ^ ε / ε) * (v.q : ℝ) ^ (-s.re) / (1 / 2) :=
          div_le_div₀ (by positivity) h_num (by positivity) h_den
      _ = (2 / ε) * ((v.q : ℝ) ^ ε * (v.q : ℝ) ^ (-s.re)) := by ring
      _ = (2 / ε) * (v.q : ℝ) ^ (-(s.re - ε)) := by
          rw [← Real.rpow_add hq_pos]
          ring_nf
  have h_eq_deriv : deriv (fun z : ℂ ↦ ∑' v : FinPlace k, u v z) s = ∑' v : FinPlace k, u' v s := by
    simp_rw [h_deriv_F] at h_deriv_lim
    exact tendsto_nhds_unique h_deriv_lim h_u'_summable.hasSum
  exact (h_eq_deriv ▸ h_diff_tsum.hasDerivAt).neg

/-- Generic complex Euler product identity on `Re s > 1` for any completely multiplicative ideal
function `χI : Ideal (𝓞 k) →* ℂ` with `‖χI I‖ ≤ 1` and entire `L` agreeing with
`(if P_prin then s - 1 else 1) * ∑' I ≠ ⊥, χI I * (Nm I)^(-s)` on `Re s > 1`. -/
lemma eq_exp_neg_tsum_log_of_mulHom {k : Type} [Field k] [NumberField k]
    {χI : Ideal (𝓞 k) →* ℂ} (hχI : ∀ I : Ideal (𝓞 k), ‖χI I‖ ≤ 1)
    {P_prin : Prop} {L : ℂ → ℂ} (hL_diff : Differentiable ℂ L)
    (hL_dir : ∀ s : ℂ, 1 < s.re → L s = (if P_prin then s - 1 else 1) *
      ∑' I : {I : Ideal (𝓞 k) // I ≠ ⊥}, χI I.1 * (I.1.absNorm : ℂ) ^ (-s))
    {s : ℂ} (hs : 1 < s.re) :
    L s = (if P_prin then s - 1 else 1) *
      Complex.exp (-∑' v : FinPlace k, Complex.log (1 + -(χI v.asIdeal * (v.q : ℂ) ^ (-s)))) := by
  let a (v : FinPlace k) : ℂ := χI v.asIdeal
  have ha (v : FinPlace k) : ‖a v‖ ≤ 1 := hχI v.asIdeal
  let f (z : ℂ) : ℂ := -∑' v : FinPlace k, Complex.log (1 + -(a v * (v.q : ℂ) ^ (-z)))
  let g (z : ℂ) : ℂ :=
    -∑' v : FinPlace k, a v * Real.log v.q * (v.q : ℂ) ^ (-z) / (1 - a v * (v.q : ℂ) ^ (-z))
  let E (z : ℂ) : ℂ := (if P_prin then z - 1 else 1) * Complex.exp (f z)
  have hf_deriv (z : ℂ) (hz : 1 < z.re) : HasDerivAt f (g z) z :=
    hasDerivAt_neg_tsum_log_euler ha hz
  have hE_an : AnalyticOnNhd ℂ E {z : ℂ | 1 < z.re} := by
    have h_open : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    refine DifferentiableOn.analyticOnNhd ?_ h_open
    intro z hz
    have h_pref : DifferentiableAt ℂ (fun w : ℂ ↦ if P_prin then w - 1 else 1) z := by
      split_ifs <;> fun_prop
    exact (h_pref.mul (hf_deriv z hz).cexp.differentiableAt).differentiableWithinAt
  have h_real_eq (x : ℝ) (hx : 1 < x) : L x = E x := by
    have hx_re : 1 < (x : ℂ).re := by simpa using hx
    rw [hL_dir x hx_re]
    have h_euler := (hasSum_eulerProd χI hχI hx).tsum_eq
    rw [eulerProd_eq_exp_neg_tsum_log_of_norm_le_one (fun v ↦ hχI v.asIdeal) hx] at h_euler
    have h_sub_eq :
        ∑' I : {I : Ideal (𝓞 k) // I ≠ ⊥}, χI I.1 * (I.1.absNorm : ℂ) ^ (-(x : ℂ)) =
          ∑' I : Ideal (𝓞 k), χI I * (I.absNorm : ℂ) ^ (-(x : ℂ)) := by
      change ∑' I : ({I : Ideal (𝓞 k) | I ≠ ⊥} : Set (Ideal (𝓞 k))),
          χI I.1 * (I.1.absNorm : ℂ) ^ (-(x : ℂ)) = _
      refine tsum_subtype_eq_of_support_subset
        (f := fun I : Ideal (𝓞 k) ↦ χI I * (I.absNorm : ℂ) ^ (-(x : ℂ))) fun I hI ↦ ?_
      simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hI ⊢
      intro hbot
      subst hbot
      have hx_ne : -(x : ℂ) ≠ 0 := neg_ne_zero.2 (ofReal_ne_zero.2 (zero_lt_one.trans hx).ne')
      simp [Complex.zero_cpow hx_ne] at hI
    rw [h_sub_eq, h_euler]
  have h_eqOn : Set.EqOn L E {z : ℂ | 1 < z.re} := by
    have h_conv : IsPreconnected {z : ℂ | 1 < z.re} := (convex_halfSpace_re_gt 1).isPreconnected
    have h_freq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), L z = E z := by
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 hU
      let x : ℝ := 2 + min (1 / 2) (δ / 2)
      have hx_gt : 1 < x := by
        have : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
        linarith
      have h_ne : (x : ℂ) ≠ 2 := by
        have : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
        exact_mod_cast (show x ≠ 2 by linarith)
      have h_dist : dist (x : ℂ) 2 < δ := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.dist_eq, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        have hpos : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
        have hle : min (1 / 2 : ℝ) (δ / 2) ≤ δ / 2 := min_le_right _ _
        rw [show x - 2 = min (1 / 2) (δ / 2) by simp [x], abs_of_pos hpos]
        linarith
      exact ⟨(x : ℂ), hδ_sub ⟨Metric.mem_ball.2 h_dist, h_ne⟩, h_real_eq x hx_gt⟩
    exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (fun z _ ↦ hL_diff.analyticAt z) hE_an h_conv (by norm_num) h_freq
  exact h_eqOn hs

/-- Generic prime-power logarithmic-derivative double sum on `Re s > 1` for any completely
multiplicative `χI : Ideal (𝓞 k) →* ℂ` with `‖χI I‖ ≤ 1`. -/
private lemma hasSum_prod_logDeriv_of_mulHom {k : Type} [Field k] [NumberField k]
    {χI : Ideal (𝓞 k) →* ℂ} (hχI : ∀ I : Ideal (𝓞 k), ‖χI I‖ ≤ 1)
    {P_prin : Prop} {L : ℂ → ℂ} (hL_diff : Differentiable ℂ L)
    (hL_dir : ∀ s : ℂ, 1 < s.re → L s = (if P_prin then s - 1 else 1) *
      ∑' I : {I : Ideal (𝓞 k) // I ≠ ⊥}, χI I.1 * (I.1.absNorm : ℂ) ^ (-s))
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : FinPlace k × ℕ ↦
        (χI p.1.asIdeal) ^ (p.2 + 1) * (Real.log p.1.q : ℂ) *
          ((p.1.q ^ (p.2 + 1) : ℕ) : ℂ) ^ (-s))
      ((if P_prin then 1 else 0) / (s - 1) - logDeriv L s) := by
  let a (v : FinPlace k) : ℂ := χI v.asIdeal
  have ha (v : FinPlace k) : ‖a v‖ ≤ 1 := hχI v.asIdeal
  let f (z : ℂ) : ℂ := -∑' v : FinPlace k, Complex.log (1 + -(a v * (v.q : ℂ) ^ (-z)))
  let g (z : ℂ) : ℂ :=
    -∑' v : FinPlace k, a v * Real.log v.q * (v.q : ℂ) ^ (-z) / (1 - a v * (v.q : ℂ) ^ (-z))
  let E (z : ℂ) : ℂ := (if P_prin then z - 1 else 1) * Complex.exp (f z)
  have hf_deriv (z : ℂ) (hz : 1 < z.re) : HasDerivAt f (g z) z :=
    hasDerivAt_neg_tsum_log_euler ha hz
  have h_open : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have h_ev : L =ᶠ[𝓝 s] E := Filter.eventually_of_mem h_open fun z hz ↦
    eq_exp_neg_tsum_log_of_mulHom hχI hL_diff hL_dir hz
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 (ne_of_apply_ne re hs.ne')
  have h_logDeriv : logDeriv L s = (if P_prin then 1 else 0) / (s - 1) + g s := by
    have h_eq_ld : logDeriv L s = logDeriv E s := by
      rw [logDeriv_apply, logDeriv_apply, h_ev.eq_of_nhds, h_ev.deriv_eq]
    rw [h_eq_ld]
    have h_ld_exp : logDeriv (fun z : ℂ ↦ Complex.exp (f z)) s = g s := by
      rw [logDeriv_apply, (hf_deriv s hs).cexp.deriv]
      field_simp [Complex.exp_ne_zero (f s)]
    have h_pref_ne : (if P_prin then s - 1 else 1) ≠ 0 := by
      split_ifs <;> simp [hs1]
    have h_pref_diff : DifferentiableAt ℂ (fun z : ℂ ↦ if P_prin then z - 1 else 1) s := by
      split_ifs <;> fun_prop
    have h_mul : logDeriv E s =
        logDeriv (fun z : ℂ ↦ if P_prin then z - 1 else 1) s +
          logDeriv (fun z : ℂ ↦ Complex.exp (f z)) s :=
      logDeriv_mul (f := fun z : ℂ ↦ if P_prin then z - 1 else 1)
        (g := fun z : ℂ ↦ Complex.exp (f z)) s h_pref_ne (Complex.exp_ne_zero (f s))
        h_pref_diff (hf_deriv s hs).cexp.differentiableAt
    rw [h_mul, h_ld_exp]
    congr 1
    split_ifs <;> simp [logDeriv_apply]
  have h_geom (v : FinPlace k) :
      HasSum (fun j : ℕ ↦ (a v) ^ (j + 1) * (Real.log v.q : ℂ) * ((v.q ^ (j + 1) : ℕ) : ℂ) ^ (-s))
        (a v * Real.log v.q * (v.q : ℂ) ^ (-s) / (1 - a v * (v.q : ℂ) ^ (-s))) := by
    set w : ℂ := a v * (v.q : ℂ) ^ (-s)
    have hw : ‖w‖ < 1 := by
      have h1 := norm_neg_mul_cpow_le_rpow_complex ha hs.le v
      rw [norm_neg] at h1
      calc ‖w‖ ≤ (v.q : ℝ) ^ (-1 : ℝ) := h1
        _ = (v.q : ℝ)⁻¹ := Real.rpow_neg_one _
        _ < 1 := inv_lt_one_of_one_lt₀ (mod_cast v.one_lt_q)
    have h_base := (hasSum_geometric_of_norm_lt_one hw).mul_left (a v * Real.log v.q * (v.q : ℂ) ^ (-s))
    rw [← div_eq_mul_inv] at h_base
    refine h_base.congr_fun fun j ↦ ?_
    have h_cpow_pow (m : ℕ) : ((v.q ^ m : ℕ) : ℂ) ^ (-s) = ((v.q : ℂ) ^ (-s)) ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]
    have h_cpow : ((v.q ^ (j + 1) : ℕ) : ℂ) ^ (-s) = (v.q : ℂ) ^ (-s) * ((v.q : ℂ) ^ (-s)) ^ j := by
      rw [h_cpow_pow, _root_.pow_succ']
    rw [h_cpow, _root_.pow_succ']
    simp only [w, mul_pow]
    ring
  have h_summable_prod :
      Summable (fun p : FinPlace k × ℕ ↦
        (a p.1) ^ (p.2 + 1) * (Real.log p.1.q : ℂ) * ((p.1.q ^ (p.2 + 1) : ℕ) : ℂ) ^ (-s)) := by
    let term (p : FinPlace k × ℕ) : ℂ :=
      (a p.1) ^ (p.2 + 1) * (Real.log p.1.q : ℂ) * ((p.1.q ^ (p.2 + 1) : ℕ) : ℂ) ^ (-s)
    have h_norm_term (p : FinPlace k × ℕ) :
        ‖term p‖ ≤ Real.log p.1.q * ((p.1.q : ℝ) ^ (-s.re)) ^ (p.2 + 1) := by
      have hq_nat_pos : 0 < p.1.q := zero_lt_one.trans p.1.one_lt_q
      have hq_pos : (0 : ℝ) < p.1.q := mod_cast hq_nat_pos
      have hq_pow_nat_pos : 0 < p.1.q ^ (p.2 + 1) := pow_pos hq_nat_pos _
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (log_natCast_nonneg _),
        Complex.norm_natCast_cpow_of_pos hq_pow_nat_pos, neg_re, Nat.cast_pow,
        ← Real.rpow_natCast_mul hq_pos.le, mul_comm (↑(p.2 + 1) : ℝ),
        Real.rpow_mul_natCast hq_pos.le]
      calc ‖a p.1‖ ^ (p.2 + 1) * Real.log p.1.q * ((p.1.q : ℝ) ^ (-s.re)) ^ (p.2 + 1)
          ≤ 1 ^ (p.2 + 1) * Real.log p.1.q * ((p.1.q : ℝ) ^ (-s.re)) ^ (p.2 + 1) := by
            gcongr; exact ha p.1
        _ = Real.log p.1.q * ((p.1.q : ℝ) ^ (-s.re)) ^ (p.2 + 1) := by simp
    refine Summable.of_norm ?_
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun v ↦ (h_geom v).summable.norm, ?_⟩
    set ε : ℝ := (s.re - 1) / 2 with hε_def
    have hε_pos : 0 < ε := by rw [hε_def]; linarith
    have h_gt : 1 < s.re - ε := by rw [hε_def]; linarith
    have h_dom : Summable fun v : FinPlace k ↦ (2 / ε) * (v.q : ℝ) ^ (-(s.re - ε)) :=
      ((summable_absNorm_rpow h_gt).comp_injective
        IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).mul_left _
    refine h_dom.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun v ↦ ?_
    have hq_pos : (0 : ℝ) < v.q := zero_lt_one.trans (mod_cast v.one_lt_q)
    have h_r_lt : (v.q : ℝ) ^ (-s.re) < 1 := by
      calc (v.q : ℝ) ^ (-s.re) ≤ (v.q : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (mod_cast v.one_lt_q.le) (by linarith)
        _ = (v.q : ℝ)⁻¹ := Real.rpow_neg_one _
        _ < 1 := inv_lt_one_of_one_lt₀ (mod_cast v.one_lt_q)
    have h_r_le_half : (v.q : ℝ) ^ (-s.re) ≤ 1 / 2 := by
      calc (v.q : ℝ) ^ (-s.re) ≤ (v.q : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (mod_cast v.one_lt_q.le) (by linarith)
        _ = (v.q : ℝ)⁻¹ := Real.rpow_neg_one _
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos (mod_cast v.one_lt_q)
    have h_geom_r :
        HasSum (fun j : ℕ ↦ Real.log v.q * ((v.q : ℝ) ^ (-s.re)) ^ (j + 1))
          (Real.log v.q * (v.q : ℝ) ^ (-s.re) / (1 - (v.q : ℝ) ^ (-s.re))) := by
      have h1 := (hasSum_geometric_of_lt_one (by positivity) h_r_lt).mul_left
        (Real.log v.q * (v.q : ℝ) ^ (-s.re))
      rw [← div_eq_mul_inv] at h1
      exact h1.congr_fun fun j ↦ by rw [_root_.pow_succ']; ring
    have h_tsum_le : ∑' j : ℕ, ‖term (v, j)‖ ≤
        Real.log v.q * (v.q : ℝ) ^ (-s.re) / (1 - (v.q : ℝ) ^ (-s.re)) :=
      (Summable.tsum_le_tsum (fun j ↦ h_norm_term (v, j)) (h_geom v).summable.norm h_geom_r.summable).trans_eq
        h_geom_r.tsum_eq
    have h_log_le : Real.log v.q ≤ (v.q : ℝ) ^ ε / ε := by
      have h1 : ε * Real.log v.q ≤ Real.exp (ε * Real.log v.q) :=
        (lt_add_one _).le.trans (Real.add_one_le_exp _)
      rw [mul_comm, ← Real.rpow_def_of_pos hq_pos] at h1
      exact (le_div_iff₀ hε_pos).2 h1
    calc ∑' j : ℕ, ‖term (v, j)‖
        ≤ Real.log v.q * (v.q : ℝ) ^ (-s.re) / (1 - (v.q : ℝ) ^ (-s.re)) := h_tsum_le
      _ ≤ ((v.q : ℝ) ^ ε / ε) * (v.q : ℝ) ^ (-s.re) / (1 / 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right h_log_le (by positivity)) (by positivity) (by linarith)
      _ = (2 / ε) * ((v.q : ℝ) ^ ε * (v.q : ℝ) ^ (-s.re)) := by ring
      _ = (2 / ε) * (v.q : ℝ) ^ (-(s.re - ε)) := by
          rw [← Real.rpow_add hq_pos]
          ring_nf
  have h_eq : ∑' p : FinPlace k × ℕ,
      (a p.1) ^ (p.2 + 1) * (Real.log p.1.q : ℂ) * ((p.1.q ^ (p.2 + 1) : ℕ) : ℂ) ^ (-s) = -g s := by
    rw [h_summable_prod.tsum_prod]
    simp only [g, neg_neg]
    exact tsum_congr fun v ↦ (h_geom v).tsum_eq
  convert (h_eq ▸ h_summable_prod.hasSum) using 1
  rw [h_logDeriv]
  ring

/-- **Complex Euler product on `Re s > 1` for ANY narrow ray-class character `χ`:**
directly from `IsEntireRayHeckeL k χ L` and `∀ I, ‖χ I‖ ≤ 1`,
`L s = (if χ.IsPrincipal then s - 1 else 1) * exp (-∑_v log (1 - χ(v) v.q^{-s}))`. -/
lemma IsEntireRayHeckeL.eq_exp_neg_tsum_log
    {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    {χ : DedekindZetaZeroFree.RayClassCharacter k m} (hχ : ∀ I : Ideal (𝓞 k), ‖χ I‖ ≤ 1)
    {L : ℂ → ℂ} (hL : IsEntireRayHeckeL k χ L) {s : ℂ} (hs : 1 < s.re) :
    L s = (if χ.IsPrincipal then s - 1 else 1) *
      Complex.exp (-∑' v : FinPlace k, Complex.log (1 + -(χ v.asIdeal * (v.q : ℂ) ^ (-s)))) := by
  let χI : Ideal (𝓞 k) →* ℂ :=
    { toFun := χ
      map_one' := by rw [Ideal.one_eq_top]; exact χ.map_top'
      map_mul' := χ.map_mul' }
  have hL_eq : ∀ z : ℂ, 1 < z.re →
      L z = (if χ.IsPrincipal then z - 1 else 1) *
        ∑' I : {I : Ideal (𝓞 k) // I ≠ ⊥}, χI I.1 * (I.1.absNorm : ℂ) ^ (-z) := fun z hz ↦ by
    rw [hL.2 z hz, tsum_rayClassChar_eq_tsum_ne_bot]
    rfl
  exact eq_exp_neg_tsum_log_of_mulHom (χI := χI) hχ hL.1 hL_eq hs

/-- **Complex Euler product on `Re s > 1` for `normRayClassChar k χ`:** specialisation of
`IsEntireRayHeckeL.eq_exp_neg_tsum_log`. -/
lemma IsEntireRayHeckeL.eq_exp_neg_tsum_log_norm
    {k : Type} [Field k] [NumberField k] {q : ℕ}
    {χ : DirichletCharacter ℂ q} {L : ℂ → ℂ} (hL : IsEntireRayHeckeL k (normRayClassChar k χ) L)
    {s : ℂ} (hs : 1 < s.re) :
    L s = (if (normRayClassChar k χ).IsPrincipal then s - 1 else 1) *
      Complex.exp (-∑' v : FinPlace k, Complex.log (1 + -(χ v.q * (v.q : ℂ) ^ (-s)))) := by
  have hχ : ∀ I : Ideal (𝓞 k), ‖normRayClassChar k χ I‖ ≤ 1 := fun I ↦ by
    rw [normRayClassChar_apply]; split_ifs <;> [simp; exact χ.norm_le_one _]
  rw [hL.eq_exp_neg_tsum_log hχ hs]
  congr 3
  refine tsum_congr fun v ↦ ?_
  rw [normRayClassChar_apply, ite_eq_right v.ne_bot]

/-- **Euler product and logarithmic derivative on `Re s > 1` for ANY narrow ray-class character `χ`:**
directly from `IsEntireRayHeckeL k χ L` and `∀ I, ‖χ I‖ ≤ 1`,
`LSeriesHasSum (vonMangoldtRay k χ) s (1_{principal}/(s - 1) - logDeriv L s)`. -/
lemma IsEntireRayHeckeL.LSeriesHasSum_vonMangoldtRay
    {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    {χ : DedekindZetaZeroFree.RayClassCharacter k m} (hχ : ∀ I : Ideal (𝓞 k), ‖χ I‖ ≤ 1)
    {L : ℂ → ℂ} (hL : IsEntireRayHeckeL k χ L) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (vonMangoldtRay k χ) s
      ((if χ.IsPrincipal then 1 else 0) / (s - 1) - logDeriv L s) := by
  let χI : Ideal (𝓞 k) →* ℂ :=
    { toFun := χ
      map_one' := by rw [Ideal.one_eq_top]; exact χ.map_top'
      map_mul' := χ.map_mul' }
  have hL_eq : ∀ z : ℂ, 1 < z.re →
      L z = (if χ.IsPrincipal then z - 1 else 1) *
        ∑' I : {I : Ideal (𝓞 k) // I ≠ ⊥}, χI I.1 * (I.1.absNorm : ℂ) ^ (-z) := fun z hz ↦ by
    rw [hL.2 z hz, tsum_rayClassChar_eq_tsum_ne_bot]
    rfl
  have h_sum_prod :
      HasSum (fun p : FinPlace k × ℕ ↦
          (χ p.1.asIdeal) ^ (p.2 + 1) * (Real.log p.1.q : ℂ) * ((p.1.q ^ (p.2 + 1) : ℕ) : ℂ) ^ (-s))
        ((if χ.IsPrincipal then 1 else 0) / (s - 1) - logDeriv L s) :=
    hasSum_prod_logDeriv_of_mulHom (χI := χI) hχ hL.1 hL_eq hs
  have h_fiber := h_sum_prod.tsum_fiberwise (fun p : FinPlace k × ℕ ↦ p.1.q ^ (p.2 + 1))
  have h_fiber_eq (n : ℕ) :
      ∑' p : {p : FinPlace k × ℕ // p.1.q ^ (p.2 + 1) = n},
          (χ p.1.1.asIdeal) ^ (p.1.2 + 1) * (Real.log p.1.1.q : ℂ) *
            ((p.1.1.q ^ (p.1.2 + 1) : ℕ) : ℂ) ^ (-s) =
        LSeries.term (vonMangoldtRay k χ) s n := by
    by_cases hn0 : n = 0
    · subst hn0
      rw [LSeries.term_zero]
      have : IsEmpty {p : FinPlace k × ℕ // p.1.q ^ (p.2 + 1) = 0} :=
        ⟨fun ⟨⟨v, j⟩, hvj⟩ ↦ pow_ne_zero (j + 1) (zero_lt_one.trans v.one_lt_q).ne' hvj⟩
      exact tsum_empty
    · rw [LSeries.term_of_ne_zero hn0, vonMangoldtRay, ite_eq_right hn0, Finset.sum_div]
      have h_factor (p : {p : FinPlace k × ℕ // p.1.q ^ (p.2 + 1) = n}) :
          (χ p.1.1.asIdeal) ^ (p.1.2 + 1) * (Real.log p.1.1.q : ℂ) *
              ((p.1.1.q ^ (p.1.2 + 1) : ℕ) : ℂ) ^ (-s) =
            (χ p.1.1.asIdeal) ^ (Nat.log p.1.1.q n) * (Real.log p.1.1.q : ℂ) / (n : ℂ) ^ s := by
        have hlog : Nat.log p.1.1.q n = p.1.2 + 1 := by
          obtain ⟨⟨v, j⟩, hvj⟩ := p
          dsimp only at hvj ⊢
          rw [← hvj, Nat.log_pow v.one_lt_q]
        rw [hlog, p.2, cpow_neg, div_eq_mul_inv]
      simp_rw [h_factor]
      let T : Finset (FinPlace k) :=
        (finPlacesAbove k n.minFac).filter fun v ↦ ∃ j : ℕ, j ≠ 0 ∧ v.q ^ j = n
      let h_eqv : {p : FinPlace k × ℕ // p.1.q ^ (p.2 + 1) = n} ≃ {v : FinPlace k // v ∈ T} :=
        { toFun p := ⟨p.1.1, by
            have hn1 : n ≠ 1 := by
              intro h1
              have hgt : 1 < p.1.1.q ^ (p.1.2 + 1) := one_lt_pow₀ p.1.1.one_lt_q (Nat.succ_ne_zero _)
              omega
            have hp : n.minFac.Prime := Nat.minFac_prime hn1
            have h_dvd_q : n.minFac ∣ p.1.1.q := by
              have h1 : n.minFac ∣ p.1.1.q ^ (p.1.2 + 1) := p.2.symm ▸ Nat.minFac_dvd n
              exact hp.dvd_of_dvd_pow h1
            have h_mem : (n.minFac : 𝓞 k) ∈ p.1.1.asIdeal := by
              have h_abs : Ideal.absNorm (p.1.1.asIdeal.under ℤ) = p.1.1.q.minFac := by
                have h_under_prime := Nat.absNorm_under_prime p.1.1.asIdeal
                have h_pow : Ideal.absNorm (p.1.1.asIdeal.under ℤ) ^ p.1.1.asIdeal.inertiaDeg ℤ =
                    p.1.1.q :=
                  (p.1.1.asIdeal.under ℤ).absNorm_pow_inertiaDeg p.1.1.asIdeal
                rw [← h_pow, h_under_prime.pow_minFac (p.1.1.asIdeal.inertiaDeg_pos ℤ).ne']
              have h_min_eq : p.1.1.q.minFac = n.minFac := by
                have h_le1 : p.1.1.q.minFac ≤ n.minFac := Nat.minFac_le_of_dvd hp.two_le h_dvd_q
                have h_dvd_n : p.1.1.q.minFac ∣ n :=
                  ((Nat.minFac_dvd _).trans (dvd_pow_self _ (Nat.succ_ne_zero _))).trans
                    (dvd_of_eq p.2)
                have h_le2 : n.minFac ≤ p.1.1.q.minFac :=
                  Nat.minFac_le_of_dvd (Nat.minFac_prime p.1.1.one_lt_q.ne').two_le h_dvd_n
                omega
              have h_mem_under : (n.minFac : ℤ) ∈ p.1.1.asIdeal.under ℤ := by
                have h_eq_span : p.1.1.asIdeal.under ℤ = Ideal.span {(n.minFac : ℤ)} := by
                  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (p.1.1.asIdeal.under ℤ)
                  have ha_abs : a.natAbs = n.minFac := by
                    have h_n := congrArg Ideal.absNorm ha
                    rw [h_abs, h_min_eq, Ideal.absNorm_span_singleton, Algebra.norm_self] at h_n
                    simpa using h_n.symm
                  rw [ha, Ideal.span_singleton_eq_span_singleton, ← ha_abs]
                  exact Int.associated_natAbs a
                rw [h_eq_span]
                exact Ideal.subset_span rfl
              simpa [Ideal.mem_under] using h_mem_under
            exact Finset.mem_filter.2 ⟨(mem_finPlacesAbove_iff hp).2 h_mem,
              ⟨p.1.2 + 1, Nat.succ_ne_zero _, p.2⟩⟩⟩
          invFun v :=
            have hex : ∃ j : ℕ, j ≠ 0 ∧ v.1.q ^ j = n := (Finset.mem_filter.1 v.2).2
            ⟨(v.1, hex.choose - 1), by
              have h1 := hex.choose_spec.1
              have h2 := hex.choose_spec.2
              rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h1)]⟩
          left_inv p := by
            apply Subtype.ext
            apply Prod.ext
            · rfl
            · dsimp only
              have h_pow_eq : p.1.1.q ^ (Exists.choose
                  (⟨p.1.2 + 1, Nat.succ_ne_zero _, p.2⟩ : ∃ j, j ≠ 0 ∧ p.1.1.q ^ j = n)) =
                  p.1.1.q ^ (p.1.2 + 1) :=
                (Exists.choose_spec
                  (⟨p.1.2 + 1, Nat.succ_ne_zero _, p.2⟩ : ∃ j, j ≠ 0 ∧ p.1.1.q ^ j = n)).2.trans
                  p.2.symm
              have h_eq := Nat.pow_right_injective p.1.1.one_lt_q h_pow_eq
              omega
          right_inv v := Subtype.ext rfl }
      have h_tsum_eq :
          (∑' p : {p : FinPlace k × ℕ // p.1.q ^ (p.2 + 1) = n},
              (χ p.1.1.asIdeal) ^ (Nat.log p.1.1.q n) * (Real.log p.1.1.q : ℂ) / (n : ℂ) ^ s) =
            ∑' v : {v : FinPlace k // v ∈ T},
              (χ v.1.asIdeal) ^ (Nat.log v.1.q n) * (Real.log v.1.q : ℂ) / (n : ℂ) ^ s :=
        Equiv.tsum_eq h_eqv
          (fun v : {v : FinPlace k // v ∈ T} ↦
            (χ v.1.asIdeal) ^ (Nat.log v.1.q n) * (Real.log v.1.q : ℂ) / (n : ℂ) ^ s)
      rw [h_tsum_eq, tsum_fintype,
        Finset.sum_coe_sort T (fun v : FinPlace k ↦
          (χ v.asIdeal) ^ (Nat.log v.q n) * (Real.log v.q : ℂ) / (n : ℂ) ^ s),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> simp
  rw [LSeriesHasSum]
  exact h_fiber.congr_fun fun n ↦ (h_fiber_eq n).symm

/-- **Euler product and logarithmic derivative on `Re s > 1` for `normRayClassChar k χ`:**
specialisation of `IsEntireRayHeckeL.LSeriesHasSum_vonMangoldtRay`. -/
lemma IsEntireRayHeckeL.LSeriesHasSum_mul_vonMangoldtK
    {k : Type} [Field k] [NumberField k] {q : ℕ}
    {χ : DirichletCharacter ℂ q} {L : ℂ → ℂ} (hL : IsEntireRayHeckeL k (normRayClassChar k χ) L)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ χ n * vonMangoldtK k n) s
      ((if (normRayClassChar k χ).IsPrincipal then 1 else 0) / (s - 1) - logDeriv L s) := by
  have hχ : ∀ I : Ideal (𝓞 k), ‖normRayClassChar k χ I‖ ≤ 1 := fun I ↦ by
    rw [normRayClassChar_apply]; split_ifs <;> [simp; exact χ.norm_le_one _]
  exact (hL.LSeriesHasSum_vonMangoldtRay hχ hs).congr_fun fun n ↦
    (LSeries.term_congr fun {m} _ ↦ (vonMangoldtRay_normRayClassChar k χ m).symm) s n

end EntireNormHeckeL

/-! ### Classical analytic inputs for norm-composed Hecke L-functions (Hecke 1920, Neukirch 1999) -/

open scoped Classical in
/-- Unconditional entire continuation `IsEntireRayHeckeL` of `entireRayHeckeL k (normRayClassChar k χ)`
for every number field `k` and every Dirichlet character `χ`. -/
lemma isEntireRayHeckeL_normRayClassChar (k : Type) [Field k] [NumberField k]
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    IsEntireRayHeckeL k (normRayClassChar k χ) (entireRayHeckeL k (normRayClassChar k χ)) := by
  have hm : Ideal.span {(q : 𝓞 k)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 (NeZero.ne q))
  obtain ⟨L, hL_ent, -⟩ := exists_entire_rayHeckeL_ne_zero_of_re_gt k hm (normRayClassChar k χ)
  rwa [entireRayHeckeL_eq_of_isEntireRayHeckeL hL_ent]

open scoped Classical in
/-- Logarithmic-derivative Dirichlet series of `entireRayHeckeL k (normRayClassChar k χ)` on
`Re s > 1`, derived directly from `isEntireRayHeckeL_normRayClassChar`. -/
lemma LSeriesHasSum_mul_vonMangoldtK (k : Type) [Field k] [NumberField k]
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ χ n * vonMangoldtK k n) s
      ((if (normRayClassChar k χ).IsPrincipal then 1 else 0) / (s - 1) -
        logDeriv (entireRayHeckeL k (normRayClassChar k χ)) s) :=
  (isEntireRayHeckeL_normRayClassChar k χ).LSeriesHasSum_mul_vonMangoldtK hs

/-- **Half-plane nonvanishing (`Re s > 31 / 32`, including at `s = 1`) for every number field
`k` and every Dirichlet character `χ`**, directly from `DedekindZetaZeroFree.heckeL_ne_zero`
and `NumberField.dedekindZeta_residue_ne_zero` (`Lib/Analytic/HeckeHalfPlane.lean`). -/
theorem entireNormHeckeL_ne_zero_of_re_gt (k : Type) [Field k] [NumberField k]
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 31 / 32 < s.re) :
    entireRayHeckeL k (normRayClassChar k χ) s ≠ 0 := by
  have hm : Ideal.span {(q : 𝓞 k)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.2 (NeZero.ne q)
  exact entireRayHeckeL_ne_zero_of_re_gt k hm (normRayClassChar k χ) hs

/-! ### Exact Dirichlet factorization of `New.entireRayHeckeL` over abelian number fields -/

section AbelianFactorization

open scoped Classical

private lemma exists_cycloGalGroup_le_ker_qzChar (χ : QZChar Gal(Ω/ℚ)) :
    ∃ (N : ℕ) (_ : NeZero N), cycloGalGroup N ≤ QZChar.ker χ := by
  let R_set : Set (FinPlace ℚ) :=
    {v : FinPlace ℚ | ∀ A : ClosurePlace, IsPlaceOver A v → inertiaGroup Gal(Ω/ℚ) A ≤ QZChar.ker χ}ᶜ
  have hR_fin : R_set.Finite := finite_ramified (QZChar.isOpen_ker χ)
  let R : Finset (FinPlace ℚ) := hR_fin.toFinset
  have h_local_exp (v : FinPlace ℚ) :
      ∃ e : ℕ, 0 < e ∧ ∀ a : (LocField v)ˣ,
        Valued.v (a.val - 1) ≤ WithZero.exp (-(e : ℤ)) →
          QZChar.abelianLift χ (artinAt Gal(Ω/ℚ) v a) = 1 := by
    have hker_open : IsOpen ((((QZChar.abelianLift χ).comp (artinAt Gal(Ω/ℚ) v)).ker) : Set (LocField v)ˣ) := by
      have h_cont : Continuous ((QZChar.abelianLift χ).comp (artinAt Gal(Ω/ℚ) v)) :=
        (QZChar.continuous_abelianLift χ).comp (continuous_hom_locField_units _)
      exact (isOpen_discrete ({1} : Set (Multiplicative QZ))).preimage h_cont
    have h_nhds : (((QZChar.abelianLift χ).comp (artinAt Gal(Ω/ℚ) v)).ker : Set (LocField v)ˣ) ∈
        𝓝 (1 : (LocField v)ˣ) := hker_open.mem_nhds (one_mem _)
    rw [Units.isInducing_embedProduct.nhds_eq_comap, Filter.mem_comap] at h_nhds
    obtain ⟨U, hU_nhds, hU_sub⟩ := h_nhds
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hU_nhds
    obtain ⟨U₁, hU₁, U₂, hU₂, hU_prod⟩ := hU_nhds
    have h_basis (W : Set (LocField v)) (hW : W ∈ 𝓝 (1 : LocField v)) :
        ∃ n : ℕ, ∀ x : LocField v, Valued.v (x - 1) ≤ WithZero.exp (-(n : ℤ)) → x ∈ W := by
      have h0 : (fun y : LocField v ↦ y + 1) ⁻¹' W ∈ 𝓝 (0 : LocField v) :=
        (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hW)
      obtain ⟨γ, -, hγ⟩ := (Valued.hasBasis_nhds_zero (LocField v) _).mem_iff.1 h0
      let γ₀ : WithZero (Multiplicative ℤ) := MonoidWithZeroHom.ValueGroup₀.embedding γ.val
      have hγ₀_ne : γ₀ ≠ 0 := by simp [γ₀]
      let n : ℕ := (-γ₀.log).toNat + 1
      refine ⟨n, fun x hx ↦ ?_⟩
      have h_lt : Valued.v (x - 1) < γ₀ := by
        refine hx.trans_lt ?_
        rw [← WithZero.exp_log hγ₀_ne, WithZero.exp_lt_exp]
        omega
      have h_lt_r : Valued.v.restrict (x - 1) < (γ : _) :=
        Valued.v.restrict_lt_iff_lt_embedding.2 h_lt
      have hmem : x - 1 ∈ (fun y : LocField v ↦ y + 1) ⁻¹' W := hγ h_lt_r
      simpa using hmem
    obtain ⟨n₁, hn₁⟩ := h_basis U₁ hU₁
    obtain ⟨n₂, hn₂⟩ := h_basis (MulOpposite.op ⁻¹' U₂)
      (MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hU₂)
    refine ⟨max (max n₁ n₂) 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun a ha ↦ ?_⟩
    have ha_lt1 : Valued.v (a.val - 1) < 1 :=
      ha.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    have ha_val : Valued.v a.val = 1 := by
      have h1 : a.val = 1 + (a.val - 1) := by ring
      rw [h1, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
    have ha_inv_val : Valued.v a⁻¹.val = 1 := by
      have hmul : Valued.v a.val * Valued.v a⁻¹.val = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rwa [ha_val, one_mul] at hmul
    have ha_inv_sub : Valued.v (a⁻¹.val - 1) = Valued.v (a.val - 1) := by
      have heq : a⁻¹.val - 1 = -(a⁻¹.val * (a.val - 1)) := by
        rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; ring
      rw [heq, Valuation.map_neg, map_mul, ha_inv_val, one_mul]
    have h1 : a.val ∈ U₁ := hn₁ a.val (ha.trans (WithZero.exp_le_exp.2 (by omega)))
    have h2 : MulOpposite.op a⁻¹.val ∈ U₂ :=
      hn₂ a⁻¹.val (ha_inv_sub.le.trans (ha.trans (WithZero.exp_le_exp.2 (by omega))))
    exact hU_sub (hU_prod ⟨h1, h2⟩)
  choose e he_pos he_spec using h_local_exp
  let N : ℕ := ∏ v ∈ R, v.q ^ e v
  have hN_pos : 0 < N := Finset.prod_pos fun v _ ↦ pow_pos (zero_lt_one.trans v.one_lt_q) _
  have : NeZero N := ⟨hN_pos.ne'⟩
  refine ⟨N, inferInstance, fun g hg ↦ ?_⟩
  rw [QZChar.mem_ker_iff]
  let W : Set Gal(Ω/ℚ) := {h : Gal(Ω/ℚ) | χ.val h = χ.val g ∧ cyclotomicCharMod Ω N h = 1}
  have hW_ne : W.Nonempty := ⟨g, rfl, hg⟩
  have hW_open : IsOpen W := by
    change IsOpen ((χ.val ⁻¹' {χ.val g}) ∩ ((cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω N) ⁻¹' {1}))
    exact ((isOpen_discrete {χ.val g}).preimage χ.prop.1).inter
      (isOpen_ker_cyclotomicCharMod (Γ := Gal(Ω/ℚ)) (N := N)).out
  let S : Set (FinPlace ℚ) := (R : Set (FinPlace ℚ)) ∪ {v : FinPlace ℚ | (N : 𝓞 ℚ) ∈ v.asIdeal}
  have hS_fin : S.Finite := by
    refine R.finite_toSet.union ?_
    have hN_ne : (N : 𝓞 ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
    have h_sub : {v : FinPlace ℚ | (N : 𝓞 ℚ) ∈ v.asIdeal} ⊆
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(N : 𝓞 ℚ)})).toFinset.preimage
          IsDedekindDomain.HeightOneSpectrum.asIdeal
          (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn) := by
      intro v hv
      rw [Finset.mem_coe, Finset.mem_preimage, Multiset.mem_toFinset]
      have hdvd : v.asIdeal ∣ Ideal.span {(N : 𝓞 ℚ)} := Ideal.dvd_span_singleton.2 hv
      have hv_prim : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
      obtain ⟨P, hP_mem, hP_ass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
        (Ideal.span_singleton_eq_bot.not.2 hN_ne) hv_prim.irreducible hdvd
      rwa [associated_iff_eq.1 hP_ass]
    exact (Finset.finite_toSet _).subset h_sub
  obtain ⟨v, hv_notS, hv_prime, A, hAv, frob, hfrob_W, hfrob, -⟩ :=
    chebotarev (K := ℚ) hW_open hW_ne hS_fin
  set p : ℕ := v.q
  have hv_eq : v = ratPlace hv_prime := by
    have hp_mem : (p : 𝓞 ℚ) ∈ v.asIdeal := v.asIdeal.absNorm_mem
    have h_dvd : v.asIdeal ∣ (ratPlace hv_prime).asIdeal := Ideal.dvd_span_singleton.2 hp_mem
    exact v.ext ((prime_dvd_prime_iff_eq v.prime (ratPlace hv_prime).prime).1 h_dvd)
  have hv_notR : v ∉ R := fun h ↦ hv_notS (Or.inl h)
  have hN_not_v : (N : 𝓞 ℚ) ∉ v.asIdeal := fun h ↦ hv_notS (Or.inr h)
  have hAN : A N = 1 := by
    have hle : A N ≤ 1 := (A.valuation_le_one_iff _).2 (natCast_mem A N)
    have hnotlt : ¬A N < 1 := fun hlt ↦ hN_not_v (hAv.valuation_natCast_lt_one_iff.1 hlt)
    exact le_antisymm hle (not_lt.1 hnotlt)
  have hp_mod : (p : ZMod N) = 1 := by
    have h1 := hfrob.cyclotomicCharMod_eq hAN
    rw [hfrob_W.2] at h1
    exact h1.symm
  have hN_dvd : N ∣ p - 1 := by
    have hmod : p ≡ 1 [MOD N] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using hp_mod
    have hp1 : 1 ≤ p := hv_prime.one_lt.le
    exact (Nat.modEq_iff_dvd' hp1).1 hmod.symm
  let pU : ℚˣ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.2 hv_prime.ne_zero)
  have hpU_pos : IsTotallyPositive (pU : ℚ) := fun σ ↦ by
    change 0 < σ (p : ℚ)
    rw [map_natCast]
    exact Nat.cast_pos.2 hv_prime.pos
  have h_art : QZChar.abelianLift χ (artinMap Gal(Ω/ℚ) (principalIdele pU)) = 1 := by
    rw [artinMap_principalIdele_eq_one_of_isTotallyPositive hpU_pos, map_one]
  rw [abelianLift_artinMap_eq_finprod] at h_art
  have h_other (w : FinPlace ℚ) (hw : w ≠ v) :
      QZChar.abelianLift χ (artinAt Gal(Ω/ℚ) w (ideleAt w (principalIdele pU))) = 1 := by
    by_cases hwR : w ∈ R
    · refine he_spec w _ ?_
      have h_sub_val : Valued.v ((ideleAt w (principalIdele pU)).val - 1) =
          w.valuation ℚ ((p - 1 : ℕ) : ℚ) := by
        have h_eq_alg : (ideleAt w (principalIdele pU)).val - 1 =
            evalAt w (algebraMap ℚ (𝔸f ℚ) ((p - 1 : ℕ) : ℚ)) := by
          rw [Nat.cast_sub hv_prime.one_lt.le, Nat.cast_one, map_sub, map_one, map_sub, map_one]
          rfl
        rw [h_eq_alg]
        exact v_algebraMap_eq_valuation ((p - 1 : ℕ) : ℚ)
      rw [h_sub_val]
      have hwq_dvd : w.q ^ e w ∣ p - 1 :=
        (Finset.dvd_prod_of_mem (fun u : FinPlace ℚ ↦ u.q ^ e u) hwR).trans hN_dvd
      have hw_mem : (w.q : 𝓞 ℚ) ∈ w.asIdeal := w.asIdeal.absNorm_mem
      have h_pow_mem : ((p - 1 : ℕ) : 𝓞 ℚ) ∈ w.asIdeal ^ e w := by
        obtain ⟨m, hm⟩ := hwq_dvd
        have hcast : ((p - 1 : ℕ) : 𝓞 ℚ) = (w.q : 𝓞 ℚ) ^ e w * (m : 𝓞 ℚ) := by exact_mod_cast hm
        rw [hcast]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hw_mem (e w))
      change w.valuation ℚ (algebraMap (𝓞 ℚ) ℚ ((p - 1 : ℕ) : 𝓞 ℚ)) ≤ WithZero.exp (-(e w : ℤ))
      rw [w.valuation_of_algebraMap, w.intValuation_le_pow_iff_mem]
      exact h_pow_mem
    · have hw_unr : inertiaGroup Gal(Ω/ℚ) (placeOver w) ≤ QZChar.ker χ := by
        have : w ∉ R_set := fun h ↦ hwR (hR_fin.mem_toFinset.2 h)
        exact not_not.1 this (placeOver w) w.isPlaceOver_placeOver
      refine (w.isPlaceOver_placeOver.artinAt_units_trivial_iff_inertiaGroup_le χ).2 hw_unr _ ?_
      have h_val : Valued.v (ideleAt w (principalIdele pU)).val = w.valuation ℚ (p : ℚ) :=
        v_algebraMap_eq_valuation (pU : ℚ)
      rw [h_val]
      exact valuation_eq_one_of_ne_ratPlace hv_prime (hv_eq ▸ hw)
  rw [finprod_eq_single _ v h_other] at h_art
  have hv_unr : inertiaGroup Gal(Ω/ℚ) A ≤ QZChar.ker χ := by
    have : v ∉ R_set := fun h ↦ hv_notR (hR_fin.mem_toFinset.2 h)
    exact not_not.1 this A hAv
  rw [hAv.abelianLift_artinAt_of_inertiaGroup_le_ker χ hv_unr hfrob pU] at h_art
  have hv_val : v.valuation ℚ (pU : ℚ) = WithZero.exp (-1 : ℤ) := by
    change v.valuation ℚ (p : ℚ) = WithZero.exp (-1 : ℤ)
    rw [hv_eq]
    exact valuation_ratPlace hv_prime
  rw [hv_val, WithZero.log_exp] at h_art
  have hfrob_zero : χ.val frob = 0 := by
    simpa [ofAdd_eq_one] using h_art
  exact hfrob_W.1.symm.trans hfrob_zero

/-- **Global Kronecker–Weber Theorem (`New.abelianSubfield_eq_top_of_isAbelian`):**
every finite abelian Galois extension `k / ℚ` embeds into a cyclotomic field (`abelianSubfield k = ⊤`).
Proved directly from `New.chebotarev`, `New.artinMap_principalIdele_eq_one_of_isTotallyPositive`,
and `New.QZ.eq_zero_of_forall_hom_eq_zero`. -/
theorem abelianSubfield_eq_top_of_isAbelian
    (k : Type) [Field k] [NumberField k] [IsGalois ℚ k] [IsMulCommutative (k ≃ₐ[ℚ] k)] :
    abelianSubfield k = ⊤ := by
  let ι₀ : k →ₐ[ℚ] Ω := (Ω.fieldEmb k).toRatAlgHom
  let E' : IntermediateField ℚ Ω := ι₀.fieldRange
  let eEquiv : k ≃ₐ[ℚ] E' := AlgEquiv.ofInjectiveField ι₀
  have : FiniteDimensional ℚ E' := eEquiv.toLinearEquiv.finiteDimensional
  have : Normal ℚ E' := Normal.of_algEquiv eEquiv
  let U : Subgroup Gal(Ω/ℚ) := _root_.fixingSubgroup Gal(Ω/ℚ) (E' : Set Ω)
  have hU_open : U.IsOpen := E'.fixingSubgroup_isOpen
  have : Fact U.IsOpen := ⟨hU_open⟩
  let restrictHom : Gal(Ω/ℚ) →* (E' ≃ₐ[ℚ] E') := AlgEquiv.restrictNormalHom E'
  have h_ker : restrictHom.ker = U := by
    ext g
    rw [MonoidHom.mem_ker, _root_.mem_fixingSubgroup_iff]
    constructor
    · rintro hg _ ⟨x, rfl⟩
      have h1 := AlgEquiv.congr_fun hg ⟨ι₀ x, ⟨x, rfl⟩⟩
      simpa [restrictHom, AlgEquiv.restrictNormalHom_apply] using congrArg Subtype.val h1
    · intro hg
      ext y
      simpa [restrictHom, AlgEquiv.restrictNormalHom_apply] using hg y.1 y.2
  have hU_normal : U.Normal := h_ker ▸ restrictHom.normal_ker
  let Q := Gal(Ω/ℚ) ⧸ U
  have h_surj : Function.Surjective restrictHom := AlgEquiv.restrictNormalHom_surjective Ω
  let eQ : Q ≃* (E' ≃ₐ[ℚ] E') :=
    (QuotientGroup.quotientMulEquivOfEq h_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective restrictHom h_surj)
  let eAut : (E' ≃ₐ[ℚ] E') ≃* (k ≃ₐ[ℚ] k) :=
    { toFun := fun σ ↦ (eEquiv.trans σ).trans eEquiv.symm
      invFun := fun τ ↦ (eEquiv.symm.trans τ).trans eEquiv
      left_inv := fun σ ↦ by ext x; simp
      right_inv := fun τ ↦ by ext x; simp
      map_mul' := fun σ₁ σ₂ ↦ by ext x; simp }
  let eQk : Q ≃* (k ≃ₐ[ℚ] k) := eQ.trans eAut
  have hQ_comm : ∀ a b : Q, a * b = b * a := fun a b ↦
    eQk.injective (by rw [map_mul, map_mul]; exact IsMulCommutative.is_comm.comm (eQk a) (eQk b))
  let : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hQ_comm }
  have : Fintype Q := Fintype.ofEquiv (k ≃ₐ[ℚ] k) eQk.symm
  have h_sep (q : Q) (hq : q ≠ 1) :
      ∃ χ : QZChar Gal(Ω/ℚ), U ≤ QZChar.ker χ ∧ ∀ g : Gal(Ω/ℚ), QuotientGroup.mk g = q → χ.val g ≠ 0 := by
    have hex : ∃ u : Additive Q →+ QZ, u (Additive.ofMul q) ≠ 0 := by
      by_contra! hall
      exact hq (Additive.ofMul.injective (QZ.eq_zero_of_forall_hom_eq_zero hall))
    obtain ⟨u, hu⟩ := hex
    let f : Gal(Ω/ℚ) → QZ := fun g ↦ u (Additive.ofMul (QuotientGroup.mk g : Q))
    have hf_cont : Continuous f := by
      rw [continuous_discrete_rng]
      intro y
      have h_union : f ⁻¹' {y} = ⋃ (g : Gal(Ω/ℚ)) (_ : f g = y), (fun h ↦ g * h) '' (U : Set Gal(Ω/ℚ)) := by
        ext h
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_image,
          SetLike.mem_coe]
        constructor
        · intro hh
          exact ⟨h, hh, 1, U.one_mem, mul_one h⟩
        · rintro ⟨g, hg, x, hx, rfl⟩
          have hq_eq : (QuotientGroup.mk (g * x) : Q) = QuotientGroup.mk g := by
            rw [QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
            exact U.inv_mem hx
          simpa [f, hq_eq] using hg
      rw [h_union]
      exact isOpen_iUnion fun g ↦ isOpen_iUnion fun _ ↦ (Homeomorph.mulLeft g).isOpenMap _ hU_open
    let χ : QZChar Gal(Ω/ℚ) := ⟨f, hf_cont, fun g₁ g₂ ↦ by
      change u (Additive.ofMul (QuotientGroup.mk (g₁ * g₂) : Q)) =
        u (Additive.ofMul (QuotientGroup.mk g₁ : Q)) + u (Additive.ofMul (QuotientGroup.mk g₂ : Q))
      rw [QuotientGroup.mk_mul, ofMul_mul, map_add]⟩
    refine ⟨χ, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
    · rw [QZChar.mem_ker_iff]
      change u (Additive.ofMul (QuotientGroup.mk g : Q)) = 0
      rw [(QuotientGroup.eq_one_iff g).2 hg, ofMul_one, _root_.map_zero]
    · change u (Additive.ofMul (QuotientGroup.mk g : Q)) ≠ 0
      rwa [hg]
  have h_each (q : {q : Q // q ≠ 1}) :
      ∃ N : ℕ, 0 < N ∧ ∀ (_ : NeZero N), ∀ g ∈ cycloGalGroup N, (QuotientGroup.mk g : Q) ≠ q.1 := by
    obtain ⟨χ, -, hχ_ne⟩ := h_sep q.1 q.2
    obtain ⟨N, hN, hN_le⟩ := exists_cycloGalGroup_le_ker_qzChar χ
    refine ⟨N, NeZero.pos N, fun _ g hg hqg ↦ hχ_ne g hqg ((QZChar.mem_ker_iff χ).1 (hN_le hg))⟩
  choose N hN_pos hN_spec using h_each
  let M : ℕ := ∏ q : {q : Q // q ≠ 1}, N q
  have hM_pos : 0 < M := Finset.prod_pos fun q _ ↦ hN_pos q
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hM_le_U : cycloGalGroup M ≤ U := by
    intro g hg
    rw [← QuotientGroup.eq_one_iff]
    by_contra hne
    let q₀ : {q : Q // q ≠ 1} := ⟨QuotientGroup.mk g, hne⟩
    have : NeZero (N q₀) := ⟨(hN_pos q₀).ne'⟩
    have hgM : cyclotomicCharMod Ω M g = 1 := hg
    have hg_Nq : g ∈ cycloGalGroup (N q₀) := by
      change cyclotomicCharMod Ω (N q₀) g = 1
      ext
      simpa using cyclotomicCharMod_eq_of_dvd (a := 1)
        (Finset.dvd_prod_of_mem N (Finset.mem_univ q₀))
        (by simpa [M] using congrArg Units.val hgM)
    exact hN_spec q₀ inferInstance g hg_Nq rfl
  ext x
  simp only [IntermediateField.mem_top, iff_true]
  refine ⟨M, inferInstance, ?_⟩
  intro g
  have hgU : g.1 ∈ U := hM_le_U g.2
  exact (_root_.mem_fixingSubgroup_iff Gal(Ω/ℚ)).1 hgU (Ω.fieldEmb k x) ⟨x, rfl⟩

private lemma exists_monoidHom_ne_one_of_ne_one {Q : Type*} [CommGroup Q] [Fintype Q]
    {x : Q} (hx : x ≠ 1) : ∃ f : Q →* ℂˣ, f x ≠ 1 := by
  by_contra! h_all
  let Z : Subgroup Q := Subgroup.zpowers x
  have h_surj : Function.Surjective
      (fun g : Q ⧸ Z →* ℂˣ ↦ g.comp (QuotientGroup.mk' Z)) := fun f ↦
    ⟨QuotientGroup.lift Z f fun y hy ↦ by
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
      rw [MonoidHom.mem_ker, map_zpow, h_all f, one_zpow], by ext y; rfl⟩
  have h_card_le : Nat.card (Q →* ℂˣ) ≤ Nat.card (Q ⧸ Z →* ℂˣ) :=
    Nat.card_le_card_of_surjective _ h_surj
  rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity] at h_card_le
  have h_lag : Nat.card (Q ⧸ Z) * Nat.card Z = Nat.card Q :=
    Subgroup.card_mul_index Z |> fun h ↦ by rw [mul_comm, ← Subgroup.index_eq_card]; exact h
  have h_Z_gt : 1 < Nat.card Z := by
    have h_ne : (⟨1, Z.one_mem⟩ : Z) ≠ ⟨x, Subgroup.mem_zpowers x⟩ :=
      fun h ↦ hx (congrArg Subtype.val h).symm
    exact Nat.one_lt_iff_ne_zero_and_ne_one.2
      ⟨(Nat.card_pos (α := Z)).ne', fun h1 ↦ h_ne ((Nat.card_eq_one_iff_unique.1 h1).1.elim _ _)⟩
  have h_q_pos : 0 < Nat.card (Q ⧸ Z) := Nat.card_pos
  nlinarith

private lemma sum_monoidHom_units_complex {Q : Type*} [CommGroup Q] [Fintype Q] (x : Q) :
    ∑ f : Q →* ℂˣ, (f x : ℂ) = if x = 1 then (Fintype.card Q : ℂ) else 0 := by
  by_cases hx : x = 1
  · subst hx
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ↓reduceIte]
    rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,
      Nat.card_eq_fintype_card]
  · rw [ite_eq_right hx]
    obtain ⟨f₀, hf₀⟩ := exists_monoidHom_ne_one_of_ne_one hx
    have h_shift : (f₀ x : ℂ) * ∑ f : Q →* ℂˣ, (f x : ℂ) = ∑ f : Q →* ℂˣ, (f x : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_equiv (Equiv.mulLeft f₀) (fun _ ↦ by simp) fun f _ ↦ ?_
      simp [MonoidHom.mul_apply, Units.val_mul]
    have h_ne : (f₀ x : ℂ) - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ hf₀ (Units.ext h)
    have h_mul : ((f₀ x : ℂ) - 1) * ∑ f : Q →* ℂˣ, (f x : ℂ) = 0 := by
      rw [sub_mul, one_mul, h_shift, sub_self]
    exact (mul_eq_zero.1 h_mul).resolve_left h_ne

private lemma inertiaDeg_eq_orderOf_of_abelian {k : Type} [Field k] [NumberField k]
    (h_ab : abelianSubfield k = ⊤) {q : ℕ} [NeZero q] (hq_ab : abelianConductor k ∣ q)
    {p : ℕ} (hp : p.Prime) (hp_cop : q.Coprime p) {v : FinPlace k}
    (hv : v ∈ finPlacesAbove k p) :
    v.asIdeal.inertiaDeg ℤ =
      orderOf (QuotientGroup.mk (ZMod.unitOfCoprime p hp_cop.symm) :
        (ZMod q)ˣ ⧸ cycloSubgroup k q) := by
  let H : Subgroup (ZMod q)ˣ := cycloSubgroup k q
  let u_p : (ZMod q)ˣ := ZMod.unitOfCoprime p hp_cop.symm
  set f_p : ℕ := orderOf (QuotientGroup.mk u_p : (ZMod q)ˣ ⧸ H)
  have hmem : (p : 𝓞 k) ∈ v.asIdeal := (mem_finPlacesAbove_iff hp).1 hv
  have : Fact p.Prime := ⟨hp⟩
  have hvq : v.q = p ^ v.asIdeal.inertiaDeg ℤ := v.q_eq_pow_inertiaDeg hmem
  have h_cop_v : q.Coprime v.q := hvq ▸ hp_cop.pow_right _
  have h_dvd : f_p ∣ v.asIdeal.inertiaDeg ℤ := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have h_mem_H : u_p ^ v.asIdeal.inertiaDeg ℤ ∈ H := by
      have h_eq : u_p ^ v.asIdeal.inertiaDeg ℤ = ZMod.unitOfCoprime v.q h_cop_v.symm := by
        apply Units.ext
        simp [u_p, ZMod.coe_unitOfCoprime, hvq]
      rw [h_eq]
      exact natCast_mem_cycloSubgroup_of_finPlace v h_cop_v
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).2 h_mem_H
  have h_le₁ : f_p ≤ v.asIdeal.inertiaDeg ℤ :=
    Nat.le_of_dvd (v.asIdeal.inertiaDeg_pos ℤ) h_dvd
  -- Upper bound via Frobenius `frob ^ f_p ∈ U = fixingSubgroup Gal(Ω/ℚ) E'`.
  let ι₀ : k →ₐ[ℚ] Ω := (Ω.fieldEmb k).toRatAlgHom
  let E' : IntermediateField ℚ Ω := ι₀.fieldRange
  have : FiniteDimensional ℚ E' := (AlgEquiv.ofInjectiveField ι₀).toLinearEquiv.finiteDimensional
  let U : Subgroup Gal(Ω/ℚ) := _root_.fixingSubgroup Gal(Ω/ℚ) (E' : Set Ω)
  have : Fact U.IsOpen := ⟨E'.fixingSubgroup_isOpen⟩
  let L' : IntermediateField ℚ Ω := fixedFieldOf U
  have hL'_eq : L' = E' := fixedFieldOf_fixingSubgroup E'
  let eEquiv : k ≃ₐ[ℚ] L' :=
    (AlgEquiv.ofInjectiveField ι₀).trans (IntermediateField.equivOfEq hL'_eq.symm)
  have : FiniteDimensional ℚ L' := eEquiv.toLinearEquiv.finiteDimensional
  have : NumberField L' := {}
  let ringEquiv : 𝓞 k ≃+* 𝓞 L' := NumberField.RingOfIntegers.mapRingEquiv eEquiv.toRingEquiv
  let w'Ideal : Ideal (𝓞 L') := v.asIdeal.comap ringEquiv.symm.toRingHom
  have hw'_ne_bot : w'Ideal ≠ ⊥ := by
    intro h_bot
    apply v.ne_bot
    have h_eq : v.asIdeal = w'Ideal.comap ringEquiv.toRingHom := by ext y; simp [w'Ideal]
    rw [h_eq, h_bot]
    exact Ideal.comap_bot_of_injective ringEquiv.toRingHom ringEquiv.injective
  let w' : FinPlace L' := ⟨w'Ideal, Ideal.IsPrime.comap ringEquiv.symm.toRingHom, hw'_ne_bot⟩
  have hw'_map : v.asIdeal.map ringEquiv.toRingHom = w'.asIdeal := by
    ext y
    change y ∈ Ideal.map ringEquiv.toRingHom v.asIdeal ↔ ringEquiv.symm y ∈ v.asIdeal
    constructor
    · intro hy
      obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ ringEquiv.surjective).1 hy
      simpa using ha
    · intro hy
      exact (Ideal.mem_map_iff_of_surjective _ ringEquiv.surjective).2 ⟨ringEquiv.symm y, hy, by simp⟩
  have hq_w' : w'.q = v.q := by
    have h_card : Nat.card (𝓞 k ⧸ v.asIdeal) = Nat.card (𝓞 L' ⧸ w'.asIdeal) :=
      Nat.card_congr (Ideal.quotientEquiv v.asIdeal w'.asIdeal ringEquiv hw'_map.symm).toEquiv
    rw [FinPlace.q, FinPlace.q, Ideal.absNorm_apply, Ideal.absNorm_apply,
      Submodule.cardQuot_apply, Submodule.cardQuot_apply, h_card]
  have hp_mem_w' : (p : 𝓞 L') ∈ w'.asIdeal := by
    change ringEquiv.symm (p : 𝓞 L') ∈ v.asIdeal
    simpa using hmem
  let A : ClosurePlace := placeOver w'
  have hw' : IsPlaceOver A w' := w'.isPlaceOver_placeOver
  have hA_rat : IsPlaceOver A (ratPlace hp) :=
    isPlaceOver_ratPlace_of_valuation_lt_one hp (hw'.valuation_natCast_lt_one_iff.2 hp_mem_w')
  have hAq_le : A q ≤ 1 := (A.valuation_le_one_iff _).2 (natCast_mem A q)
  have hAq_not_lt : ¬A q < 1 := by
    intro h_lt
    have hq_mem : (q : 𝓞 ℚ) ∈ (ratPlace hp).asIdeal := hA_rat.valuation_natCast_lt_one_iff.1 h_lt
    have h_dvd : (ratPlace hp).q ∣ (Ideal.span {(q : 𝓞 ℚ)}).absNorm :=
      map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.2 hq_mem)
    have h_span : (Ideal.span {(q : 𝓞 ℚ)}).absNorm = q := by
      have h_eq : (q : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) (q : ℤ) := by simp
      rw [h_eq, Ideal.absNorm_span_singleton, Algebra.norm_algebraMap, RingOfIntegers.rank,
        Module.finrank_self]
      simp
    rw [q_ratPlace hp, h_span] at h_dvd
    exact hp.not_dvd_one (hp_cop.gcd_eq_one ▸ Nat.dvd_gcd h_dvd dvd_rfl)
  have hAq : A q = 1 := le_antisymm hAq_le (not_lt.1 hAq_not_lt)
  obtain ⟨frob, hfrob_raw⟩ : ∃ frob : Gal(Ω/ℚ), IsFrob A (ratPlace hp).q frob :=
    hA_rat.exists_isFrob (Γ := Gal(Ω/ℚ))
  have hfrob : IsFrob A p frob := by simpa [q_ratPlace hp] using hfrob_raw
  have hfrob_char : cyclotomicCharMod Ω q frob = u_p := by
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime]
    exact hfrob.cyclotomicCharMod_eq hAq
  have h_E'_le : E' ≤ cycloField q := by
    rintro _ ⟨x, rfl⟩
    exact map_mem_cycloField_of_abelianConductor_dvd hq_ab (Ω.fieldEmb k) (h_ab ▸ trivial)
  have h_comap_eq : H.comap (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω q) = U := by
    rw [comap_cycloSubgroup_eq, inf_eq_left.2 h_E'_le]
  have hfrob_pow_U : frob ^ f_p ∈ U := by
    rw [← h_comap_eq, Subgroup.mem_comap, map_pow, hfrob_char]
    exact (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow]; exact pow_orderOf_eq_one _)
  have hfrob_pow_frob : IsFrob A (p ^ f_p) (frob ^ f_p) := hfrob.pow f_p
  have h_pow_sub_mem : ∀ x : 𝓞 L', x - x ^ (p ^ f_p) ∈ w'.asIdeal := by
    intro x
    rw [← hw']
    have hx_le : A.valuation (algebraMap L' Ω (x : L')) ≤ 1 :=
      (A.valuation_le_one_iff _).2
        (Subring.isIntegrallyClosedIn_iff.mp inferInstance
          (RingOfIntegers.isIntegral_coe x).algebraMap.tower_top)
    have hfix : (frob ^ f_p) • (algebraMap L' Ω (x : L')) = algebraMap L' Ω (x : L') := by
      have hx_mem : (algebraMap L' Ω (x : L')) ∈ E' := hL'_eq ▸ (x : L').2
      exact (_root_.mem_fixingSubgroup_iff Gal(Ω/ℚ)).1 hfrob_pow_U _ hx_mem
    have h_lt := hfrob_pow_frob.valuation_sub_pow_lt_one hx_le
    rw [hfix] at h_lt
    simpa [map_sub, map_pow] using h_lt
  -- Every element of the finite field `𝓞 L' ⧸ w'.asIdeal` is a root of `X ^ (p ^ f_p) - X`.
  let F := 𝓞 L' ⧸ w'.asIdeal
  have : w'.asIdeal.IsMaximal := w'.isMaximal
  have : Fintype F := Fintype.ofFinite F
  have h_root : ∀ y : F, y ^ (p ^ f_p) = y := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h0 : (Ideal.Quotient.mk w'.asIdeal) (x - x ^ (p ^ f_p)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (h_pow_sub_mem x)
    rw [map_sub, map_pow] at h0
    exact (sub_eq_zero.1 h0).symm
  let P : Polynomial F := Polynomial.X ^ (p ^ f_p) - Polynomial.X
  have hf_p_pos : 0 < f_p := orderOf_pos _
  have h_pf_gt : 1 < p ^ f_p := one_lt_pow₀ hp.one_lt hf_p_pos.ne'
  have hP_deg : P.natDegree = p ^ f_p := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp [h_pf_gt]
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hP_deg
    omega
  have h_card_F : Fintype.card F ≤ p ^ f_p := by
    have h_sub : (Finset.univ : Finset F) ⊆ P.roots.toFinset := by
      intro y _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp [P, h_root y]
    calc Fintype.card F = (Finset.univ : Finset F).card := rfl
      _ ≤ P.roots.toFinset.card := Finset.card_le_card h_sub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = p ^ f_p := hP_deg
  have h_card_eq : Fintype.card F = p ^ v.asIdeal.inertiaDeg ℤ := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (𝓞 L' ⧸ w'.asIdeal) = p ^ v.asIdeal.inertiaDeg ℤ
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, ← FinPlace.q, hq_w', hvq]
  rw [h_card_eq] at h_card_F
  have h_le₂ : v.asIdeal.inertiaDeg ℤ ≤ f_p :=
    (Nat.pow_le_pow_iff_right hp.one_lt).1 h_card_F
  exact le_antisymm h_le₂ h_le₁

private lemma sum_isPrincipalNormChar_mul_vonMangoldt {k : Type} [Field k] [NumberField k]
    (h_ab : abelianSubfield k = ⊤) {q : ℕ} [NeZero q] (hq : discrRad k * abelianConductor k ∣ q)
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ q ↦ (normRayClassChar k ψ).IsPrincipal),
        ((ψ * χ) n : ℂ) * (vonMangoldt n : ℂ) =
      (χ n : ℂ) * (vonMangoldtK k n : ℂ) := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, e, hp_prime, he_pos, rfl⟩ := hn
    have hp : p.Prime := hp_prime.nat_prime
    have : Fact p.Prime := ⟨hp⟩
    by_cases hp_cop : q.Coprime p
    · have hq_ab : abelianConductor k ∣ q := (dvd_mul_left _ _).trans hq
      have hq_dr : discrRad k ∣ q := (dvd_mul_right _ _).trans hq
      have hp_discr : ¬(p : ℤ) ∣ NumberField.discr k := fun h_dvd ↦ by
        have hp_dr : p ∣ discrRad k := (prime_dvd_discrRad_iff k hp).2 h_dvd
        exact hp.not_dvd_one (hp_cop.gcd_eq_one ▸ Nat.dvd_gcd (hp_dr.trans hq_dr) dvd_rfl)
      let H : Subgroup (ZMod q)ˣ := cycloSubgroup k q
      let Q := (ZMod q)ˣ ⧸ H
      let u_p : (ZMod q)ˣ := ZMod.unitOfCoprime p hp_cop.symm
      set f_p : ℕ := orderOf (QuotientGroup.mk u_p : Q)
      let S : Finset (DirichletCharacter ℂ q) :=
        Finset.univ.filter fun ψ : DirichletCharacter ℂ q ↦ (normRayClassChar k ψ).IsPrincipal
      let eEquiv : S ≃ (Q →* ℂˣ) :=
        { toFun ψ :=
            QuotientGroup.lift H (MulChar.equivToUnitHom ψ.1) fun u hu ↦ by
              apply Units.ext
              exact (isPrincipalNormChar_iff_forall_mem_cycloSubgroup ψ.1).1
                (Finset.mem_filter.1 ψ.2).2 u hu
          invFun f :=
            ⟨MulChar.equivToUnitHom.symm (f.comp (QuotientGroup.mk' H)),
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                rw [isPrincipalNormChar_iff_forall_mem_cycloSubgroup]
                intro u hu
                have h1 : MulChar.equivToUnitHom (MulChar.equivToUnitHom.symm
                    (f.comp (QuotientGroup.mk' H))) u = 1 := by
                  rw [Equiv.apply_symm_apply]
                  change f (QuotientGroup.mk u) = 1
                  rw [(QuotientGroup.eq_one_iff u).2 hu, map_one]
                exact congrArg Units.val h1⟩⟩
          left_inv ψ := by
            apply Subtype.ext
            apply MulChar.equivToUnitHom.injective
            rw [Equiv.apply_symm_apply]
            ext u
            rfl
          right_inv f := by
            ext u
            change (MulChar.equivToUnitHom (MulChar.equivToUnitHom.symm
              (f.comp (QuotientGroup.mk' H))) u : ℂ) = (f (QuotientGroup.mk u) : ℂ)
            rw [Equiv.apply_symm_apply]
            rfl }
      have h_sum_chars :
          ∑ ψ ∈ S, (ψ (p ^ e : ℕ) : ℂ) =
            if f_p ∣ e then (Module.finrank ℚ k : ℂ) else 0 := by
        have h_u_pe : ((p ^ e : ℕ) : ZMod q) = ((u_p ^ e : (ZMod q)ˣ) : ZMod q) := by
          simp [u_p, ZMod.coe_unitOfCoprime]
        have h_rew :
            (∑ ψ ∈ S, (ψ (p ^ e : ℕ) : ℂ)) =
              ∑ f : Q →* ℂˣ, (f ((QuotientGroup.mk u_p : Q) ^ e) : ℂ) := by
          rw [← Finset.sum_coe_sort S]
          refine Fintype.sum_equiv eEquiv _ _ fun ψ ↦ ?_
          rw [h_u_pe, ← QuotientGroup.mk_pow]
          change (ψ.1 (u_p ^ e : (ZMod q)ˣ) : ℂ) = (eEquiv ψ (QuotientGroup.mk (u_p ^ e)) : ℂ)
          rfl
        rw [h_rew, sum_monoidHom_units_complex]
        have h_card_Q : Fintype.card Q = Module.finrank ℚ k := by
          rw [← Nat.card_eq_fintype_card]
          change H.index = Module.finrank ℚ k
          rw [index_cycloSubgroup, cycloSubfield_eq_abelianSubfield_of_dvd k hq_ab, h_ab]
          exact (IntermediateField.topEquiv (F := ℚ) (E := k)).toLinearEquiv.finrank_eq
        rw [h_card_Q]
        by_cases hfe : f_p ∣ e
        · rw [ite_eq_left hfe, ite_eq_left (orderOf_dvd_iff_pow_eq_one.1 hfe)]
        · rw [ite_eq_right hfe, ite_eq_right (mt orderOf_dvd_iff_pow_eq_one.2 hfe)]
      have h_vMK :
          vonMangoldtK k (p ^ e) =
            (if f_p ∣ e then (Module.finrank ℚ k : ℝ) else 0) * Real.log p := by
        rw [vonMangoldtK_prime_pow k hp he_pos.ne']
        congr 1
        have h_each (v : FinPlace k) (hv : v ∈ finPlacesAbove k p) :
            v.asIdeal.inertiaDeg ℤ = f_p :=
          inertiaDeg_eq_orderOf_of_abelian h_ab hq_ab hp hp_cop hv
        by_cases hfe : f_p ∣ e
        · rw [ite_eq_left hfe]
          have h_filt : (finPlacesAbove k p).filter (fun v ↦ v.asIdeal.inertiaDeg ℤ ∣ e) =
              finPlacesAbove k p :=
            Finset.filter_true_of_mem fun v hv ↦ (h_each v hv).symm ▸ hfe
          rw [h_filt]
          have h_sum_nat : ∑ v ∈ finPlacesAbove k p, v.asIdeal.inertiaDeg ℤ = Module.finrank ℚ k := by
            rw [← sum_localDeg_eq_finrank k hp]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hmem : (p : 𝓞 k) ∈ v.asIdeal := (mem_finPlacesAbove_iff hp).1 hv
            rw [FinPlace.localDeg, ramificationIdx_eq_one_of_not_dvd_discr hp_discr hmem, one_mul]
          exact_mod_cast h_sum_nat
        · rw [ite_eq_right hfe]
          have h_filt : (finPlacesAbove k p).filter (fun v ↦ v.asIdeal.inertiaDeg ℤ ∣ e) = ∅ :=
            Finset.filter_eq_empty_iff.2 fun v hv ↦ (h_each v hv).symm ▸ hfe
          simp [h_filt]
      have h_vM : vonMangoldt (p ^ e) = Real.log p := by
        rw [vonMangoldt_apply_pow he_pos.ne', vonMangoldt_apply_prime hp]
      calc ∑ ψ ∈ S, ((ψ * χ) (p ^ e : ℕ) : ℂ) * (vonMangoldt (p ^ e) : ℂ)
          = (∑ ψ ∈ S, (ψ (p ^ e : ℕ) : ℂ)) *
              ((χ (p ^ e : ℕ) : ℂ) * (vonMangoldt (p ^ e) : ℂ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ψ _ ↦ ?_
            simp [MulChar.mul_apply, mul_assoc]
        _ = (if f_p ∣ e then (Module.finrank ℚ k : ℂ) else 0) *
              ((χ (p ^ e : ℕ) : ℂ) * (Real.log p : ℂ)) := by
            rw [h_sum_chars, h_vM]
        _ = (χ (p ^ e : ℕ) : ℂ) * (vonMangoldtK k (p ^ e) : ℂ) := by
            rw [h_vMK, Complex.ofReal_mul]
            by_cases hfe : f_p ∣ e
            · simp [hfe]; ring
            · simp [hfe]
    · have h_nunit : ¬IsUnit ((p ^ e : ℕ) : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        exact hp_cop (Nat.Coprime.symm (hcop.coprime_dvd_left (dvd_pow_self p he_pos.ne')))
      have hχ0 : χ ((p : ZMod q) ^ e) = 0 := by
        rw [← Nat.cast_pow]
        exact χ.map_nonunit h_nunit
      simp [MulChar.mul_apply, hχ0]
  · rw [vonMangoldt_eq_zero_iff.2 hn, vonMangoldtK_eq_zero_of_not_isPrimePow k hn]
    simp

private lemma tendsto_entireNormHeckeL_div_atTop (k : Type) [Field k] [NumberField k]
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Tendsto (fun t : ℝ ↦ entireRayHeckeL k (normRayClassChar k χ) (t : ℂ) /
      (if (normRayClassChar k χ).IsPrincipal then (t : ℂ) - 1 else 1)) atTop (𝓝 1) := by
  have hL := isEntireRayHeckeL_normRayClassChar k χ
  let S₀ : ℝ := 2 * ∑' v : FinPlace k, (v.q : ℝ) ^ (-2 : ℝ)
  have h_sum2 : Summable fun v : FinPlace k ↦ (v.q : ℝ) ^ (-2 : ℝ) :=
    (summable_absNorm_rpow (by norm_num : (1 : ℝ) < 2)).comp_injective
      IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
  have h_tendsto_zero :
      Tendsto (fun t : ℝ ↦ -∑' v : FinPlace k,
        Complex.log (1 + -(χ v.q * (v.q : ℂ) ^ (-(t : ℂ))))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h_dom : Tendsto (fun t : ℝ ↦ (2 : ℝ) ^ (2 - t) * S₀) atTop (𝓝 0) := by
      have h_pow : Tendsto (fun t : ℝ ↦ (2 : ℝ) ^ (2 - t)) atTop (𝓝 0) := by
        have h_eq : (fun t : ℝ ↦ (2 : ℝ) ^ (2 - t)) =
            fun t : ℝ ↦ (2 : ℝ) ^ (2 : ℝ) * Real.exp (-(Real.log 2) * t) := by
          ext t
          rw [Real.rpow_sub two_pos, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos,
            div_eq_mul_inv, ← Real.exp_neg]
          ring_nf
        rw [h_eq]
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 (Real.log_pos one_lt_two)))).const_mul
          ((2 : ℝ) ^ (2 : ℝ))
      simpa using h_pow.mul_const S₀
    refine squeeze_zero_norm' ?_ h_dom
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_neg]
    have h_sum_t : Summable fun v : FinPlace k ↦ 2 * (v.q : ℝ) ^ (-t) :=
      ((summable_absNorm_rpow (by linarith : (1 : ℝ) < t)).comp_injective
        IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).mul_left _
    have h_le_v (v : FinPlace k) :
        2 * (v.q : ℝ) ^ (-t) ≤ (2 : ℝ) ^ (2 - t) * (2 * (v.q : ℝ) ^ (-2 : ℝ)) := by
      have hv2 : (2 : ℝ) ≤ v.q := mod_cast v.one_lt_q
      have h_rpow : (v.q : ℝ) ^ (-t) = (v.q : ℝ) ^ (2 - t) * (v.q : ℝ) ^ (-2 : ℝ) := by
        rw [← Real.rpow_add (by linarith)]; ring_nf
      rw [h_rpow]
      have h_mono : (v.q : ℝ) ^ (2 - t) ≤ (2 : ℝ) ^ (2 - t) :=
        Real.rpow_le_rpow_of_nonpos two_pos hv2 (by linarith)
      have h_nonneg : 0 ≤ 2 * (v.q : ℝ) ^ (-2 : ℝ) := by positivity
      calc 2 * ((v.q : ℝ) ^ (2 - t) * (v.q : ℝ) ^ (-2 : ℝ))
          = (v.q : ℝ) ^ (2 - t) * (2 * (v.q : ℝ) ^ (-2 : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ (2 - t) * (2 * (v.q : ℝ) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_right h_mono h_nonneg
    calc ‖∑' v : FinPlace k, Complex.log (1 + -(χ v.q * (v.q : ℂ) ^ (-(t : ℂ))))‖
        ≤ ∑' v : FinPlace k, ‖Complex.log (1 + -(χ v.q * (v.q : ℂ) ^ (-(t : ℂ))))‖ :=
          norm_tsum_le_tsum_norm (h_sum_t.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            fun v ↦ norm_log_one_add_neg_mul_cpow_le_complex (fun _ ↦ χ.norm_le_one _)
              (by linarith) (by simp) v)
      _ ≤ ∑' v : FinPlace k, 2 * (v.q : ℝ) ^ (-t) :=
          Summable.tsum_le_tsum
            (fun v ↦ norm_log_one_add_neg_mul_cpow_le_complex (fun _ ↦ χ.norm_le_one _)
              (by linarith) (by simp) v)
            (h_sum_t.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
              fun v ↦ norm_log_one_add_neg_mul_cpow_le_complex (fun _ ↦ χ.norm_le_one _)
                (by linarith) (by simp) v) h_sum_t
      _ ≤ ∑' v : FinPlace k, (2 : ℝ) ^ (2 - t) * (2 * (v.q : ℝ) ^ (-2 : ℝ)) :=
          Summable.tsum_le_tsum h_le_v h_sum_t ((h_sum2.mul_left 2).mul_left _)
      _ = (2 : ℝ) ^ (2 - t) * S₀ := by rw [tsum_mul_left, tsum_mul_left]
  have h_exp : Tendsto (fun t : ℝ ↦
      Complex.exp (-∑' v : FinPlace k, Complex.log (1 + -(χ v.q * (v.q : ℂ) ^ (-(t : ℂ))))))
      atTop (𝓝 1) := by
    simpa [Complex.exp_zero, Function.comp_def] using
      (Complex.continuous_exp.tendsto 0).comp h_tendsto_zero
  refine h_exp.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  rw [hL.eq_exp_neg_tsum_log_norm (by simpa using ht)]
  have h_ne : (if (normRayClassChar k χ).IsPrincipal then (t : ℂ) - 1 else 1) ≠ 0 := by
    split_ifs
    · exact sub_ne_zero.2 (by exact_mod_cast ht.ne')
    · exact one_ne_zero
  rw [mul_div_cancel_left₀ _ h_ne]

/-- **Exact Dirichlet factorization for abelian number fields:** if `abelianSubfield k = ⊤`
(i.e. `k ⊆ ℚ(ζ_{abelianConductor k})`, covering `ℚ` and every abelian number field by
Kronecker–Weber) and `discrRad k * abelianConductor k ∣ q`, then for every
`χ : DirichletCharacter ℂ q` and every `s : ℂ`,
`entireRayHeckeL k (normRayClassChar k χ) s = ∏_{ψ ∈ S_k(q)} (if ψ * χ = 1 then LFunctionTrivChar₁ q s else (ψ * χ).LFunction s)`,
where `S_k(q)` is the `[k : ℚ]`-element set of Dirichlet characters modulo `q` trivial on norms
from `k`. -/
theorem _root_.ERH.entireNormHeckeL_eq_prod_of_abelian
    (k : Type) [Field k] [NumberField k] (h_ab : abelianSubfield k = ⊤)
    {q : ℕ} [NeZero q] (hq : discrRad k * abelianConductor k ∣ q)
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    entireRayHeckeL k (normRayClassChar k χ) s =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ q ↦ (normRayClassChar k ψ).IsPrincipal),
        (if ψ * χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q s else (ψ * χ).LFunction s) := by
  let S : Finset (DirichletCharacter ℂ q) :=
    Finset.univ.filter fun ψ : DirichletCharacter ℂ q ↦ (normRayClassChar k ψ).IsPrincipal
  let f (ψ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
    if ψ * χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q z else (ψ * χ).LFunction z
  have hf_eq (ψ : DirichletCharacter ℂ q) (z : ℂ) :
      f ψ z = entireRayHeckeL ℚ (normRayClassChar ℚ (ψ * χ)) z := by
    simp only [f, entireRayHeckeL_norm_rat]
    split_ifs <;> rfl
  have hf_diff (ψ : DirichletCharacter ℂ q) : Differentiable ℂ (f ψ) := by
    have : f ψ = entireRayHeckeL ℚ (normRayClassChar ℚ (ψ * χ)) := funext (hf_eq ψ)
    rw [this]
    exact differentiable_entireRayHeckeL ℚ (normRayClassChar ℚ (ψ * χ))
  have hf_ne (ψ : DirichletCharacter ℂ q) {z : ℂ} (hz : 1 ≤ z.re) : f ψ z ≠ 0 := by
    dsimp only [f]
    split_ifs with h1
    · exact LFunctionTrivChar₁_ne_zero q hz
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (ψ * χ) (.inl h1) hz
  let P (z : ℂ) : ℂ := ∏ ψ ∈ S, f ψ z
  have hP_diff_set : ∀ T : Finset (DirichletCharacter ℂ q),
      Differentiable ℂ (fun z : ℂ ↦ ∏ ψ ∈ T, f ψ z) := by
    intro T
    induction T using Finset.induction with
    | empty => simp [differentiable_const]
    | insert ψ T hψ ih =>
      have h_eq : (fun z : ℂ ↦ ∏ ψ' ∈ insert ψ T, f ψ' z) =
          fun z ↦ f ψ z * ∏ ψ' ∈ T, f ψ' z :=
        funext fun z ↦ Finset.prod_insert hψ
      rw [h_eq]
      exact Differentiable.mul (hf_diff ψ) ih
  have hP_diff : Differentiable ℂ P := hP_diff_set S
  have hL_diff : Differentiable ℂ (entireRayHeckeL k (normRayClassChar k χ)) :=
    differentiable_entireRayHeckeL k (normRayClassChar k χ)
  have h_inv_prin : ∀ ψ : DirichletCharacter ℂ q,
      (normRayClassChar k ψ⁻¹).IsPrincipal ↔ (normRayClassChar k ψ).IsPrincipal := by
    have h_fwd : ∀ ψ : DirichletCharacter ℂ q,
        (normRayClassChar k ψ).IsPrincipal → (normRayClassChar k ψ⁻¹).IsPrincipal := by
      intro ψ hψ
      rw [normRayClassChar_isPrincipal_iff] at hψ ⊢
      intro I hI hcop
      have hu : IsUnit ((I.absNorm : ℕ) : ZMod q) :=
        (ZMod.isUnit_iff_coprime I.absNorm q).2 hcop.symm
      have hmul : ψ⁻¹ I.absNorm * ψ I.absNorm = 1 := by
        rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu]
      rw [hψ I hI hcop, mul_one] at hmul
      exact hmul
    exact fun ψ ↦ ⟨fun h ↦ by simpa using h_fwd ψ⁻¹ h, h_fwd ψ⟩
  have h_pole_sum :
      (∑ ψ ∈ S, (if ψ * χ = 1 then (1 : ℂ) else 0)) =
        if (normRayClassChar k χ).IsPrincipal then 1 else 0 := by
    have h_iff (ψ : DirichletCharacter ℂ q) : ψ * χ = 1 ↔ ψ = χ⁻¹ := mul_eq_one_iff_eq_inv
    simp_rw [h_iff]
    rw [Finset.sum_ite_eq']
    by_cases hχ : (normRayClassChar k χ).IsPrincipal
    · have hmem : χ⁻¹ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, (h_inv_prin χ).2 hχ⟩
      simp [hχ, hmem]
    · have hnot : χ⁻¹ ∉ S := fun hm ↦ hχ ((h_inv_prin χ).1 (Finset.mem_filter.1 hm).2)
      simp [hχ, hnot]
  have h_ld_prod_set : ∀ (T : Finset (DirichletCharacter ℂ q)) (z : ℂ), 1 < z.re →
      logDeriv (fun w : ℂ ↦ ∏ ψ ∈ T, f ψ w) z =
        ∑ ψ ∈ T, logDeriv (f ψ) z := by
    intro T z hz
    induction T using Finset.induction with
    | empty => simp [logDeriv_apply]
    | insert ψ T hψ ih =>
      have h_eq : (fun w : ℂ ↦ ∏ ψ' ∈ insert ψ T, f ψ' w) =
          fun w ↦ f ψ w * ∏ ψ' ∈ T, f ψ' w :=
        funext fun w ↦ Finset.prod_insert hψ
      rw [h_eq, Finset.sum_insert hψ]
      have hne1 : f ψ z ≠ 0 := hf_ne ψ hz.le
      have hne2 : (∏ ψ' ∈ T, f ψ' z) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun ψ' _ ↦ hf_ne ψ' hz.le
      have hmul := logDeriv_mul z hne1 hne2 (hf_diff ψ z) (hP_diff_set T z)
      rw [← ih]
      exact hmul
  have h_logDeriv_eq : ∀ z : ℂ, 1 < z.re →
      logDeriv (entireRayHeckeL k (normRayClassChar k χ)) z = logDeriv P z := by
    intro z hz
    have h1 := LSeriesHasSum_mul_vonMangoldtK k χ hz
    have h_ld_f (ψ : DirichletCharacter ℂ q) :
        (if ψ * χ = 1 then (1 : ℂ) else 0) / (z - 1) - logDeriv (f ψ) z =
          -logDeriv (ψ * χ).LFunction z := by
      have hf_fun : f ψ = if ψ * χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q
          else (ψ * χ).LFunction := funext fun w ↦ by dsimp only [f]; split_ifs <;> rfl
      rw [hf_fun]
      split_ifs with h1
      · rw [h1, logDeriv_LFunctionTrivChar₁_eq q hz]; ring
      · simp
    have h2 : LSeriesHasSum (fun n : ℕ ↦ ∑ ψ ∈ S, (ψ * χ) n * (vonMangoldt n : ℂ)) z
        (∑ ψ ∈ S, ((if ψ * χ = 1 then 1 else 0) / (z - 1) - logDeriv (f ψ) z)) := by
      rw [LSeriesHasSum]
      have h_sum := hasSum_sum fun ψ (_ : ψ ∈ S) ↦ LSeriesHasSum_mul_vonMangoldt (ψ * χ) hz
      have h_congr (n : ℕ) :
          (∑ ψ ∈ S, LSeries.term (fun m ↦ (ψ * χ) m * (vonMangoldt m : ℂ)) z n) =
            LSeries.term (fun m ↦ ∑ ψ ∈ S, (ψ * χ) m * (vonMangoldt m : ℂ)) z n := by
        by_cases hn : n = 0
        · simp [hn, LSeries.term_zero]
        · simp [LSeries.term_of_ne_zero hn, Finset.sum_div]
      convert h_sum.congr_fun (fun n ↦ (h_congr n).symm) using 1
      exact Finset.sum_congr rfl fun ψ _ ↦ h_ld_f ψ
    have h2' : LSeriesHasSum (fun n : ℕ ↦ (χ n : ℂ) * (vonMangoldtK k n : ℂ)) z
        (∑ ψ ∈ S, ((if ψ * χ = 1 then 1 else 0) / (z - 1) - logDeriv (f ψ) z)) :=
      h2.congr_fun fun n ↦ by
        by_cases hn : n = 0
        · simp [hn, LSeries.term_zero]
        · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
            sum_isPrincipalNormChar_mul_vonMangoldt h_ab hq χ n]
    have h_eq := h1.unique h2'
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, h_pole_sum] at h_eq
    rw [h_ld_prod_set S z hz]
    linear_combination -h_eq
  -- On `{z | 1 < z.re}`, `entireRayHeckeL k (normRayClassChar k χ) z / P z` has derivative `0`, so it is constant.
  let U : Set ℂ := {z : ℂ | 1 < z.re}
  have hP_ne (z : ℂ) (hz : z ∈ U) : P z ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun ψ _ ↦ hf_ne ψ hz.le
  have h_deriv_zero : ∀ z ∈ U, deriv (entireRayHeckeL k (normRayClassChar k χ) / P) z = 0 := by
    intro z hz
    have hL_ne : entireRayHeckeL k (normRayClassChar k χ) z ≠ 0 :=
      entireNormHeckeL_ne_zero_of_re_gt k χ (by change 1 < z.re at hz; linarith)
    have h_ld_div : logDeriv (entireRayHeckeL k (normRayClassChar k χ) / P) z = 0 := by
      rw [logDeriv_div z hL_ne (hP_ne z hz) (hL_diff z) (hP_diff z), h_logDeriv_eq z hz, sub_self]
    rw [logDeriv_apply, div_eq_zero_iff] at h_ld_div
    exact h_ld_div.resolve_right (div_ne_zero hL_ne (hP_ne z hz))
  have h_const : ∀ z ∈ U,
      entireRayHeckeL k (normRayClassChar k χ) z / P z =
        entireRayHeckeL k (normRayClassChar k χ) 2 / P 2 := by
    intro z hz
    let γ : ℝ → ℂ := fun t ↦ 2 + (t : ℂ) * (z - 2)
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U := by
      intro t ⟨ht0, ht1⟩
      change 1 < (2 + (t : ℂ) * (z - 2)).re
      have hre : (2 + (t : ℂ) * (z - 2)).re = (1 - t) * 2 + t * z.re := by simp; ring
      have hz_gt : 1 < z.re := hz
      rw [hre]
      by_cases ht : t = 0
      · subst ht; norm_num
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
        nlinarith
    let g : ℝ → ℂ := (entireRayHeckeL k (normRayClassChar k χ) / P) ∘ γ
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g 0 t := by
      intro t ht
      have hγ_d : HasDerivAt γ (z - 2) t := by
        simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - 2)).const_add 2
      have hf_d : HasDerivAt (entireRayHeckeL k (normRayClassChar k χ) / P) 0 (γ t) := by
        have hd := ((hL_diff (γ t)).div (hP_diff (γ t)) (hP_ne (γ t) (hγ_mem t ht))).hasDerivAt
        rwa [h_deriv_zero (γ t) (hγ_mem t ht)] at hd
      simpa [g] using hf_d.scomp t hγ_d
    have h_eq_10 : g 1 = g 0 :=
      (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hg_deriv t ht).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Icc zero_lt_one t ht)]
          ext
          simp)
        (by norm_num : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    simpa [g, γ] using h_eq_10
  -- Evaluate the constant as `t → +∞` along the real axis: both sides are `~ (t - 1)^{prin}`.
  have h_tendsto_P : Tendsto (fun t : ℝ ↦
      P (t : ℂ) / (if (normRayClassChar k χ).IsPrincipal then (t : ℂ) - 1 else 1)) atTop (𝓝 1) := by
    have h_prod_one_set : ∀ T : Finset (DirichletCharacter ℂ q),
        Tendsto (fun t : ℝ ↦ ∏ ψ ∈ T,
          f ψ (t : ℂ) /
            (if (normRayClassChar ℚ (ψ * χ)).IsPrincipal then (t : ℂ) - 1 else 1))
          atTop (𝓝 1) := by
      intro T
      induction T using Finset.induction with
      | empty => simp
      | insert ψ T hψ ih =>
        have h_eq : (fun t : ℝ ↦ ∏ ψ' ∈ insert ψ T,
              f ψ' (t : ℂ) /
                (if (normRayClassChar ℚ (ψ' * χ)).IsPrincipal then (t : ℂ) - 1 else 1)) =
            fun t : ℝ ↦ (f ψ (t : ℂ) /
                (if (normRayClassChar ℚ (ψ * χ)).IsPrincipal then (t : ℂ) - 1 else 1)) *
              ∏ ψ' ∈ T, f ψ' (t : ℂ) /
                (if (normRayClassChar ℚ (ψ' * χ)).IsPrincipal then (t : ℂ) - 1 else 1) :=
          funext fun t ↦ Finset.prod_insert hψ
        rw [h_eq]
        have h1 : Tendsto (fun t : ℝ ↦ f ψ (t : ℂ) /
            (if (normRayClassChar ℚ (ψ * χ)).IsPrincipal then (t : ℂ) - 1 else 1)) atTop (𝓝 1) := by
          simpa only [hf_eq] using tendsto_entireNormHeckeL_div_atTop ℚ (ψ * χ)
        simpa using h1.mul ih
    refine (h_prod_one_set S).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t _
    rw [Finset.prod_div_distrib]
    congr 1
    have h_denom : (∏ ψ ∈ S, (if (normRayClassChar ℚ (ψ * χ)).IsPrincipal then (t : ℂ) - 1 else 1)) =
        if (normRayClassChar k χ).IsPrincipal then (t : ℂ) - 1 else 1 := by
      simp_rw [normRayClassChar_rat_isPrincipal_iff, mul_eq_one_iff_eq_inv]
      rw [Finset.prod_ite_eq']
      by_cases hχ : (normRayClassChar k χ).IsPrincipal
      · have hmem : χ⁻¹ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, (h_inv_prin χ).2 hχ⟩
        simp [hχ, hmem]
      · have hnot : χ⁻¹ ∉ S := fun hm ↦ hχ ((h_inv_prin χ).1 (Finset.mem_filter.1 hm).2)
        simp [hχ, hnot]
    exact h_denom
  have h_tendsto_ratio : Tendsto (fun t : ℝ ↦ entireRayHeckeL k (normRayClassChar k χ) (t : ℂ) / P (t : ℂ))
      atTop (𝓝 1) := by
    have h_div := (tendsto_entireNormHeckeL_div_atTop k χ).div h_tendsto_P one_ne_zero
    rw [div_one] at h_div
    refine h_div.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have h_ne : (if (normRayClassChar k χ).IsPrincipal then (t : ℂ) - 1 else 1) ≠ 0 := by
      split_ifs
      · exact sub_ne_zero.2 (by exact_mod_cast ht.ne')
      · exact one_ne_zero
    exact div_div_div_cancel_right₀ h_ne _ _
  have h_tendsto_const : Tendsto (fun t : ℝ ↦ entireRayHeckeL k (normRayClassChar k χ) (t : ℂ) / P (t : ℂ))
      atTop (𝓝 (entireRayHeckeL k (normRayClassChar k χ) 2 / P 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact (h_const (t : ℂ) (by simpa [U] using ht)).symm
  have h_one : entireRayHeckeL k (normRayClassChar k χ) 2 / P 2 = 1 :=
    tendsto_nhds_unique h_tendsto_const h_tendsto_ratio
  have h_eq_U : ∀ z ∈ U, entireRayHeckeL k (normRayClassChar k χ) z = P z := fun z hz ↦ by
    have h1 := h_const z hz
    rw [h_one, div_eq_one_iff_eq (hP_ne z hz)] at h1
    exact h1
  have h_ev : entireRayHeckeL k (normRayClassChar k χ) =ᶠ[𝓝 (2 : ℂ)] P :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp [U] : (2 : ℂ) ∈ U)) h_eq_U
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ ↦ hL_diff.analyticAt z) (fun z _ ↦ hP_diff.analyticAt z)
    isPreconnected_univ (Set.mem_univ (2 : ℂ)) h_ev (Set.mem_univ s)

end AbelianFactorization

lemma analyticOrderAt_entireRayHeckeL_ne_top {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (χ : DedekindZetaZeroFree.RayClassCharacter k m) (s : ℂ) :
    analyticOrderAt (entireRayHeckeL k χ) s ≠ ⊤ :=
  fun h_top ↦ entireRayHeckeL_ne_zero_of_re_gt k hm χ (by norm_num : (31 / 32 : ℝ) < (2 : ℂ).re)
    (congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s (by fun_prop)).1 h_top) 2)

lemma analyticOrderNatAt_entireRayHeckeL_eq_zero_iff {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (χ : DedekindZetaZeroFree.RayClassCharacter k m) (s : ℂ) :
    analyticOrderNatAt (entireRayHeckeL k χ) s = 0 ↔ entireRayHeckeL k χ s ≠ 0 := by
  rw [← (analyticAt_entireRayHeckeL k χ s).analyticOrderAt_eq_zero,
    ← Nat.cast_analyticOrderNatAt (analyticOrderAt_entireRayHeckeL_ne_top hm χ s), Nat.cast_eq_zero]

lemma tendsto_sub_mul_logDeriv_entireRayHeckeL {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) (χ : DedekindZetaZeroFree.RayClassCharacter k m) (s : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - s) * logDeriv (entireRayHeckeL k χ) z) (𝓝[≠] s)
      (𝓝 (analyticOrderNatAt (entireRayHeckeL k χ) s : ℂ)) := by
  set n : ℕ := analyticOrderNatAt (entireRayHeckeL k χ) s
  obtain ⟨g, hg, hg_ne, h_eq⟩ :
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ g s ≠ 0 ∧
        entireRayHeckeL k χ =ᶠ[𝓝 s] fun z ↦ (z - s) ^ n • g z :=
    (analyticAt_entireRayHeckeL k χ s).analyticOrderAt_ne_top.1
      (analyticOrderAt_entireRayHeckeL_ne_top hm χ s)
  have h_lim : Tendsto (fun z : ℂ ↦ n + (z - s) * logDeriv g z) (𝓝[≠] s) (𝓝 (n : ℂ)) := by
    have h_cont : ContinuousAt (logDeriv g) s := (hg.deriv.div hg hg_ne).continuousAt
    simpa using (tendsto_sub_mul_of_continuousAt h_cont).const_add (n : ℂ)
  refine h_lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds h_eq.deriv, nhdsWithin_le_nhds h_eq,
    nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg_ne),
    nhdsWithin_le_nhds hg.eventually_analyticAt, self_mem_nhdsWithin]
    with z hz_deriv hz hgz hg_an (hzs : z ≠ s)
  symm
  calc
    (z - s) * logDeriv (entireRayHeckeL k χ) z =
        (z - s) * logDeriv (fun w : ℂ ↦ (w - s) ^ n * g w) z := by
      simp only [logDeriv_apply, hz, hz_deriv, smul_eq_mul]
    _ = (z - s) * (n / (z - s) + logDeriv g z) := by
      have h_mul : logDeriv (fun w : ℂ ↦ (w - s) ^ n * g w) z =
          logDeriv (fun w : ℂ ↦ (w - s) ^ n) z + logDeriv g z :=
        logDeriv_mul z (pow_ne_zero n (sub_ne_zero.2 hzs)) hgz (by fun_prop) hg_an.differentiableAt
      rw [h_mul, logDeriv_fun_pow (by fun_prop)]
      simp [logDeriv_apply, div_eq_mul_inv]
    _ = n + (z - s) * logDeriv g z := by field_simp [sub_ne_zero.2 hzs]

/-! ### Elementary Chebyshev and Mertens bounds -/

/-- Helper: `log (n!) = ∑_{d=1}^n ⌊n/d⌋ Λ(d)`. -/
private lemma log_factorial_eq_sum_div_mul_vonMangoldt (n : ℕ) :
    Real.log (n ! : ℝ) = ∑ d ∈ Ioc 0 n, ((n / d : ℕ) : ℝ) * vonMangoldt d := by
  have hfac : (n ! : ℝ) = ∏ m ∈ Ioc 0 n, (m : ℝ) := by
    induction n with
    | zero => simp [Finset.Ioc_eq_empty_of_le]
    | succ k ih =>
      rw [Finset.prod_Ioc_succ_top (Nat.zero_le k), ← ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]
  rw [hfac, Real.log_prod fun m hm ↦ Nat.cast_ne_zero.2 (mem_Ioc.1 hm).1.ne']
  have hlog (m : ℕ) (_ : m ∈ Ioc 0 n) : Real.log (m : ℝ) = ∑ d ∈ m.divisors, vonMangoldt d := by
    simp [ArithmeticFunction.vonMangoldt_sum]
  rw [Finset.sum_congr rfl hlog]
  have hswap : ∑ m ∈ Ioc 0 n, ∑ d ∈ m.divisors, vonMangoldt d =
      ∑ d ∈ Ioc 0 n, ∑ m ∈ (Ioc 0 n).filter (d ∣ ·), vonMangoldt d := by
    refine Finset.sum_comm' fun m d ↦ ?_
    simp only [Finset.mem_Ioc, Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hm0, hmn⟩, hd, -⟩
      exact ⟨⟨⟨hm0, hmn⟩, hd⟩, Nat.pos_of_dvd_of_pos hd hm0, (Nat.le_of_dvd hm0 hd).trans hmn⟩
    · rintro ⟨⟨⟨hm0, hmn⟩, hd⟩, -, -⟩
      exact ⟨⟨hm0, hmn⟩, hd, hm0.ne'⟩
  rw [hswap]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hd_pos : 0 < d := (mem_Ioc.1 hd).1
  have hcard : ((Ioc 0 n).filter (d ∣ ·)).card = n / d := by
    have hbij : ((Ioc 0 n).filter (d ∣ ·)) = (Ioc 0 (n / d)).image (d * ·) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm0, hmn⟩, k, rfl⟩
        refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le hd_pos).2 (by simpa [mul_comm] using hmn)⟩, rfl⟩
        by_contra hk
        simp [Nat.le_zero.1 (not_lt.1 hk)] at hm0
      · rintro ⟨k, ⟨hk0, hkd⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hd_pos hk0,
          by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd_pos).1 hkd⟩, dvd_mul_right d k⟩
    rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hd_pos.ne'), Nat.card_Ioc,
      Nat.sub_zero]
  exact_mod_cast hcard

/-- Helper: for `b ≤ a ≤ 2 b`, `∑_{b < d ≤ a} Λ(d) ≤ log (a.choose b)`. -/
private lemma sum_Ioc_vonMangoldt_le_log_choose (a b : ℕ) (hba : b ≤ a) (hab : a ≤ 2 * b) :
    ∑ d ∈ Ioc b a, vonMangoldt d ≤ Real.log (a.choose b : ℝ) := by
  have hchoose_pos : (0 : ℝ) < a.choose b := Nat.cast_pos.2 (Nat.choose_pos hba)
  have hmul : (a.choose b : ℝ) * (b ! : ℝ) * ((a - b)! : ℝ) = (a ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hba
  have hlog : Real.log (a.choose b : ℝ) =
      Real.log (a ! : ℝ) - Real.log (b ! : ℝ) - Real.log ((a - b)! : ℝ) := by
    have hb_ne : (b ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero b)
    have hab_ne : ((a - b)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (a - b))
    have h1 := congrArg Real.log hmul
    rw [Real.log_mul (mul_ne_zero hchoose_pos.ne' hb_ne) hab_ne,
      Real.log_mul hchoose_pos.ne' hb_ne] at h1
    linarith
  rw [hlog, log_factorial_eq_sum_div_mul_vonMangoldt a, log_factorial_eq_sum_div_mul_vonMangoldt b,
    log_factorial_eq_sum_div_mul_vonMangoldt (a - b)]
  have hsub_b : ∑ d ∈ Ioc 0 b, ((b / d : ℕ) : ℝ) * vonMangoldt d =
      ∑ d ∈ Ioc 0 a, ((b / d : ℕ) : ℝ) * vonMangoldt d := by
    refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right hba) fun d hd hdb ↦ ?_
    simp only [Finset.mem_Ioc] at hd hdb
    simp [Nat.div_eq_of_lt (by omega : b < d)]
  have hsub_ab : ∑ d ∈ Ioc 0 (a - b), (((a - b) / d : ℕ) : ℝ) * vonMangoldt d =
      ∑ d ∈ Ioc 0 a, (((a - b) / d : ℕ) : ℝ) * vonMangoldt d := by
    refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right (Nat.sub_le a b)) fun d hd hdab ↦ ?_
    simp only [Finset.mem_Ioc] at hd hdab
    simp [Nat.div_eq_of_lt (by omega : a - b < d)]
  rw [hsub_b, hsub_ab, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hle_sub : ∑ d ∈ Ioc b a, vonMangoldt d ≤
      ∑ d ∈ Ioc b a, (((a / d : ℕ) : ℝ) * vonMangoldt d - ((b / d : ℕ) : ℝ) * vonMangoldt d -
        (((a - b) / d : ℕ) : ℝ) * vonMangoldt d) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    obtain ⟨hbd, hda⟩ := Finset.mem_Ioc.1 hd
    have h1 : 1 ≤ a / d := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    rw [Nat.div_eq_of_lt hbd, Nat.div_eq_of_lt (by omega : a - b < d)]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    exact le_mul_of_one_le_left vonMangoldt_nonneg (mod_cast h1)
  refine hle_sub.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left (Nat.zero_le b)) ?_)
  intro d _ _
  have hdiv : b / d + (a - b) / d ≤ a / d := by
    have := Nat.div_add_div_le_add_div (x := b) (y := a - b) (z := d)
    rwa [Nat.add_sub_of_le hba] at this
  have hdivR : ((b / d : ℕ) : ℝ) + (((a - b) / d : ℕ) : ℝ) ≤ ((a / d : ℕ) : ℝ) := mod_cast hdiv
  have hΛ : 0 ≤ vonMangoldt d := vonMangoldt_nonneg
  nlinarith

/-- Sharp elementary Chebyshev bound: `∑_{1 ≤ n ≤ N} Λ(n) ≤ 2 log 2 * N`. -/
private lemma sum_Ioc_vonMangoldt_le_two_mul_log_two (N : ℕ) :
    ∑ n ∈ Ioc 0 N, vonMangoldt n ≤ 2 * Real.log 2 * N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    match N with
    | 0 => simp [Finset.Ioc_self]
    | 1 => simp [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    | n + 2 =>
      rcases Nat.even_or_odd (n + 2) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h2m : n + 2 = 2 * m := by omega
        have hchoose : (2 * m).choose m ≤ 2 ^ (2 * m) := by
          calc (2 * m).choose m ≤ ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (by omega))
            _ = 2 ^ (2 * m) := Nat.sum_range_choose (2 * m)
        have hlog : Real.log ((2 * m).choose m : ℝ) ≤ 2 * Real.log 2 * m := by
          calc Real.log ((2 * m).choose m : ℝ) ≤ Real.log ((2 ^ (2 * m) : ℕ) : ℝ) :=
                Real.log_le_log (Nat.cast_pos.2 (Nat.choose_pos (by omega))) (mod_cast hchoose)
            _ = 2 * Real.log 2 * m := by rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
        have hsplit : ∑ j ∈ Ioc 0 (2 * m), vonMangoldt j =
            (∑ j ∈ Ioc 0 m, vonMangoldt j) + ∑ j ∈ Ioc m (2 * m), vonMangoldt j := by
          rw [← Finset.sum_union (Finset.disjoint_left.2 fun j hj1 hj2 ↦ by
              simp only [Finset.mem_Ioc] at hj1 hj2; omega)]
          congr 1; ext j; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
        rw [h2m, hsplit]
        have h1 := ih m (by omega)
        have h2 := (sum_Ioc_vonMangoldt_le_log_choose (2 * m) m (by omega) (by omega)).trans hlog
        push_cast; linarith
      · have h2m1 : n + 2 = 2 * m + 1 := by omega
        have hsymm : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
          have := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
          simpa [show 2 * m + 1 - m = m + 1 by omega] using this.symm
        have hchoose2 : 2 * (2 * m + 1).choose (m + 1) ≤ 2 ^ (2 * m + 1) := by
          have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
            intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rw [Finset.mem_range]; omega
          calc 2 * (2 * m + 1).choose (m + 1)
              = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := by rw [hsymm]; ring
            _ = ∑ j ∈ ({m, m + 1} : Finset ℕ), (2 * m + 1).choose j := by
                rw [Finset.sum_pair (by omega)]
            _ ≤ ∑ j ∈ Finset.range (2 * m + 2), (2 * m + 1).choose j :=
                Finset.sum_le_sum_of_subset hsub
            _ = 2 ^ (2 * m + 1) := Nat.sum_range_choose (2 * m + 1)
        have hchoose : (2 * m + 1).choose (m + 1) ≤ 2 ^ (2 * m) := by
          rw [_root_.pow_succ'] at hchoose2
          omega
        have hlog : Real.log ((2 * m + 1).choose (m + 1) : ℝ) ≤ 2 * Real.log 2 * m := by
          calc Real.log ((2 * m + 1).choose (m + 1) : ℝ) ≤ Real.log ((2 ^ (2 * m) : ℕ) : ℝ) :=
                Real.log_le_log (Nat.cast_pos.2 (Nat.choose_pos (by omega))) (mod_cast hchoose)
            _ = 2 * Real.log 2 * m := by rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
        have hsplit : ∑ j ∈ Ioc 0 (2 * m + 1), vonMangoldt j =
            (∑ j ∈ Ioc 0 (m + 1), vonMangoldt j) + ∑ j ∈ Ioc (m + 1) (2 * m + 1), vonMangoldt j := by
          rw [← Finset.sum_union (Finset.disjoint_left.2 fun j hj1 hj2 ↦ by
              simp only [Finset.mem_Ioc] at hj1 hj2; omega)]
          congr 1; ext j; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
        rw [h2m1, hsplit]
        have h1 := ih (m + 1) (by omega)
        have h2 := (sum_Ioc_vonMangoldt_le_log_choose (2 * m + 1) (m + 1) (by omega)
          (by omega)).trans hlog
        push_cast at h1 ⊢; linarith

/-- Elementary Stirling upper bound: `log (N!) ≤ N log N - N + 1 + log N` for `1 ≤ N`. -/
private lemma log_factorial_le (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N ! : ℝ) ≤ N * Real.log N - N + 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep : Real.log ((m : ℝ) / ((m : ℝ) + 1)) ≤ (m : ℝ) / ((m : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hstep
    have hmul : ((m : ℝ) + 1) * (Real.log m - Real.log ((m : ℝ) + 1)) ≤ -1 := by
      calc ((m : ℝ) + 1) * (Real.log m - Real.log ((m : ℝ) + 1))
          ≤ ((m : ℝ) + 1) * ((m : ℝ) / ((m : ℝ) + 1) - 1) :=
            mul_le_mul_of_nonneg_left hstep hm1_pos.le
        _ = -1 := by field_simp [hm1_pos.ne']; ring
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m))
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)), Nat.cast_succ]
    linarith

/-- A sharp bound of Mertens's type (`IMP-244`): `∑_{n ≤ N} Λ(n) / n ≤ log N + 1`. -/
lemma sum_vonMangoldt_div_le (N : ℕ) : ∑ n ∈ Ioc 0 N, vonMangoldt n / n ≤ Real.log N + 1 := by
  -- Use `N / n ≤ ⌊N / n⌋ + 1`, `∑ Λ(n) ⌊N / n⌋ = log N!`, Stirling, and Chebyshev `ψ(N) ≤ 2 log 2 * N`.
  match N with
  | 0 => simp [Finset.Ioc_self]
  | 1 => simp
  | 2 =>
    have hIoc : (Ioc 0 2 : Finset ℕ) = {1, 2} := by decide
    rw [hIoc, Finset.sum_pair (by decide), vonMangoldt_apply_one, zero_div, zero_add,
      vonMangoldt_apply_prime Nat.prime_two]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  | 3 =>
    have hIoc : (Ioc 0 3 : Finset ℕ) = {1, 2, 3} := by decide
    rw [hIoc, Finset.sum_insert (by decide), Finset.sum_pair (by decide), vonMangoldt_apply_one,
      zero_div, zero_add, vonMangoldt_apply_prime Nat.prime_two,
      vonMangoldt_apply_prime Nat.prime_three]
    have h23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log two_pos (by norm_num)
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    push_cast; linarith
  | n + 4 =>
    set N : ℕ := n + 4
    have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast (show 4 ≤ N by omega)
    have hN_pos : (0 : ℝ) < N := by linarith
    have h_floor (j : ℕ) : (N : ℝ) / j ≤ (N / j : ℕ) + 1 := by
      simpa [Nat.floor_div_eq_div] using (Nat.lt_floor_add_one ((N : ℝ) / j)).le
    have h_logN : Real.log N ≤ 2 * Real.log 2 + (N : ℝ) / 4 - 1 := by
      have h1 : Real.log ((N : ℝ) / 4) ≤ (N : ℝ) / 4 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hN_pos.ne' (by norm_num), Real.log_four_eq] at h1
      linarith
    have h_log2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    refine le_of_mul_le_mul_left ?_ hN_pos
    calc (N : ℝ) * ∑ j ∈ Ioc 0 N, vonMangoldt j / j
        ≤ ∑ j ∈ Ioc 0 N, vonMangoldt j * ((N / j : ℕ) + 1) := by
          simp only [mul_sum, mul_div_left_comm (N : ℝ)]
          exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h_floor j) vonMangoldt_nonneg
      _ = Real.log (N ! : ℝ) + ∑ j ∈ Ioc 0 N, vonMangoldt j := by
          rw [log_factorial_eq_sum_div_mul_vonMangoldt N, ← sum_add_distrib]
          refine sum_congr rfl fun j _ ↦ by ring
      _ ≤ (N * Real.log N - N + 1 + Real.log N) + 2 * Real.log 2 * N :=
          add_le_add (log_factorial_le N (by omega)) (sum_Ioc_vonMangoldt_le_two_mul_log_two N)
      _ ≤ N * (Real.log N + 1) := by
          have h2log2 : 2 * Real.log 2 ≤ (Real.log 2 / 2) * N := by nlinarith [Real.log_pos one_lt_two]
          nlinarith

/-! ### Intrinsic ray-class prime-counting remainder and polarity (`prop:polar` for `RayClassCharacter`) -/

section IntrinsicRayRemainder

open Polynomial
open scoped Classical Polynomial

variable (k : Type) [Field k] [NumberField k] {m : Ideal (𝓞 k)}
  (η : DedekindZetaZeroFree.RayClassCharacter k m) (q : ℕ)

/-- The intrinsic prime-ideal weight `λ_{k,η,q}(n) = Λ_k(n) - Re (vonMangoldtRay k η n)` on
`n ≡ 1 [MOD q]` (`0` otherwise). When `η = quadRayClassChar k hδ_pos hδ_4`, this is the exact
weight `∑_{𝔮^j : Nm(𝔮^j) = n} (1 - η(𝔮)^j) log(Nm 𝔮)` for the intrinsic CM host `F = k(√-δ)`. -/
def lambdaRayResidueClass (n : ℕ) : ℝ :=
  if (n : ZMod q) = 1 then vonMangoldtK k n - (vonMangoldtRay k η n).re else 0

/-- The sum `y ^ (-r) ∑_{1 ≤ n ≤ y} λ_{k,η,q}(n) n ^ (r - 1)`, used for `r = 0` and `r = 1`. -/
def lambdaRaySum (r : ℕ) (y : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊y⌋₊, lambdaRayResidueClass k η q n / n * n ^ r) / y ^ r

/-- The intrinsic log-derivative mean `G_{k,η,q}(s)`:
`(∑_{ψ mod q} (ℒ'_{ψ·η}/ℒ_{ψ·η}(s) - ℒ'_ψ/ℒ_ψ(s)) - [k ∩ ℚ(ζ_q) : ℚ]) / φ(q)`. -/
def logDerivMeanRay [NeZero q] (s : ℂ) : ℂ :=
  (∑ ψ : DirichletCharacter ℂ q,
    (logDeriv (entireRayHeckeL k
        (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) s -
      logDeriv (entireRayHeckeL k (normRayClassChar k ψ)) s) -
    (Module.finrank ℚ (cycloSubfield k q) : ℂ)) / φ q

/-- The intrinsic remainder `R_{k,η,q}(x) = ∑_{n ≤ x} λ_{k,η,q}(n) (1/n - 1/x) - log x / h_q - re G_{k,η,q}(1)`. -/
def primeRemainderRay [NeZero q] (x : ℝ) : ℝ :=
  lambdaRaySum k η q 0 x - lambdaRaySum k η q 1 x - x.log / cycloRelDeg k q -
    re (logDerivMeanRay k η q 1)

variable {k η q}

lemma lambdaRayResidueClass_nonneg (hη_le : ∀ v : FinPlace k, ‖η v.asIdeal‖ ≤ 1) (n : ℕ) :
    0 ≤ lambdaRayResidueClass k η q n := by
  rw [lambdaRayResidueClass]
  split_ifs
  · have h1 : (vonMangoldtRay k η n).re ≤ vonMangoldtK k n :=
      (Complex.re_le_norm _).trans (norm_vonMangoldtRay_le k hη_le n)
    linarith
  · exact le_rfl

lemma lambdaRayResidueClass_le_two_mul_finrank_mul_vonMangoldt
    (hη_le : ∀ v : FinPlace k, ‖η v.asIdeal‖ ≤ 1) (n : ℕ) :
    lambdaRayResidueClass k η q n ≤ 2 * Module.finrank ℚ k * vonMangoldt n := by
  rw [lambdaRayResidueClass]
  split_ifs
  · have h1 : -(vonMangoldtRay k η n).re ≤ vonMangoldtK k n := by
      have := Complex.abs_re_le_norm (vonMangoldtRay k η n)
      have h2 := (abs_le.1 (this.trans (norm_vonMangoldtRay_le k hη_le n))).1
      linarith
    have hvk := vonMangoldtK_le_finrank_mul_vonMangoldt k n
    linarith
  · positivity [vonMangoldt_nonneg (n := n)]

lemma abs_lambdaRaySum_exp_le (hη_le : ∀ v : FinPlace k, ‖η v.asIdeal‖ ≤ 1) (r : ℕ)
    {v : ℝ} (hv : 0 ≤ v) :
    |lambdaRaySum k η q r (rexp v)| ≤ 2 * Module.finrank ℚ k * (v + 1) := by
  have hexp_ge : (1 : ℝ) ≤ rexp v := one_le_exp hv
  have hfloor_pos : 0 < ⌊rexp v⌋₊ := Nat.floor_pos.2 hexp_ge
  have hlog_le : Real.log ⌊rexp v⌋₊ ≤ v := by
    rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 hfloor_pos)]
    exact Nat.floor_le (exp_nonneg v)
  have h_sum_nn : 0 ≤ ∑ n ∈ Icc 1 ⌊rexp v⌋₊, lambdaRayResidueClass k η q n / n * (n : ℝ) ^ r :=
    sum_nonneg fun n _ ↦ mul_nonneg (div_nonneg (lambdaRayResidueClass_nonneg hη_le n) n.cast_nonneg)
      (pow_nonneg n.cast_nonneg r)
  have h_term (n : ℕ) (hn : n ∈ Icc 1 ⌊rexp v⌋₊) :
      lambdaRayResidueClass k η q n / n * (n : ℝ) ^ r ≤
        (2 * Module.finrank ℚ k * (vonMangoldt n / n)) * rexp v ^ r := by
    have hn_le : (n : ℝ) ≤ rexp v := (le_floor_iff (exp_nonneg v)).1 (mem_Icc.1 hn).2
    have hlam : lambdaRayResidueClass k η q n / n ≤ 2 * Module.finrank ℚ k * (vonMangoldt n / n) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (lambdaRayResidueClass_le_two_mul_finrank_mul_vonMangoldt hη_le n)
        n.cast_nonneg
    exact mul_le_mul hlam (pow_le_pow_left₀ n.cast_nonneg hn_le r)
      (pow_nonneg n.cast_nonneg r) (by positivity [vonMangoldt_nonneg (n := n)])
  rw [lambdaRaySum, abs_div, abs_pow, Real.abs_exp, abs_of_nonneg h_sum_nn,
    div_le_iff₀ (pow_pos (exp_pos v) r)]
  calc ∑ n ∈ Icc 1 ⌊rexp v⌋₊, lambdaRayResidueClass k η q n / n * (n : ℝ) ^ r
      ≤ ∑ n ∈ Icc 1 ⌊rexp v⌋₊, (2 * Module.finrank ℚ k * (vonMangoldt n / n)) * rexp v ^ r :=
        sum_le_sum h_term
    _ = (2 * Module.finrank ℚ k * ∑ n ∈ Ioc 0 ⌊rexp v⌋₊, vonMangoldt n / n) * rexp v ^ r := by
        rw [← sum_mul, ← mul_sum, show Icc 1 ⌊rexp v⌋₊ = Ioc 0 ⌊rexp v⌋₊ by ext; simp; omega]
    _ ≤ (2 * Module.finrank ℚ k * (Real.log ⌊rexp v⌋₊ + 1)) * rexp v ^ r := by
        gcongr
        exact sum_vonMangoldt_div_le ⌊rexp v⌋₊
    _ ≤ 2 * Module.finrank ℚ k * (v + 1) * rexp v ^ r := by gcongr

lemma LSeries_lambdaRayResidueClass (hη_le : ∀ v : FinPlace k, ‖η v.asIdeal‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) (r : ℕ) :
    LSeries (fun n : ℕ ↦ lambdaRayResidueClass k η q n) s =
      (s + r - 1) *
        ∫ v : ℝ in Set.Ioi 0, lambdaRaySum k η q r (rexp v) * Complex.exp ((1 - s) * v) := by
  let f (n : ℕ) : ℂ := lambdaRayResidueClass k η q n / n * n ^ r
  set α : ℝ := (s.re - 1) / 2
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have h_sum : (fun n : ℕ ↦ ∑ j ∈ Icc 1 n, ‖f j‖) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) + α) := by
    refine .of_bound (2 * Module.finrank ℚ k * (1 / α + 1))
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_ge1 : (1 : ℝ) ≤ n := mod_cast hn
    have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn_ge1
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn_ge1
    have h_bound := abs_lambdaRaySum_exp_le (q := q) hη_le r hlog_nn
    rw [Real.exp_log hn_pos] at h_bound
    have h_sum_eq : ∑ j ∈ Icc 1 n, ‖f j‖ = |lambdaRaySum k η q r n| * (n : ℝ) ^ r := by
      have h_nn : 0 ≤ ∑ j ∈ Icc 1 n, lambdaRayResidueClass k η q j / j * (j : ℝ) ^ r :=
        sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg (lambdaRayResidueClass_nonneg hη_le j) j.cast_nonneg)
          (pow_nonneg j.cast_nonneg r)
      have h_norm (j : ℕ) : ‖f j‖ = lambdaRayResidueClass k η q j / j * (j : ℝ) ^ r := by
        simp [f, abs_of_nonneg, lambdaRayResidueClass_nonneg hη_le]
      rw [sum_congr rfl fun j _ ↦ h_norm j, lambdaRaySum, Nat.floor_natCast, abs_div, abs_pow,
        abs_of_nonneg h_nn, abs_of_pos hn_pos, div_mul_cancel₀ _ (pow_pos hn_pos r).ne']
    have h_log_rpow : Real.log n + 1 ≤ (1 / α + 1) * (n : ℝ) ^ α := by
      have h1 : Real.log n ≤ (n : ℝ) ^ α / α := Real.log_le_rpow_div hn_pos.le hα_pos
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn_ge1 hα_pos.le
      rw [div_eq_mul_inv, ← one_div, mul_comm] at h1
      nlinarith
    rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), h_sum_eq,
      Real.rpow_add hn_pos, Real.rpow_natCast]
    calc |lambdaRaySum k η q r n| * (n : ℝ) ^ r
        ≤ (2 * Module.finrank ℚ k * (Real.log n + 1)) * (n : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right h_bound (pow_nonneg hn_pos.le r)
      _ ≤ (2 * Module.finrank ℚ k * ((1 / α + 1) * (n : ℝ) ^ α)) * (n : ℝ) ^ r := by gcongr
      _ = 2 * Module.finrank ℚ k * (1 / α + 1) * ((n : ℝ) ^ r * (n : ℝ) ^ α) := by ring
  have h_re : (r : ℝ) + α < (s + r - 1).re := by
    dsimp only [α]
    linarith [show (s + r - 1).re = s.re + r - 1 by simp]
  have h_subst (v : ℝ) :
      rexp v • ((∑ j ∈ Icc 1 ⌊rexp v⌋₊, f j) * (rexp v : ℂ) ^ (-(s + r - 1 + 1))) =
        lambdaRaySum k η q r (rexp v) * cexp ((1 - s) * v) := by
    simp [f, lambdaRaySum, field, cpow_add, cpow_neg, sub_mul, Complex.exp_sub, cpow_def _ s,
      Complex.log_exp, mul_comm s, le_of_lt, pi_pos]
  calc
    LSeries (fun n : ℕ ↦ lambdaRayResidueClass k η q n) s = LSeries f (s + r - 1) := by
      refine tsum_congr fun n ↦ ?_
      obtain rfl | hn := eq_or_ne n 0 <;> simp [f, cpow_sub, cpow_add, field, *]
    _ = (s + r - 1) * ∫ t in .Ioi (1 : ℝ), (∑ j ∈ Icc 1 ⌊t⌋₊, f j) * t ^ (-(s + r - 1 + 1)) :=
      LSeries_eq_mul_integral' f (by positivity) h_re h_sum
    _ = (s + r - 1) * ∫ v : ℝ in .Ioi 0, lambdaRaySum k η q r (rexp v) * cexp ((1 - s) * v) := by
      simp only [← Real.exp_zero, ← integral_comp_exp_Ioi, h_subst]

lemma analyticAt_logDerivMeanRay_of_one_le_re [NeZero q] (hm : m ≠ ⊥) {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (logDerivMeanRay k η q) s := by
  have hm_q : Ideal.span {(q : 𝓞 k)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 (NeZero.ne q))
  have hm_mul : Ideal.span {(q : 𝓞 k)} * m ≠ ⊥ := mul_ne_zero hm_q hm
  have hnz_tw (ψ : DirichletCharacter ℂ q) :
      entireRayHeckeL k
        (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η) s ≠ 0 :=
    entireRayHeckeL_ne_zero_of_re_gt k hm_mul _ (by linarith)
  have hnz_base (ψ : DirichletCharacter ℂ q) :
      entireRayHeckeL k (normRayClassChar k ψ) s ≠ 0 :=
    entireNormHeckeL_ne_zero_of_re_gt k ψ (by linarith)
  have h_sum_an : AnalyticAt ℂ (fun z : ℂ ↦ ∑ ψ : DirichletCharacter ℂ q,
      (logDeriv (entireRayHeckeL k
          (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) z -
        logDeriv (entireRayHeckeL k (normRayClassChar k ψ)) z)) s := by
    have h_each (ψ : DirichletCharacter ℂ q) : AnalyticAt ℂ (fun z : ℂ ↦
        logDeriv (entireRayHeckeL k
            (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) z -
          logDeriv (entireRayHeckeL k (normRayClassChar k ψ)) z) s :=
      ((analyticAt_entireRayHeckeL k _ s).deriv.div (analyticAt_entireRayHeckeL k _ s)
        (hnz_tw ψ)).sub ((analyticAt_entireRayHeckeL k _ s).deriv.div
        (analyticAt_entireRayHeckeL k _ s) (hnz_base ψ))
    induction (Finset.univ : Finset (DirichletCharacter ℂ q)) using Finset.induction with
    | empty => simpa using analyticAt_const
    | insert ψ S hψ ih =>
      have heq : (fun z : ℂ ↦ ∑ χ ∈ insert ψ S,
            (logDeriv (entireRayHeckeL k
              (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k χ) η)) z -
              logDeriv (entireRayHeckeL k (normRayClassChar k χ)) z)) =
          fun z ↦ (logDeriv (entireRayHeckeL k
              (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) z -
              logDeriv (entireRayHeckeL k (normRayClassChar k ψ)) z) +
            ∑ χ ∈ S, (logDeriv (entireRayHeckeL k
              (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k χ) η)) z -
              logDeriv (entireRayHeckeL k (normRayClassChar k χ)) z) :=
        funext fun z ↦ Finset.sum_insert hψ
      rw [heq]
      exact (h_each ψ).add ih
  exact (h_sum_an.sub analyticAt_const).div analyticAt_const
    (Nat.cast_ne_zero.2 (totient_pos.2 (NeZero.pos q)).ne')

lemma abs_primeRemainderRay_exp_le [NeZero q] (hη_le : ∀ v : FinPlace k, ‖η v.asIdeal‖ ≤ 1)
    {v : ℝ} (hv : 0 ≤ v) :
    |primeRemainderRay k η q (rexp v)| ≤
      (4 * Module.finrank ℚ k + (cycloRelDeg k q : ℝ)⁻¹) * v +
        (4 * Module.finrank ℚ k + |re (logDerivMeanRay k η q 1)|) := by
  have h_log : |v / cycloRelDeg k q| = (cycloRelDeg k q : ℝ)⁻¹ * v := by
    rw [abs_of_nonneg (by positivity), div_eq_inv_mul]
  set c : ℝ := re (logDerivMeanRay k η q 1) with hc
  calc
    |primeRemainderRay k η q (rexp v)|
        ≤ |lambdaRaySum k η q 0 (rexp v)| + |lambdaRaySum k η q 1 (rexp v)| +
            |v / cycloRelDeg k q| + |c| := by
      grw [primeRemainderRay, Real.log_exp, ← hc, abs_sub, abs_sub, abs_sub]
    _ ≤ 2 * Module.finrank ℚ k * (v + 1) + 2 * Module.finrank ℚ k * (v + 1) +
          (cycloRelDeg k q : ℝ)⁻¹ * v + |c| := by
      rw [h_log]
      gcongr
      exacts [abs_lambdaRaySum_exp_le hη_le 0 hv, abs_lambdaRaySum_exp_le hη_le 1 hv]
    _ = (4 * Module.finrank ℚ k + (cycloRelDeg k q : ℝ)⁻¹) * v +
          (4 * Module.finrank ℚ k + |c|) := by ring

/-- **Proposition `prop:polar`(a) for arbitrary real-valued non-principal `RayClassCharacter k m`:**
on `Re s > 1`, `∑ λ_{k,η,q}(n) n ^ (-s) = s / (h_q (s - 1)) + G_{k,η,q}(s)`. -/
lemma LSeries_lambdaRayResidueClass_eq_add_logDerivMeanRay [NeZero q] (hm : m ≠ ⊥)
    (hη_le : ∀ I : Ideal (𝓞 k), ‖η I‖ ≤ 1)
    (hη_im : ∀ v : FinPlace k, (η v.asIdeal).im = 0)
    (hη_nonprin : ∀ ψ : DirichletCharacter ℂ q,
      ¬(DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η).IsPrincipal)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ lambdaRayResidueClass k η q n) s =
      s / (cycloRelDeg k q * (s - 1)) + logDerivMeanRay k η q s := by
  have hm_q : Ideal.span {(q : 𝓞 k)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 (NeZero.ne q))
  have hm_mul : Ideal.span {(q : 𝓞 k)} * m ≠ ⊥ := mul_ne_zero hm_q hm
  let a (ψ : DirichletCharacter ℂ q) : ℕ → ℂ :=
    (fun n : ℕ ↦ ψ n * vonMangoldtK k n) -
      vonMangoldtRay k (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)
  have h_orth (n : ℕ) :
      (lambdaRayResidueClass k η q n : ℂ) =
        ((φ q : ℂ)⁻¹ • ∑ ψ : DirichletCharacter ℂ q, a ψ) n := by
    by_cases hn_pp : IsPrimePow n
    · have hΛ_ne : (vonMangoldt n : ℂ) ≠ 0 := by
        obtain ⟨p, e, hp, he, rfl⟩ := hn_pp
        rw [Complex.ofReal_ne_zero, vonMangoldt_apply_pow he.ne', vonMangoldt_apply_prime hp.nat_prime]
        exact (Real.log_pos (mod_cast hp.nat_prime.one_lt)).ne'
      have h_res := residueClass_apply (isUnit_one : IsUnit (1 : ZMod q)) n
      have h_char_sum : (φ q : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q, ψ n =
          if (n : ZMod q) = 1 then 1 else 0 := by
        have h1 : (φ q : ℂ)⁻¹ * (∑ ψ : DirichletCharacter ℂ q, ψ n) * (vonMangoldt n : ℂ) =
            (if (n : ZMod q) = 1 then 1 else 0) * (vonMangoldt n : ℂ) := by
          have h2 : ((residueClass (1 : ZMod q) n : ℝ) : ℂ) =
              (φ q : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q, ψ n * (vonMangoldt n : ℂ) := by
            simpa [mul_comm, Finset.mul_sum] using h_res
          rw [mul_assoc, Finset.sum_mul, ← h2]
          simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator, Set.mem_ofPred_eq]
          split_ifs <;> simp
        exact mul_right_cancel₀ hΛ_ne h1
      have h_re_eq : ((vonMangoldtRay k η n).re : ℂ) = vonMangoldtRay k η n :=
        Complex.ext (by simp) (by simpa using (vonMangoldtRay_im_eq_zero k hη_im n).symm)
      simp only [a, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, smul_eq_mul,
        vonMangoldtRay_mul_normRayClassChar, Finset.sum_sub_distrib, ← Finset.sum_mul, ← mul_sub,
        lambdaRayResidueClass]
      rw [← mul_assoc, h_char_sum]
      split_ifs <;> simp [h_re_eq]
    · have h0 : vonMangoldtK k n = 0 := vonMangoldtK_eq_zero_of_not_isPrimePow k hn_pp
      have h0' : vonMangoldtRay k η n = 0 := vonMangoldtRay_eq_zero_of_not_isPrimePow k η hn_pp
      simp [a, lambdaRayResidueClass, vonMangoldtRay_mul_normRayClassChar, h0, h0']
  let D (ψ : DirichletCharacter ℂ q) : ℂ :=
    logDeriv (entireRayHeckeL k
        (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) s -
      logDeriv (entireRayHeckeL k (normRayClassChar k ψ)) s
  have h_series (ψ : DirichletCharacter ℂ q) :
      LSeriesHasSum (a ψ) s ((if (normRayClassChar k ψ).IsPrincipal then (1 : ℂ) else 0) / (s - 1) + D ψ) := by
    let χ_tw := DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η
    obtain ⟨L_tw, hL_tw, -⟩ := exists_entire_rayHeckeL_ne_zero_of_re_gt k hm_mul χ_tw
    have hχ_tw_le (I : Ideal (𝓞 k)) : ‖χ_tw I‖ ≤ 1 := by
      rw [DedekindZetaZeroFree.LargeSieve.RayOperations.mul_apply, norm_mul, normRayClassChar_apply]
      split_ifs
      · simp
      · exact (mul_le_mul (ψ.norm_le_one _) (hη_le I) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h_tw_sum := hL_tw.LSeriesHasSum_vonMangoldtRay hχ_tw_le hs
    rw [← entireRayHeckeL_eq_of_isEntireRayHeckeL hL_tw] at h_tw_sum
    have h_sub := (LSeriesHasSum_mul_vonMangoldtK k ψ hs).sub h_tw_sum
    have h_val :
        ((if (normRayClassChar k ψ).IsPrincipal then (1 : ℂ) else 0) / (s - 1) -
            logDeriv (entireRayHeckeL k (normRayClassChar k ψ)) s) -
          ((if χ_tw.IsPrincipal then (1 : ℂ) else 0) / (s - 1) -
            logDeriv (entireRayHeckeL k χ_tw) s) =
          (if (normRayClassChar k ψ).IsPrincipal then (1 : ℂ) else 0) / (s - 1) + D ψ := by
      rw [ite_eq_right (hη_nonprin ψ)]
      dsimp only [D, χ_tw]
      ring
    rwa [h_val] at h_sub
  have h_card : ∑ ψ : DirichletCharacter ℂ q,
      (if (normRayClassChar k ψ).IsPrincipal then (1 : ℂ) else 0) =
      (Module.finrank ℚ (cycloSubfield k q) : ℂ) := by
    rw [Finset.sum_boole]
    exact_mod_cast card_isPrincipalNormChar_eq k q
  have h_total : LSeriesHasSum (∑ ψ : DirichletCharacter ℂ q, a ψ) s
      ((Module.finrank ℚ (cycloSubfield k q) : ℂ) / (s - 1) + ∑ ψ, D ψ) := by
    have h_sum := LSeriesHasSum.sum (S := univ) fun ψ _ ↦ h_series ψ
    simpa only [Finset.sum_add_distrib, ← Finset.sum_div, h_card] using h_sum
  have hs_sub_ne : s - 1 ≠ 0 := sub_ne_zero.2 (ne_of_apply_ne re hs.ne')
  have h_deg : (Module.finrank ℚ (cycloSubfield k q) : ℂ) * (cycloRelDeg k q : ℂ) = (φ q : ℂ) := by
    exact_mod_cast finrank_mul_cycloRelDeg k q
  have hh_ne : (cycloRelDeg k q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (cycloRelDeg_pos k q).ne'
  rw [LSeries_congr (fun _ ↦ h_orth _), (h_total.smul (φ q : ℂ)⁻¹).LSeries_eq, logDerivMeanRay]
  rw [← h_deg]
  field_simp [hs_sub_ne, hh_ne, show (Module.finrank ℚ (cycloSubfield k q) : ℂ) ≠ 0 from
    Nat.cast_ne_zero.2 Module.finrank_pos.ne']
  ring

/-- **Proposition `prop:polar`(b) for arbitrary real-valued non-principal `RayClassCharacter k m`.** -/
lemma integral_primeRemainderRay [NeZero q] (hm : m ≠ ⊥)
    (hη_le : ∀ I : Ideal (𝓞 k), ‖η I‖ ≤ 1)
    (hη_im : ∀ v : FinPlace k, (η v.asIdeal).im = 0)
    (hη_nonprin : ∀ ψ : DirichletCharacter ℂ q,
      ¬(DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η).IsPrincipal)
    {s : ℂ} (hs : 1 < s.re) :
    ∫ v : ℝ in Set.Ioi 0, primeRemainderRay k η q (Real.exp v) * Complex.exp ((1 - s) * v) =
      (logDerivMeanRay k η q s / s - re (logDerivMeanRay k η q 1)) / (s - 1) := by
  let F (r : ℕ) (v : ℝ) : ℂ := lambdaRaySum k η q r (rexp v) * cexp ((1 - s) * v)
  let P (j : ℕ) (v : ℝ) : ℂ := v ^ j * cexp ((1 - s) * v)
  let c : ℂ := re (logDerivMeanRay k η q 1)
  have hF_val (r : ℕ) :
      s / (cycloRelDeg k q * (s - 1)) + logDerivMeanRay k η q s =
        (s + r - 1) * ∫ v in Set.Ioi 0, F r v :=
    (LSeries_lambdaRayResidueClass_eq_add_logDerivMeanRay hm hη_le hη_im hη_nonprin hs).symm.trans
      (LSeries_lambdaRayResidueClass (fun v ↦ hη_le v.asIdeal) hs r)
  set α : ℝ := (s.re - 1) / 2
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hF_int (r : ℕ) : IntegrableOn (F r) (Set.Ioi 0) :=
    integrableOn_laplace_of_abs_le (C := 2 * Module.finrank ℚ k * (1 / α + 1)) (α := α)
      (by fun_prop [lambdaRaySum])
      (fun v hv ↦ by
        have hlin : v + 1 ≤ (1 / α + 1) * rexp (α * v) := by
          have h1 : α * v + 1 ≤ rexp (α * v) := Real.add_one_le_exp _
          have h2 : 1 ≤ rexp (α * v) := Real.one_le_exp (by positivity)
          have h3 : v ≤ (1 / α) * rexp (α * v) := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hα_pos]
            linarith
          nlinarith
        calc |lambdaRaySum k η q r (rexp v)| ≤ 2 * Module.finrank ℚ k * (v + 1) :=
              abs_lambdaRaySum_exp_le (fun w ↦ hη_le w.asIdeal) r hv
          _ ≤ 2 * Module.finrank ℚ k * ((1 / α + 1) * rexp (α * v)) := by gcongr
          _ = 2 * Module.finrank ℚ k * (1 / α + 1) * rexp (α * v) := by ring)
      (by dsimp only [α]; linarith)
  have hs_sub_ne : s - 1 ≠ 0 := sub_ne_zero.2 (ne_of_apply_ne re hs.ne')
  have hs_ne : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hP_val (j : ℕ) : ∫ v in Set.Ioi 0, P j v = j ! / (s - 1) ^ (j + 1) := by
    simpa only [neg_sub] using laplace_pow (s := s - 1) (by simpa using hs) j
  have hP_int (j : ℕ) : IntegrableOn (P j) (Set.Ioi 0) :=
    .of_integral_ne_zero (by simp [hP_val, j.factorial_ne_zero, hs_sub_ne])
  have h_split (v : ℝ) : primeRemainderRay k η q (rexp v) * cexp ((1 - s) * v) =
      F 0 v - F 1 v - (cycloRelDeg k q : ℂ)⁻¹ * P 1 v - c * P 0 v := by
    simp [F, P, c, primeRemainderRay, field]
  have h_integral : ∫ v : ℝ in Set.Ioi 0, primeRemainderRay k η q (rexp v) * cexp ((1 - s) * v) =
      (∫ v in Set.Ioi 0, F 0 v) - (∫ v in Set.Ioi 0, F 1 v) -
        (cycloRelDeg k q : ℂ)⁻¹ * (∫ v in Set.Ioi 0, P 1 v) - c * ∫ v in Set.Ioi 0, P 0 v := by
    unfold IntegrableOn at hF_int hP_int
    simp (disch := fun_prop) only [h_split, integral_sub, integral_const_mul]
  have hF_zero : ∫ v in Set.Ioi 0, F 0 v =
      (s / (cycloRelDeg k q * (s - 1)) + logDerivMeanRay k η q s) / (s - 1) := by
    simp [hF_val 0, hs_sub_ne]
  have hF_one : ∫ v in Set.Ioi 0, F 1 v =
      (s / (cycloRelDeg k q * (s - 1)) + logDerivMeanRay k η q s) / s := by
    simp [hF_val 1, hs_ne]
  simp [h_integral, hF_zero, hF_one, hP_val, field]

lemma ofReal_re_logDerivMeanRay_one [NeZero q] (hm : m ≠ ⊥)
    (hη_le : ∀ I : Ideal (𝓞 k), ‖η I‖ ≤ 1)
    (hη_im : ∀ v : FinPlace k, (η v.asIdeal).im = 0)
    (hη_nonprin : ∀ ψ : DirichletCharacter ℂ q,
      ¬(DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η).IsPrincipal) :
    ((logDerivMeanRay k η q 1).re : ℂ) = logDerivMeanRay k η q 1 := by
  let F (s : ℂ) : ℂ := logDerivMeanRay k η q s / s - re (logDerivMeanRay k η q 1)
  have hF : AnalyticOnNhd ℂ F (ofReal '' Set.Ici 1) := by
    rintro _ ⟨x, hx : 1 ≤ x, rfl⟩
    exact ((analyticAt_logDerivMeanRay_of_one_le_re (η := η) (q := q) hm (by simpa)).div
      analyticAt_id (ofReal_ne_zero.2 (by positivity))).sub analyticAt_const
  have h_real (x : ℝ) (hx : 1 < x) : (F x).im = 0 := by
    have h_eq : F x =
        (∫ v : ℝ in .Ioi 0, primeRemainderRay k η q (rexp v) * cexp ((1 - x : ℂ) * v)) * (x - 1) := by
      rw [integral_primeRemainderRay hm hη_le hη_im hη_nonprin (by simpa),
        div_mul_cancel₀ _ (mod_cast (by linarith : 0 < x - 1).ne')]
    rw [h_eq]
    norm_cast
  have h_im : Set.EqOn (fun x : ℝ ↦ (F x).im) 0 (.Ici 1) :=
    hF.im_ofReal.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ici
      (z₀ := 2) (by simp) ((lt_mem_nhds (by norm_num)).mono h_real)
  exact Complex.ext (ofReal_re _) (by simpa [F, eq_comm] using h_im Set.self_mem_Ici)

/-- Residue of `logDerivMeanRay k η q` at any `ρ : ℂ` (generalizing `tendsto_sub_mul_logDerivMean`
to arbitrary `RayClassCharacter k m`): `(z - ρ) * logDerivMeanRay k η q z` tends to
`(∑ ψ, (ord_ρ L(ψ · η) - ord_ρ L(ψ))) / φ(q)` as `z → ρ` (`z ≠ ρ`). -/
lemma tendsto_sub_mul_logDerivMeanRay [NeZero q] (hm : m ≠ ⊥) (ρ : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - ρ) * logDerivMeanRay k η q z) (𝓝[≠] ρ)
      (𝓝 ((∑ ψ : DirichletCharacter ℂ q,
        (analyticOrderNatAt (entireRayHeckeL k
          (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) ρ -
          analyticOrderNatAt (entireRayHeckeL k (normRayClassChar k ψ)) ρ : ℂ)) / φ q)) := by
  have hm_q : Ideal.span {(q : 𝓞 k)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 (NeZero.ne q))
  have hm_mul : Ideal.span {(q : 𝓞 k)} * m ≠ ⊥ := mul_ne_zero hm_q hm
  have h_term (ψ : DirichletCharacter ℂ q) : Tendsto
      (fun z : ℂ ↦ (z - ρ) *
        (logDeriv (entireRayHeckeL k
          (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) z -
        logDeriv (entireRayHeckeL k (normRayClassChar k ψ)) z))
      (𝓝[≠] ρ)
      (𝓝 (analyticOrderNatAt (entireRayHeckeL k
          (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) ρ -
        analyticOrderNatAt (entireRayHeckeL k (normRayClassChar k ψ)) ρ)) := by
    simpa only [mul_sub] using
      (tendsto_sub_mul_logDeriv_entireRayHeckeL hm_mul _ ρ).sub
        (tendsto_sub_mul_logDeriv_entireRayHeckeL hm_q _ ρ)
  have h_sub : Tendsto (fun z : ℂ ↦ (z - ρ) * (Module.finrank ℚ (cycloSubfield k q) : ℂ))
      (𝓝[≠] ρ) (𝓝 0) := by
    simpa using (tendsto_sub_nhds_zero_iff.2 (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const
      (Module.finrank ℚ (cycloSubfield k q) : ℂ)
  have h_eq (z : ℂ) : (z - ρ) * logDerivMeanRay k η q z =
      (∑ ψ : DirichletCharacter ℂ q, (z - ρ) *
        (logDeriv (entireRayHeckeL k
            (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) z -
          logDeriv (entireRayHeckeL k (normRayClassChar k ψ)) z) -
        (z - ρ) * (Module.finrank ℚ (cycloSubfield k q) : ℂ)) / φ q := by
    simp [logDerivMeanRay, ← mul_sum, field]
  simpa only [h_eq, sub_zero] using
    ((tendsto_finsetSum univ fun ψ _ ↦ h_term ψ).sub h_sub).div_const (φ q : ℂ)

/-- Residue of `(logDerivMeanRay k η q z / z - κ) / (z - 1)` at any `ρ ∉ {0, 1}` (generalizing
`tendsto_logDerivMean_residue` to arbitrary `RayClassCharacter k m`). -/
lemma tendsto_logDerivMeanRay_residue [NeZero q] (hm : m ≠ ⊥) (κ : ℂ) {ρ : ℂ}
    (hρ₀ : ρ ≠ 0) (hρ₁ : ρ ≠ 1) :
    Tendsto (fun z : ℂ ↦ (z - ρ) * ((logDerivMeanRay k η q z / z - κ) / (z - 1))) (𝓝[≠] ρ)
      (𝓝 ((∑ ψ : DirichletCharacter ℂ q,
        (analyticOrderNatAt (entireRayHeckeL k (normRayClassChar k ψ)) ρ -
          analyticOrderNatAt (entireRayHeckeL k
            (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) ρ : ℂ)) /
        φ q / (ρ * (1 - ρ)))) := by
  let m_res : ℂ := (∑ ψ : DirichletCharacter ℂ q,
    (analyticOrderNatAt (entireRayHeckeL k
      (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) ρ -
      analyticOrderNatAt (entireRayHeckeL k (normRayClassChar k ψ)) ρ : ℂ)) / φ q
  have h_mean := tendsto_sub_mul_logDerivMeanRay (k := k) (η := η) (q := q) hm ρ
  have h_id : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] ρ) (𝓝 ρ) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h_lim : Tendsto (fun z : ℂ ↦ ((z - ρ) * logDerivMeanRay k η q z / z - (z - ρ) * κ) / (z - 1))
      (𝓝[≠] ρ) (𝓝 ((m_res / ρ - (ρ - ρ) * κ) / (ρ - 1))) :=
    (((h_mean.div h_id hρ₀).sub ((h_id.sub_const ρ).mul_const κ)).div
      (h_id.sub_const 1) (sub_ne_zero.2 hρ₁))
  convert h_lim using 2 with z
  · ring
  · simp only [m_res, sum_sub_distrib]
    field [sub_ne_zero.2 hρ₁, sub_ne_zero.2 hρ₁.symm]

/-- **Proposition `prop:polar`(c) for arbitrary real-valued non-principal `RayClassCharacter k m`:**
for any nonzero modulus `m` and real-valued `η : RayClassCharacter k m` whose twists with
`normRayClassChar k ψ` (`ψ mod q`) are non-principal, `v ↦ primeRemainderRay k η q (exp v)` is
polar with exact residue matching `ERH.main_of_polar_family`. -/
lemma isPolar_primeRemainderRay [NeZero q] (hm : m ≠ ⊥)
    (hη_le : ∀ I : Ideal (𝓞 k), ‖η I‖ ≤ 1)
    (hη_im : ∀ v : FinPlace k, (η v.asIdeal).im = 0)
    (hη_nonprin : ∀ ψ : DirichletCharacter ℂ q,
      ¬(DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η).IsPrincipal) :
    IsPolar (fun v : ℝ ↦ primeRemainderRay k η q (Real.exp v)) fun s : ℂ ↦
      (∑ ψ : DirichletCharacter ℂ q,
        (analyticOrderNatAt (entireRayHeckeL k (normRayClassChar k ψ)) s -
          analyticOrderNatAt (entireRayHeckeL k
            (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) s : ℂ)) /
        φ q / (s * (1 - s)) := by
  let c : ℝ := re (logDerivMeanRay k η q 1)
  let F (s : ℂ) : ℂ := logDerivMeanRay k η q s / s - c
  have h_meas : Measurable fun v : ℝ ↦ primeRemainderRay k η q (rexp v) := by
    fun_prop [primeRemainderRay, lambdaRaySum]
  have h_mero : Meromorphic fun s : ℂ ↦ F s / (s - 1) := by
    intro s
    have h_each (ψ : DirichletCharacter ℂ q) : MeromorphicAt (fun z : ℂ ↦
        logDeriv (entireRayHeckeL k
            (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) z -
          logDeriv (entireRayHeckeL k (normRayClassChar k ψ)) z) s :=
      ((analyticAt_entireRayHeckeL k _ s).deriv.meromorphicAt.div
        (analyticAt_entireRayHeckeL k _ s).meromorphicAt).sub
        ((analyticAt_entireRayHeckeL k _ s).deriv.meromorphicAt.div
        (analyticAt_entireRayHeckeL k _ s).meromorphicAt)
    have h_sum : MeromorphicAt (fun z : ℂ ↦ ∑ ψ : DirichletCharacter ℂ q,
        (logDeriv (entireRayHeckeL k
            (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) z -
          logDeriv (entireRayHeckeL k (normRayClassChar k ψ)) z)) s := by
      induction (Finset.univ : Finset (DirichletCharacter ℂ q)) using Finset.induction with
      | empty => simp [analyticAt_const.meromorphicAt]
      | insert ψ S hψ ih =>
        have heq : (fun z : ℂ ↦ ∑ χ ∈ insert ψ S,
              (logDeriv (entireRayHeckeL k
                (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k χ) η)) z -
                logDeriv (entireRayHeckeL k (normRayClassChar k χ)) z)) =
            fun z ↦ (logDeriv (entireRayHeckeL k
                (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k ψ) η)) z -
                logDeriv (entireRayHeckeL k (normRayClassChar k ψ)) z) +
              ∑ χ ∈ S, (logDeriv (entireRayHeckeL k
                (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (normRayClassChar k χ) η)) z -
                logDeriv (entireRayHeckeL k (normRayClassChar k χ)) z) :=
          funext fun z ↦ Finset.sum_insert hψ
        rw [heq]
        exact (h_each ψ).add ih
    have h_ldm : MeromorphicAt (logDerivMeanRay k η q) s :=
      (h_sum.sub analyticAt_const.meromorphicAt).div analyticAt_const.meromorphicAt
    exact ((h_ldm.div analyticAt_id.meromorphicAt).sub analyticAt_const.meromorphicAt).div
      (analyticAt_id.meromorphicAt.sub analyticAt_const.meromorphicAt)
  have h_transform (s : ℂ) (hs : 2 < s.re) : F s / (s - 1) =
      ∫ v : ℝ in Set.Ioi 0, primeRemainderRay k η q (rexp v) * cexp ((1 - s) * v) :=
    (integral_primeRemainderRay hm hη_le hη_im hη_nonprin (by linarith)).symm
  have h_growth (v : ℝ) (hv : 0 ≤ v) :
      |primeRemainderRay k η q (rexp v)| ≤ (|c| + 8 * Module.finrank ℚ k + 1) * rexp v := by
    have h1 := abs_primeRemainderRay_exp_le (k := k) (η := η) (q := q) (fun w ↦ hη_le w.asIdeal) hv
    have h_v : v ≤ rexp v := by linarith [Real.add_one_le_exp v]
    have h_one : 1 ≤ rexp v := Real.one_le_exp hv
    have h_inv : (cycloRelDeg k q : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (mod_cast cycloRelDeg_pos k q)
    calc |primeRemainderRay k η q (rexp v)|
        ≤ (4 * Module.finrank ℚ k + (cycloRelDeg k q : ℝ)⁻¹) * v +
            (4 * Module.finrank ℚ k + |c|) := h1
      _ ≤ (4 * Module.finrank ℚ k + 1) * rexp v + (4 * Module.finrank ℚ k + |c|) * rexp v := by
            have h_c : 0 ≤ 4 * (Module.finrank ℚ k : ℝ) + |c| := by positivity
            have h_k : 0 ≤ 4 * (Module.finrank ℚ k : ℝ) + (cycloRelDeg k q : ℝ)⁻¹ := by positivity
            nlinarith
      _ = (|c| + 8 * Module.finrank ℚ k + 1) * rexp v := by ring
  refine ⟨h_meas, |c| + 8 * Module.finrank ℚ k + 1, fun s ↦ F s / (s - 1), h_mero, h_growth,
    h_transform, fun ρ hρ ↦ ?_⟩
  obtain rfl | hρ₁ := eq_or_ne ρ 1
  · have hF : AnalyticAt ℂ F 1 :=
      ((analyticAt_logDerivMeanRay_of_one_le_re (η := η) (q := q) hm one_re.ge).div
        analyticAt_id one_ne_zero).sub analyticAt_const
    have hF_one : F 1 = 0 := by
      simp [F, c, ofReal_re_logDerivMeanRay_one hm hη_le hη_im hη_nonprin]
    have h_lim : Tendsto F (𝓝[≠] 1) (𝓝 0) := by
      simpa [hF_one] using hF.continuousAt.continuousWithinAt.tendsto
    simp only [sub_self, mul_zero, div_zero]
    exact h_lim.congr' (eventually_nhdsWithin_of_forall fun z hz ↦
      (mul_div_cancel₀ (F z) (sub_ne_zero.2 hz)).symm)
  · exact tendsto_logDerivMeanRay_residue (k := k) (η := η) (q := q) hm (c : ℂ)
      (ne_zero_of_re_pos hρ) hρ₁

/-- Every value of `quadRayClassChar k hδ_pos hδ_4` is real and has norm at most `1` (in fact lies
in `{0, 1, -1}`). -/
lemma quadRayClassChar_im_eq_zero_and_norm_le_one {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {δ : 𝓞 k}
    (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re) (hδ_4 : (4 : 𝓞 k) ∣ 1 + δ)
    (I : Ideal (𝓞 k)) :
    (quadRayClassChar k hδ_pos hδ_4 I).im = 0 ∧ ‖quadRayClassChar k hδ_pos hδ_4 I‖ ≤ 1 := by
  let η := quadRayClassChar k hδ_pos hδ_4
  have h_val : ∀ J : Ideal (𝓞 k), η J = 0 ∨ η J = 1 ∨ η J = -1 := by
    intro J
    induction J using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
      left
      change η ⊥ = 0
      exact (η.eq_zero_iff' ⊥).2 (Or.inl rfl)
    | h₂ u hu =>
      have hu1 : u = ⊤ := Ideal.isUnit_iff.1 hu
      right; left
      rw [hu1]; exact η.map_top'
    | h₃ J P hJ_ne hP ih =>
      have hP_prime : P.IsPrime := Ideal.isPrime_of_prime hP
      let v : FinPlace k := ⟨P, hP_prime, hP.ne_zero⟩
      have hv : η P = 0 ∨ η P = 1 ∨ η P = -1 := by
        change quadRayClassChar k hδ_pos hδ_4 v.asIdeal = 0 ∨
          quadRayClassChar k hδ_pos hδ_4 v.asIdeal = 1 ∨
          quadRayClassChar k hδ_pos hδ_4 v.asIdeal = -1
        rw [quadRayClassChar_apply_prime, quadCharPrime]
        split_ifs <;> simp
      rw [η.map_mul']
      rcases hv with h1 | h1 | h1 <;> rcases ih with h2 | h2 | h2 <;> simp [h1, h2]
  change (η I).im = 0 ∧ ‖η I‖ ≤ 1
  rcases h_val I with h | h | h <;> rw [h] <;> simp

/-- **Non-principality of `RayOperations.mul (normRayClassChar k ψ) (quadRayClassChar k hδ_pos hδ_4)`:**
for every totally real number field `k`, every `q ≥ 1`, every totally positive `δ : 𝓞 k` with
`(4 : 𝓞 k) ∣ 1 + δ`, `(Ideal.span {δ}).absNorm.Prime`, and `q.Coprime (Ideal.span {δ}).absNorm`,
and every Dirichlet character `ψ : DirichletCharacter ℂ q`, the twisted intrinsic ray-class
character `(ψ ∘ Nm) · η_δ` is NOT principal. -/
lemma not_isPrincipal_mul_quadRayClassChar {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {q : ℕ} [NeZero q] {δ : 𝓞 k}
    (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re) (hδ_4 : (4 : 𝓞 k) ∣ 1 + δ)
    (hδ_prime : (Ideal.span {δ}).absNorm.Prime)
    (h_cop : q.Coprime (Ideal.span {δ}).absNorm)
    (ψ : DirichletCharacter ℂ q) :
    ¬(DedekindZetaZeroFree.LargeSieve.RayOperations.mul
      (normRayClassChar k ψ) (quadRayClassChar k hδ_pos hδ_4)).IsPrincipal := by
  -- Transport `k` to an embedded copy `E' ⊆ Ω` via `Ω.fieldEmb k`.
  let e : k →+* Ω := Ω.fieldEmb k
  let E' : IntermediateField ℚ Ω := e.toRatAlgHom.fieldRange
  let eEquiv : k ≃ₐ[ℚ] E' := AlgEquiv.ofInjectiveField e.toRatAlgHom
  have : FiniteDimensional ℚ E' := eEquiv.toLinearEquiv.finiteDimensional
  have : NumberField E' := {}
  let ringEquiv : 𝓞 k ≃+* 𝓞 E' := NumberField.RingOfIntegers.mapRingEquiv eEquiv.toRingEquiv
  have h_absNorm_map (I : Ideal (𝓞 k)) : (I.map ringEquiv.toRingHom).absNorm = I.absNorm := by
    have hq_eqv : (𝓞 k ⧸ I) ≃+* (𝓞 E' ⧸ I.map ringEquiv.toRingHom) :=
      Ideal.quotientEquiv I (I.map ringEquiv.toRingHom) ringEquiv rfl
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot, Submodule.cardQuot,
      AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
    exact (Nat.card_congr hq_eqv.toEquiv).symm
  let δ' : 𝓞 E' := ringEquiv δ
  have hδ'_4 : (4 : 𝓞 E') ∣ 1 + δ' := by
    obtain ⟨c, hc⟩ := hδ_4
    refine ⟨ringEquiv c, ?_⟩
    simpa [δ', map_add, map_mul, map_one, map_ofNat] using congrArg ringEquiv hc
  have hδ'_ne : δ' ≠ 0 := by
    intro h0
    have hδ0 : δ = 0 := ringEquiv.injective (h0.trans (map_zero ringEquiv).symm)
    rw [hδ0, Ideal.span_singleton_zero, Ideal.absNorm_bot] at hδ_prime
    exact hδ_prime.ne_zero rfl
  have hδ'_norm : (Ideal.span {δ'}).absNorm = (Ideal.span {δ}).absNorm := by
    have hmap : (Ideal.span {δ}).map ringEquiv.toRingHom = Ideal.span {δ'} := by
      rw [Ideal.map_span, Set.image_singleton]; rfl
    rw [← hmap]
    exact h_absNorm_map (Ideal.span {δ})
  have hδ'_prime : (Ideal.span {δ'}).absNorm.Prime := hδ'_norm ▸ hδ_prime
  have hδ'_isPrime : (Ideal.span {δ'}).IsPrime := by
    have hne : Ideal.span {δ'} ≠ (⊥ : Ideal (𝓞 E')) := Ideal.span_singleton_eq_bot.not.2 hδ'_ne
    set S_fac := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ'})
    have h_prod : S_fac.prod = Ideal.span {δ'} :=
      associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors hne)
    have h_card : S_fac.card = 1 := by
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have h0 : S_fac = 0 := Multiset.card_eq_zero.1 (by omega)
        rw [h0, Multiset.prod_zero, Ideal.one_eq_top] at h_prod
        rw [← h_prod, Ideal.absNorm_top] at hδ'_prime
        exact hδ'_prime.ne_one rfl
      · have hpos1 : 0 < S_fac.card := by omega
        obtain ⟨P, hP_mem⟩ := Multiset.card_pos_iff_exists_mem.1 hpos1
        have h_card_erase : 0 < (S_fac.erase P).card := by
          rw [Multiset.card_erase_of_mem hP_mem]
          exact Nat.sub_pos_of_lt hgt
        obtain ⟨Q, hQ_mem⟩ := Multiset.card_pos_iff_exists_mem.1 h_card_erase
        have h_eq : Ideal.span {δ'} = P * (Q * ((S_fac.erase P).erase Q).prod) := by
          calc Ideal.span {δ'} = S_fac.prod := h_prod.symm
            _ = (P ::ₘ S_fac.erase P).prod := by rw [Multiset.cons_erase hP_mem]
            _ = P * (S_fac.erase P).prod := Multiset.prod_cons _ _
            _ = P * (Q ::ₘ (S_fac.erase P).erase Q).prod := by rw [Multiset.cons_erase hQ_mem]
            _ = P * (Q * ((S_fac.erase P).erase Q).prod) := by rw [Multiset.prod_cons]
        have hP_prime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP_mem
        have hQ_prime : Prime Q :=
          UniqueFactorizationMonoid.prime_of_normalized_factor Q (Multiset.mem_of_mem_erase hQ_mem)
        have hP_gt : 1 < P.absNorm := by
          have h1 : P.absNorm ≠ 1 := (Ideal.absNorm_eq_one_iff.not.2 (Ideal.isUnit_iff.not.1 hP_prime.not_isUnit))
          have h0 : P.absNorm ≠ 0 := (Ideal.absNorm_eq_zero_iff.not.2 hP_prime.ne_zero)
          omega
        have hQ_gt : 1 < Q.absNorm := by
          have h1 : Q.absNorm ≠ 1 := (Ideal.absNorm_eq_one_iff.not.2 (Ideal.isUnit_iff.not.1 hQ_prime.not_isUnit))
          have h0 : Q.absNorm ≠ 0 := (Ideal.absNorm_eq_zero_iff.not.2 hQ_prime.ne_zero)
          omega
        have h_dvd : P.absNorm * Q.absNorm ∣ (Ideal.span {δ'}).absNorm := by
          rw [h_eq, map_mul, map_mul, ← mul_assoc]
          exact dvd_mul_right _ _
        obtain ⟨c, hc⟩ := h_dvd
        have hc_pos : 0 < c := by
          rcases Nat.eq_zero_or_pos c with rfl | hcpos
          · rw [mul_zero] at hc; exact absurd hc hδ'_prime.ne_zero
          · exact hcpos
        have hP_dvd : P.absNorm ∣ (Ideal.span {δ'}).absNorm := by
          rw [hc]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        have hδ'_pos : 0 < (Ideal.span {δ'}).absNorm := hδ'_prime.pos
        rcases hδ'_prime.eq_one_or_self_of_dvd P.absNorm hP_dvd with h1 | h2
        · omega
        · rw [h2, mul_assoc] at hc
          have hQc : Q.absNorm * c = 1 := Nat.eq_of_mul_eq_mul_left hδ'_pos (by simpa using hc.symm)
          have hge : 2 ≤ Q.absNorm * c := by nlinarith
          omega
    obtain ⟨P, hP_eq⟩ := Multiset.card_eq_one.1 h_card
    have hP_mem : P ∈ S_fac := by rw [hP_eq]; simp
    have hI_eq : Ideal.span {δ'} = P := by rw [← h_prod, hP_eq, Multiset.prod_singleton]
    rw [hI_eq]
    exact Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hP_mem)
  let v₀ : FinPlace E' := ⟨Ideal.span {δ'}, hδ'_isPrime, Ideal.span_singleton_eq_bot.not.2 hδ'_ne⟩
  -- Pick `α : Ω` with `α ^ 2 - α + c' = 0` where `4 * c' = 1 + δ'`, so `(2 * α - 1) ^ 2 = -δ'`.
  let c' : 𝓞 E' := hδ'_4.choose
  have hc'_spec : (1 : 𝓞 E') + δ' = 4 * c' := hδ'_4.choose_spec
  let poly : Polynomial Ω := X ^ 2 - X + Polynomial.C (algebraMap E' Ω (c' : E'))
  have hpoly_deg : poly.degree ≠ 0 := by
    have hmon : poly.Monic := by
      have h1 : (X ^ 2 - X : Polynomial Ω).natDegree = 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow 2
        · simp
      have h2 : (X ^ 2 - X : Polynomial Ω).Monic :=
        (Polynomial.monic_X_pow 2).sub_of_left (by rw [Polynomial.degree_X, Polynomial.degree_X_pow]; norm_num)
      exact h2.add_of_left (by
        refine lt_of_le_of_lt Polynomial.degree_C_le ?_
        rw [Polynomial.degree_eq_natDegree h2.ne_zero, h1]; norm_num)
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero]
    have hnd : poly.natDegree = 2 := by
      have h1 : (X ^ 2 - X : Polynomial Ω).natDegree = 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow 2
        · simp
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact h1
      · simp [h1]
    rw [hnd]; norm_num
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root poly hpoly_deg
  have hα_eq : α ^ 2 - α + algebraMap E' Ω (c' : E') = 0 := by
    simpa [poly, Polynomial.IsRoot.def] using hα_root
  have h2α_sq : (2 * α - 1) ^ 2 = -(algebraMap E' Ω (δ' : E')) := by
    have h4c : algebraMap E' Ω ((1 : 𝓞 E') + δ' : E') = 4 * algebraMap E' Ω (c' : E') := by
      have := congrArg (fun z : 𝓞 E' ↦ algebraMap E' Ω (z : E')) hc'_spec
      simpa [map_add, map_mul, map_one, map_ofNat] using this
    have h4c' : (1 : Ω) + algebraMap E' Ω (δ' : E') = 4 * algebraMap E' Ω (c' : E') := by
      simpa [map_add, map_one] using h4c
    linear_combination 4 * hα_eq + h4c'
  -- Show `∃ g ∈ ker (cyclotomicCharMod Ω q), g • α = 1 - α` via inertia at `v₀ = (δ')`.
  have h_exists_g : ∃ g : Gal(Ω/E'), cyclotomicCharMod Ω q g = 1 ∧ g • α = 1 - α := by
    by_contra h_all
    push Not at h_all
    -- Every `g ∈ ker (cyclotomicCharMod Ω q)` fixes `α`, hence `2 * α - 1` lies in the fixed field `K_cyc`.
    have h_fix_α (g : Gal(Ω/E')) (hg : cyclotomicCharMod Ω q g = 1) : g • α = α := by
      have hsq : (g • α) ^ 2 - g • α + algebraMap E' Ω (c' : E') = 0 := by
        have := congrArg g hα_eq
        rw [_root_.map_zero, map_add, map_sub, map_pow, AlgEquiv.commutes] at this
        exact this
      have hfac : (g • α - α) * (g • α - (1 - α)) = 0 := by linear_combination hsq - hα_eq
      rcases mul_eq_zero.1 hfac with h1 | h2
      · exact sub_eq_zero.1 h1
      · exact absurd (sub_eq_zero.1 h2) (h_all g hg)
    let U : Subgroup Gal(Ω/E') := (cyclotomicCharMod (Γ := Gal(Ω/E')) Ω q).ker
    have : Fact U.IsOpen := ⟨(isOpen_ker_cyclotomicCharMod (Γ := Gal(Ω/E')) (N := q)).out⟩
    let K_cyc : IntermediateField E' Ω := fixedFieldOf U
    -- `inertiaGroup Gal(Ω/E') (placeOver v₀) ≤ U` because `q.Coprime v₀.q`.
    have hA₀_q : (placeOver v₀) (q : Ω) = 1 := by
      have hle : (placeOver v₀) (q : Ω) ≤ 1 := ((placeOver v₀).valuation_le_one_iff _).2 (natCast_mem _ q)
      have hnot_lt : ¬(placeOver v₀) (q : Ω) < 1 := by
        intro hlt
        have hq_mem : (q : 𝓞 E') ∈ v₀.asIdeal := v₀.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.1 hlt
        have hq_dvd : v₀.q ∣ (Ideal.span {(q : 𝓞 E')}).absNorm :=
          map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.2 hq_mem)
        have h_span_norm : (Ideal.span {(q : 𝓞 E')}).absNorm = q ^ Module.finrank ℚ E' := by
          have h_eq : (q : 𝓞 E') = algebraMap ℤ (𝓞 E') (q : ℤ) := by simp
          rw [h_eq, Ideal.absNorm_span_singleton, Algebra.norm_algebraMap, RingOfIntegers.rank]
          simp [Int.natAbs_pow]
        rw [h_span_norm] at hq_dvd
        have hv₀_p : v₀.q.Prime := hδ'_prime
        have hdvd_q : v₀.q ∣ q := hv₀_p.dvd_of_dvd_pow hq_dvd
        have hv₀_eq : v₀.q = (Ideal.span {δ}).absNorm := hδ'_norm
        exact hv₀_p.ne_one (Nat.eq_one_of_dvd_one (h_cop ▸ Nat.dvd_gcd hdvd_q (dvd_of_eq hv₀_eq)))
      exact le_antisymm hle (not_lt.1 hnot_lt)
    have h_iner_le : inertiaGroup Gal(Ω/E') (placeOver v₀) ≤ U := by
      intro g hg
      change cyclotomicCharMod Ω q g = 1
      apply Units.ext
      rw [Units.val_one]
      have h_val_one : (cyclotomicCharMod Ω q g).val = (1 : ℕ) := by
        refine cyclotomicCharMod_eq_iff.2 fun ζ hζ ↦ ?_
        rw [pow_one]
        by_contra hne
        have h_sub_lt : (placeOver v₀).valuation (g • ζ - ζ) < 1 := by
          have hζ_le : (placeOver v₀).valuation ζ ≤ 1 := by
            have h1 : (placeOver v₀).valuation ζ ^ q = 1 := by rw [← map_pow, hζ, map_one]
            by_contra hgt
            push Not at hgt
            have : 1 < (placeOver v₀).valuation ζ ^ q := one_lt_pow₀ hgt (NeZero.ne q)
            exact this.ne' h1
          simpa [pow_one] using hg.2 ζ hζ_le
        -- `g • ζ / ζ` is a nontrivial `q`-th root of unity, so `g • ζ - ζ` divides `q` in `placeOver v₀`.
        set η₀ : Ω := g • ζ / ζ
        have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (NeZero.ne q)] at hζ; exact zero_ne_one hζ
        have hη₀_ne : η₀ ≠ 1 := fun h1 ↦ hne (by simpa [η₀, div_eq_one_iff_eq hζ_ne] using h1)
        have hη₀_pow : η₀ ^ q = 1 := by
          have hgζ : (g • ζ) ^ q = 1 := by rw [AlgEquiv.smul_def, ← map_pow, hζ, map_one]
          simp only [η₀, div_pow, hgζ, hζ, div_one]
        have h_sum_zero : ∑ i ∈ Finset.range q, η₀ ^ i = 0 := by
          have h1 := geom_sum_mul η₀ q
          rw [hη₀_pow, sub_self] at h1
          exact (mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hη₀_ne)
        have h_q_eq : (q : Ω) = ∑ i ∈ Finset.range q, (1 - η₀ ^ i) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one, h_sum_zero,
            sub_zero]
        have h_eta_sub : (placeOver v₀).valuation (1 - η₀) < 1 := by
          have hζ_val : (placeOver v₀).valuation ζ = 1 := by
            have h1 : (placeOver v₀).valuation ζ ^ q = 1 := by rw [← map_pow, hζ, map_one]
            by_contra hne1
            rcases lt_or_gt_of_ne hne1 with hlt | hgt
            · exact (pow_lt_one₀ _root_.zero_le hlt (NeZero.ne q)).ne h1
            · exact (one_lt_pow₀ hgt (NeZero.ne q)).ne' h1
          have h_eq : 1 - η₀ = -(g • ζ - ζ) / ζ := by
            dsimp only [η₀]; field_simp [hζ_ne]; ring
          rw [h_eq, map_div₀, Valuation.map_neg, hζ_val, div_one]
          exact h_sub_lt
        have h_q_lt : (placeOver v₀).valuation (q : Ω) < 1 := by
          rw [h_q_eq]
          refine (placeOver v₀).valuation.map_sum_lt one_ne_zero fun i _ ↦ ?_
          have h_fac : 1 - η₀ ^ i = (1 - η₀) * ∑ j ∈ Finset.range i, η₀ ^ j := by
            have h1 := geom_sum_mul η₀ i
            calc 1 - η₀ ^ i = -(η₀ ^ i - 1) := by ring
              _ = -((∑ j ∈ Finset.range i, η₀ ^ j) * (η₀ - 1)) := by rw [h1]
              _ = (1 - η₀) * ∑ j ∈ Finset.range i, η₀ ^ j := by ring
          rw [h_fac, map_mul]
          have h_sum_le : (placeOver v₀).valuation (∑ j ∈ Finset.range i, η₀ ^ j) ≤ 1 := by
            refine (placeOver v₀).valuation.map_sum_le fun j _ ↦ ?_
            have hη_le : (placeOver v₀).valuation η₀ ≤ 1 := by
              have h1 : (placeOver v₀).valuation η₀ ^ q = 1 := by rw [← map_pow, hη₀_pow, map_one]
              by_contra hgt; push Not at hgt
              exact (one_lt_pow₀ hgt (NeZero.ne q)).ne' h1
            rw [map_pow]; exact pow_le_one₀ _root_.zero_le hη_le
          exact (mul_le_mul_of_nonneg_left h_sum_le _root_.zero_le).trans_lt (by simpa using h_eta_sub)
        exact h_q_lt.ne hA₀_q
      simpa using h_val_one
    -- Since `inertiaGroup ≤ U`, `v₀` is unramified in `K_cyc / E'`, contradicting `(2α - 1)^2 = -δ'`.
    obtain ⟨w₀, hw₀, hbelow⟩ := v₀.isPlaceOver_placeOver.exists_above (L := K_cyc)
    have h_ram1 : w₀.asIdeal.ramificationIdx (𝓞 E') = 1 :=
      (v₀.isPlaceOver_placeOver.ramification_in_tower U hw₀).2.1 h_iner_le
    have h2α_mem : 2 * α - 1 ∈ K_cyc := by
      change ∀ g : U, g.1 • (2 * α - 1) = 2 * α - 1
      intro g
      change g.1 (2 * α - 1) = 2 * α - 1
      rw [map_sub, map_mul, map_ofNat, map_one, show g.1 α = α from h_fix_α g.1 g.2]
    let z : K_cyc := ⟨2 * α - 1, h2α_mem⟩
    have hz_sq : z ^ 2 = -(algebraMap E' K_cyc (δ' : E')) := by
      apply Subtype.ext
      simpa [z] using h2α_sq
    have hz_int : IsIntegral ℤ z := by
      have hsq_int : IsIntegral ℤ (z ^ 2) := by
        rw [hz_sq]
        exact (δ'.2.map (algebraMap E' K_cyc).toIntAlgHom).neg
      exact hsq_int.of_pow two_pos
    let z₀ : 𝓞 K_cyc := ⟨z, hz_int⟩
    have hz₀_sq : z₀ ^ 2 = -(algebraMap (𝓞 E') (𝓞 K_cyc) δ') := by
      apply Subtype.ext
      change z ^ 2 = -(algebraMap E' K_cyc (δ' : E'))
      exact hz_sq
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hz₀_sq
      have h1 : (δ' : E') = 0 := (algebraMap E' K_cyc).injective (by
        have h_val : -(algebraMap E' K_cyc (δ' : E')) = 0 :=
          congrArg (fun u : 𝓞 K_cyc ↦ (u : K_cyc)) hz₀_sq.symm
        simpa using neg_eq_zero.1 h_val)
      exact hδ'_ne (Subtype.ext h1)
    have h_span_eq : Ideal.span {z₀} ^ 2 = Ideal.map (algebraMap (𝓞 E') (𝓞 K_cyc)) v₀.asIdeal := by
      rw [Ideal.span_singleton_pow, hz₀_sq, Ideal.span_singleton_neg, Ideal.map_span,
        Set.image_singleton]
    have h_map_ne : Ideal.map (algebraMap (𝓞 E') (𝓞 K_cyc)) v₀.asIdeal ≠ ⊥ := by
      rw [← h_span_eq]
      exact pow_ne_zero 2 (Ideal.span_singleton_eq_bot.not.2 hz₀_ne)
    have h_ram_count : w₀.asIdeal.ramificationIdx (𝓞 E') =
        (UniqueFactorizationMonoid.normalizedFactors
          (Ideal.map (algebraMap (𝓞 E') (𝓞 K_cyc)) v₀.asIdeal)).count w₀.asIdeal := by
      have : w₀.asIdeal.LiesOver v₀.asIdeal :=
        ⟨congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hbelow.symm⟩
      have : w₀.asIdeal.IsPrime := w₀.isPrime
      have : NeZero w₀.asIdeal := ⟨w₀.ne_bot⟩
      exact Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
        v₀.asIdeal w₀.asIdeal h_map_ne
    rw [h_ram1, ← h_span_eq, UniqueFactorizationMonoid.normalizedFactors_pow,
      Multiset.count_nsmul] at h_ram_count
    omega
  obtain ⟨g₀, hg₀_cyc, hg₀_α⟩ := h_exists_g
  -- Apply Chebotarev to `W = {g ∈ Gal(Ω/E') | cyclotomicCharMod Ω q g = 1 ∧ g • α = 1 - α}`.
  let W : Set Gal(Ω/E') := {g : Gal(Ω/E') | cyclotomicCharMod Ω q g = 1 ∧ g • α = 1 - α}
  have hW_ne : W.Nonempty := ⟨g₀, hg₀_cyc, hg₀_α⟩
  have hW_open : IsOpen W := by
    have h1 : IsOpen {g : Gal(Ω/E') | cyclotomicCharMod Ω q g = 1} :=
      (isOpen_ker_cyclotomicCharMod (Γ := Gal(Ω/E')) (N := q)).out
    have h2 : IsOpen {g : Gal(Ω/E') | g • α = 1 - α} := by
      have h_eq : {g : Gal(Ω/E') | g • α = 1 - α} =
          (fun h : Gal(Ω/E') ↦ g₀ * h) '' (MulAction.stabilizer Gal(Ω/E') α : Set Gal(Ω/E')) := by
        ext h
        constructor
        · intro hh
          refine ⟨g₀⁻¹ * h, ?_, by simp⟩
          change (g₀⁻¹ * h) • α = α
          rw [mul_smul, hh, inv_smul_eq_iff, hg₀_α]
        · rintro ⟨x, hx, rfl⟩
          change (g₀ * x) • α = 1 - α
          rw [mul_smul, show x • α = α from hx, hg₀_α]
      rw [h_eq]
      exact (Homeomorph.mulLeft g₀).isOpenMap _ (IsProGalois.isOpen_stabilizer (Γ := Gal(Ω/E')) α)
    exact h1.inter h2
  let S : Set (FinPlace E') := {w : FinPlace E' | (q : 𝓞 E') * δ' ∈ w.asIdeal}
  have hS_fin : S.Finite := by
    have hne : (q : 𝓞 E') * δ' ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne q)) hδ'_ne
    simpa [S, ← Ideal.dvd_span_singleton] using
      Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.2 hne)
  obtain ⟨w, hw_notS, hw_prime, A, hAw, σ, ⟨hσ_cyc, hσ_α⟩, hσ_frob, -⟩ :=
    New.chebotarev hW_open hW_ne hS_fin
  have hq_not_w : (q : 𝓞 E') ∉ w.asIdeal := fun hq_mem ↦
    hw_notS (w.asIdeal.mul_mem_right δ' hq_mem)
  have hδ'_not_w : δ' ∉ w.asIdeal := fun hδ_mem ↦
    hw_notS (w.asIdeal.mul_mem_left (q : 𝓞 E') hδ_mem)
  -- `w.q ≡ 1 [MOD q]`.
  have hAq : A q = 1 := le_antisymm
    ((A.valuation_le_one_iff _).2 (natCast_mem A q))
    (not_lt.1 fun hlt ↦ hq_not_w (hAw.valuation_natCast_lt_one_iff.1 hlt))
  have hw_mod_q : (w.q : ZMod q) = 1 := by
    rw [← hσ_frob.cyclotomicCharMod_eq hAq, hσ_cyc, Units.val_one]
  -- `X^2 - X + c'` has no root mod `w.asIdeal`, so `quadCharPrime E' δ' w = -1`.
  have h_no_root : ¬∃ x : 𝓞 E', x ^ 2 - x + c' ∈ w.asIdeal := by
    rintro ⟨x, hx⟩
    have hA_mem_of_int {t : Ω} (ht : IsIntegral ℤ t) : t ∈ A :=
      Subring.isIntegrallyClosedIn_iff.mp inferInstance ht.tower_top
    have h_α_mem : α ∈ A := by
      have hα_int : IsIntegral ℤ α := by
        have h1 : IsIntegral (𝓞 E') α :=
          ⟨X ^ 2 - X + C c', by
            have h2 : (X ^ 2 - X : Polynomial (𝓞 E')).Monic :=
              (Polynomial.monic_X_pow 2).sub_of_left
                (by rw [Polynomial.degree_X, Polynomial.degree_X_pow]; norm_num)
            exact h2.add_of_left (lt_of_le_of_lt Polynomial.degree_C_le
              (by rw [Polynomial.degree_eq_natDegree h2.ne_zero,
                Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp)]; norm_num)),
            by
              simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
                Polynomial.eval₂_X, Polynomial.eval₂_C]
              exact hα_eq⟩
        exact isIntegral_trans (A := 𝓞 E') _ h1
      exact hA_mem_of_int hα_int
    have h_prod_lt : A.valuation ((α - algebraMap E' Ω (x : E')) *
        (α - (1 - algebraMap E' Ω (x : E')))) < 1 := by
      have h_id : (α - algebraMap E' Ω (x : E')) * (α - (1 - algebraMap E' Ω (x : E'))) =
          -(algebraMap E' Ω ((x ^ 2 - x + c' : 𝓞 E') : E')) := by
        push_cast [map_add, map_sub, map_pow]
        linear_combination hα_eq
      rw [h_id, Valuation.map_neg]
      exact (hAw (x ^ 2 - x + c')).2 hx
    have h_case : A.valuation (α - algebraMap E' Ω (x : E')) < 1 ∨
        A.valuation (α - (1 - algebraMap E' Ω (x : E'))) < 1 := by
      rw [map_mul] at h_prod_lt
      by_contra h_neither
      push Not at h_neither
      exact h_prod_lt.not_ge (one_le_mul_of_one_le_of_one_le h_neither.1 h_neither.2)
    have h_frob_lt (y : 𝓞 E') (hy : A.valuation (α - algebraMap E' Ω (y : E')) < 1) :
        A.valuation (σ • α - α) < 1 := by
      have hσy : σ • algebraMap E' Ω (y : E') = algebraMap E' Ω (y : E') :=
        AlgEquiv.commutes σ (y : E')
      have h_frob_α : A.valuation (σ • α - α ^ w.q) < 1 :=
        hσ_frob.2 α ((A.valuation_le_one_iff _).2 h_α_mem)
      have hy_mem : algebraMap E' Ω (y : E') ∈ A :=
        hA_mem_of_int ((NumberField.RingOfIntegers.isIntegral_coe y).map (algebraMap E' Ω).toIntAlgHom)
      have h_frob_y : A.valuation (algebraMap E' Ω (y : E') - (algebraMap E' Ω (y : E')) ^ w.q) < 1 := by
        have h := hσ_frob.2 (algebraMap E' Ω (y : E')) ((A.valuation_le_one_iff _).2 hy_mem)
        rwa [hσy] at h
      have h_pow_diff : A.valuation (α ^ w.q - (algebraMap E' Ω (y : E')) ^ w.q) < 1 := by
        have h_fac : α ^ w.q - (algebraMap E' Ω (y : E')) ^ w.q =
            (α - algebraMap E' Ω (y : E')) *
              ∑ i ∈ Finset.range w.q, α ^ i * (algebraMap E' Ω (y : E')) ^ (w.q - 1 - i) := by
          rw [mul_comm, geom_sum₂_mul]
        rw [h_fac, map_mul]
        have h_le1 : A.valuation (∑ i ∈ Finset.range w.q,
            α ^ i * (algebraMap E' Ω (y : E')) ^ (w.q - 1 - i)) ≤ 1 := by
          refine A.valuation.map_sum_le fun i _ ↦ ?_
          rw [map_mul, map_pow, map_pow]
          exact mul_le_one' (pow_le_one₀ _root_.zero_le ((A.valuation_le_one_iff _).2 h_α_mem))
            (pow_le_one₀ _root_.zero_le ((A.valuation_le_one_iff _).2 hy_mem))
        exact (mul_le_mul_of_nonneg_left h_le1 _root_.zero_le).trans_lt (by simpa using hy)
      have h_split : σ • α - α =
          (σ • α - α ^ w.q) + (α ^ w.q - (algebraMap E' Ω (y : E')) ^ w.q) -
            (algebraMap E' Ω (y : E') - (algebraMap E' Ω (y : E')) ^ w.q) -
            (α - algebraMap E' Ω (y : E')) := by ring
      rw [h_split]
      exact (A.valuation.map_sub _ _).trans_lt (max_lt
        ((A.valuation.map_sub _ _).trans_lt (max_lt
          ((A.valuation.map_add _ _).trans_lt (max_lt h_frob_α h_pow_diff)) h_frob_y)) hy)
    have h_diff_lt : A.valuation (1 - 2 * α) < 1 := by
      have h_eq : 1 - 2 * α = σ • α - α := by rw [hσ_α]; ring
      rw [h_eq]
      rcases h_case with h1 | h2
      · exact h_frob_lt x h1
      · exact h_frob_lt (1 - x) (by simpa [map_sub, map_one] using h2)
    have hδ'_lt : A.valuation (algebraMap E' Ω (δ' : E')) < 1 := by
      have h_sq : -(algebraMap E' Ω (δ' : E')) = (1 - 2 * α) ^ 2 := by linear_combination -h2α_sq
      rw [← Valuation.map_neg, h_sq, map_pow]
      exact pow_lt_one₀ _root_.zero_le h_diff_lt two_ne_zero
    exact hδ'_not_w ((hAw δ').1 hδ'_lt)
  -- Transport `w` back to `v : FinPlace k` via `ringEquiv : 𝓞 k ≃+* 𝓞 E'`.
  let vIdeal : Ideal (𝓞 k) := w.asIdeal.comap ringEquiv.toRingHom
  have hv_ne_bot : vIdeal ≠ ⊥ := by
    intro h_bot
    apply w.ne_bot
    have h_eq : w.asIdeal = vIdeal.comap ringEquiv.symm.toRingHom := by
      ext y; change y ∈ w.asIdeal ↔ ringEquiv (ringEquiv.symm y) ∈ w.asIdeal; simp
    rw [h_eq, h_bot]
    exact Ideal.comap_bot_of_injective ringEquiv.symm.toRingHom ringEquiv.symm.injective
  let v : FinPlace k := ⟨vIdeal, Ideal.IsPrime.comap ringEquiv.toRingHom, hv_ne_bot⟩
  have hv_map : v.asIdeal.map ringEquiv.toRingHom = w.asIdeal :=
    Ideal.map_comap_of_surjective ringEquiv.toRingHom ringEquiv.surjective w.asIdeal
  have hv_q : v.q = w.q := by
    rw [FinPlace.q, FinPlace.q, ← hv_map]
    exact (h_absNorm_map v.asIdeal).symm
  have hδ_not_v : δ ∉ v.asIdeal := fun hmem ↦ hδ'_not_w hmem
  have h_no_root_k : ¬∃ x : 𝓞 k, x ^ 2 - x + hδ_4.choose ∈ v.asIdeal := by
    rintro ⟨x, hx⟩
    apply h_no_root
    refine ⟨ringEquiv x, ?_⟩
    have hc_eq : ringEquiv hδ_4.choose = c' := by
      have h1 : (4 : 𝓞 E') * ringEquiv hδ_4.choose = (4 : 𝓞 E') * c' := by
        rw [← hc'_spec, ← map_ofNat ringEquiv 4, ← map_mul, ← hδ_4.choose_spec, map_add, map_one]
      exact mul_left_cancel₀ (by norm_num) h1
    have hmem : ringEquiv (x ^ 2 - x + hδ_4.choose) ∈ w.asIdeal := hx
    simpa [map_add, map_sub, map_pow, hc_eq] using hmem
  have hη_v : quadRayClassChar k hδ_pos hδ_4 v.asIdeal = -1 := by
    rw [quadRayClassChar_apply_prime, quadCharPrime, ite_eq_right hδ_not_v, dite_eq_left hδ_4,
      ite_eq_right h_no_root_k]
  have h_cop_vq : q.Coprime v.q := by
    rw [hv_q, Nat.coprime_comm, ← ZMod.isUnit_iff_coprime, hw_mod_q]
    exact isUnit_one
  have h_sup_q : v.asIdeal ⊔ Ideal.span {(q : 𝓞 k)} = ⊤ :=
    (sup_span_natCast_eq_top_iff_coprime v.ne_bot).2 h_cop_vq
  have h_sup_δ : v.asIdeal ⊔ Ideal.span {δ} = ⊤ := by
    by_contra hne
    have hle := v.isMaximal.eq_of_le hne le_sup_left
    exact hδ_not_v (hle ▸ (le_sup_right : Ideal.span {δ} ≤ v.asIdeal ⊔ Ideal.span {δ})
      (Ideal.subset_span rfl))
  have h_sup : v.asIdeal ⊔ (Ideal.span {(q : 𝓞 k)} * Ideal.span {δ}) = ⊤ := by
    rw [Ideal.sup_mul_eq_of_coprime_left h_sup_q, h_sup_δ]
  -- Evaluate `(normRayClassChar k ψ * quadRayClassChar k hδ_pos hδ_4) v.asIdeal = -1 ≠ 1`.
  intro h_prin
  have h1 := h_prin v.asIdeal v.ne_bot h_sup
  rw [DedekindZetaZeroFree.LargeSieve.RayOperations.mul_apply, normRayClassChar_apply,
    ite_eq_right v.ne_bot] at h1
  change ψ v.q * quadRayClassChar k hδ_pos hδ_4 v.asIdeal = 1 at h1
  rw [hv_q, hw_mod_q, map_one, one_mul, hη_v] at h1
  norm_num at h1

end IntrinsicRayRemainder

/-! ### Stage-2 Seam-2 mixed prime remainder (`-ζ'_ℚ/ζ_ℚ + (1/[k:ℚ]) L'_k/L_k(·, η)`) -/

section IntrinsicMixedRemainder

variable (k : Type) [Field k] [NumberField k] {m : Ideal (𝓞 k)}
  (η : DedekindZetaZeroFree.RayClassCharacter k m)

/-- The Stage-2 Seam-2 mixed prime weight `Λ(n) - (1 / [k : ℚ]) Re (vonMangoldtRay k η n)`. -/
def lambdaMixed (n : ℕ) : ℝ :=
  vonMangoldt n - (vonMangoldtRay k η n).re / Module.finrank ℚ k

/-- The sum `y ^ (-r) ∑_{1 ≤ n ≤ y} lambdaMixed k η n * n ^ (r - 1)`, used for `r = 0, 1`. -/
def lambdaMixedSum (r : ℕ) (y : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊y⌋₊, lambdaMixed k η n / n * n ^ r) / y ^ r

/-- The Stage-2 Seam-2 mixed log-derivative `G_{mix}(k, η, s) = (1 / [k : ℚ]) ℒ'_η/ℒ_η(s) - ℒ'_{ℚ,1}/ℒ_{ℚ,1}(s) - 1`.
At `s = 1`, its real part is the exact intrinsic Colmez constant
`-1 - γ + (1 / [k : ℚ]) Re (L'_k/L_k)(1, η)` (`re_logDerivMixed_one`). -/
def logDerivMixed (s : ℂ) : ℂ :=
  logDeriv (entireRayHeckeL k η) s / (Module.finrank ℚ k : ℂ) -
    logDeriv (entireRayHeckeL ℚ (normRayClassChar ℚ (1 : DirichletCharacter ℂ 1))) s - 1

/-- The Stage-2 Seam-2 mixed remainder
`R_{mix}(k, η, x) = ∑_{n ≤ x} lambdaMixed k η n * (1/n - 1/x) - log x - re G_{mix}(k, η, 1)`. -/
def primeRemainderMixed (x : ℝ) : ℝ :=
  lambdaMixedSum k η 0 x - lambdaMixedSum k η 1 x - x.log - re (logDerivMixed k η 1)

variable {k η}

lemma lambdaMixed_nonneg (hη_le : ∀ v : FinPlace k, ‖η v.asIdeal‖ ≤ 1) (n : ℕ) :
    0 ≤ lambdaMixed k η n := by
  have hk_pos : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have h1 : (vonMangoldtRay k η n).re ≤ Module.finrank ℚ k * vonMangoldt n :=
    ((Complex.re_le_norm _).trans (norm_vonMangoldtRay_le k hη_le n)).trans
      (vonMangoldtK_le_finrank_mul_vonMangoldt k n)
  rw [lambdaMixed, sub_nonneg, div_le_iff₀ hk_pos]
  linarith

lemma lambdaMixed_le_two_mul_vonMangoldt (hη_le : ∀ v : FinPlace k, ‖η v.asIdeal‖ ≤ 1) (n : ℕ) :
    lambdaMixed k η n ≤ 2 * vonMangoldt n := by
  have hk_pos : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have h1 : -(vonMangoldtRay k η n).re ≤ Module.finrank ℚ k * vonMangoldt n := by
    have h2 := ((Complex.abs_re_le_norm _).trans (norm_vonMangoldtRay_le k hη_le n)).trans
      (vonMangoldtK_le_finrank_mul_vonMangoldt k n)
    linarith [(abs_le.1 h2).1]
  have hdiv : -((vonMangoldtRay k η n).re / Module.finrank ℚ k) ≤ vonMangoldt n := by
    rw [← neg_div, div_le_iff₀ hk_pos]
    linarith
  rw [lambdaMixed]
  linarith

lemma abs_lambdaMixedSum_exp_le (hη_le : ∀ v : FinPlace k, ‖η v.asIdeal‖ ≤ 1) (r : ℕ)
    {v : ℝ} (hv : 0 ≤ v) :
    |lambdaMixedSum k η r (rexp v)| ≤ 2 * (v + 1) := by
  have hexp_ge : (1 : ℝ) ≤ rexp v := one_le_exp hv
  have hfloor_pos : 0 < ⌊rexp v⌋₊ := Nat.floor_pos.2 hexp_ge
  have hlog_le : Real.log ⌊rexp v⌋₊ ≤ v := by
    rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 hfloor_pos)]
    exact Nat.floor_le (exp_nonneg v)
  have h_sum_nn : 0 ≤ ∑ n ∈ Icc 1 ⌊rexp v⌋₊, lambdaMixed k η n / n * (n : ℝ) ^ r :=
    sum_nonneg fun n _ ↦ mul_nonneg (div_nonneg (lambdaMixed_nonneg hη_le n) n.cast_nonneg)
      (pow_nonneg n.cast_nonneg r)
  have h_term (n : ℕ) (hn : n ∈ Icc 1 ⌊rexp v⌋₊) :
      lambdaMixed k η n / n * (n : ℝ) ^ r ≤ (2 * (vonMangoldt n / n)) * rexp v ^ r := by
    have hn_le : (n : ℝ) ≤ rexp v := (le_floor_iff (exp_nonneg v)).1 (mem_Icc.1 hn).2
    have hlam : lambdaMixed k η n / n ≤ 2 * (vonMangoldt n / n) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (lambdaMixed_le_two_mul_vonMangoldt hη_le n) n.cast_nonneg
    exact mul_le_mul hlam (pow_le_pow_left₀ n.cast_nonneg hn_le r)
      (pow_nonneg n.cast_nonneg r) (by positivity [vonMangoldt_nonneg (n := n)])
  rw [lambdaMixedSum, abs_div, abs_pow, Real.abs_exp, abs_of_nonneg h_sum_nn,
    div_le_iff₀ (pow_pos (exp_pos v) r)]
  calc ∑ n ∈ Icc 1 ⌊rexp v⌋₊, lambdaMixed k η n / n * (n : ℝ) ^ r
      ≤ ∑ n ∈ Icc 1 ⌊rexp v⌋₊, (2 * (vonMangoldt n / n)) * rexp v ^ r := sum_le_sum h_term
    _ = (2 * ∑ n ∈ Ioc 0 ⌊rexp v⌋₊, vonMangoldt n / n) * rexp v ^ r := by
        rw [← sum_mul, ← mul_sum, show Icc 1 ⌊rexp v⌋₊ = Ioc 0 ⌊rexp v⌋₊ by ext; simp; omega]
    _ ≤ (2 * (Real.log ⌊rexp v⌋₊ + 1)) * rexp v ^ r := by
        gcongr
        exact sum_vonMangoldt_div_le ⌊rexp v⌋₊
    _ ≤ 2 * (v + 1) * rexp v ^ r := by gcongr

lemma LSeries_lambdaMixed (hη_le : ∀ v : FinPlace k, ‖η v.asIdeal‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) (r : ℕ) :
    LSeries (fun n : ℕ ↦ (lambdaMixed k η n : ℂ)) s =
      (s + r - 1) *
        ∫ v : ℝ in Set.Ioi 0, lambdaMixedSum k η r (rexp v) * Complex.exp ((1 - s) * v) := by
  let f (n : ℕ) : ℂ := lambdaMixed k η n / n * n ^ r
  set α : ℝ := (s.re - 1) / 2
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have h_sum : (fun n : ℕ ↦ ∑ j ∈ Icc 1 n, ‖f j‖) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) + α) := by
    refine .of_bound (2 * (1 / α + 1)) ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_ge1 : (1 : ℝ) ≤ n := mod_cast hn
    have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn_ge1
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn_ge1
    have h_bound := abs_lambdaMixedSum_exp_le (k := k) (η := η) hη_le r hlog_nn
    rw [Real.exp_log hn_pos] at h_bound
    have h_sum_eq : ∑ j ∈ Icc 1 n, ‖f j‖ = |lambdaMixedSum k η r n| * (n : ℝ) ^ r := by
      have h_nn : 0 ≤ ∑ j ∈ Icc 1 n, lambdaMixed k η j / j * (j : ℝ) ^ r :=
        sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg (lambdaMixed_nonneg hη_le j) j.cast_nonneg)
          (pow_nonneg j.cast_nonneg r)
      have h_norm (j : ℕ) : ‖f j‖ = lambdaMixed k η j / j * (j : ℝ) ^ r := by
        simp [f, abs_of_nonneg, lambdaMixed_nonneg hη_le]
      rw [sum_congr rfl fun j _ ↦ h_norm j, lambdaMixedSum, Nat.floor_natCast, abs_div, abs_pow,
        abs_of_nonneg h_nn, abs_of_pos hn_pos, div_mul_cancel₀ _ (pow_pos hn_pos r).ne']
    have h_log_rpow : Real.log n + 1 ≤ (1 / α + 1) * (n : ℝ) ^ α := by
      have h1 : Real.log n ≤ (n : ℝ) ^ α / α := Real.log_le_rpow_div hn_pos.le hα_pos
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn_ge1 hα_pos.le
      rw [div_eq_mul_inv, ← one_div, mul_comm] at h1
      nlinarith
    rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), h_sum_eq,
      Real.rpow_add hn_pos, Real.rpow_natCast]
    calc |lambdaMixedSum k η r n| * (n : ℝ) ^ r
        ≤ (2 * (Real.log n + 1)) * (n : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right h_bound (pow_nonneg hn_pos.le r)
      _ ≤ (2 * ((1 / α + 1) * (n : ℝ) ^ α)) * (n : ℝ) ^ r := by gcongr
      _ = 2 * (1 / α + 1) * ((n : ℝ) ^ r * (n : ℝ) ^ α) := by ring
  have h_re : (r : ℝ) + α < (s + r - 1).re := by
    dsimp only [α]
    linarith [show (s + r - 1).re = s.re + r - 1 by simp]
  have h_subst (v : ℝ) :
      rexp v • ((∑ j ∈ Icc 1 ⌊rexp v⌋₊, f j) * (rexp v : ℂ) ^ (-(s + r - 1 + 1))) =
        lambdaMixedSum k η r (rexp v) * cexp ((1 - s) * v) := by
    simp [f, lambdaMixedSum, field, cpow_add, cpow_neg, sub_mul, Complex.exp_sub, cpow_def _ s,
      Complex.log_exp, mul_comm s, le_of_lt, pi_pos]
  calc
    LSeries (fun n : ℕ ↦ (lambdaMixed k η n : ℂ)) s = LSeries f (s + r - 1) := by
      refine tsum_congr fun n ↦ ?_
      obtain rfl | hn := eq_or_ne n 0 <;> simp [f, cpow_sub, cpow_add, field, *]
    _ = (s + r - 1) * ∫ t in .Ioi (1 : ℝ), (∑ j ∈ Icc 1 ⌊t⌋₊, f j) * t ^ (-(s + r - 1 + 1)) :=
      LSeries_eq_mul_integral' f (by positivity) h_re h_sum
    _ = (s + r - 1) * ∫ v : ℝ in .Ioi 0, lambdaMixedSum k η r (rexp v) * cexp ((1 - s) * v) := by
      simp only [← Real.exp_zero, ← integral_comp_exp_Ioi, h_subst]

lemma analyticAt_logDerivMixed_of_one_le_re (hm : m ≠ ⊥) {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (logDerivMixed k η) s := by
  have hη_ne : entireRayHeckeL k η s ≠ 0 :=
    entireRayHeckeL_ne_zero_of_re_gt k hm η (by linarith)
  have hq_ne : entireRayHeckeL ℚ (normRayClassChar ℚ (1 : DirichletCharacter ℂ 1)) s ≠ 0 :=
    entireNormHeckeL_ne_zero_of_re_gt ℚ (1 : DirichletCharacter ℂ 1) (by linarith)
  have hη_an : AnalyticAt ℂ (entireRayHeckeL k η) s := analyticAt_entireRayHeckeL k η s
  have hq_an : AnalyticAt ℂ
      (entireRayHeckeL ℚ (normRayClassChar ℚ (1 : DirichletCharacter ℂ 1))) s :=
    analyticAt_entireRayHeckeL ℚ _ s
  unfold logDerivMixed
  exact (((hη_an.deriv.div hη_an hη_ne).div analyticAt_const
    (Nat.cast_ne_zero.2 Module.finrank_pos.ne')).sub (hq_an.deriv.div hq_an hq_ne)).sub
    analyticAt_const

lemma LSeries_lambdaMixed_eq_add_logDerivMixed (hm : m ≠ ⊥)
    (hη_le : ∀ I : Ideal (𝓞 k), ‖η I‖ ≤ 1)
    (hη_im : ∀ v : FinPlace k, (η v.asIdeal).im = 0)
    (hη_nonprin : ¬η.IsPrincipal)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (lambdaMixed k η n : ℂ)) s =
      s / (s - 1) + logDerivMixed k η s := by
  have hs_ne : s - 1 ≠ 0 := sub_ne_zero.2 (ne_of_apply_ne re hs.ne')
  have h_q1_prin : (normRayClassChar ℚ (1 : DirichletCharacter ℂ 1)).IsPrincipal :=
    (normRayClassChar_isPrincipal_iff ℚ _).2 fun I _ _ ↦ by
      simp [Subsingleton.elim (I.absNorm : ZMod 1) 1]
  have h_q1 : LSeriesHasSum (fun n : ℕ ↦ (vonMangoldt n : ℂ)) s
      (1 / (s - 1) - logDeriv (entireRayHeckeL ℚ (normRayClassChar ℚ (1 : DirichletCharacter ℂ 1))) s) := by
    have h1 := (isEntireRayHeckeL_normRayClassChar ℚ (1 : DirichletCharacter ℂ 1)).LSeriesHasSum_vonMangoldtRay
      (fun I ↦ by rw [normRayClassChar_apply]; split_ifs <;> [simp; exact (1 : DirichletCharacter ℂ 1).norm_le_one _])
      hs
    rw [ite_eq_left h_q1_prin] at h1
    refine h1.congr_fun fun n ↦ ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, hn, ↓reduceIte, vonMangoldtRay_normRayClassChar, vonMangoldtK_rat,
        Subsingleton.elim (n : ZMod 1) 1, map_one, one_mul]
  have h_η : LSeriesHasSum (fun n : ℕ ↦ ((vonMangoldtRay k η n).re : ℂ)) s
      (-logDeriv (entireRayHeckeL k η) s) := by
    obtain ⟨L, hL, -⟩ := exists_entire_rayHeckeL_ne_zero_of_re_gt k hm η
    have h1 := hL.LSeriesHasSum_vonMangoldtRay hη_le hs
    rw [← entireRayHeckeL_eq_of_isEntireRayHeckeL hL, ite_eq_right hη_nonprin, zero_div, zero_sub] at h1
    refine h1.congr_fun fun n ↦ ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, hn, ↓reduceIte]
      congr 1
      exact Complex.ext (by simp) (by simpa using (vonMangoldtRay_im_eq_zero k hη_im n).symm)
  have h_div : LSeriesHasSum
      (fun n : ℕ ↦ ((vonMangoldtRay k η n).re : ℂ) / (Module.finrank ℚ k : ℂ)) s
      ((-logDeriv (entireRayHeckeL k η) s) / (Module.finrank ℚ k : ℂ)) := by
    have hsm := HasSum.mul_left ((Module.finrank ℚ k : ℂ)⁻¹) h_η
    rw [div_eq_inv_mul]
    refine hsm.congr_fun fun n ↦ ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, hn, ↓reduceIte]
      ring
  have h_comb := h_q1.sub h_div
  have h_fun : (fun n : ℕ ↦ (lambdaMixed k η n : ℂ)) =
      (fun n : ℕ ↦ (vonMangoldt n : ℂ)) -
        fun n : ℕ ↦ ((vonMangoldtRay k η n).re : ℂ) / (Module.finrank ℚ k : ℂ) := by
    ext n
    simp [lambdaMixed]
  rw [h_fun, h_comb.LSeries_eq, logDerivMixed]
  field_simp [hs_ne]
  ring

lemma integral_primeRemainderMixed (hm : m ≠ ⊥)
    (hη_le : ∀ I : Ideal (𝓞 k), ‖η I‖ ≤ 1)
    (hη_im : ∀ v : FinPlace k, (η v.asIdeal).im = 0)
    (hη_nonprin : ¬η.IsPrincipal)
    {s : ℂ} (hs : 1 < s.re) :
    ∫ v : ℝ in Set.Ioi 0, primeRemainderMixed k η (rexp v) * cexp ((1 - s) * v) =
      (logDerivMixed k η s / s - re (logDerivMixed k η 1)) / (s - 1) := by
  let F (r : ℕ) (v : ℝ) : ℂ := lambdaMixedSum k η r (rexp v) * cexp ((1 - s) * v)
  let P (j : ℕ) (v : ℝ) : ℂ := v ^ j * cexp ((1 - s) * v)
  let c : ℂ := re (logDerivMixed k η 1)
  have hF_val (r : ℕ) :
      s / (s - 1) + logDerivMixed k η s = (s + r - 1) * ∫ v in Set.Ioi 0, F r v :=
    (LSeries_lambdaMixed_eq_add_logDerivMixed hm hη_le hη_im hη_nonprin hs).symm.trans
      (LSeries_lambdaMixed (fun v ↦ hη_le v.asIdeal) hs r)
  set α : ℝ := (s.re - 1) / 2
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hF_int (r : ℕ) : IntegrableOn (F r) (Set.Ioi 0) :=
    integrableOn_laplace_of_abs_le (C := 2 * (1 / α + 1)) (α := α)
      (by fun_prop [lambdaMixedSum])
      (fun v hv ↦ by
        have hlin : v + 1 ≤ (1 / α + 1) * rexp (α * v) := by
          have h1 : α * v + 1 ≤ rexp (α * v) := Real.add_one_le_exp _
          have h2 : 1 ≤ rexp (α * v) := Real.one_le_exp (by positivity)
          have h3 : v ≤ (1 / α) * rexp (α * v) := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hα_pos]
            linarith
          nlinarith
        calc |lambdaMixedSum k η r (rexp v)| ≤ 2 * (v + 1) :=
              abs_lambdaMixedSum_exp_le (fun w ↦ hη_le w.asIdeal) r hv
          _ ≤ 2 * ((1 / α + 1) * rexp (α * v)) := by gcongr
          _ = 2 * (1 / α + 1) * rexp (α * v) := by ring)
      (by dsimp only [α]; linarith)
  have hs_sub_ne : s - 1 ≠ 0 := sub_ne_zero.2 (ne_of_apply_ne re hs.ne')
  have hs_ne : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hP_val (j : ℕ) : ∫ v in Set.Ioi 0, P j v = j ! / (s - 1) ^ (j + 1) := by
    simpa only [neg_sub] using laplace_pow (s := s - 1) (by simpa using hs) j
  have hP_int (j : ℕ) : IntegrableOn (P j) (Set.Ioi 0) :=
    .of_integral_ne_zero (by simp [hP_val, j.factorial_ne_zero, hs_sub_ne])
  have h_split (v : ℝ) : primeRemainderMixed k η (rexp v) * cexp ((1 - s) * v) =
      F 0 v - F 1 v - P 1 v - c * P 0 v := by
    simp [F, P, c, primeRemainderMixed, field]
  have h_integral : ∫ v : ℝ in Set.Ioi 0, primeRemainderMixed k η (rexp v) * cexp ((1 - s) * v) =
      (∫ v in Set.Ioi 0, F 0 v) - (∫ v in Set.Ioi 0, F 1 v) -
        (∫ v in Set.Ioi 0, P 1 v) - c * ∫ v in Set.Ioi 0, P 0 v := by
    unfold IntegrableOn at hF_int hP_int
    simp (disch := fun_prop) only [h_split, integral_sub, integral_const_mul]
  have hF_zero : ∫ v in Set.Ioi 0, F 0 v = (s / (s - 1) + logDerivMixed k η s) / (s - 1) := by
    simp [hF_val 0, hs_sub_ne]
  have hF_one : ∫ v in Set.Ioi 0, F 1 v = (s / (s - 1) + logDerivMixed k η s) / s := by
    simp [hF_val 1, hs_ne]
  simp [h_integral, hF_zero, hF_one, hP_val, field]

lemma ofReal_re_logDerivMixed_one (hm : m ≠ ⊥)
    (hη_le : ∀ I : Ideal (𝓞 k), ‖η I‖ ≤ 1)
    (hη_im : ∀ v : FinPlace k, (η v.asIdeal).im = 0)
    (hη_nonprin : ¬η.IsPrincipal) :
    ((logDerivMixed k η 1).re : ℂ) = logDerivMixed k η 1 := by
  let F (s : ℂ) : ℂ := logDerivMixed k η s / s - re (logDerivMixed k η 1)
  have hF : AnalyticOnNhd ℂ F (ofReal '' Set.Ici 1) := by
    rintro _ ⟨x, hx : 1 ≤ x, rfl⟩
    exact ((analyticAt_logDerivMixed_of_one_le_re (η := η) hm (by simpa)).div
      analyticAt_id (ofReal_ne_zero.2 (by positivity))).sub analyticAt_const
  have h_real (x : ℝ) (hx : 1 < x) : (F x).im = 0 := by
    have h_eq : F x =
        (∫ v : ℝ in .Ioi 0, primeRemainderMixed k η (rexp v) * cexp ((1 - x : ℂ) * v)) * (x - 1) := by
      rw [integral_primeRemainderMixed hm hη_le hη_im hη_nonprin (by simpa),
        div_mul_cancel₀ _ (mod_cast (by linarith : 0 < x - 1).ne')]
    rw [h_eq]
    norm_cast
  have h_im : Set.EqOn (fun x : ℝ ↦ (F x).im) 0 (.Ici 1) :=
    hF.im_ofReal.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ici
      (z₀ := 2) (by simp) ((lt_mem_nhds (by norm_num)).mono h_real)
  exact Complex.ext (ofReal_re _) (by simpa [F, eq_comm] using h_im Set.self_mem_Ici)

/-- **Exact Stage-2 Seam-2 Colmez constant identity (`ERH-RESEARCH.md` Seam 2 & M-5):**
for every number field `k` and every `η : RayClassCharacter k m`,
`re (logDerivMixed k η 1) = -1 - γ + (1 / [k : ℚ]) Re (L'_k/L_k)(1, η)`. -/
lemma re_logDerivMixed_one :
    (logDerivMixed k η 1).re =
      -1 - eulerMascheroniConstant + (logDeriv (entireRayHeckeL k η) 1).re / Module.finrank ℚ k := by
  have h_zeta : DirichletCharacter.LFunctionTrivChar₁ 1 = riemannZeta₁ := by
    have h_eq (s : ℂ) (hs : s ≠ 1) : (s - 1) * riemannZeta s = riemannZeta₁ s := by
      rw [riemannZeta_eq_inv_sub_mul hs, mul_inv_cancel_left₀ (sub_ne_zero.2 hs)]
    simpa [Function.update_eq_iff] using h_eq
  have h_triv :
      entireRayHeckeL ℚ (normRayClassChar ℚ (1 : DirichletCharacter ℂ 1)) = riemannZeta₁ := by
    rw [entireRayHeckeL_norm_rat, ite_eq_left rfl, h_zeta]
  rw [logDerivMixed, h_triv]
  simp only [Complex.sub_re, Complex.one_re, Complex.div_natCast_re, logDeriv, Pi.div_apply,
    riemannZeta₁_one, deriv_riemannZeta₁_one, div_one, Complex.ofReal_re]
  ring

end IntrinsicMixedRemainder

/-! ### Intrinsic `Parameters` prime-weight averaging and finite-sum identities (Stage 2) -/

section IntrinsicParameterSums

lemma primeRemainderRay_eq_sum_posPart {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (η : DedekindZetaZeroFree.RayClassCharacter k m)
    {q : ℕ} [NeZero q] {A : ℕ} {z : ℝ} (hz_pos : 0 < z) (hz_le : ⌊z⌋₊ ≤ A) :
    primeRemainderRay k η q z = ∑ n ∈ Icc 1 A,
      lambdaRayResidueClass k η q n * (1 / n - 1 / z)⁺ - z.log / cycloRelDeg k q -
      re (logDerivMeanRay k η q 1) := by
  simp only [primeRemainderRay, lambdaRaySum, sum_div, ← sum_sub_distrib, sub_left_inj]
  refine sum_subset_zero_on_sdiff (Icc_subset_Icc_right hz_le) (fun n hn ↦ ?_) fun n hn ↦ ?_
  · have hz_lt : z < n := Nat.lt_of_floor_lt (by grind)
    rw [posPart_of_nonpos (sub_nonpos.2 (by gcongr)), mul_zero]
  · have hn_le : (n : ℝ) ≤ z := (Nat.le_floor_iff hz_pos.le).1 (mem_Icc.1 hn).2
    have hn_pos : 0 < n := (mem_Icc.1 hn).1
    rw [posPart_of_nonneg (sub_nonneg.2 (by gcongr))]
    field

lemma sum_lambdaRayResidueClass_mul_posPart {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (η : DedekindZetaZeroFree.RayClassCharacter k m)
    {q : ℕ} [NeZero q] (A : ℕ) {z : ℝ} (hz : 0 < z) (hzA : z ≤ A) :
    ∑ n ∈ Icc 1 A, lambdaRayResidueClass k η q n * (A / n - A / z : ℝ)⁺ =
      A * (primeRemainderRay k η q z + Real.log z / cycloRelDeg k q +
        (logDerivMeanRay k η q 1).re) := by
  have hA : (0 : ℝ) < A := hz.trans_le hzA
  have h_scale (n : ℕ) : (A / n - A / z : ℝ)⁺ = A * (1 / n - 1 / z)⁺ := by
    simp [posPart_def, mul_max_of_nonneg, hA.le, mul_sub, div_eq_mul_inv]
  have h_eq : ∑ n ∈ Icc 1 A, lambdaRayResidueClass k η q n * (A / n - A / z : ℝ)⁺ =
      A * ∑ n ∈ Icc 1 A, lambdaRayResidueClass k η q n * (1 / n - 1 / z)⁺ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [h_scale n]; ring
  rw [h_eq, primeRemainderRay_eq_sum_posPart η hz (Nat.floor_le_of_le hzA)]
  ring

lemma primeRemainderMixed_eq_sum_posPart {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (η : DedekindZetaZeroFree.RayClassCharacter k m)
    {A : ℕ} {z : ℝ} (hz_pos : 0 < z) (hz_le : ⌊z⌋₊ ≤ A) :
    primeRemainderMixed k η z = ∑ n ∈ Icc 1 A,
      lambdaMixed k η n * (1 / n - 1 / z)⁺ - z.log - re (logDerivMixed k η 1) := by
  simp only [primeRemainderMixed, lambdaMixedSum, sum_div, ← sum_sub_distrib, sub_left_inj]
  refine sum_subset_zero_on_sdiff (Icc_subset_Icc_right hz_le) (fun n hn ↦ ?_) fun n hn ↦ ?_
  · have hz_lt : z < n := Nat.lt_of_floor_lt (by grind)
    rw [posPart_of_nonpos (sub_nonpos.2 (by gcongr)), mul_zero]
  · have hn_le : (n : ℝ) ≤ z := (Nat.le_floor_iff hz_pos.le).1 (mem_Icc.1 hn).2
    have hn_pos : 0 < n := (mem_Icc.1 hn).1
    rw [posPart_of_nonneg (sub_nonneg.2 (by gcongr))]
    field

lemma sum_lambdaMixed_mul_posPart {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (η : DedekindZetaZeroFree.RayClassCharacter k m)
    (A : ℕ) {z : ℝ} (hz : 0 < z) (hzA : z ≤ A) :
    ∑ n ∈ Icc 1 A, lambdaMixed k η n * (A / n - A / z : ℝ)⁺ =
      A * (primeRemainderMixed k η z + Real.log z + (logDerivMixed k η 1).re) := by
  have hA : (0 : ℝ) < A := hz.trans_le hzA
  have h_scale (n : ℕ) : (A / n - A / z : ℝ)⁺ = A * (1 / n - 1 / z)⁺ := by
    simp [posPart_def, mul_max_of_nonneg, hA.le, mul_sub, div_eq_mul_inv]
  have h_eq : ∑ n ∈ Icc 1 A, lambdaMixed k η n * (A / n - A / z : ℝ)⁺ =
      A * ∑ n ∈ Icc 1 A, lambdaMixed k η n * (1 / n - 1 / z)⁺ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [h_scale n]; ring
  rw [h_eq, primeRemainderMixed_eq_sum_posPart η hz (Nat.floor_le_of_le hzA)]
  ring

lemma re_vonMangoldtRay_prime_pow {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (χ : DedekindZetaZeroFree.RayClassCharacter k m)
    {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    (vonMangoldtRay k χ (p ^ e)).re =
      ∑ q ∈ finPlacesAbove k p,
        if q.asIdeal.inertiaDeg ℤ ∣ e then
          (χ q.asIdeal ^ (e / q.asIdeal.inertiaDeg ℤ)).re *
            (q.asIdeal.inertiaDeg ℤ : ℝ) * Real.log p
        else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  have hmin : (p ^ e).minFac = p := hp.pow_minFac he
  rw [vonMangoldtRay, ite_eq_right hne, hmin, Complex.re_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq_pow : q.q = p ^ q.asIdeal.inertiaDeg ℤ :=
    q.q_eq_pow_inertiaDeg ((mem_finPlacesAbove_iff hp).1 hq)
  have hf_pos : 0 < q.asIdeal.inertiaDeg ℤ := q.asIdeal.inertiaDeg_pos ℤ
  have h_iff : (∃ j : ℕ, j ≠ 0 ∧ q.q ^ j = p ^ e) ↔ q.asIdeal.inertiaDeg ℤ ∣ e := by
    constructor
    · rintro ⟨j, -, hpow⟩
      rw [hq_pow, ← pow_mul] at hpow
      exact ⟨j, (Nat.pow_right_injective hp.two_le hpow).symm⟩
    · rintro ⟨j, hj⟩
      refine ⟨j, fun h0 ↦ he (by simp [hj, h0]), ?_⟩
      rw [hq_pow, ← pow_mul, ← hj]
  by_cases h2 : q.asIdeal.inertiaDeg ℤ ∣ e
  · rw [ite_eq_left (h_iff.2 h2), ite_eq_left h2]
    have hlog : Nat.log q.q (p ^ e) = e / q.asIdeal.inertiaDeg ℤ := by
      have hpow : q.q ^ (e / q.asIdeal.inertiaDeg ℤ) = p ^ e := by
        rw [hq_pow, ← pow_mul, Nat.mul_div_cancel' h2]
      rw [← hpow, Nat.log_pow q.one_lt_q]
    have hlogq : Real.log (q.q : ℝ) = (q.asIdeal.inertiaDeg ℤ : ℝ) * Real.log p := by
      rw [hq_pow, Nat.cast_pow, Real.log_pow]
    rw [hlog, hlogq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  · rw [ite_eq_right (mt h_iff.1 h2), ite_eq_right h2]
    simp

/-- Exact averaging identity (1): for EVERY rational prime `p` (including `p ∣ d_k`, `p ∣ P.q₀`,
and `p = P.d`) and every `e ≠ 0`, averaging `2 * P.localWeight q e * log p` over `q ∣ p` with
`avgOverPrimesAbove k p` equals `lambdaMixed k P.quadChar (p ^ e)` identically. -/
lemma Parameters.avgOverPrimesAbove_localWeight_eq_lambdaMixed {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    avgOverPrimesAbove k p (fun q ↦ 2 * P.localWeight q e * Real.log p) =
      lambdaMixed k P.quadChar (p ^ e) := by
  have hk_ne : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hterm (q : FinPlace k) :
      ((q.localDeg : ℝ) / Module.finrank ℚ k) * (2 * P.localWeight q e * Real.log p) =
        ((q.localDeg : ℝ) / Module.finrank ℚ k) * Real.log p -
          (if q.asIdeal.inertiaDeg ℤ ∣ e then
            (P.quadChar q.asIdeal ^ (e / q.asIdeal.inertiaDeg ℤ)).re *
              (q.asIdeal.inertiaDeg ℤ : ℝ) * Real.log p
          else 0) / Module.finrank ℚ k := by
    have he_ne : (q.asIdeal.ramificationIdx ℤ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (q.asIdeal.ramificationIdx_pos ℤ).ne'
    rw [Parameters.localWeight, ite_eq_right he, FinPlace.localDeg, Nat.cast_mul]
    split_ifs
    · field_simp [hk_ne, he_ne]
    · field_simp [hk_ne, he_ne]; ring
  rw [avgOverPrimesAbove, Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← avgOverPrimesAbove, avgOverPrimesAbove_const k hp,
    ← re_vonMangoldtRay_prime_pow P.quadChar hp he, lambdaMixed,
    vonMangoldt_apply_pow he, vonMangoldt_apply_prime hp]

/-- Exact averaging identity (2): whenever `(p ^ e : ZMod P.q₀) = 1` (so `p ∤ P.q₀` and `p ∤ d_k`),
averaging `if f(q) ∣ e then 2 * P.localWeight q e * log p else 0` over `q ∣ p` equals
`lambdaRayResidueClass k P.quadChar P.q₀ (p ^ e) / [k : ℚ]` identically. -/
lemma Parameters.avgOverPrimesAbove_localWeight_ite_dvd_eq_lambdaRayResidueClass
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] (P : Parameters k)
    {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) (hmod : ((p ^ e : ℕ) : ZMod P.q₀) = 1) :
    avgOverPrimesAbove k p (fun q ↦
        if q.asIdeal.inertiaDeg ℤ ∣ e then 2 * P.localWeight q e * Real.log p else 0) =
      lambdaRayResidueClass k P.quadChar P.q₀ (p ^ e) / Module.finrank ℚ k := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ndvd : ¬(p : ℤ) ∣ NumberField.discr k := by
    intro hdvd
    have hp_q₀ : p ∣ P.q₀ :=
      ((prime_dvd_discrRad_iff k hp).2 hdvd).trans P.discrRad_dvd_q₀
    have h0 : ((p ^ e : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact dvd_pow_self p he
    have h1p : ((p ^ e : ℕ) : ZMod p) = 1 := by
      have h := congrArg (ZMod.castHom hp_q₀ (ZMod p)) hmod
      rwa [map_natCast, map_one] at h
    exact one_ne_zero (h1p.symm.trans h0)
  rw [avgOverPrimesAbove, lambdaRayResidueClass, ite_eq_left hmod,
    vonMangoldtK_prime_pow k hp he, re_vonMangoldtRay_prime_pow P.quadChar hp he]
  rw [Finset.sum_mul, Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have he_one : q.asIdeal.ramificationIdx ℤ = 1 :=
    ramificationIdx_eq_one_of_not_dvd_discr hp_ndvd ((mem_finPlacesAbove_iff hp).1 hq)
  rw [FinPlace.localDeg, he_one, one_mul, Parameters.localWeight, ite_eq_right he, he_one,
    Nat.cast_one, div_one]
  split_ifs <;> ring

lemma Parameters.re_logDerivMixed_one_quadChar {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) :
    (logDerivMixed k P.quadChar 1).re = -1 - P.colmezConst := by
  rw [re_logDerivMixed_one, Parameters.colmezConst]
  ring

lemma Parameters.quadChar_not_isPrincipal {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) :
    ¬P.quadChar.IsPrincipal := by
  have h1 := not_isPrincipal_mul_quadRayClassChar (q := 1) P.δ_totPos P.four_dvd_one_add_δ
    P.norm_δ_prime (Nat.coprime_one_left _) 1
  intro hprin
  apply h1
  intro I hI hcop
  rw [DedekindZetaZeroFree.LargeSieve.RayOperations.mul_apply, normRayClassChar_apply,
    ite_eq_right hI, Subsingleton.elim (I.absNorm : ZMod 1) 1, map_one, one_mul]
  have hcop_δ : I ⊔ Ideal.span {P.δ} = ⊤ := by
    have hle : Ideal.span {((1 : ℕ) : 𝓞 k)} * Ideal.span {P.δ} = Ideal.span {P.δ} := by simp
    rwa [hle] at hcop
  exact hprin I hI hcop_δ

lemma Parameters.not_isPrincipal_mul_quadChar {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (ψ : DirichletCharacter ℂ P.q₀) :
    ¬(DedekindZetaZeroFree.LargeSieve.RayOperations.mul
      (normRayClassChar k ψ) P.quadChar).IsPrincipal :=
  not_isPrincipal_mul_quadRayClassChar P.δ_totPos P.four_dvd_one_add_δ
    P.norm_δ_prime (P.coprime_q₁_d 0).coprime_mul_right ψ

end IntrinsicParameterSums

end New

end
