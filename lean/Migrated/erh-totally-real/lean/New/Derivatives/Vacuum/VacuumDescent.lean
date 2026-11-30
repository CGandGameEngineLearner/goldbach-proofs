import Lib.General.Geometry.LineBundles
import Lib.General.NumberTheory.TotallyRealBase
import Lib.Shimura.ThetaNormality.NormalGeneration
import Lib.Weil.DualPair.GaloisLawTo
import New.Derivatives.Field.FrobeniusPatternAverage
import New.Derivatives.Sharpness.JetModuleCriterion
import New.Derivatives.Vacuum.PhysicalThetaTransport
import New.Derivatives.Vacuum.TightFrames
import New.Reduction.Lattices.Heights
import New.Reduction.Zeros.HeckeThetaFold

/-!
# Constructive physical vacuum descent, integral CM similitudes & primitive vacuum height

Formalises:
- `physical-vacuum-descent.md` (§§1–8, `GoldbachResearch` PR `#1426`, roadmap §10.12),
- `primitive-vacuum-height-verification.md` (§§1–4, eqs. (1)–(3)), and
- `integral-similitude-addendum.md` (§§1–6: §2/§4 concrete `ThetaDictionary` Appell–Humbert
  norm-similitude power law `j(a λ, a z) = j(λ, z)^N` reusing
  `FiniteMultiplier.semichar_smul_of_star_mul_eq_natCast`; §3 eq. (B) DVR vertical-divisor vanishing
  & unique rigidified integral extension; §5 eq. (D) constructive split-CM norm-similitude sequence
  `a_j → e`, `N_j = h_j² p^{2j} → 0` feeding `JetModuleCriterion` for `f ∈ (valRingCp p)[[X]]ˣ` and
  `(w f)^M A_D = f^M A_D = f A_D`; §5–§6 negative controls `exp(p^(-A) z^2)` and `[i](1,0) ≠ (1,0)`),

directly on the tree's adelic Weil-representation, `New.LineBundle`, `New.JetModuleCriterion`,
`ERH.ThetaModel`, and theta-function objects, reducing `New.Parameters.HasIntegralVacuum` for every
totally real `k` (including `[k : ℚ] > 1`) directly to `ERH.ThetaModel` Field 5 +
`ERH.VacuumMeanBound` (from Steinitz `ERH.BostMoretBaillyKeyFormula` or isogeny mean `L²` slope):

1. **Stagewise ideal principalisation after finite coefficient extension (§2, eq. (2)):**
   * `ERH.VacuumDescent.ideal_eq_of_pow_eq` and `ERH.VacuumDescent.fractionalIdeal_eq_of_pow_eq`:
     torsion-freeness of ideals and fractional ideals in any Dedekind domain (`I ^ h = J ^ h → I = J`).
   * `ERH.VacuumDescent.exists_intermediateField_principalizing_ideal`: for any number subfield
     `K : IntermediateField ℚ New.Ω` and nonzero integral ideal `I` of `𝓞 K`, there exists a
     finite extension `K' : IntermediateField ℚ New.Ω` (`K ≤ K'`, `NumberField K'`) and a nonzero
     `β : 𝓞 K'` with `I.map _ = Ideal.span {β}` (eq. (2)).
   * `ERH.VacuumDescent.exists_intermediateField_principalizing_finset`: for any finite family of
     nonzero ideals `{I i : i ∈ S}` (any finite set of stages), there exists one finite extension
     `K' ≥ K` principalising every `I i` simultaneously (and preserving principality under further
     extensions).
2. **Rigid analytic vacuum identification (§3, eq. (3)):**
   * `ERH.VacuumDescent.existsUnique_vacuumScalar_of_isThetaFunction`: for any CM field `E` with
     `[CMType E] [WeilData E]` and any nonzero `IsThetaFunction (idealLattice E Unit) F`, there
     exists a **unique** nonzero `λ : ℂ` (not asserted algebraic or rational) such that
     `F = λ • entireTheta (stdSpace E Unit).vacElem` (eq. (3)).
   * `ERH.VacuumDescent.not_isThetaFunction_exp_mul_vacElem`: rigidity against non-periodic
     quadratic gauges `exp (q z) * entireTheta vacElem z`.
3. **Equivariant extension to finite linear combinations of finite Heisenberg translates (§4, eqs. (4)–(5)):**
   * `ERH.VacuumDescent.entireTheta_sum_finHeisenbergOp_smul_vacElem` and
     `ERH.VacuumDescent.jetSeriesPi_sum_finHeisenbergOp_smul_vacElem`: `entireTheta` and
     per-place `jetSeriesPi` pull out the **same** scalar `λ ^ card n` on every finite linear
     combination of finite Heisenberg translates (eqs. (4)–(5)).
4. **Cubical `N²`-th root integrality & the distinct twelve-copy torsion value `c_n` (§5, eqs. (6)–(7), (9)):**
   * `ERH.VacuumDescent.norm_le_one_of_pow_sq_eq_unit_mul` (eq. (6)): `z ^ (N ^ 2) = ζ * a`
     (`N ≠ 0`, `‖ιₚ ζ‖ = 1`, `‖ιₚ a‖ ≤ 1`) implies `‖ιₚ z‖ ≤ 1` at **every** prime `p`, including
     `p ∣ N`.
   * `ERH.VacuumDescent.norm_ratShift_smul_le` (eq. (7)): scaling a primitive section by `a_w`
     contributes `‖ιₚ a_w‖` per copy and `‖ιₚ a_w‖ ^ 12` in twelve copies.
   * `ERH.VacuumDescent.exists_twelveCopyTorsionValue`: from any nonzero
     `IsThetaFunction (idealLattice E Unit) F` with cubical torsion integrality and Proposition V
     conjugate bound `B`, constructs the distinct complex vacuum scalar `λ ≠ 0` and a single
     nonzero twelve-copy torsion value `c₀ = (λ ^ 12 • vacElem₁₂) (finVec y₀) = (ratShift γ₀ F 0) ^ 12`
     satisfying `∀ p, ‖ιₚ c₀‖ ≤ 1` and `∀ σ, ‖σ c₀‖ ≤ B ^ 12` without requiring `λ` or `c₀` in `ℤ`.
5. **Unconditional all-`k` tight-frame clause (§§1, 8):**
   * `ERH.VacuumDescent.exists_tightFrame_one_le_mul_q₁`: proves Clause 2 of `P.HasIntegralVacuum`
     **unconditionally for every totally real `k`** via `exists_totallyReal_frame_with_one k` and
     `P.isTightFrame_tensor_totallyReal`.
   * `ERH.VacuumDescent.exists_balanced_vacuumScale_of_mean_L2` and
     `ERH.VacuumDescent.exists_vacuumScale_of_thetaModel_and_mean_L2`: consume `ERH.ThetaModel`
     Field 5 directly into `New.Parameters.hasIntegralVacuum_of_mean_L2` (`IntegralVacuum.lean`).
6. **Upper/lower vacuum homogeneity & seesaw `c_ss` covariance (§7, eqs. (8)–(9)):**
   * `ERH.VacuumDescent.seesaw_rescaling_covariance` and
     `ERH.VacuumDescent.log_norm_sq_terminal_rescaling`: proves exact Lemma V(1)–(3) covariance
     (`c_ss' = μ * λ ^ (-D_X) * c_ss`, normalized column scales by `λ ^ D_X * μ⁻¹`, terminal
     coordinates scale by `λ ^ D_X` independently of `μ`, and non-primitive content `a_w` pays
     exactly `2 * D_X * log ‖a_w‖` in squared-norm logarithms).
-/

noncomputable section

namespace ERH.VacuumDescent

open NumberField RingOfIntegers Ideal IsDedekindDomain FractionalIdeal Complex Real Finset
  New New.Space

/-! ## §2. Stagewise ideal principalisation after finite coefficient extension (eq. (2)) -/

section StagewisePrincipalisation

/-- In any Dedekind domain `R`, if `I ^ h = J ^ h` for nonzero ideals `I, J` and `h > 0`, then
`I = J` (valuation-by-valuation uniqueness / torsion-freeness of ideals; `physical-vacuum-descent.md`
§2 eq. (2)). -/
theorem ideal_eq_of_pow_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) {h : ℕ} (hh : 0 < h) (heq : I ^ h = J ^ h) :
    I = J := by
  have h_eq_nf : UniqueFactorizationMonoid.normalizedFactors (I ^ h) =
      UniqueFactorizationMonoid.normalizedFactors (J ^ h) := congrArg _ heq
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_pow] at h_eq_nf
  have h_nf : UniqueFactorizationMonoid.normalizedFactors I =
      UniqueFactorizationMonoid.normalizedFactors J := by
    ext p
    have hcnt := congrArg (Multiset.count p) h_eq_nf
    simp only [Multiset.count_nsmul] at hcnt
    exact Nat.eq_of_mul_eq_mul_left hh hcnt
  have h_assoc : Associated I J :=
    (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors hI hJ).2 h_nf
  obtain ⟨u, hu⟩ := h_assoc
  have hu_top : (u : Ideal R) = ⊤ := Ideal.isUnit_iff.1 u.isUnit
  simpa [hu_top] using hu

/-- Fractional-ideal form of eq. (2): in any Dedekind domain `R` with fraction field `K`,
`𝔞 ^ h = 𝔟 ^ h` (`h > 0`) implies `𝔞 = 𝔟`. -/
theorem fractionalIdeal_eq_of_pow_eq {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {𝔞 𝔟 : FractionalIdeal (nonZeroDivisors R) K} {h : ℕ} (hh : 0 < h) (heq : 𝔞 ^ h = 𝔟 ^ h) :
    𝔞 = 𝔟 := by
  by_cases h𝔞 : 𝔞 = 0
  · subst h𝔞
    rw [zero_pow hh.ne'] at heq
    exact (eq_zero_of_pow_eq_zero heq.symm).symm
  have h𝔟 : 𝔟 ≠ 0 := by
    intro h0
    rw [h0, zero_pow hh.ne'] at heq
    exact h𝔞 (eq_zero_of_pow_eq_zero heq)
  obtain ⟨a₁, ha₁_mem, ha₁⟩ := 𝔞.isFractional
  obtain ⟨a₂, ha₂_mem, ha₂⟩ := 𝔟.isFractional
  let d : R := a₁ * a₂
  have hd_mem : d ∈ nonZeroDivisors R := mul_mem ha₁_mem ha₂_mem
  have hd_ne : algebraMap R K d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 (nonZeroDivisors.ne_zero hd_mem)
  have hd_span_ne : FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K d) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.2 hd_ne
  have h_le₁ : FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K d) * 𝔞 ≤ 1 := by
    refine FractionalIdeal.mul_le.2 fun y hy x hx ↦ ?_
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors R)).1 hy
    obtain ⟨b, hb⟩ := ha₁ x hx
    rw [FractionalIdeal.mem_one_iff]
    refine ⟨r * a₂ * b, ?_⟩
    simp only [d, map_mul, Algebra.smul_def]
    rw [hb, Algebra.smul_def]
    ring
  have h_le₂ : FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K d) * 𝔟 ≤ 1 := by
    refine FractionalIdeal.mul_le.2 fun y hy x hx ↦ ?_
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors R)).1 hy
    obtain ⟨b, hb⟩ := ha₂ x hx
    rw [FractionalIdeal.mem_one_iff]
    refine ⟨r * a₁ * b, ?_⟩
    simp only [d, map_mul, Algebra.smul_def]
    rw [hb, Algebra.smul_def]
    ring
  obtain ⟨I, hI⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 h_le₁
  obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 h_le₂
  have hI_ne : I ≠ ⊥ := by
    intro h0
    apply mul_ne_zero hd_span_ne h𝔞
    simpa [h0] using hI.symm
  have hJ_ne : J ≠ ⊥ := by
    intro h0
    apply mul_ne_zero hd_span_ne h𝔟
    simpa [h0] using hJ.symm
  have h_pow_eq : I ^ h = J ^ h := by
    apply FractionalIdeal.coeIdeal_injective (R := R) (K := K)
    change ((I ^ h : Ideal R) : FractionalIdeal (nonZeroDivisors R) K) =
      ((J ^ h : Ideal R) : FractionalIdeal (nonZeroDivisors R) K)
    rw [FractionalIdeal.coeIdeal_pow, FractionalIdeal.coeIdeal_pow, hI, hJ, mul_pow, mul_pow, heq]
  have hIJ : I = J := ideal_eq_of_pow_eq hI_ne hJ_ne hh h_pow_eq
  have hmul : FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K d) * 𝔞 =
      FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K d) * 𝔟 := by
    rw [← hI, ← hJ, hIJ]
  exact mul_left_cancel₀ hd_span_ne hmul

section Principalization

variable {W : Type} [Field W] [CharZero W]

/-- Lifting an inclusion of number subfields `K ≤ K'` in a common overfield to the ring-of-integers inclusion
`𝓞 K →+* 𝓞 K'`. -/
def ringOfIntegersIncl {K K' : IntermediateField ℚ W} (h : K ≤ K') : 𝓞 K →+* 𝓞 K' :=
  RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom

/-- Principality is preserved under further extension of number subfields (`K ≤ K' ≤ K''`). -/
lemma ideal_map_ringOfIntegersIncl_comp {K K' K'' : IntermediateField ℚ W}
    (h₁ : K ≤ K') (h₂ : K' ≤ K'') (I : Ideal (𝓞 K)) :
    I.map (ringOfIntegersIncl (h₁.trans h₂)) =
      (I.map (ringOfIntegersIncl h₁)).map (ringOfIntegersIncl h₂) := by
  rw [Ideal.map_map]
  rfl

private lemma ringOfIntegersIncl_injective {K K' : IntermediateField ℚ W} (h : K ≤ K') :
    Function.Injective (ringOfIntegersIncl h) := by
  intro a b hab
  apply RingOfIntegers.ext
  apply Subtype.ext
  exact congrArg (fun z : 𝓞 K' ↦ ((z : K') : W)) hab

private lemma ideal_map_ringOfIntegersIncl_ne_bot {K K' : IntermediateField ℚ W} (h : K ≤ K')
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : I.map (ringOfIntegersIncl h) ≠ ⊥ := by
  intro hbot
  apply hI
  rw [eq_bot_iff]
  intro x hx
  have hx' : ringOfIntegersIncl h x ∈ I.map (ringOfIntegersIncl h) := Ideal.mem_map_of_mem _ hx
  rw [hbot, Submodule.mem_bot] at hx'
  exact (Submodule.mem_bot (𝓞 K)).2 (ringOfIntegersIncl_injective h (hx'.trans (map_zero _).symm))

private lemma isIntegral_of_pow_eq_ringOfIntegers {K : IntermediateField ℚ W}
    {x : W} {a : 𝓞 K} {n : ℕ} (hn : 0 < n) (hx : x ^ n = ((a : K) : W)) :
    IsIntegral ℤ x := by
  obtain ⟨p, hp_monic, hp_eval⟩ := a.2.map K.val.toRingHom.toIntAlgHom
  refine ⟨p.comp (Polynomial.X ^ n),
    hp_monic.comp (Polynomial.monic_X_pow n) (by simp [hn.ne']), ?_⟩
  rw [Polynomial.eval₂_comp, Polynomial.eval₂_X_pow, hx]
  exact hp_eval

private lemma isIntegral_sub_of_mem {K' : IntermediateField ℚ W} {z : W}
    (hz_mem : z ∈ K') (hz_int : IsIntegral ℤ z) :
    IsIntegral ℤ (⟨z, hz_mem⟩ : K') := by
  obtain ⟨q, hq_monic, hq_eval⟩ := hz_int
  refine ⟨q, hq_monic, ?_⟩
  apply K'.val.injective
  have hcomp : (K'.val : K' →+* W).comp (Int.castRingHom K') = Int.castRingHom W :=
    RingHom.ext fun n ↦ by simp
  change (K'.val : K' →+* W) (Polynomial.eval₂ (Int.castRingHom K') ⟨z, hz_mem⟩ q) =
    (K'.val : K' →+* W) 0
  rw [Polynomial.hom_eval₂, hcomp, map_zero]
  exact hq_eval

private lemma exists_root_extension [IsAlgClosed W] (K : IntermediateField ℚ W) [NumberField K]
    (α : 𝓞 K) {n : ℕ} (hn : 0 < n) :
    ∃ (K' : IntermediateField ℚ W) (_ : NumberField K') (hKK' : K ≤ K') (β : 𝓞 K'),
      β ^ n = ringOfIntegersIncl hKK' α := by
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : W, β₀ ^ n = ((α : K) : W) :=
    IsAlgClosed.exists_pow_nat_eq ((α : K) : W) hn
  have hβ₀_int : IsIntegral ℤ β₀ := isIntegral_of_pow_eq_ringOfIntegers hn hβ₀
  let K' : IntermediateField ℚ W := K ⊔ IntermediateField.adjoin ℚ ({β₀} : Set W)
  have hKK' : K ≤ K' := le_sup_left
  have hβ₀_mem : β₀ ∈ K' :=
    (le_sup_right : IntermediateField.adjoin ℚ ({β₀} : Set W) ≤ K')
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton β₀))
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({β₀} : Set W)) :=
    IntermediateField.adjoin.finiteDimensional hβ₀_int.tower_top.isAlgebraic.isIntegral
  have : FiniteDimensional ℚ K' := IntermediateField.finiteDimensional_sup K _
  have : NumberField K' := {}
  let β : 𝓞 K' := ⟨⟨β₀, hβ₀_mem⟩, isIntegral_sub_of_mem hβ₀_mem hβ₀_int⟩
  refine ⟨K', inferInstance, hKK', β, ?_⟩
  apply RingOfIntegers.ext
  apply Subtype.ext
  exact hβ₀

private lemma exists_unit_root_extension (K : IntermediateField ℚ New.Ω) [NumberField K]
    (u : (𝓞 K)ˣ) {n : ℕ} (hn : 0 < n) :
    ∃ (K' : IntermediateField ℚ New.Ω) (_ : NumberField K') (hKK' : K ≤ K') (η : (𝓞 K')ˣ),
      (η : 𝓞 K') ^ n = ringOfIntegersIncl hKK' (u : 𝓞 K) := by
  obtain ⟨η₀, hη₀⟩ : ∃ η₀ : New.Ω, η₀ ^ n = (((u : 𝓞 K) : K) : New.Ω) :=
    IsAlgClosed.exists_pow_nat_eq (((u : 𝓞 K) : K) : New.Ω) hn
  have hη₀_ne : η₀ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne'] at hη₀
    exact u.ne_zero (RingOfIntegers.ext (Subtype.ext hη₀.symm))
  have hη₀_int : IsIntegral ℤ η₀ := isIntegral_of_pow_eq_ringOfIntegers hn hη₀
  let u_inv : 𝓞 K := (u⁻¹ : (𝓞 K)ˣ)
  have hη₀_inv_pow : η₀⁻¹ ^ n = ((u_inv : K) : New.Ω) := by
    rw [inv_pow, hη₀]
    have hu1 : ((u : 𝓞 K) : K) * (u_inv : K) = 1 := by exact_mod_cast Units.mul_inv u
    exact inv_eq_of_mul_eq_one_right (by exact_mod_cast congrArg (fun z : K ↦ (z : New.Ω)) hu1)
  have hη₀_inv_int : IsIntegral ℤ η₀⁻¹ := isIntegral_of_pow_eq_ringOfIntegers hn hη₀_inv_pow
  let K' : IntermediateField ℚ New.Ω := K ⊔ IntermediateField.adjoin ℚ ({η₀} : Set New.Ω)
  have hKK' : K ≤ K' := le_sup_left
  have hη₀_mem : η₀ ∈ K' :=
    (le_sup_right : IntermediateField.adjoin ℚ ({η₀} : Set New.Ω) ≤ K')
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton η₀))
  have hη₀_inv_mem : η₀⁻¹ ∈ K' := K'.inv_mem hη₀_mem
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({η₀} : Set New.Ω)) :=
    IntermediateField.adjoin.finiteDimensional hη₀_int.tower_top.isAlgebraic.isIntegral
  have : FiniteDimensional ℚ K' := IntermediateField.finiteDimensional_sup K _
  have : NumberField K' := {}
  let η_int : 𝓞 K' := ⟨⟨η₀, hη₀_mem⟩, isIntegral_sub_of_mem hη₀_mem hη₀_int⟩
  let η_inv_int : 𝓞 K' := ⟨⟨η₀⁻¹, hη₀_inv_mem⟩, isIntegral_sub_of_mem hη₀_inv_mem hη₀_inv_int⟩
  have h_mul_inv : η_int * η_inv_int = 1 := by
    apply RingOfIntegers.ext
    apply Subtype.ext
    exact mul_inv_cancel₀ hη₀_ne
  let η : (𝓞 K')ˣ := ⟨η_int, η_inv_int, h_mul_inv, by rw [mul_comm]; exact h_mul_inv⟩
  refine ⟨K', inferInstance, hKK', η, ?_⟩
  apply RingOfIntegers.ext
  apply Subtype.ext
  exact hη₀

/-- **Stagewise ideal principalisation (`physical-vacuum-descent.md` §2 eq. (2)):**
For any number subfield `K : IntermediateField ℚ W` and any nonzero integral ideal `I` of
`𝓞 K`, adjoining an `h`-th root `β` of a generator `α` of `I ^ h` (`h = classNumber K`) produces
a finite extension `K' : IntermediateField ℚ W` (`K ≤ K'`, `NumberField K'`) in which `I`
becomes principal: `I.map (ringOfIntegersIncl hKK') = Ideal.span {β}` with `β ≠ 0`. -/
theorem exists_intermediateField_principalizing_ideal [IsAlgClosed W]
    (K : IntermediateField ℚ W) [NumberField K] (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ (K' : IntermediateField ℚ W) (_ : NumberField K') (hKK' : K ≤ K') (β : 𝓞 K'),
      β ≠ 0 ∧ I.map (ringOfIntegersIncl hKK') = Ideal.span {β} := by
  classical
  let h : ℕ := NumberField.classNumber K
  have hh_pos : 0 < h := Nat.pos_of_ne_zero (NumberField.classNumber_ne_zero K)
  have h_princ : (I ^ h).IsPrincipal := by
    let I0 : nonZeroDivisors (Ideal (𝓞 K)) := ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
    have h1 : ClassGroup.mk0 (I0 ^ h) = 1 := by
      rw [map_pow]
      exact pow_card_eq_one (x := ClassGroup.mk0 I0)
    simpa [I0] using (ClassGroup.mk0_eq_one_iff _).1 h1
  obtain ⟨α, hα⟩ := h_princ.principal
  have hα_ne : α ≠ 0 := fun h0 ↦ pow_ne_zero h hI (by simpa [h0] using hα)
  obtain ⟨K', hNF', hKK', β, hβ_pow⟩ := exists_root_extension K α hh_pos
  have hβ_ne : β ≠ 0 := fun h0 ↦ hα_ne <| ringOfIntegersIncl_injective hKK' <| by
    rw [← hβ_pow, h0, zero_pow hh_pos.ne', map_zero]
  have hI'_ne : I.map (ringOfIntegersIncl hKK') ≠ ⊥ := ideal_map_ringOfIntegersIncl_ne_bot hKK' hI
  have hβ_span_ne : Ideal.span {β} ≠ (⊥ : Ideal (𝓞 K')) :=
    Ideal.span_singleton_eq_bot.not.2 hβ_ne
  have h_pow : (I.map (ringOfIntegersIncl hKK')) ^ h = (Ideal.span {β}) ^ h := by
    rw [← Ideal.map_pow, hα, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, hβ_pow]
  exact ⟨K', hNF', hKK', β, hβ_ne, ideal_eq_of_pow_eq hI'_ne hβ_span_ne hh_pos h_pow⟩

end Principalization

/-- **Simultaneous principalisation for any finite set of stages (`physical-vacuum-descent.md` §2):**
for any number subfield `K : IntermediateField ℚ New.Ω` and any finite family `{I i : i ∈ S}` of
nonzero ideals of `𝓞 K`, there exists a single finite extension `K' ≥ K` (`NumberField K'`) in
which every `I i` (`i ∈ S`) extends to a principal ideal `Ideal.span {β i}` (`β i ≠ 0`). -/
theorem exists_intermediateField_principalizing_finset {ι : Type*}
    (K : IntermediateField ℚ New.Ω) [NumberField K] (S : Finset ι)
    (I : ι → Ideal (𝓞 K)) (hI : ∀ i ∈ S, I i ≠ ⊥) :
    ∃ (K' : IntermediateField ℚ New.Ω) (_ : NumberField K') (hKK' : K ≤ K'),
      ∀ i ∈ S, ∃ β : 𝓞 K', β ≠ 0 ∧ (I i).map (ringOfIntegersIncl hKK') = Ideal.span {β} := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨K, inferInstance, le_rfl, fun i hi ↦ (Finset.notMem_empty i hi).elim⟩
  | insert a s ha ih =>
    obtain ⟨K₁, hNF₁, hKK₁, h_princ₁⟩ := ih fun i hi ↦ hI i (Finset.mem_insert_of_mem hi)
    have hIa₁_ne : (I a).map (ringOfIntegersIncl hKK₁) ≠ ⊥ :=
      ideal_map_ringOfIntegersIncl_ne_bot hKK₁ (hI a (Finset.mem_insert_self a s))
    obtain ⟨K₂, hNF₂, hK₁K₂, βa, hβa_ne, hβa_eq⟩ :=
      exists_intermediateField_principalizing_ideal K₁ ((I a).map (ringOfIntegersIncl hKK₁)) hIa₁_ne
    refine ⟨K₂, hNF₂, hKK₁.trans hK₁K₂, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | his
    · exact ⟨βa, hβa_ne, by rw [ideal_map_ringOfIntegersIncl_comp hKK₁ hK₁K₂, hβa_eq]⟩
    · obtain ⟨βi, hβi_ne, hβi_eq⟩ := h_princ₁ i his
      refine ⟨ringOfIntegersIncl hK₁K₂ βi,
        fun h0 ↦ hβi_ne (ringOfIntegersIncl_injective hK₁K₂ (h0.trans (map_zero _).symm)), ?_⟩
      rw [ideal_map_ringOfIntegersIncl_comp hKK₁ hK₁K₂, hβi_eq, Ideal.map_span, Set.image_singleton]

/-- **Ideal norm power law under extension of number subfields (`physical-vacuum-descent.md` §2):**
for any number subfields `K ≤ K'` in `Ω` and any nonzero ideal `I` of `𝓞 K`,
`(I.map (ringOfIntegersIncl hKK')).absNorm = I.absNorm ^ ([K' : ℚ] / [K : ℚ])`
(equivalently `I.absNorm ^ [K' : K]`). -/
theorem absNorm_map_ringOfIntegersIncl {K K' : IntermediateField ℚ New.Ω}
    [NumberField K] [NumberField K'] (hKK' : K ≤ K') (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    let : Algebra K K' := (IntermediateField.inclusion hKK').toAlgebra
    (I.map (ringOfIntegersIncl hKK')).absNorm = I.absNorm ^ Module.finrank K K' := by
  classical
  let : Algebra K K' := (IntermediateField.inclusion hKK').toAlgebra
  have : IsScalarTower ℚ K K' :=
    IsScalarTower.of_algebraMap_eq fun q ↦ Subtype.ext rfl
  let h : ℕ := NumberField.classNumber K
  have hh_pos : 0 < h := Nat.pos_of_ne_zero (NumberField.classNumber_ne_zero K)
  have h_princ : (I ^ h).IsPrincipal := by
    let I0 : nonZeroDivisors (Ideal (𝓞 K)) := ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
    have h1 : ClassGroup.mk0 (I0 ^ h) = 1 := by
      rw [map_pow]
      exact pow_card_eq_one (x := ClassGroup.mk0 I0)
    simpa [I0] using (ClassGroup.mk0_eq_one_iff _).1 h1
  obtain ⟨α, hα⟩ := h_princ.principal
  have h_norm_K : I.absNorm ^ h = (Algebra.norm ℤ α).natAbs := by
    rw [← map_pow, hα, Ideal.absNorm_span_singleton]
  have h_norm_K' : (I.map (ringOfIntegersIncl hKK')).absNorm ^ h =
      (Algebra.norm ℤ (ringOfIntegersIncl hKK' α)).natAbs := by
    rw [← map_pow, ← Ideal.map_pow, hα, Ideal.map_span, Set.image_singleton,
      Ideal.absNorm_span_singleton]
  have h_alg_norm : Algebra.norm ℚ ((ringOfIntegersIncl hKK' α : K')) =
      (Algebra.norm ℚ (α : K)) ^ Module.finrank K K' := by
    have h_coe : ((ringOfIntegersIncl hKK' α : K')) = algebraMap K K' (α : K) := by
      apply Subtype.ext
      rfl
    rw [h_coe, ← Algebra.norm_norm (R := ℚ) (S := K), Algebra.norm_algebraMap, map_pow]
  have h_int_norm : Algebra.norm ℤ (ringOfIntegersIncl hKK' α) =
      (Algebra.norm ℤ α) ^ Module.finrank K K' := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_pow, Algebra.coe_norm_int, Algebra.coe_norm_int, h_alg_norm]
  have h_pow_eq : (I.map (ringOfIntegersIncl hKK')).absNorm ^ h =
      (I.absNorm ^ Module.finrank K K') ^ h := by
    rw [h_norm_K', h_int_norm, Int.natAbs_pow, ← h_norm_K, ← pow_mul, mul_comm, pow_mul]
  exact Nat.pow_left_injective hh_pos.ne' h_pow_eq

/-- **Extension-invariance of normalized Arakelov ideal degree (`physical-vacuum-descent.md` §2 & §7):**
for any number subfields `K ≤ K'` in `Ω` and any nonzero ideal `I` of `𝓞 K`,
`log (I · 𝓞 K').absNorm / [K' : ℚ] = log I.absNorm / [K : ℚ]` — no degree bound on the
principalising coefficient extension `K' / K` is required. -/
theorem normalized_log_absNorm_extension_invariant {K K' : IntermediateField ℚ New.Ω}
    [NumberField K] [NumberField K'] (hKK' : K ≤ K') (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    Real.log ((I.map (ringOfIntegersIncl hKK')).absNorm : ℝ) / (Module.finrank ℚ K' : ℝ) =
      Real.log (I.absNorm : ℝ) / (Module.finrank ℚ K : ℝ) := by
  let : Algebra K K' := (IntermediateField.inclusion hKK').toAlgebra
  have : IsScalarTower ℚ K K' := IsScalarTower.of_algebraMap_eq fun q ↦ Subtype.ext rfl
  have h_tower : Module.finrank ℚ K * Module.finrank K K' = Module.finrank ℚ K' :=
    Module.finrank_mul_finrank ℚ K K'
  have h_pos_K : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  have h_pos_KK' : (0 : ℝ) < Module.finrank K K' := Nat.cast_pos.2 Module.finrank_pos
  rw [absNorm_map_ringOfIntegersIncl hKK' I hI, Nat.cast_pow, Real.log_pow, ← h_tower,
    Nat.cast_mul]
  field_simp [h_pos_K.ne', h_pos_KK'.ne']

end StagewisePrincipalisation

/-! ## §3. Rigid analytic vacuum identification (eq. (3)) -/

section AnalyticIdentification

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- **Rigid analytic vacuum comparison (`physical-vacuum-descent.md` §3 eq. (3)):**
On ANY CM field `E` with `[CMType E]` and `[WeilData E]`, every nonzero theta function `F` for
`idealLattice E Unit` determines a **unique** nonzero complex scalar `λ : ℂ` (not asserted
algebraic or rational) such that `F = λ • entireTheta (stdSpace E Unit).vacElem`. -/
theorem existsUnique_vacuumScalar_of_isThetaFunction
    {F : (InfinitePlace E × Unit → ℂ) → ℂ} (hF_ne : F ≠ 0)
    (hF_theta : IsThetaFunction (idealLattice E Unit) F) :
    ∃! lam : ℂ, lam ≠ 0 ∧ lam • entireTheta (stdSpace E Unit).vacElem = F := by
  let V₁ : Space E Unit 1 := stdSpace E Unit
  obtain ⟨lam, hlam⟩ := V₁.isThetaFunction_iff.1 hF_theta
  have hlam_ne : lam ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hlam
    exact hF_ne hlam.symm
  refine ⟨lam, ⟨hlam_ne, hlam⟩, fun lam' ⟨_, hlam'⟩ ↦ ?_⟩
  have hdiff : (lam' - lam) • entireTheta V₁.vacElem = 0 := by
    rw [sub_smul, hlam', hlam, sub_self]
  rcases smul_eq_zero.1 hdiff with hzero | hvac0
  · exact sub_eq_zero.1 hzero
  · exact absurd hvac0 V₁.entireTheta_vacElem_ne_zero

/-- **Rigidity against quadratic gauge shifts (`physical-vacuum-descent.md` §3):**
Multiplying `entireTheta vacElem` by `exp (q z)` preserves `IsThetaFunction (idealLattice E Unit)`
ONLY if `exp (q (z + realImage γ) - q z) = 1` wherever `entireTheta vacElem (z + realImage γ) ≠ 0`.
In particular, if `q` fails that periodicity condition at some period `γ` and point `z` with
`entireTheta vacElem (z + realImage γ) ≠ 0`, then `fun z ↦ exp (q z) * entireTheta vacElem z` is
NOT a theta function for `idealLattice E Unit`. -/
theorem not_isThetaFunction_exp_mul_vacElem
    {q : (InfinitePlace E × Unit → ℂ) → ℂ}
    {γ : Unit → E} (hγ : γ ∈ idealLattice E Unit) {z : InfinitePlace E × Unit → ℂ}
    (hvac : entireTheta (stdSpace E Unit).vacElem (z + realImage γ) ≠ 0)
    (hq : Complex.exp (q (z + realImage γ) - q z) ≠ 1) :
    ¬IsThetaFunction (idealLattice E Unit)
        (fun w ↦ Complex.exp (q w) * entireTheta (stdSpace E Unit).vacElem w) := by
  intro h_theta
  have h_inv := congrFun (h_theta.signedShift_eq γ hγ) z
  have h_vac_inv := congrFun ((stdSpace E Unit).isThetaFunction_vacElem.signedShift_eq γ hγ) z
  simp only [signedShift_apply, ratShift, RealComplexForm.thetaShift, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul, Pi.mul_apply, LinearMap.funLeft_apply] at h_inv h_vac_inv
  have h_factor :
      stdLattice.semichar (finiteImage γ) *
        (Complex.exp (-(fockForm (InfinitePlace E × Unit) (realImage γ) z +
            fockForm (InfinitePlace E × Unit) (realImage γ) (realImage γ) / 2)) *
          (Complex.exp (q (z + realImage γ)) *
            entireTheta (stdSpace E Unit).vacElem (z + realImage γ))) =
      Complex.exp (q (z + realImage γ)) *
        (stdLattice.semichar (finiteImage γ) *
          (Complex.exp (-(fockForm (InfinitePlace E × Unit) (realImage γ) z +
              fockForm (InfinitePlace E × Unit) (realImage γ) (realImage γ) / 2)) *
            entireTheta (stdSpace E Unit).vacElem (z + realImage γ))) := by ring
  rw [h_factor, h_vac_inv] at h_inv
  have h_nz_z : entireTheta (stdSpace E Unit).vacElem z ≠ 0 := by
    rw [← h_vac_inv]
    refine mul_ne_zero ?_ (mul_ne_zero (Complex.exp_ne_zero _) hvac)
    intro h0
    have hnorm : ‖stdLattice.semichar (finiteImage γ)‖ = 1 := by
      rw [stdLattice.semichar]
      exact (isOfFinOrder_ψf _).norm_eq_one
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have h_exp_eq : Complex.exp (q (z + realImage γ)) = Complex.exp (q z) :=
    mul_right_cancel₀ h_nz_z h_inv
  apply hq
  rw [Complex.exp_sub, h_exp_eq, div_self (Complex.exp_ne_zero _)]

end AnalyticIdentification

/-! ## §4. Equivariant extension to finite translates with the SAME `λ` (eqs. (4)–(5)) -/

section EquivariantExtension

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} (V : Space E n ε)

/-- **Finite-translate equivariance with the SAME scalar `λ` (`physical-vacuum-descent.md` §4 eq. (4)):**
`entireTheta` pulls out `λ ^ card n` uniformly across every finite linear combination of finite
Heisenberg translates of `λ ^ card n • V.vacElem`. -/
theorem entireTheta_sum_finHeisenbergOp_smul_vacElem {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (x : ι → n → 𝔸f E) (lam : ℂ) :
    entireTheta (∑ j ∈ s, a j • V.finHeisenbergOp (x j) (lam ^ Fintype.card n • V.vacElem)) =
      lam ^ Fintype.card n • entireTheta (∑ j ∈ s, a j • V.finHeisenbergOp (x j) V.vacElem) := by
  have h_vec : (∑ j ∈ s, a j • V.finHeisenbergOp (x j) (lam ^ Fintype.card n • V.vacElem)) =
      lam ^ Fintype.card n • (∑ j ∈ s, a j • V.finHeisenbergOp (x j) V.vacElem) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_comm]
  rw [h_vec, ← entireThetaHom_apply, map_smul, entireThetaHom_apply]

/-- **Per-place jet-series equivariance with the SAME scalar `λ` (`physical-vacuum-descent.md` §4 eq. (5)):**
for every per-place scaling profile `r : InfinitePlace E → ℂ`, `V.jetSeriesPi r` pulls out
`λ ^ card n` uniformly across every finite linear combination of finite Heisenberg translates. -/
theorem jetSeriesPi_sum_finHeisenbergOp_smul_vacElem {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (x : ι → n → 𝔸f E) (r : InfinitePlace E → ℂ) (lam : ℂ) :
    V.jetSeriesPi r (∑ j ∈ s, a j • V.finHeisenbergOp (x j) (lam ^ Fintype.card n • V.vacElem)) =
      lam ^ Fintype.card n • V.jetSeriesPi r (∑ j ∈ s, a j • V.finHeisenbergOp (x j) V.vacElem) := by
  have h_vec : (∑ j ∈ s, a j • V.finHeisenbergOp (x j) (lam ^ Fintype.card n • V.vacElem)) =
      lam ^ Fintype.card n • (∑ j ∈ s, a j • V.finHeisenbergOp (x j) V.vacElem) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_comm]
  rw [h_vec, map_smul]

end EquivariantExtension

/-! ## §5. Cubical `N²`-th root integrality & the distinct twelve-copy torsion value `c_n` (eqs. (6)–(7), (9)) -/

section CubicalAndTwelveCopy

/-- **`N`-th root integrality at EVERY prime `p`, including `p ∣ N`:**
if `z ^ N = ζ * a` with `N ≠ 0`, `‖ιₚ ζ‖ = 1`, and `‖ιₚ a‖ ≤ 1`, then `‖ιₚ z‖ ≤ 1`. -/
theorem norm_le_one_of_pow_eq_unit_mul {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {z ζ a : ℂ} {N : ℕ} (hN : N ≠ 0) (hζ : ‖ιₚ ζ‖ = 1) (ha : ‖ιₚ a‖ ≤ 1)
    (heq : z ^ N = ζ * a) : ‖ιₚ z‖ ≤ 1 := by
  have hpow_le : ‖ιₚ z‖ ^ N ≤ 1 := by
    rw [← norm_pow, ← map_pow, heq, map_mul, norm_mul, hζ, one_mul]
    exact ha
  by_contra hgt
  push Not at hgt
  have h1 : (1 : ℝ) < ‖ιₚ z‖ ^ N := one_lt_pow₀ hgt hN
  linarith

/-- **Cubical `N²`-th root integrality at EVERY prime `p`, including `p ∣ N` (`physical-vacuum-descent.md`
§5 eq. (6)):** if `z ^ (N ^ 2) = ζ * a` with `N ≠ 0`, `‖ιₚ ζ‖ = 1`, and `‖ιₚ a‖ ≤ 1`, then
`‖ιₚ z‖ ≤ 1`. -/
theorem norm_le_one_of_pow_sq_eq_unit_mul {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {z ζ a : ℂ} {N : ℕ} (hN : N ≠ 0) (hζ : ‖ιₚ ζ‖ = 1) (ha : ‖ιₚ a‖ ≤ 1)
    (heq : z ^ (N ^ 2) = ζ * a) : ‖ιₚ z‖ ≤ 1 :=
  norm_le_one_of_pow_eq_unit_mul (pow_ne_zero 2 hN) hζ ha heq

/-- **Non-primitive content scaling (`physical-vacuum-descent.md` §5 eq. (7)):**
for any scaled section `a_w • F`, every rational torsion reading satisfies
`‖ιₚ (ratShift γ (a_w • F) 0)‖ ≤ ‖ιₚ a_w‖` (and `≤ ‖ιₚ a_w‖ ^ 12` in twelve copies) whenever
`‖ιₚ (ratShift γ F 0)‖ ≤ 1`. -/
theorem norm_ratShift_smul_le {E : Type} [Field E] [CMType E] [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {F : (InfinitePlace E × Unit → ℂ) → ℂ}
    {γ : Unit → E} (hF : ‖ιₚ (ratShift γ F 0)‖ ≤ 1) (a_w : ℂ) :
    ‖ιₚ (ratShift γ (a_w • F) 0)‖ ≤ ‖ιₚ a_w‖ ∧
      ‖ιₚ (ratShift γ (a_w • F) 0 ^ 12)‖ ≤ ‖ιₚ a_w‖ ^ 12 := by
  have h_eq : ratShift γ (a_w • F) 0 = a_w * ratShift γ F 0 := by
    simp [ratShift, Pi.smul_apply, smul_eq_mul]
  have h1 : ‖ιₚ (ratShift γ (a_w • F) 0)‖ ≤ ‖ιₚ a_w‖ := by
    rw [h_eq, map_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hF
  refine ⟨h1, ?_⟩
  rw [map_pow, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 12

/-- On any complex torus `V / L` with positive Appell–Humbert datum `(B₂, χ₂)`, if `f, g` are theta
functions with `f z ≠ 0` and `g w ≠ 0`, then some dual-lattice translate `thetaShift B₂ (-a) g z`
is nonzero (immediate from Schur orthogonality `IsAppellHumbert.sum_shift_mul_shift`). -/
private lemma exists_shift_ne_zero_of_isAppellHumbert {V : Type} [FinComplexSpace V]
    {L : Submodule ℤ V} [IsFullRankLattice L] {B₂ : ThetaTori.LatticeForm L}
    {χ₂ : V → ℂ} [hB₂ : IsAppellHumbert B₂ χ₂] [hpos₂ : IsPosRiemann B₂]
    {f g : B₂.thetaSpace χ₂} {z w : V} (hf : f.val z ≠ 0) (hg : g.val w ≠ 0) :
    ∃ a : B₂.dualLattice, B₂.thetaShift (-a.val) g.val z ≠ 0 := by
  let Lsub : AddSubgroup B₂.dualLattice := (L.submoduleOf B₂.dualLattice).toAddSubgroup
  let T := B₂.dualLattice ⧸ Lsub
  have : Finite T := hB₂.finite_dualLattice_quotient
  let instFinT : Fintype T := Fintype.ofFinite T
  let aRep : T → B₂.dualLattice := fun q ↦ (QuotientAddGroup.mk_surjective (s := Lsub) q).choose
  have haRep_spec (q : T) : QuotientAddGroup.mk (s := Lsub) (aRep q) = q :=
    (QuotientAddGroup.mk_surjective (s := Lsub) q).choose_spec
  have haRep : ∀ t : B₂.dualLattice, ∃ e : T ≃ T,
      ∀ s : T, (t + aRep s - aRep (e s)).val ∈ L := by
    intro t
    refine ⟨Equiv.addLeft (QuotientAddGroup.mk (s := Lsub) t), fun s ↦ ?_⟩
    have hq : QuotientAddGroup.mk (s := Lsub)
        (t + aRep s - aRep (Equiv.addLeft (QuotientAddGroup.mk (s := Lsub) t) s)) = 0 := by
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, haRep_spec s,
        haRep_spec (Equiv.addLeft (QuotientAddGroup.mk (s := Lsub) t) s)]
      exact sub_self _
    exact (QuotientAddGroup.eq_zero_iff (N := Lsub) _).1 hq
  have h_schur := @IsAppellHumbert.sum_shift_mul_shift _ _ L _ B₂ χ₂ hB₂ hpos₂
    T instFinT aRep haRep f g z w
  have h_rhs_ne : (@Fintype.card T instFinT : ℂ) * f.val z * g.val w ≠ 0 := by
    have hT_pos : 0 < @Fintype.card T instFinT := (@Fintype.card_pos_iff T instFinT).2 ⟨0⟩
    have hcard_ne : (@Fintype.card T instFinT : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hT_pos.ne'
    exact mul_ne_zero (mul_ne_zero hcard_ne hf) hg
  have h_sum_ne :
      @Finset.sum T ℂ _ (@Finset.univ T instFinT)
        (fun s ↦ B₂.thetaShift (-(aRep s).val) g.val z *
          B₂.thetaShift (aRep s).val f.val w) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h_schur
    exact h_rhs_ne h_schur.symm
  obtain ⟨s, -, hs_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_sum_ne
  exact ⟨aRep s, left_ne_zero_of_mul hs_ne⟩

/-- **Unconditional nonvanishing of a 2-torsion reading for EVERY CM field `E` (`theta-dictionary.md`
§3.4 D3(iii) & §5 Field 5, eliminating the second conjunct of `ERH.ThetaModel.torsion_readings` as a
hypothesis):**
For ANY CM field `E` with `[CMType E] [WeilData E]`, ANY finite rank `n`, and ANY nonzero
`F : IsThetaFunction (idealLattice E n) F` (in particular `a • entireTheta (stdSpace E n).vacElem`
for any `a ≠ 0`), there exists a **2-torsion** rational vector `γ₂ : n → E` with
`(2 : ℕ) • γ₂ ∈ idealLattice E n` such that `ratShift γ₂ F 0 ≠ 0`.

Proved unconditionally via Schur orthogonality (`IsAppellHumbert.sum_shift_mul_shift`) for the
degree-2 theta space `(2 • fockForm).thetaSpace (χ ^ 2)` on `realLattice E n`, whose dual lattice is
exact 2-torsion `½ realLattice E n`. -/
theorem exists_twoTorsion_ratShift_ne_zero {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n]
    {F : (NumberField.InfinitePlace E × n → ℂ) → ℂ} (hF_ne : F ≠ 0)
    (hF_theta : IsThetaFunction (idealLattice E n) F) :
    ∃ γ₂ : n → E, (2 : ℕ) • γ₂ ∈ idealLattice E n ∧ ratShift γ₂ F 0 ≠ 0 := by
  classical
  let X := NumberField.InfinitePlace E × n
  let b : (X → ℂ) →L[ℂ] (X → ℂ) :=
    ContinuousLinearMap.pi fun x ↦ starRingEnd ℂ (Φ x.1 (WeilData.traceOne : E)) •
      ContinuousLinearMap.proj x
  have hb (u : X → ℂ) (x : X) : b u x = starRingEnd ℂ (Φ x.1 (WeilData.traceOne : E)) * u x := rfl
  let B : ThetaTori.LatticeForm (realLattice E n) := fockForm X
  let χ : (X → ℂ) → ℂ := ThetaTori.canonicalMultiplier B b
  have hB : IsAppellHumbert B χ := isAppellHumbert_realLattice hb
  have hpos : IsPosRiemann B := isPosRiemann_fockForm
  have hF_mem : F ∈ B.thetaSpace χ := (mem_thetaSpace_iff_isThetaFunction hb).2 hF_theta
  let Fneg : (X → ℂ) → ℂ := fun z ↦ F (-z)
  have hFneg_theta : IsThetaFunction (idealLattice E n) Fneg := by
    refine ⟨hF_theta.differentiable.comp differentiable_id.neg, fun γ hγ ↦ funext fun z ↦ ?_⟩
    have h_eq := congrFun (hF_theta.signedShift_eq (-γ) (neg_mem hγ)) (-z)
    have h_neg_fock (u v : NumberField.InfinitePlace E × n → ℂ) :
        fockForm (NumberField.InfinitePlace E × n) (-u) (-v) =
          fockForm (NumberField.InfinitePlace E × n) u v := by
      simp [fockForm_apply, dotProduct]
    have h_lhs : signedShift γ Fneg z = signedShift (-γ) F (-z) := by
      rw [signedShift_apply, signedShift_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, ratShift, ratShift, thetaShift_apply_apply, thetaShift_apply_apply, map_neg,
        semichar_neg, realImage_neg, h_neg_fock, h_neg_fock]
      simp only [Fneg, neg_add]
    exact h_lhs.trans h_eq
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : X → ℂ, F z₀ ≠ 0 := Function.ne_iff.1 hF_ne
  have hFneg_z₀ : F (-z₀) ≠ 0 := by
    obtain ⟨lam, hlam⟩ := (stdSpace E n).isThetaFunction_iff.1 hF_theta
    obtain ⟨lam', hlam'⟩ := (stdSpace E n).isThetaFunction_iff.1 hFneg_theta
    have hlam_ne : lam ≠ 0 := fun h0 ↦ hF_ne (by simpa [h0] using hlam.symm)
    let c : ℂ := lam' / lam
    have h_rel (z : X → ℂ) : F (-z) = c * F z := by
      have h1 := congrFun hlam z
      have h2 := congrFun hlam' z
      simp only [Pi.smul_apply, smul_eq_mul, Fneg] at h1 h2
      rw [← h1, ← h2]
      dsimp only [c]
      field_simp [hlam_ne]
    intro h0
    have h1 := h_rel (-z₀)
    rw [neg_neg, h0, mul_zero] at h1
    exact hz₀ h1
  let B₂ : ThetaTori.LatticeForm (realLattice E n) := (2 : ℕ) • B
  let χ₂ : (X → ℂ) → ℂ := χ ^ 2
  have hB₂ : IsAppellHumbert B₂ χ₂ := hB.nsmul 2
  have hpos₂ : IsPosRiemann B₂ := hpos.nsmul two_ne_zero
  have h_mem_theta₂ (u : X → ℂ) :
      (fun z ↦ F (z + u) * F (z - u)) ∈ B₂.thetaSpace χ₂ := by
    refine ⟨(hF_theta.differentiable.comp (differentiable_id.add_const u)).mul
      (hF_theta.differentiable.comp (differentiable_id.sub_const u)), fun l hl z ↦ ?_⟩
    dsimp only
    have h1 := hF_mem.2 l hl (z + u)
    have h2 := hF_mem.2 l hl (z - u)
    have ha : z + l + u = z + u + l := by abel
    have hb' : z + l - u = z - u + l := by abel
    rw [ha, hb', h1, h2]
    have h_exp :
        Complex.exp (B l (z + u) + B l l / 2) * Complex.exp (B l (z - u) + B l l / 2) =
          Complex.exp (B₂ l z + B₂ l l / 2) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [B₂, FunLike.coe_smul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
        map_add, map_sub]
      ring
    calc χ l * Complex.exp (B l (z + u) + B l l / 2) * F (z + u) *
            (χ l * Complex.exp (B l (z - u) + B l l / 2) * F (z - u))
        = (χ l) ^ 2 *
            (Complex.exp (B l (z + u) + B l l / 2) * Complex.exp (B l (z - u) + B l l / 2)) *
            (F (z + u) * F (z - u)) := by ring
      _ = χ₂ l * Complex.exp (B₂ l z + B₂ l l / 2) * (F (z + u) * F (z - u)) := by
            rw [h_exp]; rfl
  let F_z₀ : B₂.thetaSpace χ₂ := ⟨fun z ↦ F (z + z₀) * F (z - z₀), h_mem_theta₂ z₀⟩
  let F_sq : B₂.thetaSpace χ₂ := ⟨F ^ 2, by
    have h_eq : F ^ 2 = fun z ↦ F (z + 0) * F (z - 0) := by ext z; simp [sq]
    rw [h_eq]
    exact h_mem_theta₂ 0⟩
  have hFz₀_ne : F_z₀.val 0 ≠ 0 := by
    simp only [F_z₀, zero_add, zero_sub]
    exact mul_ne_zero hz₀ hFneg_z₀
  have hFsq_ne : F_sq.val z₀ ≠ 0 := by
    simp only [F_sq, Pi.pow_apply]
    exact pow_ne_zero 2 hz₀
  obtain ⟨a_dual, h_shift_sq_ne⟩ :=
    @exists_shift_ne_zero_of_isAppellHumbert (X → ℂ) _ (realLattice E n) _ B₂ χ₂ hB₂ hpos₂
      F_z₀ F_sq 0 z₀ hFz₀_ne hFsq_ne
  have h_shift_ne : B.thetaShift (-a_dual.val) F 0 ≠ 0 := by
    intro h0
    apply h_shift_sq_ne
    have hpow : B₂.thetaShift (-a_dual.val) (F ^ 2) = (B.thetaShift (-a_dual.val) F) ^ 2 :=
      thetaShift_pow (-a_dual.val) 2
    rw [hpow, Pi.pow_apply, h0, zero_pow two_ne_zero]
  have h_2_dual : (2 : ℕ) • (-a_dual.val) ∈ B.dualLattice := by
    intro l hl
    have h2 : B₂.riemannForm (-a_dual.val) l = B.riemannForm ((2 : ℕ) • (-a_dual.val)) l := by
      change (RealComplexForm.riemannForm ((2 : ℕ) • B)) (-a_dual.val) l =
        B.riemannForm ((2 : ℕ) • (-a_dual.val)) l
      rw [map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply, map_nsmul, LinearMap.smul_apply]
    rw [← h2]
    exact (neg_mem a_dual.property) l hl
  have h_2_lat : (2 : ℕ) • (-a_dual.val) ∈ realLattice E n :=
    dualLattice_fockForm_le_realLattice hB h_2_dual
  obtain ⟨γ₀, hγ₀_mem, hγ₀_eq⟩ := mem_realLattice.1 h_2_lat
  let γ₂ : n → E := (2 : E)⁻¹ • γ₀
  have h2γ₂ : (2 : ℕ) • γ₂ = γ₀ := by
    ext i
    simp [γ₂, nsmul_eq_mul]
  have h_real_γ₂ : realImage γ₂ = -a_dual.val := by
    ext x
    have hx := congrFun hγ₀_eq x
    simp only [realImage_apply, Pi.smul_apply, nsmul_eq_mul] at hx ⊢
    simp only [γ₂, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_ofNat]
    rw [mul_div_assoc, hx]
    ring
  refine ⟨γ₂, h2γ₂ ▸ hγ₀_mem, ?_⟩
  rw [ratShift, h_real_γ₂]
  exact h_shift_ne

/-- Direct corollary of `exists_twoTorsion_ratShift_ne_zero` for `a • entireTheta vacElem`
(unconditionally discharging the second conjunct of `ERH.ThetaModel.torsion_readings` for every
CM field `E` with `[CMType E] [WeilData E]` and every `a ≠ 0`). -/
theorem exists_twoTorsion_smul_vacElem_ne_zero {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {a : ℂ} (ha_ne : a ≠ 0) :
    ∃ γ₂ : n → E, (2 : ℕ) • γ₂ ∈ idealLattice E n ∧
      ratShift γ₂ (a • entireTheta (stdSpace E n).vacElem) 0 ≠ 0 :=
  exists_twoTorsion_ratShift_ne_zero
    (smul_ne_zero ha_ne (stdSpace E n).entireTheta_vacElem_ne_zero)
    ((stdSpace E n).isThetaFunction_iff.2 ⟨a, rfl⟩)

/-- **Distinct complex vacuum scalar `λ` and single nonzero 2-torsion twelve-copy value `c₀`
(`physical-vacuum-descent.md` §§1, 5, 7 eqs. (3), (6), (9); `theta-dictionary.md` §3.4 D3(iii)):**
On ANY CM field `E` with `[CMType E] [WeilData E]`, let `F` be a nonzero theta function for
`idealLattice E Unit` whose rational torsion readings `ratShift γ F 0` satisfy cubical
`N²`-th root integrality (eq. (6)) at every prime `p` and Proposition V conjugate bound `B`
(`0 ≤ B`). Then there exist:
* the **unique** nonzero complex vacuum scalar `λ : ℂ` with `F = λ • entireTheta vacElem` (eq. (3)),
  making `λ ^ card n • V.vacElem` `p`-integral with conjugates `≤ B ^ card n` on every standard
  space `V` of rank `n`; AND
* ONE explicit **2-torsion** rational vector `γ₀ : Unit → E` (`(2 : ℕ) • γ₀ ∈ idealLattice E Unit`)
  with `y₀ = finiteImage (-γ₀)` whose single twelve-copy torsion value
  `c₀ := (λ ^ 12 • vacElem₁₂) (finVec fun _ ↦ y₀ ()) = (ratShift γ₀ F 0) ^ 12` satisfies `c₀ ≠ 0`,
  `∀ p, ‖ιₚ c₀‖ ≤ 1`, and `∀ σ, ‖σ c₀‖ ≤ B ^ 12` — with NO requirement that `λ` or `c₀` be a
  rational integer. -/
theorem exists_twelveCopyTorsionValue {E : Type} [Field E] [CMType E] [WeilData E]
    {F : (InfinitePlace E × Unit → ℂ) → ℂ} (hF_ne : F ≠ 0)
    (hF_theta : IsThetaFunction (idealLattice E Unit) F) {B : ℝ}
    (hF_cubical : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → E),
      ∃ (N : ℕ) (ζ a : ℂ), N ≠ 0 ∧ ‖ιₚ ζ‖ = 1 ∧ ‖ιₚ a‖ ≤ 1 ∧ (ratShift γ F 0) ^ (N ^ 2) = ζ * a)
    (hF_arch : ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → E), ‖σ (ratShift γ F 0)‖ ≤ B) :
    ∃ (lam : ℂ) (y₀ : Unit → 𝔸f E) (γ₀ : Unit → E),
      lam ≠ 0 ∧
      lam • entireTheta (stdSpace E Unit).vacElem = F ∧
      (2 : ℕ) • γ₀ ∈ idealLattice E Unit ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f E),
        ‖ιₚ (lam * (stdSpace E Unit).vacElem (finVec x))‖ ≤ 1) ∧
      (∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f E),
        ‖σ (lam * (stdSpace E Unit).vacElem (finVec x))‖ ≤ B) ∧
      let V₁₂ := stdSpace E (Fin 12 × Unit)
      let c₀ : ℂ := (lam ^ 12 • V₁₂.vacElem) (finVec fun _ : Fin 12 × Unit ↦ y₀ ())
      c₀ = (ratShift γ₀ F 0) ^ 12 ∧
      c₀ ≠ 0 ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ c₀‖ ≤ 1) ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ c₀‖ ≤ B ^ 12) := by
  have hF_int (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → E) :
      ‖ιₚ (ratShift γ F 0)‖ ≤ 1 := by
    obtain ⟨N, ζ, a, hN, hζ, ha, heq⟩ := hF_cubical p γ
    exact norm_le_one_of_pow_sq_eq_unit_mul hN hζ ha heq
  obtain ⟨lam', ⟨hlam'_ne, hlam'_eq⟩, _⟩ :=
    existsUnique_vacuumScalar_of_isThetaFunction hF_ne hF_theta
  let V₁ : Space E Unit 1 := stdSpace E Unit
  have h_mem : lam' • V₁.vacElem ∈ V₁.finitePart :=
    V₁.finitePart.smul_mem lam' V₁.vacElem_mem_finitePart
  have h_et : entireTheta (lam' • V₁.vacElem) = F := by
    rw [← entireThetaHom_apply, map_smul, entireThetaHom_apply, hlam'_eq]
  have h_range (x : Unit → 𝔸f E) :
      ∃ γ : Unit → E, lam' * V₁.vacElem (finVec x) = ratShift γ F 0 := by
    have hx : (lam' • V₁.vacElem) (finVec x) ∈
        Set.range (fun γ : Unit → E ↦ ratShift γ (entireTheta (lam' • V₁.vacElem)) 0) :=
      (V₁.range_apply_finVec_eq_range_ratShift_entireTheta h_mem).subset ⟨x, rfl⟩
    obtain ⟨γ, hγ⟩ := hx
    exact ⟨γ, by simpa [h_et, Space.smul_apply] using hγ.symm⟩
  have h_int' (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f E) :
      ‖ιₚ (lam' * V₁.vacElem (finVec x))‖ ≤ 1 := by
    obtain ⟨γ, hγ⟩ := h_range x
    rw [hγ]; exact hF_int p γ
  have h_arch' (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f E) :
      ‖σ (lam' * V₁.vacElem (finVec x))‖ ≤ B := by
    obtain ⟨γ, hγ⟩ := h_range x
    rw [hγ]; exact hF_arch σ γ
  -- Choose an explicit 2-torsion point `γ₀` where `ratShift γ₀ F 0 ≠ 0`.
  obtain ⟨γ₀, hγ₀_two, hγ₀_ne⟩ := exists_twoTorsion_ratShift_ne_zero hF_ne hF_theta
  let y₀ : Unit → 𝔸f E := finiteImage (-γ₀)
  have hγ₀ : lam' * V₁.vacElem (finVec y₀) = ratShift γ₀ F 0 := by
    have h_shift : entireTheta (V₁.ϱ (finVec y₀) (lam' • V₁.vacElem)) = ratShift γ₀ F := by
      dsimp only [y₀]
      rw [V₁.entireTheta_rho, neg_neg, h_et]
    have h_at0 := congrFun h_shift 0
    simpa [entireTheta, Fock.realVac, Space.smul_apply] using h_at0
  refine ⟨lam', y₀, γ₀, hlam'_ne, hlam'_eq, hγ₀_two, h_int', h_arch', ?_⟩
  let V₁₂ := stdSpace E (Fin 12 × Unit)
  have h_prod :
      (lam' ^ 12 • V₁₂.vacElem) (finVec fun _ : Fin 12 × Unit ↦ y₀ ()) =
        (lam' * V₁.vacElem (finVec y₀)) ^ 12 := by
    have h_line12 : V₁₂.vacElem (finVec fun _ : Fin 12 × Unit ↦ y₀ ()) =
        ∏ _i : Fin 12 × Unit, lineTheta (1 : ℤˣ) (0, ((WeilData.α : (𝔸f E)ˣ) : 𝔸f E) * y₀ ()) := by
      change (signedSpace E (1 : Fin 12 × Unit → ℤˣ)).vacElem (finVec fun _ ↦ y₀ ()) = _
      rw [vacElem_apply_eq_prod_lineTheta (fun _ ↦ rfl)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rfl
    have h_line1 : V₁.vacElem (finVec y₀) =
        lineTheta (1 : ℤˣ) (0, ((WeilData.α : (𝔸f E)ˣ) : 𝔸f E) * y₀ ()) := by
      change (signedSpace E (1 : Unit → ℤˣ)).vacElem (finVec y₀) = _
      rw [vacElem_apply_eq_prod_lineTheta (fun _ ↦ rfl), Fintype.prod_unique]
      rfl
    have h_card : Fintype.card (Fin 12 × Unit) = 12 := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one]
    rw [Space.smul_apply, h_line12, h_line1, Finset.prod_const, Finset.card_univ, h_card, ← mul_pow]
  have hc₀_eq : (lam' ^ 12 • V₁₂.vacElem) (finVec fun _ : Fin 12 × Unit ↦ y₀ ()) =
      (ratShift γ₀ F 0) ^ 12 := by
    rw [h_prod, hγ₀]
  refine ⟨hc₀_eq, ?_, ?_, ?_⟩
  · rw [hc₀_eq]
    exact pow_ne_zero 12 hγ₀_ne
  · intro p _ _
    rw [hc₀_eq, map_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hF_int p γ₀)
  · intro σ
    rw [hc₀_eq, map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hF_arch σ γ₀) 12

end CubicalAndTwelveCopy

/-! ## §§1, 8. Per-stage physical vacuum-descent contract & direct discharge of `HasIntegralVacuum` -/

section HasIntegralVacuumBridge

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Clause 2 of `New.Parameters.HasIntegralVacuum` holds unconditionally for EVERY totally real
number field `k`:** tensoring the fixed `k`-frame from `New.exists_totallyReal_frame_with_one k`
with `{ζ^j : 0 ≤ j < q₁}` via `P.isTightFrame_tensor_totallyReal` produces an unweighted tight
frame of `P.E s` of positive length `L * P.q₁ s` with `L` depending only on `k` (independent of `s`). -/
theorem exists_tightFrame_one_le_mul_q₁ (P : Parameters k) :
    ∃ L : ℕ, ∀ s : ℕ, ∃ b : ℕ, 0 < b ∧ b ≤ L * P.q₁ s ∧
      ∃ (I : Type) (_ : Fintype I) (v : I → P.E s), IsTightFrame v 1 b := by
  obtain ⟨u, c, L, hL_pos, -, -, hu⟩ := exists_totallyReal_frame_with_one k
  refine ⟨L, fun s ↦ ⟨L * P.q₁ s, Nat.mul_pos hL_pos (NeZero.pos _), le_rfl, _, inferInstance, _,
    (P.isTightFrame_tensor_totallyReal (s := s) hu).repeat_vectors⟩⟩

end HasIntegralVacuumBridge

/-! ## §7. Upper/lower vacuum homogeneity & seesaw `c_ss` covariance (eqs. (8)–(9)) -/

section SeesawCovariance

/-- **Exact upper/lower vacuum rescaling & seesaw `c_ss` covariance (`physical-vacuum-descent.md`
§7 eqs. (8)–(9), `vacuum-homogeneity-lemma-V-erh-15.md` Lemma V(1)–(3)):**
Given complex-linear maps `Upper : S →ₗ[ℂ] W`, `P_col : S →ₗ[ℂ] V`, and `T : V →ₗ[ℂ] W`
satisfying the seesaw identity `T ∘ P_col = c_ss • Upper` (`c_ss ≠ 0`), rescaling the upper
composite lift by `lam ^ D_X` (eq. (8), `lam ≠ 0`) and the lower lift by `μ` (`μ ≠ 0`) gives:
1. the rescaled seesaw constant is `c_ss' = μ * lam⁻¹ ^ D_X * c_ss` (`T ∘ (μ • P_col) = c_ss' • (lam ^ D_X • Upper)`);
2. the normalized Poincaré column `(c_ss')⁻¹ • (μ • P_col)` equals `(lam ^ D_X * μ⁻¹) • (c_ss⁻¹ • P_col)`;
3. the terminal coordinates `T ∘ ((c_ss')⁻¹ • (μ • P_col))` equal `lam ^ D_X • (T ∘ (c_ss⁻¹ • P_col))`
   (completely independent of `μ`, matching eq. (8));
4. for any `s ∈ S`, the squared norm of the terminal vector scales by `‖lam‖ ^ (2 * D_X)` (giving
   the exact `2 * D_X * log ‖lam‖` shift in squared-norm logarithms). -/
theorem seesaw_rescaling_covariance {S V W : Type*}
    [AddCommGroup S] [Module ℂ S] [AddCommGroup V] [Module ℂ V]
    [SeminormedAddCommGroup W] [NormedSpace ℂ W]
    (Upper : S →ₗ[ℂ] W) (P_col : S →ₗ[ℂ] V) (T : V →ₗ[ℂ] W)
    {c_ss lam μ : ℂ} (hc_ss : c_ss ≠ 0) (hlam : lam ≠ 0) (hμ : μ ≠ 0) (D_X : ℕ)
    (h_seesaw : T.comp P_col = c_ss • Upper) :
    let c_ss' : ℂ := μ * lam⁻¹ ^ D_X * c_ss
    c_ss' ≠ 0 ∧
    T.comp (μ • P_col) = c_ss' • (lam ^ D_X • Upper) ∧
    c_ss'⁻¹ • P_col = (lam ^ D_X * μ⁻¹) • (c_ss⁻¹ • P_col) ∧
    c_ss'⁻¹ • (μ • P_col) = lam ^ D_X • (c_ss⁻¹ • P_col) ∧
    T.comp (c_ss'⁻¹ • (μ • P_col)) = lam ^ D_X • (T.comp (c_ss⁻¹ • P_col)) ∧
    ∀ x : S, ‖(T.comp (c_ss'⁻¹ • (μ • P_col))) x‖ ^ 2 =
      ‖lam‖ ^ (2 * D_X) * ‖(T.comp (c_ss⁻¹ • P_col)) x‖ ^ 2 := by
  intro c_ss'
  have hlam_pow : lam ^ D_X ≠ 0 := pow_ne_zero D_X hlam
  have hlam_inv_pow : lam⁻¹ ^ D_X ≠ 0 := pow_ne_zero D_X (inv_ne_zero hlam)
  have hc_ss' : c_ss' ≠ 0 := mul_ne_zero (mul_ne_zero hμ hlam_inv_pow) hc_ss
  have h_seesaw' : T.comp (μ • P_col) = c_ss' • (lam ^ D_X • Upper) := by
    rw [LinearMap.comp_smul, h_seesaw, smul_smul, smul_smul]
    congr 1
    simp only [c_ss', inv_pow]
    field_simp [hlam_pow]
  have h_col_raw : c_ss'⁻¹ • P_col = (lam ^ D_X * μ⁻¹) • (c_ss⁻¹ • P_col) := by
    rw [smul_smul]
    congr 1
    simp only [c_ss', inv_pow]
    field_simp [hc_ss, hlam_pow, hμ]
  have h_col : c_ss'⁻¹ • (μ • P_col) = lam ^ D_X • (c_ss⁻¹ • P_col) := by
    rw [smul_smul, smul_smul]
    congr 1
    simp only [c_ss', inv_pow]
    field_simp [hc_ss, hlam_pow, hμ]
  have h_term : T.comp (c_ss'⁻¹ • (μ • P_col)) = lam ^ D_X • (T.comp (c_ss⁻¹ • P_col)) := by
    rw [h_col, LinearMap.comp_smul]
  refine ⟨hc_ss', h_seesaw', h_col_raw, h_col, h_term, fun x ↦ ?_⟩
  rw [h_term, LinearMap.smul_apply, norm_smul, norm_pow, mul_pow, ← pow_mul, mul_comm D_X 2]

/-- **Exact `2 * D_X * log ‖a_w‖` squared-norm logarithm shift for non-primitive content
(`physical-vacuum-descent.md` §7):** when a terminal vector `w ≠ 0` is rescaled by `a ^ D_X`
(`a ≠ 0`), `log (‖a ^ D_X • w‖ ^ 2) = log (‖w‖ ^ 2) + 2 * D_X * log ‖a‖`. -/
theorem log_norm_sq_terminal_rescaling {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℂ W]
    {a : ℂ} (ha : a ≠ 0) (D_X : ℕ) {w : W} (hw : ‖w‖ ≠ 0) :
    Real.log (‖a ^ D_X • w‖ ^ 2) = Real.log (‖w‖ ^ 2) + 2 * D_X * Real.log ‖a‖ := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
  rw [norm_smul, norm_pow, mul_pow, ← pow_mul, mul_comm D_X 2,
    Real.log_mul (pow_ne_zero _ ha_pos.ne') (pow_ne_zero 2 hw_pos.ne'), Real.log_pow,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- **Prescribed non-primitive section twelve-copy torsion value (`physical-vacuum-descent.md`
§§5, 7 eqs. (7), (9)):** if `F = a • F₀` (`a ≠ 0`) scales a primitive theta function `F₀`
satisfying cubical integrality and conjugate bound `B`, then the **same** torsion point `y₀`
gives `c_S := a ^ 12 * c₀ = (ratShift γ₀ F 0) ^ 12 ≠ 0` satisfying
`‖ιₚ c_S‖ ≤ ‖ιₚ a‖ ^ 12` at every prime `p` and `‖σ c_S‖ ≤ ‖σ a‖ ^ 12 * B ^ 12` for every `σ`. -/
theorem exists_twelveCopyTorsionValue_of_prescribedSection {E : Type} [Field E] [CMType E]
    [WeilData E] {F₀ : (InfinitePlace E × Unit → ℂ) → ℂ} (hF₀_ne : F₀ ≠ 0)
    (hF₀_theta : IsThetaFunction (idealLattice E Unit) F₀) {B : ℝ}
    (hF₀_cubical : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → E),
      ∃ (N : ℕ) (ζ a : ℂ), N ≠ 0 ∧ ‖ιₚ ζ‖ = 1 ∧ ‖ιₚ a‖ ≤ 1 ∧ (ratShift γ F₀ 0) ^ (N ^ 2) = ζ * a)
    (hF₀_arch : ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → E), ‖σ (ratShift γ F₀ 0)‖ ≤ B)
    {a : ℂ} (ha : a ≠ 0) :
    ∃ (lam : ℂ) (y₀ : Unit → 𝔸f E) (γ₀ : Unit → E),
      lam ≠ 0 ∧
      (a * lam) • entireTheta (stdSpace E Unit).vacElem = a • F₀ ∧
      (2 : ℕ) • γ₀ ∈ idealLattice E Unit ∧
      let V₁₂ := stdSpace E (Fin 12 × Unit)
      let c_S : ℂ := ((a * lam) ^ 12 • V₁₂.vacElem) (finVec fun _ : Fin 12 × Unit ↦ y₀ ())
      c_S = (ratShift γ₀ (a • F₀) 0) ^ 12 ∧
      c_S ≠ 0 ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ c_S‖ ≤ ‖ιₚ a‖ ^ 12) ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ c_S‖ ≤ ‖σ a‖ ^ 12 * B ^ 12) := by
  obtain ⟨lam, y₀, γ₀, hlam_ne, hlam_eq, hγ₀_two, -, -, hc₀_eq, hc₀_ne, hc₀_int, hc₀_arch⟩ :=
    exists_twelveCopyTorsionValue hF₀_ne hF₀_theta hF₀_cubical hF₀_arch
  refine ⟨lam, y₀, γ₀, hlam_ne, by rw [mul_smul, hlam_eq], hγ₀_two, ?_, ?_, ?_, ?_⟩
  · have h_rs : ratShift γ₀ (a • F₀) 0 = a * ratShift γ₀ F₀ 0 := by
      simp [ratShift, Pi.smul_apply, smul_eq_mul]
    rw [mul_pow, mul_smul, Space.smul_apply, hc₀_eq, h_rs, mul_pow]
  · rw [mul_pow, mul_smul, Space.smul_apply]
    exact mul_ne_zero (pow_ne_zero 12 ha) hc₀_ne
  · intro p _ _
    rw [mul_pow, mul_smul, Space.smul_apply, map_mul, norm_mul, map_pow, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (hc₀_int p)
  · intro σ
    rw [mul_pow, mul_smul, Space.smul_apply, map_mul, norm_mul, map_pow, norm_pow]
    exact mul_le_mul_of_nonneg_left (hc₀_arch σ) (by positivity)

/-! ## §6. Grade-zero invariance under root dilation (`physical-vacuum-descent.md` §6) -/

/-- **Grade-zero invariance under root dilation (`physical-vacuum-descent.md` §6):**
for any coordinate grading `deg : ι → ℤ` and dilation multiplier `u : ℂ`, rescaling each variable
`i` by `u ^ (deg i)` fixes every power series `G` supported on grade-zero variables (`deg i = 0`).
In particular, external grade-zero theta factors retain their original period coordinates, tangent
vectors, and jet series under the moved cut without inserting `u` twice. -/
theorem gradeZero_rootDilation_invariant {ι R : Type*} [CommRing R] (u : Rˣ) (deg : ι → ℤ)
    (G : MvPowerSeries ι R)
    (hG : ∀ α : ι →₀ ℕ, MvPowerSeries.coeff α G ≠ 0 → ∀ i ∈ α.support, deg i = 0) :
    MvPowerSeries.rescale (fun i : ι ↦ ((u ^ deg i : Rˣ) : R)) G = G := by
  ext α
  rw [MvPowerSeries.coeff_rescale]
  by_cases h0 : MvPowerSeries.coeff α G = 0
  · simp [h0]
  · have hprod : (α.prod fun i k ↦ ((u ^ deg i : Rˣ) : R) ^ k) = 1 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_one fun i hi ↦ by rw [hG α h0 i hi, zpow_zero, Units.val_one, one_pow]
    rw [hprod, one_mul]

end SeesawCovariance

/-! ## §8. Primitive vacuum height: general Dirichlet-unit balancing, Gaussian torsion bound & exact finite cost (`primitive-vacuum-height-verification.md` §§1–4, eqs. (1)–(3)) -/

section PrimitiveVacuumHeight

/-- Summing a function of `InfinitePlace K` over all complex embeddings `K →ₐ[ℚ] ℂ` weights each
infinite place `w` by its multiplicity `w.mult` (`1` if real, `2` if complex). -/
lemma sum_comp_mk_eq_sum_mult_mul {K : Type} [Field K] [NumberField K]
    (h : NumberField.InfinitePlace K → ℝ) :
    ∑ φ : K →ₐ[ℚ] ℂ, h (NumberField.InfinitePlace.mk φ.toRingHom) =
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * h w := by
  classical
  let g : (K →ₐ[ℚ] ℂ) → NumberField.InfinitePlace K :=
    fun φ ↦ NumberField.InfinitePlace.mk φ.toRingHom
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have h_const : ∑ φ ∈ Finset.univ.filter (fun φ ↦ g φ = w), h (g φ) =
      ((Finset.univ.filter (fun φ ↦ g φ = w)).card : ℝ) * h w := by
    calc ∑ φ ∈ Finset.univ.filter (fun φ ↦ g φ = w), h (g φ)
        = ∑ _φ ∈ Finset.univ.filter (fun φ ↦ g φ = w), h w :=
          Finset.sum_congr rfl fun φ hφ ↦ by rw [(Finset.mem_filter.1 hφ).2]
      _ = ((Finset.univ.filter (fun φ ↦ g φ = w)).card : ℝ) * h w := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [h_const]
  congr 1
  norm_cast
  let φ₁ : K →ₐ[ℚ] ℂ := w.embedding.toRatAlgHom
  let φ₂ : K →ₐ[ℚ] ℂ := (NumberField.ComplexEmbedding.conjugate w.embedding).toRatAlgHom
  have h_filter : Finset.univ.filter (fun φ : K →ₐ[ℚ] ℂ ↦ g φ = w) = {φ₁, φ₂} := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, g]
    rw [← NumberField.InfinitePlace.mk_embedding w, NumberField.InfinitePlace.mk_eq_iff]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl (AlgHom.ext fun x ↦ RingHom.congr_fun h1 x)
      · refine Or.inr (AlgHom.ext fun x ↦ ?_)
        have hx := congrArg (starRingEnd ℂ) (RingHom.congr_fun h2 x)
        simpa [φ₂, NumberField.ComplexEmbedding.conjugate] using hx
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · refine Or.inr (RingHom.ext fun x ↦ ?_)
        simp [φ₂, NumberField.ComplexEmbedding.conjugate]
  rw [h_filter]
  by_cases hw : w.IsReal
  · have h_eq : φ₁ = φ₂ := by
      apply AlgHom.ext
      intro x
      exact (RingHom.congr_fun
        (NumberField.ComplexEmbedding.isReal_iff.1 (NumberField.InfinitePlace.isReal_iff.1 hw))
        x).symm
    rw [h_eq, Finset.pair_eq_singleton, Finset.card_singleton,
      NumberField.InfinitePlace.mult, ite_eq_left hw]
  · have h_ne : φ₁ ≠ φ₂ := by
      intro h_eq
      apply hw
      rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
      exact RingHom.ext fun x ↦ (AlgHom.congr_fun h_eq x).symm
    rw [Finset.card_pair h_ne, NumberField.InfinitePlace.mult, ite_eq_right hw]

/-- `avgOverComplexEmbsOf` of a conjugate-invariant function `h ∘ InfinitePlace.mk` equals the
multiplicity-weighted mean `(∑ w, w.mult * h w) / [K : ℚ]`. -/
lemma avgOverComplexEmbsOf_comp_mk_eq {K : Type} [Field K] [NumberField K]
    (h : NumberField.InfinitePlace K → ℝ) :
    New.avgOverComplexEmbsOf K (fun φ ↦ h (NumberField.InfinitePlace.mk φ.toRingHom)) =
      (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * h w) / Module.finrank ℚ K := by
  rw [New.avgOverComplexEmbsOf, sum_comp_mk_eq_sum_mult_mul]

/-- Product formula for units of an arbitrary number field `K` (real, complex, or mixed signature):
`∑ w : InfinitePlace K, w.mult * log (w u) = 0`. -/
lemma sum_mult_mul_log_unit_eq_zero {K : Type} [Field K] [NumberField K] (u : (𝓞 K)ˣ) :
    ∑ w : NumberField.InfinitePlace K,
        (w.mult : ℝ) * Real.log (w ((u : 𝓞 K) : K)) = 0 := by
  have h_norm : |Algebra.norm ℚ ((u : 𝓞 K) : K)| = 1 := by
    have h_int : Algebra.norm ℚ ((u : 𝓞 K) : K) =
        ((Algebra.norm ℤ (u : 𝓞 K) : ℤ) : ℚ) := (Algebra.coe_norm_int (u : 𝓞 K)).symm
    rw [h_int, ← Int.cast_abs]
    have hu_norm : IsUnit (Algebra.norm ℤ (u : 𝓞 K)) := u.isUnit.map (Algebra.norm ℤ)
    rcases Int.isUnit_iff.1 hu_norm with h1 | h1 <;> simp [h1]
  have h_prod : ∏ w : NumberField.InfinitePlace K, w ((u : 𝓞 K) : K) ^ w.mult = 1 := by
    rw [NumberField.InfinitePlace.prod_eq_abs_norm ((u : 𝓞 K) : K)]
    exact_mod_cast h_norm
  have h_log := congrArg Real.log h_prod
  rw [Real.log_one, Real.log_prod fun w _ ↦ pow_ne_zero w.mult
    ((NumberField.InfinitePlace.pos_iff (w := w)).2 (by exact_mod_cast u.ne_zero)).ne'] at h_log
  simpa only [Real.log_pow] using h_log

/-- Product formula in `avgOverComplexEmbsOf` form for any unit `u : (𝓞 K)ˣ`. -/
lemma avgOverComplexEmbsOf_log_norm_unit_eq_zero {K : Type} [Field K] [NumberField K]
    (u : (𝓞 K)ˣ) :
    New.avgOverComplexEmbsOf K (fun φ ↦ Real.log ‖φ ((u : 𝓞 K) : K)‖) = 0 := by
  have h_eq : (fun φ : K →ₐ[ℚ] ℂ ↦ Real.log ‖φ ((u : 𝓞 K) : K)‖) =
      fun φ ↦ Real.log (NumberField.InfinitePlace.mk φ.toRingHom ((u : 𝓞 K) : K)) := by
    ext φ; rfl
  rw [h_eq, avgOverComplexEmbsOf_comp_mk_eq (h := fun w ↦ Real.log (w ((u : 𝓞 K) : K))),
    sum_mult_mul_log_unit_eq_zero, zero_div]

private lemma exists_unit_balanced_log_norm (K : Type) [Field K] [NumberField K]
    (h : NumberField.InfinitePlace K → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let h_bar : ℝ :=
      (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * h w) / Module.finrank ℚ K
    ∃ (n : ℕ) (u : (𝓞 K)ˣ),
      0 < n ∧
      ∀ w : NumberField.InfinitePlace K,
        |Real.log (w ((u : 𝓞 K) : K)) / (n : ℝ) + h w - h_bar| < ε := by
  classical
  intro h_bar
  have hdeg_pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  have hmult_sum : ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) = Module.finrank ℚ K := by
    exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := K)
  let v_vec : NumberField.InfinitePlace K → ℝ := fun w ↦ h w - h_bar
  have hv_sum : ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * v_vec w = 0 := by
    simp only [v_vec, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult_sum, h_bar]
    field_simp [hdeg_pos.ne']
    ring
  let w₀ : NumberField.InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀
  let e_rank : {w : NumberField.InfinitePlace K // w ≠ w₀} ≃ Fin (NumberField.Units.rank K) :=
    (NumberField.Units.equivFinRank K).symm
  let fund (i : {w : NumberField.InfinitePlace K // w ≠ w₀}) : (𝓞 K)ˣ :=
    NumberField.Units.fundSystem K (e_rank i)
  let M : Matrix (NumberField.InfinitePlace K) (NumberField.InfinitePlace K) ℝ :=
    Matrix.of fun i w ↦
      if hi : i = w₀ then 1 else Real.log (w ((fund ⟨i, hi⟩ : 𝓞 K) : K))
  have hM_det : M.det ≠ 0 := by
    have h_reg : Module.finrank ℚ K * NumberField.Units.regulator K =
        |(Matrix.of fun i (w : NumberField.InfinitePlace K) ↦ (w.mult : ℝ) * M i w).det| := by
      rw [NumberField.Units.finrank_mul_regulator_eq_det K w₀ e_rank]
      congr 2
      ext i w
      by_cases hi : i = w₀ <;> simp [M, fund, hi]
    intro h0
    have h_det0 :
        (Matrix.of fun i (w : NumberField.InfinitePlace K) ↦ (w.mult : ℝ) * M i w).det = 0 := by
      have h_eq : (Matrix.of fun i (w : NumberField.InfinitePlace K) ↦ (w.mult : ℝ) * M i w) =
          M * Matrix.diagonal (fun w : NumberField.InfinitePlace K ↦ (w.mult : ℝ)) := by
        ext i w; simp [Matrix.mul_diagonal, mul_comm]
      rw [h_eq, Matrix.det_mul, h0, zero_mul]
    rw [h_det0, abs_zero] at h_reg
    exact mul_ne_zero (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
      (NumberField.Units.regulator_ne_zero K) h_reg
  have hM_inv : M.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  let R_K : ℝ := ∑ i : {w : NumberField.InfinitePlace K // w ≠ w₀},
    ∑ w : NumberField.InfinitePlace K, |Real.log (w ((fund i : 𝓞 K) : K))|
  let n : ℕ := ⌈(R_K + 1) / ε⌉₊ + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  have hn_bound : R_K / (n : ℝ) < ε := by
    have h1 : (R_K + 1) / ε ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 : R_K + 1 ≤ (n : ℝ) * ε := (div_le_iff₀ hε).1 h1
    rw [div_lt_iff₀ hn_r]
    linarith
  let c : NumberField.InfinitePlace K → ℝ := Matrix.mulVec M.transpose⁻¹ (-(n : ℝ) • v_vec)
  have hc_eq (w : NumberField.InfinitePlace K) :
      ∑ i : NumberField.InfinitePlace K, c i * M i w = -(n : ℝ) * v_vec w := by
    have h1 : Matrix.mulVec M.transpose c = -(n : ℝ) • v_vec := by
      simp [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM_inv)]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun h1 w
  have hc_w₀ : c w₀ = 0 := by
    have h_sum_zero : ∑ w : NumberField.InfinitePlace K,
        (w.mult : ℝ) * ∑ i : NumberField.InfinitePlace K, c i * M i w = 0 := by
      have h1 : ∑ w : NumberField.InfinitePlace K,
          (w.mult : ℝ) * (-(n : ℝ) * v_vec w) = 0 := by
        calc ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * (-(n : ℝ) * v_vec w)
            = -(n : ℝ) * ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * v_vec w := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ ↦ by ring
          _ = 0 := by rw [hv_sum, mul_zero]
      simpa only [hc_eq] using h1
    have h_swap : ∑ i : NumberField.InfinitePlace K,
        c i * ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * M i w = 0 := by
      rw [← h_sum_zero]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have h_inner (i : NumberField.InfinitePlace K) :
        c i * ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * M i w =
          if i = w₀ then c w₀ * Module.finrank ℚ K else 0 := by
      split_ifs with hi
      · subst hi
        simp [M, hmult_sum]
      · have h0 : ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * M i w = 0 := by
          simpa [M, hi] using sum_mult_mul_log_unit_eq_zero (fund ⟨i, hi⟩)
        rw [h0, mul_zero]
    simp_rw [h_inner] at h_swap
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h_swap
    exact (mul_eq_zero.1 h_swap).resolve_right hdeg_pos.ne'
  let m : {i : NumberField.InfinitePlace K // i ≠ w₀} → ℤ := fun i ↦ ⌊c i.1⌋
  let u : (𝓞 K)ˣ := ∏ i : {i : NumberField.InfinitePlace K // i ≠ w₀}, fund i ^ m i
  have hu_log (w : NumberField.InfinitePlace K) :
      Real.log (w ((u : 𝓞 K) : K)) =
        ∑ i : {i : NumberField.InfinitePlace K // i ≠ w₀},
          (m i : ℝ) * Real.log (w ((fund i : 𝓞 K) : K)) := by
    let coeU : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
    have h_map : ((u : 𝓞 K) : K) =
        ∏ i : {i : NumberField.InfinitePlace K // i ≠ w₀},
          (((fund i : 𝓞 K) : K) ^ m i) := by
      change (coeU u : K) = _
      simp [u, coeU, map_prod, map_zpow]
    rw [h_map, map_prod, Real.log_prod fun i _ ↦ by
      rw [map_zpow₀]
      exact zpow_ne_zero _ ((NumberField.InfinitePlace.pos_iff (w := w)).2 (by
        exact_mod_cast (fund i).ne_zero)).ne']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zpow₀, Real.log_zpow]
  refine ⟨n, u, hn_pos, fun w ↦ ?_⟩
  have h_c_sum : -(n : ℝ) * v_vec w =
      ∑ i : {i : NumberField.InfinitePlace K // i ≠ w₀},
        c i.1 * Real.log (w ((fund i : 𝓞 K) : K)) := by
    rw [← hc_eq w, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i = w₀)]
    have h_w₀ : ∑ i ∈ Finset.univ.filter (fun i ↦ i = w₀), c i * M i w = 0 := by
      simp [Finset.sum_filter, hc_w₀]
    rw [h_w₀, zero_add]
    refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.1 hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun i _ ↦ ⟨i.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩, Subtype.ext rfl⟩)
      fun i hi ↦ ?_
    simp [M, (Finset.mem_filter.1 hi).2]
  have h_balance : |Real.log (w ((u : 𝓞 K) : K)) + (n : ℝ) * v_vec w| ≤ R_K := by
    have h_diff : Real.log (w ((u : 𝓞 K) : K)) + (n : ℝ) * v_vec w =
        ∑ i : {i : NumberField.InfinitePlace K // i ≠ w₀},
          ((m i : ℝ) - c i.1) * Real.log (w ((fund i : 𝓞 K) : K)) := by
      rw [show Real.log (w ((u : 𝓞 K) : K)) + (n : ℝ) * v_vec w =
        Real.log (w ((u : 𝓞 K) : K)) - (-(n : ℝ) * v_vec w) by ring,
        hu_log w, h_c_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h_diff]
    calc |∑ i : {i : NumberField.InfinitePlace K // i ≠ w₀},
            ((m i : ℝ) - c i.1) * Real.log (w ((fund i : 𝓞 K) : K))|
        ≤ ∑ i : {i : NumberField.InfinitePlace K // i ≠ w₀},
            |((m i : ℝ) - c i.1) * Real.log (w ((fund i : 𝓞 K) : K))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : {i : NumberField.InfinitePlace K // i ≠ w₀},
            |Real.log (w ((fund i : 𝓞 K) : K))| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          have h_fl : |(m i : ℝ) - c i.1| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [Int.floor_le (c i.1), Int.lt_floor_add_one (c i.1)]
          exact mul_le_of_le_one_left (abs_nonneg _) h_fl
      _ ≤ R_K := Finset.sum_le_sum fun i _ ↦
          Finset.single_le_sum (f := fun w' ↦ |Real.log (w' ((fund i : 𝓞 K) : K))|)
            (fun w' _ ↦ abs_nonneg _) (Finset.mem_univ w)
  have h_rew : Real.log (w ((u : 𝓞 K) : K)) / (n : ℝ) + h w - h_bar =
      (Real.log (w ((u : 𝓞 K) : K)) + (n : ℝ) * v_vec w) / (n : ℝ) := by
    dsimp only [v_vec]
    field_simp [hn_r.ne']
    ring
  rw [h_rew, abs_div, abs_of_pos hn_r]
  exact (div_le_div_of_nonneg_right h_balance hn_r.le).trans_lt hn_bound

/-- **General Dirichlet-unit balancing after finite coefficient extension (`primitive-vacuum-height-verification.md`
§2):** for **any** number subfield `K : IntermediateField ℚ New.Ω` (real, complex, or mixed
signature), any complex-conjugate-invariant archimedean log-norm vector `h : InfinitePlace K → ℝ`
with weighted mean `h_bar = (∑ w, w.mult * h w) / [K : ℚ]`, and any `ε > 0`, there exist a finite
extension `K' ≥ K` (`NumberField K'`), a positive integer `n > 0`, and a **unit** `η : (𝓞 K')ˣ`
with `(η : 𝓞 K') ^ n ∈ Set.range (ringOfIntegersIncl hKK')` such that:
1. at **every** complex embedding `σ' : K' →ₐ[ℚ] ℂ`,
   `|log ‖σ' η‖ + h (σ'|_K) - h_bar| < ε`;
2. the embedding mean over `K'` remains **exactly** `h_bar` (by the product formula for a unit). -/
theorem exists_unit_root_balanced_log_norm (K : IntermediateField ℚ New.Ω) [NumberField K]
    (h : NumberField.InfinitePlace K → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let h_bar : ℝ :=
      (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * h w) / Module.finrank ℚ K
    ∃ (K' : IntermediateField ℚ New.Ω) (_ : NumberField K') (hKK' : K ≤ K')
      (n : ℕ) (η : (𝓞 K')ˣ),
      0 < n ∧
      (∃ u : (𝓞 K)ˣ, (η : 𝓞 K') ^ n = ringOfIntegersIncl hKK' (u : 𝓞 K)) ∧
      (∀ σ' : K' →ₐ[ℚ] ℂ,
        |Real.log ‖σ' ((η : 𝓞 K') : K')‖ +
            h (NumberField.InfinitePlace.mk
              (σ'.toRingHom.comp (IntermediateField.inclusion hKK').toRingHom)) -
            h_bar| < ε) ∧
      New.avgOverComplexEmbsOf K'
        (fun σ' ↦ Real.log ‖σ' ((η : 𝓞 K') : K')‖ +
          h (NumberField.InfinitePlace.mk
            (σ'.toRingHom.comp (IntermediateField.inclusion hKK').toRingHom))) = h_bar := by
  intro h_bar
  obtain ⟨n, u, hn_pos, hu_bal⟩ := exists_unit_balanced_log_norm K h hε
  obtain ⟨K', hNF', hKK', η, hη_pow⟩ := exists_unit_root_extension K u hn_pos
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  refine ⟨K', hNF', hKK', n, η, hn_pos, ⟨u, hη_pow⟩, fun σ' ↦ ?_, ?_⟩
  · let w : NumberField.InfinitePlace K :=
      NumberField.InfinitePlace.mk (σ'.toRingHom.comp (IntermediateField.inclusion hKK').toRingHom)
    have h_norm_pow : ‖σ' ((η : 𝓞 K') : K')‖ ^ n = w ((u : 𝓞 K) : K) := by
      have h_pow_K' : (((η : 𝓞 K') : K') ^ n) =
          IntermediateField.inclusion hKK' ((u : 𝓞 K) : K) := by
        have h1 := congrArg (fun z : 𝓞 K' ↦ (z : K')) hη_pow
        simpa [ringOfIntegersIncl] using h1
      calc ‖σ' ((η : 𝓞 K') : K')‖ ^ n
          = ‖σ' (((η : 𝓞 K') : K') ^ n)‖ := by rw [map_pow, norm_pow]
        _ = ‖σ' (IntermediateField.inclusion hKK' ((u : 𝓞 K) : K))‖ := by rw [h_pow_K']
        _ = w ((u : 𝓞 K) : K) := rfl
    have h_log_eq : Real.log ‖σ' ((η : 𝓞 K') : K')‖ =
        Real.log (w ((u : 𝓞 K) : K)) / (n : ℝ) := by
      have h1 := congrArg Real.log h_norm_pow
      rw [Real.log_pow] at h1
      exact eq_div_of_mul_eq hn_r.ne' (by linarith)
    rw [h_log_eq]
    exact hu_bal w
  · have h_add : New.avgOverComplexEmbsOf K'
        (fun σ' ↦ Real.log ‖σ' ((η : 𝓞 K') : K')‖ +
          h (NumberField.InfinitePlace.mk
            (σ'.toRingHom.comp (IntermediateField.inclusion hKK').toRingHom))) =
      New.avgOverComplexEmbsOf K' (fun σ' ↦ Real.log ‖σ' ((η : 𝓞 K') : K')‖) +
      New.avgOverComplexEmbsOf K' (fun σ' ↦
        h (NumberField.InfinitePlace.mk
          (σ'.toRingHom.comp (IntermediateField.inclusion hKK').toRingHom))) := by
      simp only [New.avgOverComplexEmbsOf, Finset.sum_add_distrib, add_div]
    rw [h_add, avgOverComplexEmbsOf_log_norm_unit_eq_zero η, zero_add]
    have h_comap := New.avgOverComplexEmbsOf_comap_hom (IntermediateField.inclusion hKK')
      (fun σ : K →ₐ[ℚ] ℂ ↦ h (NumberField.InfinitePlace.mk σ.toRingHom))
    rw [avgOverComplexEmbsOf_comp_mk_eq] at h_comap
    exact h_comap

/-- **Combined ideal principalisation and Dirichlet-unit balancing (`primitive-vacuum-height-verification.md`
§2):** for any number subfield `K ≤ Ω`, any nonzero integral ideal `I` of `𝓞 K`, any
conjugate-invariant archimedean log-norm profile `h : InfinitePlace K → ℝ`, and any `ε > 0`,
there exist a finite extension `K' ≥ K` and a nonzero generator `β : 𝓞 K'` with
`I · 𝓞 K' = (β)` such that at every embedding `σ' : K' →ₐ[ℚ] ℂ`,
`|log ‖σ' β‖ + h (σ'|_K) - (h_bar + log (absNorm I) / [K : ℚ])| < ε`, and the exact embedding
mean equals `h_bar + log (absNorm I) / [K : ℚ]`. -/
theorem exists_principal_balanced_generator (K : IntermediateField ℚ New.Ω) [NumberField K]
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (h : NumberField.InfinitePlace K → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let h_bar : ℝ :=
      (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * h w) / Module.finrank ℚ K +
        Real.log (I.absNorm : ℝ) / Module.finrank ℚ K
    ∃ (K' : IntermediateField ℚ New.Ω) (_ : NumberField K') (hKK' : K ≤ K') (β : 𝓞 K'),
      β ≠ 0 ∧
      I.map (ringOfIntegersIncl hKK') = Ideal.span {β} ∧
      (∀ σ' : K' →ₐ[ℚ] ℂ,
        |Real.log ‖σ' (β : K')‖ +
            h (NumberField.InfinitePlace.mk
              (σ'.toRingHom.comp (IntermediateField.inclusion hKK').toRingHom)) -
            h_bar| < ε) ∧
      New.avgOverComplexEmbsOf K'
        (fun σ' ↦ Real.log ‖σ' (β : K')‖ +
          h (NumberField.InfinitePlace.mk
            (σ'.toRingHom.comp (IntermediateField.inclusion hKK').toRingHom))) = h_bar := by
  classical
  intro h_bar
  obtain ⟨K₁, _, hKK₁, β₁, hβ₁_ne, hβ₁_eq⟩ := exists_intermediateField_principalizing_ideal K I hI
  let h₁ : NumberField.InfinitePlace K₁ → ℝ := fun w₁ ↦
    Real.log (w₁ (β₁ : K₁)) +
      h (NumberField.InfinitePlace.mk
        (w₁.embedding.comp (IntermediateField.inclusion hKK₁).toRingHom))
  have hβ₁_K₁ : (β₁ : K₁) ≠ 0 := fun h0 ↦ hβ₁_ne (RingOfIntegers.ext h0)
  have h_log_β₁ :
      (∑ w₁ : NumberField.InfinitePlace K₁, (w₁.mult : ℝ) * Real.log (w₁ (β₁ : K₁))) /
          Module.finrank ℚ K₁ =
        Real.log (I.absNorm : ℝ) / Module.finrank ℚ K := by
    have h_prod := NumberField.InfinitePlace.prod_eq_abs_norm (β₁ : K₁)
    have h_abs_norm : |(Algebra.norm ℚ (β₁ : K₁) : ℝ)| =
        ((Ideal.span {β₁}).absNorm : ℝ) := by
      rw [Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
      simp [Int.cast_abs]
    have h_log := congrArg Real.log (h_prod.trans h_abs_norm)
    rw [Real.log_prod fun w₁ _ ↦ pow_ne_zero w₁.mult
      ((NumberField.InfinitePlace.pos_iff (w := w₁)).2 hβ₁_K₁).ne'] at h_log
    simp_rw [Real.log_pow] at h_log
    rw [h_log, ← hβ₁_eq]
    exact normalized_log_absNorm_extension_invariant hKK₁ I hI
  have h_mean₁ :
      (∑ w₁ : NumberField.InfinitePlace K₁, (w₁.mult : ℝ) * h₁ w₁) / Module.finrank ℚ K₁ =
        h_bar := by
    have h_h_part :
        (∑ w₁ : NumberField.InfinitePlace K₁,
            (w₁.mult : ℝ) *
              h (NumberField.InfinitePlace.mk
                (w₁.embedding.comp (IntermediateField.inclusion hKK₁).toRingHom))) /
            Module.finrank ℚ K₁ =
          (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * h w) / Module.finrank ℚ K := by
      have h_eq : (fun σ₁ : K₁ →ₐ[ℚ] ℂ ↦
          h (NumberField.InfinitePlace.mk
            (σ₁.toRingHom.comp (IntermediateField.inclusion hKK₁).toRingHom))) =
          fun σ₁ ↦ h (NumberField.InfinitePlace.mk
            ((NumberField.InfinitePlace.mk σ₁.toRingHom).embedding.comp
              (IntermediateField.inclusion hKK₁).toRingHom)) := by
        ext σ₁
        congr 1
        rcases NumberField.InfinitePlace.mk_eq_iff.1
            (NumberField.InfinitePlace.mk_embedding (NumberField.InfinitePlace.mk σ₁.toRingHom))
            with heq | heq
        · rw [heq]
        · rw [NumberField.InfinitePlace.mk_eq_iff]
          right
          ext x
          have hx := congrArg (starRingEnd ℂ)
            (RingHom.congr_fun heq (IntermediateField.inclusion hKK₁ x))
          simpa [NumberField.ComplexEmbedding.conjugate] using hx.symm
      rw [← avgOverComplexEmbsOf_comp_mk_eq, ← h_eq]
      have h_comap := New.avgOverComplexEmbsOf_comap_hom (IntermediateField.inclusion hKK₁)
        (fun σ : K →ₐ[ℚ] ℂ ↦ h (NumberField.InfinitePlace.mk σ.toRingHom))
      rw [avgOverComplexEmbsOf_comp_mk_eq] at h_comap
      exact h_comap
    simp only [h₁, mul_add, Finset.sum_add_distrib, add_div, h_log_β₁, h_h_part, h_bar, add_comm]
  obtain ⟨K', _, hK₁K', n, η, -, -, h_bal, h_avg⟩ := exists_unit_root_balanced_log_norm K₁ h₁ hε
  let hKK' : K ≤ K' := hKK₁.trans hK₁K'
  let β : 𝓞 K' := (η : 𝓞 K') * ringOfIntegersIncl hK₁K' β₁
  have hβ₁_incl_ne : ringOfIntegersIncl hK₁K' β₁ ≠ 0 :=
    fun h0 ↦ hβ₁_ne (ringOfIntegersIncl_injective hK₁K' (h0.trans (map_zero _).symm))
  have hβ_ne : β ≠ 0 := mul_ne_zero η.ne_zero hβ₁_incl_ne
  have hβ_span : I.map (ringOfIntegersIncl hKK') = Ideal.span {β} := by
    rw [ideal_map_ringOfIntegersIncl_comp hKK₁ hK₁K', hβ₁_eq, Ideal.map_span, Set.image_singleton]
    have h_unit : Ideal.span {((η : 𝓞 K') * ringOfIntegersIncl hK₁K' β₁)} =
        Ideal.span {ringOfIntegersIncl hK₁K' β₁} :=
      Ideal.span_singleton_mul_left_unit η.isUnit _
    exact h_unit.symm
  have h_log_rew (σ' : K' →ₐ[ℚ] ℂ) :
      Real.log ‖σ' (β : K')‖ +
          h (NumberField.InfinitePlace.mk
            (σ'.toRingHom.comp (IntermediateField.inclusion hKK').toRingHom)) =
        Real.log ‖σ' ((η : 𝓞 K') : K')‖ +
          h₁ (NumberField.InfinitePlace.mk
            (σ'.toRingHom.comp (IntermediateField.inclusion hK₁K').toRingHom)) := by
    have h_prod_K' : (β : K') = ((η : 𝓞 K') : K') *
        IntermediateField.inclusion hK₁K' (β₁ : K₁) := rfl
    have hη_ne_C : ‖σ' ((η : 𝓞 K') : K')‖ ≠ 0 :=
      norm_ne_zero_iff.2 ((map_ne_zero σ').2 (by exact_mod_cast η.ne_zero))
    have hβ₁_ne_C : ‖σ' (IntermediateField.inclusion hK₁K' (β₁ : K₁))‖ ≠ 0 :=
      norm_ne_zero_iff.2 ((map_ne_zero σ').2
        ((IntermediateField.inclusion hK₁K').injective.ne hβ₁_K₁))
    have h_place_eq :
        NumberField.InfinitePlace.mk
            (σ'.toRingHom.comp (IntermediateField.inclusion hKK').toRingHom) =
          NumberField.InfinitePlace.mk
            ((NumberField.InfinitePlace.mk
                (σ'.toRingHom.comp (IntermediateField.inclusion hK₁K').toRingHom)).embedding.comp
              (IntermediateField.inclusion hKK₁).toRingHom) := by
      rcases NumberField.InfinitePlace.mk_eq_iff.1
          (NumberField.InfinitePlace.mk_embedding
            (NumberField.InfinitePlace.mk
              (σ'.toRingHom.comp (IntermediateField.inclusion hK₁K').toRingHom)))
          with heq | heq
      · rw [heq]; rfl
      · rw [NumberField.InfinitePlace.mk_eq_iff]
        right
        ext x
        have hx := congrArg (starRingEnd ℂ)
          (RingHom.congr_fun heq (IntermediateField.inclusion hKK₁ x))
        simpa [NumberField.ComplexEmbedding.conjugate] using hx.symm
    rw [h_prod_K', map_mul, norm_mul, Real.log_mul hη_ne_C hβ₁_ne_C, add_assoc]
    congr 1
    dsimp only [h₁]
    rw [← h_place_eq]
    rfl
  refine ⟨K', inferInstance, hKK', β, hβ_ne, hβ_span, fun σ' ↦ ?_, ?_⟩
  · rw [h_log_rew σ', ← h_mean₁]
    exact h_bal σ'
  · simp_rw [h_log_rew]
    rw [← h_mean₁]
    exact h_avg

/-- **From `L²` size to torsion readings (`primitive-vacuum-height-verification.md` §3 eq. (2)):**
for any CM field `E` with `[CMType E] [WeilData E]`, `g = Core.numInfPlaces E`, uniform Gaussian
rate `0 < a_σ ≤ π * Im (Φ w WeilData.j)` for all `w : InfinitePlace E`, and any `λ : ℂ` with
`‖λ‖ ≤ exp h_L2`, every adelic finite-point evaluation satisfies
`‖λ * (stdSpace E Unit).vacElem (finVec y)‖ ≤ exp (h_L2 + (g + 1 / 2) * log (1 / (1 - exp (-a_σ / 4))))`. -/
theorem norm_smul_vacElem_le_of_gaussianRate {E : Type} [Field E] [CMType E] [WeilData E]
    {lam : ℂ} {h_L2 a_σ : ℝ} (hlam : ‖lam‖ ≤ Real.exp h_L2)
    (ha : 0 < a_σ) (hw : ∀ w : NumberField.InfinitePlace E, a_σ ≤ Real.pi * (New.Φ w (WeilData.j : E)).im)
    (y : Unit → 𝔸f E) :
    ‖lam * (stdSpace E Unit).vacElem (finVec y)‖ ≤
      Real.exp (h_L2 + ((Core.numInfPlaces E : ℝ) + 1 / 2) *
        Real.log (1 / (1 - Real.exp (-a_σ / 4)))) := by
  have h_sub_pos : 0 < 1 - Real.exp (-a_σ / 4) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have h_inv_pos : 0 < 1 / (1 - Real.exp (-a_σ / 4)) := div_pos one_pos h_sub_pos
  have h_sq := Space.norm_omega_vac_sq_le (stdSpace E Unit) 1 (finVec y) ha hw
  rw [map_one, Fintype.card_unit, mul_one] at h_sq
  change ‖(stdSpace E Unit).vacElem (finVec y)‖ ^ 2 ≤ _ at h_sq
  have h_vac_le : ‖(stdSpace E Unit).vacElem (finVec y)‖ ≤
      Real.exp (((Core.numInfPlaces E : ℝ) + 1 / 2) *
        Real.log (1 / (1 - Real.exp (-a_σ / 4)))) := by
    have h_exp_sq :
        (Real.exp (((Core.numInfPlaces E : ℝ) + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-a_σ / 4))))) ^ 2 =
        1 / (1 - Real.exp (-a_σ / 4)) ^ (2 * Core.numInfPlaces E + 1) := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (((Core.numInfPlaces E : ℝ) + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-a_σ / 4)))) =
          ((2 * Core.numInfPlaces E + 1 : ℕ) : ℝ) *
            Real.log (1 / (1 - Real.exp (-a_σ / 4))) by push_cast; ring,
        ← Real.log_pow, Real.exp_log (pow_pos h_inv_pos _), one_div_pow]
    have h_sq' : ‖(stdSpace E Unit).vacElem (finVec y)‖ ^ 2 ≤
        (Real.exp (((Core.numInfPlaces E : ℝ) + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-a_σ / 4))))) ^ 2 := by
      rw [h_exp_sq]
      exact h_sq
    nlinarith [norm_nonneg ((stdSpace E Unit).vacElem (finVec y)),
      Real.exp_pos (((Core.numInfPlaces E : ℝ) + 1 / 2) *
        Real.log (1 / (1 - Real.exp (-a_σ / 4))))]
  calc ‖lam * (stdSpace E Unit).vacElem (finVec y)‖
      = ‖lam‖ * ‖(stdSpace E Unit).vacElem (finVec y)‖ := norm_mul _ _
    _ ≤ Real.exp h_L2 * Real.exp (((Core.numInfPlaces E : ℝ) + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-a_σ / 4)))) :=
        mul_le_mul hlam h_vac_le (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (h_L2 + ((Core.numInfPlaces E : ℝ) + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-a_σ / 4)))) := (Real.exp_add _ _).symm

private lemma norm_padic_unit_eq_one {K' : Type} [Field K'] [NumberField K']
    (ι : K' →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] (η : (𝓞 K')ˣ) :
    ‖ιₚ (ι ((η : 𝓞 K') : K'))‖ = 1 := by
  let η_inv : 𝓞 K' := (η⁻¹ : (𝓞 K')ˣ)
  have h1 : ‖ιₚ (ι ((η : 𝓞 K') : K'))‖ ≤ 1 :=
    New.norm_ringOfIntegers_le (ιₚ.comp ι) (η : 𝓞 K')
  have h2 : ‖ιₚ (ι (η_inv : K'))‖ ≤ 1 :=
    New.norm_ringOfIntegers_le (ιₚ.comp ι) η_inv
  have hmul : ‖ιₚ (ι ((η : 𝓞 K') : K'))‖ * ‖ιₚ (ι (η_inv : K'))‖ = 1 := by
    rw [← norm_mul, ← map_mul, ← map_mul]
    have h_u1 : ((η : 𝓞 K') : K') * (η_inv : K') = 1 := by exact_mod_cast Units.mul_inv η
    rw [h_u1, map_one, map_one, norm_one]
  have h_nn₁ : 0 ≤ ‖ιₚ (ι ((η : 𝓞 K') : K'))‖ := norm_nonneg _
  have h_nn₂ : 0 ≤ ‖ιₚ (ι (η_inv : K'))‖ := norm_nonneg _
  exact le_antisymm h1 (by nlinarith)

private lemma exists_algHom_extend_incl {K K' : Type} [Field K] [Field K'] [NumberField K]
    [NumberField K'] (f : K →ₐ[ℚ] K') (ι_K : K →ₐ[ℚ] ℂ) :
    ∃ ι_K' : K' →ₐ[ℚ] ℂ, ι_K'.comp f = ι_K := by
  let _ : Algebra K K' := f.toRingHom.toAlgebra
  let _ : Algebra K ℂ := ι_K.toRingHom.toAlgebra
  have : IsScalarTower ℚ K K' := IsScalarTower.of_algebraMap_eq fun q ↦ by
    change algebraMap ℚ K' q = f (algebraMap ℚ K q)
    exact (f.commutes q).symm
  have : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq fun q ↦ by
    change algebraMap ℚ ℂ q = ι_K (algebraMap ℚ K q)
    exact (ι_K.commutes q).symm
  let liftK : K' →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨liftK.restrictScalars ℚ, AlgHom.ext fun x ↦ liftK.commutes x⟩

/-- **Constructive unit-root balancing of a theta section from Pazuki/Moret–Bailly mean `L²` height
+ §2 Dirichlet-unit balancing + uniform Gaussian rate `a_* > 0` (`primitive-vacuum-height-verification.md`
§§1–3, eqs. (1)–(2)):**
Given a nonzero theta function `F` at stage `s` of `P : Parameters k` with cubical `N²`-th root
integrality, a coefficient number field `K ≤ Ω` with `ι_K : K →ₐ[ℚ] ℂ`, a conjugate-invariant `L²`
log-norm profile `h : InfinitePlace K → ℝ` whose weighted mean satisfies the Pazuki/Moret–Bailly
slope bound `(∑ w, w.mult * h w) / [K : ℚ] ≤ h_F / 2 + (g / 4) log (2π)` (eq. (1)), and a uniform
positive Gaussian rate `a_* > 0` bounding every conjugate torsion reading by
`exp (h (σ|_K)) * (1 - exp (-a_* / 4)) ^ (-(g + 1/2))` (eq. (2), matching `norm_smul_vacElem_le_of_gaussianRate`),
multiplying `F` by the balancing unit root `η ∈ (𝓞 K')ˣ` from `exists_unit_root_balanced_log_norm`
produces a balanced theta function `F' = ι_K' η • F` satisfying `p`-integrality at every prime `p`
and the uniform all-conjugate bound `≤ exp (C * q₁ ^ 2)`. -/
theorem exists_balanced_thetaSection {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s C : ℕ)
    (K : IntermediateField ℚ New.Ω) [NumberField K] (ι_K : K →ₐ[ℚ] ℂ)
    {F : (NumberField.InfinitePlace (P.E s) × Unit → ℂ) → ℂ} (hF_ne : F ≠ 0)
    (hF_theta : IsThetaFunction (idealLattice (P.E s) Unit) F)
    (hF_cubical : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
      ∃ (N : ℕ) (ζ a : ℂ), N ≠ 0 ∧ ‖ιₚ ζ‖ = 1 ∧ ‖ιₚ a‖ ≤ 1 ∧ (ratShift γ F 0) ^ (N ^ 2) = ζ * a)
    (h : NumberField.InfinitePlace K → ℝ) {h_F a_star ε : ℝ} (hε : 0 < ε)
    (h_slope : (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * h w) / Module.finrank ℚ K ≤
      h_F / 2 + (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi))
    (h_torsion : ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
      ‖σ (ratShift γ F 0)‖ ≤
        Real.exp (h (NumberField.InfinitePlace.mk (σ.toRingHom.comp ι_K.toRingHom)) +
          ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-a_star / 4)))))
    (h_budget : h_F / 2 + (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi) + ε +
      ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
        Real.log (1 / (1 - Real.exp (-a_star / 4))) ≤ (C : ℝ) * (P.q₁ s : ℝ) ^ 2) :
    ∃ (K' : IntermediateField ℚ New.Ω) (_ : NumberField K') (hKK' : K ≤ K')
      (ι_K' : K' →ₐ[ℚ] ℂ) (η : (𝓞 K')ˣ),
      ι_K'.comp (IntermediateField.inclusion hKK') = ι_K ∧
      let F' := ι_K' ((η : 𝓞 K') : K') • F
      F' ≠ 0 ∧
      IsThetaFunction (idealLattice (P.E s) Unit) F' ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s), ‖ιₚ (ratShift γ F' 0)‖ ≤ 1) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
        ‖ιₚ (ratShift γ F' 0)‖ = ‖ιₚ (ratShift γ F 0)‖) ∧
      ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
        ‖σ (ratShift γ F' 0)‖ ≤ Real.exp ((C : ℝ) * (P.q₁ s : ℝ) ^ 2) := by
  classical
  obtain ⟨K', hNF', hKK', _, η, -, -, h_bal, -⟩ := exists_unit_root_balanced_log_norm K h hε
  obtain ⟨ι_K', hι_comp⟩ := exists_algHom_extend_incl (IntermediateField.inclusion hKK') ι_K
  let c_η : ℂ := ι_K' ((η : 𝓞 K') : K')
  have hc_η_ne : c_η ≠ 0 := (map_ne_zero ι_K').2 (by exact_mod_cast η.ne_zero)
  have hF'_ne : c_η • F ≠ 0 := by
    intro h0
    exact hF_ne (by simpa [hc_η_ne] using smul_eq_zero.1 h0)
  have hF'_theta : IsThetaFunction (idealLattice (P.E s) Unit) (c_η • F) := by
    obtain ⟨lam, hlam⟩ := (stdSpace (P.E s) Unit).isThetaFunction_iff.1 hF_theta
    exact (stdSpace (P.E s) Unit).isThetaFunction_iff.2 ⟨c_η * lam, by rw [mul_smul, hlam]⟩
  have hη_padic (p : ℕ) [Fact p.Prime] [PadicPlace p] : ‖ιₚ c_η‖ = 1 :=
    norm_padic_unit_eq_one ι_K'.toRingHom p η
  have hF'_norm (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s) :
      ‖ιₚ (ratShift γ (c_η • F) 0)‖ = ‖ιₚ (ratShift γ F 0)‖ := by
    have h_rs : ratShift γ (c_η • F) 0 = c_η * ratShift γ F 0 := by
      simp [ratShift, Pi.smul_apply, smul_eq_mul]
    rw [h_rs, map_mul, norm_mul, hη_padic p, one_mul]
  have hF'_int (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s) :
      ‖ιₚ (ratShift γ (c_η • F) 0)‖ ≤ 1 := by
    obtain ⟨N, ζ, a, hN, hζ, ha_le, heq⟩ := hF_cubical p γ
    refine norm_le_one_of_pow_sq_eq_unit_mul hN (ζ := c_η ^ (N ^ 2) * ζ) (a := a) ?_ ha_le ?_
    · rw [map_mul, map_pow, norm_mul, norm_pow, hη_padic p, one_pow, one_mul, hζ]
    · have h_rs : ratShift γ (c_η • F) 0 = c_η * ratShift γ F 0 := by
        simp [ratShift, Pi.smul_apply, smul_eq_mul]
      rw [h_rs, mul_pow, heq, mul_assoc]
  have hF'_arch (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s) :
      ‖σ (ratShift γ (c_η • F) 0)‖ ≤ Real.exp ((C : ℝ) * (P.q₁ s : ℝ) ^ 2) := by
    let σ' : K' →ₐ[ℚ] ℂ := (σ.toRingHom.comp ι_K'.toRingHom).toRatAlgHom
    have h_comp_eq : σ'.toRingHom.comp (IntermediateField.inclusion hKK').toRingHom =
        σ.toRingHom.comp ι_K.toRingHom := by
      ext x
      exact congrArg σ (AlgHom.congr_fun hι_comp x)
    have h_bal_σ := (abs_lt.1 (h_bal σ')).2
    rw [h_comp_eq] at h_bal_σ
    have h_rs : ratShift γ (c_η • F) 0 = c_η * ratShift γ F 0 := by
      simp [ratShift, Pi.smul_apply, smul_eq_mul]
    have h_norm_c : ‖σ c_η‖ = Real.exp (Real.log ‖σ' ((η : 𝓞 K') : K')‖) :=
      (Real.exp_log (norm_pos_iff.2 ((map_ne_zero σ').2 (by exact_mod_cast η.ne_zero)))).symm
    calc ‖σ (ratShift γ (c_η • F) 0)‖
        = ‖σ c_η‖ * ‖σ (ratShift γ F 0)‖ := by rw [h_rs, map_mul, norm_mul]
      _ ≤ Real.exp (Real.log ‖σ' ((η : 𝓞 K') : K')‖) *
            Real.exp (h (NumberField.InfinitePlace.mk (σ.toRingHom.comp ι_K.toRingHom)) +
              ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
                Real.log (1 / (1 - Real.exp (-a_star / 4)))) := by
          rw [h_norm_c]
          exact mul_le_mul_of_nonneg_left (h_torsion σ γ) (Real.exp_pos _).le
      _ = Real.exp (Real.log ‖σ' ((η : 𝓞 K') : K')‖ +
            h (NumberField.InfinitePlace.mk (σ.toRingHom.comp ι_K.toRingHom)) +
            ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
              Real.log (1 / (1 - Real.exp (-a_star / 4)))) := by
          rw [← Real.exp_add, add_assoc]
      _ ≤ Real.exp ((C : ℝ) * (P.q₁ s : ℝ) ^ 2) :=
          Real.exp_le_exp.2 (by linarith)
  exact ⟨K', inferInstance, hKK', ι_K', η, hι_comp, hF'_ne, hF'_theta, hF'_int, hF'_norm, hF'_arch⟩

/-- **Exact normalized ideal product formula (`primitive-vacuum-height-verification.md` §4):**
for any number field `K`, any nonzero integral ideal `I : Ideal (𝓞 K)`, and any finite set `T` of
rational primes containing every prime divisor of `I.absNorm`,
`log (I.absNorm) / [K : ℚ] = ∑ p ∈ T, avgOverPrimesAbove K p (fun w ↦ ord_w(I) / e_w) * log p`,
where `ord_w(I) = (normalizedFactors I).count w.asIdeal` and `e_w = w.asIdeal.ramificationIdx ℤ`
(so `v_w(p) = 1` and `μ_w = [K_w : ℚ_p] / [K : ℚ]`). -/
theorem log_absNorm_div_finrank_eq_sum_avgOverPrimesAbove {K : Type} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (T : Finset ℕ) (hT_prime : ∀ p ∈ T, p.Prime)
    (hT_cover : ∀ p : ℕ, p.Prime → p ∣ I.absNorm → p ∈ T) :
    Real.log (I.absNorm : ℝ) / Module.finrank ℚ K =
      ∑ p ∈ T, New.avgOverPrimesAbove K p
        (fun w ↦ ((UniqueFactorizationMonoid.normalizedFactors I).count w.asIdeal : ℝ) /
          (w.asIdeal.ramificationIdx ℤ : ℝ)) * Real.log p := by
  classical
  let nf : Multiset (Ideal (𝓞 K)) := UniqueFactorizationMonoid.normalizedFactors I
  have hI_prod : nf.prod = I :=
    associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors hI)
  have h_absNorm_prod : I.absNorm = (nf.map Ideal.absNorm).prod := by
    conv_lhs => rw [← hI_prod]
    exact map_multiset_prod Ideal.absNorm nf
  have h_prime_mem_of_place (w : New.FinPlace K) :
      ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ w.asIdeal := by
    have hq_mem : (w.q : 𝓞 K) ∈ w.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← nsmul_one]
      have h_card : Nat.card (𝓞 K ⧸ w.asIdeal) = w.q := by
        rw [New.FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
      rw [← h_card]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (addOrderOf_dvd_natCard _)
    have hq_pos : 0 < w.q := lt_trans zero_lt_one w.one_lt_q
    have h_aux : ∀ m : ℕ, m ≠ 0 → (m : 𝓞 K) ∈ w.asIdeal →
        ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ w.asIdeal := by
      intro m hm
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hm_mem
        have hm1 : m ≠ 1 := fun h1 ↦ by
          rw [h1, Nat.cast_one] at hm_mem
          exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm_mem isUnit_one)
        by_cases hmp : m.Prime
        · exact ⟨m, hmp, hm_mem⟩
        · let p := m.minFac
          have hp : p.Prime := Nat.minFac_prime hm1
          have hpdvd : p ∣ m := Nat.minFac_dvd m
          obtain ⟨k, hk⟩ := hpdvd
          have hk_ne : k ≠ 0 := fun hk0 ↦ hm (by simp [hk, hk0])
          have hk_lt : k < m := by
            have hp2 : 2 ≤ p := hp.two_le
            have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne
            nlinarith
          rw [hk, Nat.cast_mul] at hm_mem
          rcases w.isPrime.mem_or_mem hm_mem with hp_mem | hk_mem
          · exact ⟨p, hp, hp_mem⟩
          · exact ih k hk_lt hk_ne hk_mem
    exact h_aux w.q hq_pos.ne' hq_mem
  let S_pairs : Finset ((p : ℕ) × New.FinPlace K) :=
    T.sigma fun p ↦ New.finPlacesAbove K p
  have h_inj : Set.InjOn (fun x : (p : ℕ) × New.FinPlace K ↦ x.2.asIdeal) (S_pairs : Set _) := by
    rintro ⟨p₁, w₁⟩ h₁ ⟨p₂, w₂⟩ h₂ h_eq
    have h₁' := Finset.mem_sigma.1 h₁
    have h₂' := Finset.mem_sigma.1 h₂
    have hw_eq : w₁ = w₂ := IsDedekindDomain.HeightOneSpectrum.ext h_eq
    subst hw_eq
    have hp₁ : p₁.Prime := hT_prime p₁ h₁'.1
    have hp₂ : p₂.Prime := hT_prime p₂ h₂'.1
    have hmem₁ : (p₁ : 𝓞 K) ∈ w₁.asIdeal := (New.mem_finPlacesAbove_iff hp₁).1 h₁'.2
    have hmem₂ : (p₂ : 𝓞 K) ∈ w₁.asIdeal := (New.mem_finPlacesAbove_iff hp₂).1 h₂'.2
    have hp_eq : p₁ = p₂ := by
      by_contra hne
      have hcop : IsCoprime (p₁ : 𝓞 K) (p₂ : 𝓞 K) :=
        ((Nat.coprime_primes hp₁ hp₂).2 hne).cast
      obtain ⟨a, b, hab⟩ := hcop
      have h1_mem : (1 : 𝓞 K) ∈ w₁.asIdeal := by
        rw [← hab]
        exact w₁.asIdeal.add_mem (w₁.asIdeal.mul_mem_left a hmem₁)
          (w₁.asIdeal.mul_mem_left b hmem₂)
      exact w₁.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    subst hp_eq
    rfl
  have h_mem_image : ∀ Q ∈ nf, ∃ x ∈ S_pairs, x.2.asIdeal = Q := by
    intro Q hQ
    have hQ_irred : Irreducible Q := UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hQ
    have hQ_prime : Q.IsPrime :=
      Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.1 hQ_irred)
    have hQ_ne : Q ≠ ⊥ := fun h0 ↦ hQ_irred.ne_zero h0
    let w : New.FinPlace K := ⟨Q, hQ_prime, hQ_ne⟩
    obtain ⟨p, hp, hp_mem⟩ := h_prime_mem_of_place w
    have hQ_dvd : Q ∣ I := by
      rw [← hI_prod]
      exact Multiset.dvd_prod hQ
    have h_norm_dvd : w.q ∣ I.absNorm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hQ_dvd)
    have hp_dvd_q : p ∣ w.q := by
      have : Fact p.Prime := ⟨hp⟩
      rw [w.q_eq_pow_inertiaDeg hp_mem]
      exact dvd_pow_self p (w.asIdeal.inertiaDeg_pos ℤ).ne'
    have hp_T : p ∈ T := hT_cover p hp (hp_dvd_q.trans h_norm_dvd)
    exact ⟨⟨p, w⟩, Finset.mem_sigma.2 ⟨hp_T, (New.mem_finPlacesAbove_iff hp).2 hp_mem⟩, rfl⟩
  have h_log_I : Real.log (I.absNorm : ℝ) =
      ∑ x ∈ S_pairs, (nf.count x.2.asIdeal : ℝ) * Real.log (x.2.q : ℝ) := by
    have h_log_ms_gen : ∀ s : Multiset (Ideal (𝓞 K)),
        (∀ Q ∈ s, (Q.absNorm : ℝ) ≠ 0) →
        Real.log ((s.map fun Q ↦ (Q.absNorm : ℝ)).prod) =
          (s.map fun Q ↦ Real.log (Q.absNorm : ℝ)).sum := by
      intro s
      induction s using Multiset.induction with
      | empty => intro _; simp
      | cons Q s ih =>
        intro h_pos
        have hQ_ne : (Q.absNorm : ℝ) ≠ 0 := h_pos Q (Multiset.mem_cons_self Q s)
        have hs_ne : (s.map fun Q' ↦ (Q'.absNorm : ℝ)).prod ≠ 0 := by
          intro h0
          have hmem : (0 : ℝ) ∈ s.map fun Q' ↦ (Q'.absNorm : ℝ) :=
            Multiset.prod_eq_zero_iff.1 h0
          obtain ⟨Q', hQ', hQ'0⟩ := Multiset.mem_map.1 hmem
          exact h_pos Q' (Multiset.mem_cons_of_mem hQ') hQ'0
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
          Real.log_mul hQ_ne hs_ne, ih fun Q' hQ' ↦ h_pos Q' (Multiset.mem_cons_of_mem hQ')]
    have h_log_ms : Real.log (I.absNorm : ℝ) =
        (nf.map fun Q ↦ Real.log (Q.absNorm : ℝ)).sum := by
      rw [h_absNorm_prod, Nat.cast_multiset_prod, Multiset.map_map]
      exact h_log_ms_gen nf fun Q hQ ↦ by
        obtain ⟨x, -, hx⟩ := h_mem_image Q hQ
        rw [← hx]
        exact Nat.cast_ne_zero.2 (lt_trans zero_lt_one x.2.one_lt_q).ne'
    rw [h_log_ms]
    have h_sub : nf.toFinset ⊆ S_pairs.image (fun x ↦ x.2.asIdeal) := by
      intro Q hQ
      obtain ⟨x, hx, rfl⟩ := h_mem_image Q (Multiset.mem_toFinset.1 hQ)
      exact Finset.mem_image_of_mem _ hx
    have h_sum_nf : (nf.map fun Q ↦ Real.log (Q.absNorm : ℝ)).sum =
        ∑ Q ∈ nf.toFinset, (nf.count Q : ℝ) * Real.log (Q.absNorm : ℝ) := by
      rw [Finset.sum_multiset_map_count]
      exact Finset.sum_congr rfl fun Q _ ↦ by rw [nsmul_eq_mul]
    rw [h_sum_nf, Finset.sum_subset h_sub (fun Q _ hQ_not ↦ by
      rw [Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 hQ_not), Nat.cast_zero, zero_mul]),
      Finset.sum_image h_inj]
  rw [h_log_I, Finset.sum_sigma, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have : Fact p.Prime := ⟨hT_prime p hp⟩
  rw [New.avgOverPrimesAbove, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw_mem : (p : 𝓞 K) ∈ w.asIdeal := (New.mem_finPlacesAbove_iff (hT_prime p hp)).1 hw
  have he_ne : (w.asIdeal.ramificationIdx ℤ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (w.asIdeal.ramificationIdx_pos ℤ).ne'
  rw [w.q_eq_pow_inertiaDeg hw_mem, Nat.cast_pow, Real.log_pow, New.FinPlace.localDeg, Nat.cast_mul]
  dsimp only [nf]
  field_simp [he_ne]

/-- **Exact normalized product formula for an algebraic integer `c ≠ 0` relative to any content
ideal `𝔳` (`primitive-vacuum-height-verification.md` §4 eq. (3)):**
for any number field `K`, nonzero `c : 𝓞 K`, nonzero ideal `𝔳 : Ideal (𝓞 K)`, `r : ℕ`, and any
finite set `T` of rational primes covering all prime divisors of `(Algebra.norm ℤ c).natAbs * 𝔳.absNorm`,
`∑ p ∈ T, avgOverPrimesAbove K p ((ord_w(c) - r * ord_w(𝔳)) / e_w) * log p = avgOverComplexEmbsOf K (log ‖σ c‖) - r * log (absNorm 𝔳) / [K : ℚ]`.
Specialises to the primitive case at `𝔳 = ⊤` (or `r = 0`), to twelve copies with content `𝔳` at
`r = 12`, and to a conjugate pair of twelve-copy values at `r = 24`. -/
theorem sum_avgOverPrimesAbove_idealVal_sub_eq {K : Type} [Field K] [NumberField K]
    {c : 𝓞 K} (hc : c ≠ 0) (𝔳 : Ideal (𝓞 K)) (h𝔳 : 𝔳 ≠ ⊥) (r : ℕ)
    (T : Finset ℕ) (hT_prime : ∀ p ∈ T, p.Prime)
    (hT_cover : ∀ p : ℕ, p.Prime → p ∣ (Algebra.norm ℤ c).natAbs * 𝔳.absNorm → p ∈ T) :
    ∑ p ∈ T, New.avgOverPrimesAbove K p
        (fun w ↦ (((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {c})).count w.asIdeal : ℝ) -
            (r : ℝ) * ((UniqueFactorizationMonoid.normalizedFactors 𝔳).count w.asIdeal : ℝ)) /
          (w.asIdeal.ramificationIdx ℤ : ℝ)) * Real.log p =
      New.avgOverComplexEmbsOf K (fun σ ↦ Real.log ‖σ (c : K)‖) -
        (r : ℝ) * Real.log (𝔳.absNorm : ℝ) / Module.finrank ℚ K := by
  have hc_span_ne : Ideal.span {c} ≠ (⊥ : Ideal (𝓞 K)) :=
    Ideal.span_singleton_eq_bot.not.2 hc
  have h_c := log_absNorm_div_finrank_eq_sum_avgOverPrimesAbove (Ideal.span {c}) hc_span_ne T hT_prime
    fun p hp hdvd ↦ hT_cover p hp (by rw [Ideal.absNorm_span_singleton] at hdvd; exact dvd_mul_of_dvd_left hdvd _)
  have h_v := log_absNorm_div_finrank_eq_sum_avgOverPrimesAbove 𝔳 h𝔳 T hT_prime
    fun p hp hdvd ↦ hT_cover p hp (dvd_mul_of_dvd_right hdvd _)
  have h_avg_c : Real.log ((Ideal.span {c}).absNorm : ℝ) / Module.finrank ℚ K =
      New.avgOverComplexEmbsOf K (fun σ ↦ Real.log ‖σ (c : K)‖) := by
    have hc_K : (c : K) ≠ 0 := fun h0 ↦ hc (RingOfIntegers.ext h0)
    have h_prod : ∏ σ : K →ₐ[ℚ] ℂ, ‖σ (c : K)‖ = ((Ideal.span {c}).absNorm : ℝ) := by
      have h_alg : ‖algebraMap ℚ ℂ (Algebra.norm ℚ (c : K))‖ = ∏ σ : K →ₐ[ℚ] ℂ, ‖σ (c : K)‖ := by
        rw [Algebra.norm_eq_prod_embeddings, norm_prod]
      rw [← h_alg, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
      simp [Int.cast_abs]
    rw [New.avgOverComplexEmbsOf, ← Real.log_prod fun σ _ ↦
      norm_ne_zero_iff.2 ((map_ne_zero σ).2 hc_K), h_prod]
  rw [← h_avg_c, h_c, mul_div_assoc, h_v, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← mul_assoc, ← sub_mul]
  congr 1
  simp only [sub_div, New.avgOverPrimesAbove_sub, mul_div_assoc, New.avgOverPrimesAbove_const_mul]

/-- **End-to-end balanced twelve-copy torsion value and exact finite-cost budget
(`primitive-vacuum-height-verification.md` §§1–4, eqs. (1)–(3)):**
Under the hypotheses of `exists_balanced_thetaSection`, if the balanced twelve-copy
torsion value `c₀ = (ratShift γ₀ (c_η • F) 0) ^ 12` lies in `𝓞 K'` (with optional content ideal
`𝔳` of `𝓞 K'`, taking `𝔳 = ⊤` in the primitive case), then:
1. `c_η • F` is a nonzero `p`-integral theta function with all conjugates `≤ exp (C * q₁ ^ 2)`;
2. the exact normalized finite cost of `c₀` above `𝔳 ^ 12` satisfies eq. (3):
   `∑ p ∈ T, avgOverPrimesAbove K' p ((ord_w(c₀) - 12 * ord_w(𝔳)) / e_w) * log p ≤ 12 * V_max - 12 * log (absNorm 𝔳) / [K' : ℚ]`,
   where `V_max = h_F / 2 + (g / 4) log (2π) + ε + (g + 1/2) log (1 / (1 - exp (-a_* / 4)))`;
3. for any conjugate reading `c₀' : 𝓞 K'` with the same bound `‖σ c₀'‖ ≤ exp (12 * V_max)`, the
   product `c₀ * c₀'` satisfies the doubled bound `≤ 24 * V_max - 24 * log (absNorm 𝔳) / [K' : ℚ]`. -/
theorem exists_balanced_twelveCopyTorsionValue_and_finiteCost {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s C : ℕ)
    (K : IntermediateField ℚ New.Ω) [NumberField K] (ι_K : K →ₐ[ℚ] ℂ)
    {F : (NumberField.InfinitePlace (P.E s) × Unit → ℂ) → ℂ} (hF_ne : F ≠ 0)
    (hF_theta : IsThetaFunction (idealLattice (P.E s) Unit) F)
    (hF_cubical : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
      ∃ (N : ℕ) (ζ a : ℂ), N ≠ 0 ∧ ‖ιₚ ζ‖ = 1 ∧ ‖ιₚ a‖ ≤ 1 ∧ (ratShift γ F 0) ^ (N ^ 2) = ζ * a)
    (h : NumberField.InfinitePlace K → ℝ) {h_F a_star ε : ℝ} (hε : 0 < ε)
    (h_slope : (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * h w) / Module.finrank ℚ K ≤
      h_F / 2 + (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi))
    (h_torsion : ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
      ‖σ (ratShift γ F 0)‖ ≤
        Real.exp (h (NumberField.InfinitePlace.mk (σ.toRingHom.comp ι_K.toRingHom)) +
          ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-a_star / 4)))))
    (h_budget : h_F / 2 + (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi) + ε +
      ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
        Real.log (1 / (1 - Real.exp (-a_star / 4))) ≤ (C : ℝ) * (P.q₁ s : ℝ) ^ 2) :
    let V_max : ℝ := h_F / 2 + (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi) + ε +
      ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
        Real.log (1 / (1 - Real.exp (-a_star / 4)))
    ∃ (K' : IntermediateField ℚ New.Ω) (_ : NumberField K') (hKK' : K ≤ K')
      (ι_K' : K' →ₐ[ℚ] ℂ) (η : (𝓞 K')ˣ),
      ι_K'.comp (IntermediateField.inclusion hKK') = ι_K ∧
      let F' := ι_K' ((η : 𝓞 K') : K') • F
      F' ≠ 0 ∧
      IsThetaFunction (idealLattice (P.E s) Unit) F' ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s), ‖ιₚ (ratShift γ F' 0)‖ ≤ 1) ∧
      (∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
        ‖σ (ratShift γ F' 0)‖ ≤ Real.exp ((C : ℝ) * (P.q₁ s : ℝ) ^ 2)) ∧
      ∀ {c₀ : 𝓞 K'}, c₀ ≠ 0 → ∀ (𝔳 : Ideal (𝓞 K')), 𝔳 ≠ ⊥ →
        ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime) →
        (∀ p : ℕ, p.Prime → p ∣ (Algebra.norm ℤ c₀).natAbs * 𝔳.absNorm → p ∈ T) →
        (∀ σ : K' →ₐ[ℚ] ℂ, ‖σ (c₀ : K')‖ ≤ Real.exp (12 * V_max)) →
        (∑ p ∈ T, New.avgOverPrimesAbove K' p
            (fun w ↦ (((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {c₀})).count w.asIdeal : ℝ) -
                (12 : ℝ) * ((UniqueFactorizationMonoid.normalizedFactors 𝔳).count w.asIdeal : ℝ)) /
              (w.asIdeal.ramificationIdx ℤ : ℝ)) * Real.log p ≤
          12 * V_max - 12 * Real.log (𝔳.absNorm : ℝ) / Module.finrank ℚ K') ∧
        ∀ {c₀' : 𝓞 K'}, c₀' ≠ 0 →
          (∀ p : ℕ, p.Prime → p ∣ (Algebra.norm ℤ (c₀ * c₀')).natAbs * 𝔳.absNorm → p ∈ T) →
          (∀ σ : K' →ₐ[ℚ] ℂ, ‖σ (c₀' : K')‖ ≤ Real.exp (12 * V_max)) →
          ∑ p ∈ T, New.avgOverPrimesAbove K' p
              (fun w ↦ (((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {c₀ * c₀'})).count w.asIdeal : ℝ) -
                  (24 : ℝ) * ((UniqueFactorizationMonoid.normalizedFactors 𝔳).count w.asIdeal : ℝ)) /
                (w.asIdeal.ramificationIdx ℤ : ℝ)) * Real.log p ≤
            24 * V_max - 24 * Real.log (𝔳.absNorm : ℝ) / Module.finrank ℚ K' := by
  intro V_max
  obtain ⟨K', _, hKK', ι_K', η, hι_comp, hF'_ne, hF'_theta, hF'_int, -, hF'_arch⟩ :=
    exists_balanced_thetaSection P s C K ι_K hF_ne hF_theta hF_cubical h
      hε h_slope h_torsion h_budget
  have hdeg_pos : (0 : ℝ) < Module.finrank ℚ K' := Nat.cast_pos.2 Module.finrank_pos
  have h_avg_bound {a : 𝓞 K'} (ha : a ≠ 0) {B : ℝ}
      (ha_arch : ∀ σ : K' →ₐ[ℚ] ℂ, ‖σ (a : K')‖ ≤ Real.exp B) :
      New.avgOverComplexEmbsOf K' (fun σ ↦ Real.log ‖σ (a : K')‖) ≤ B := by
    rw [New.avgOverComplexEmbsOf, div_le_iff₀ hdeg_pos]
    calc ∑ σ : K' →ₐ[ℚ] ℂ, Real.log ‖σ (a : K')‖
        ≤ ∑ _σ : K' →ₐ[ℚ] ℂ, B := Finset.sum_le_sum fun σ _ ↦ by
          have ha_pos : 0 < ‖σ (a : K')‖ :=
            norm_pos_iff.2 ((map_ne_zero σ).2 (fun h0 ↦ ha (RingOfIntegers.ext h0)))
          exact (Real.log_le_iff_le_exp ha_pos).2 (ha_arch σ)
      _ = B * Module.finrank ℚ K' := by
          rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ K' ℂ, nsmul_eq_mul, mul_comm]
  refine ⟨K', inferInstance, hKK', ι_K', η, hι_comp, hF'_ne, hF'_theta, hF'_int, hF'_arch,
    fun {c₀} hc₀ 𝔳 h𝔳 T hT_prime hT_cover hc₀_arch ↦ ⟨?_, fun {c₀'} hc₀' hT_cover' hc₀'_arch ↦ ?_⟩⟩
  · have h_id := sum_avgOverPrimesAbove_idealVal_sub_eq hc₀ 𝔳 h𝔳 12 T hT_prime hT_cover
    simp only [Nat.cast_ofNat] at h_id
    rw [h_id]
    linarith [h_avg_bound hc₀ hc₀_arch]
  · have h_id := sum_avgOverPrimesAbove_idealVal_sub_eq (mul_ne_zero hc₀ hc₀') 𝔳 h𝔳 24 T
      hT_prime hT_cover'
    simp only [Nat.cast_ofNat] at h_id
    rw [h_id]
    have h_mul_arch (σ : K' →ₐ[ℚ] ℂ) : ‖σ ((c₀ * c₀' : 𝓞 K') : K')‖ ≤ Real.exp (24 * V_max) := by
      have h_coe : ((c₀ * c₀' : 𝓞 K') : K') = (c₀ : K') * (c₀' : K') := rfl
      rw [h_coe, map_mul, norm_mul, show (24 : ℝ) * V_max = 12 * V_max + 12 * V_max by ring,
        Real.exp_add]
      exact mul_le_mul (hc₀_arch σ) (hc₀'_arch σ) (norm_nonneg _) (Real.exp_pos _).le
    linarith [h_avg_bound (mul_ne_zero hc₀ hc₀') h_mul_arch]

end PrimitiveVacuumHeight

/-! ## §9. DVR vertical-divisor vanishing & unique rigidified integral similitude extension (`integral-similitude-addendum.md` §3 eq. (B) & §5 eq. (D)) -/

section IntegralSimilitudeExtension

open CategoryTheory AlgebraicGeometry

/-- **Uniformizer rigidity over any integral domain (`integral-similitude-addendum.md` §3):**
If `ϖ` is a nonzero non-unit of an integral domain `R` with fraction field `K` (in particular, a
uniformizer of a DVR) and `(ϖ : K) ^ m = (u : K)` for `m : ℤ` and a unit `u : Rˣ`, then
`m = 0` and `u = 1`. Needs no separability assumption on `[a]`. -/
theorem zpow_eq_unit_iff_of_not_isUnit {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {ϖ : R} (hϖ_ne : ϖ ≠ 0) (hϖ_nu : ¬IsUnit ϖ)
    (m : ℤ) (u : Rˣ) :
    (algebraMap R K ϖ) ^ m = algebraMap R K (u : R) ↔ m = 0 ∧ u = 1 := by
  have hϖK : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hϖ_ne
  refine ⟨fun h ↦ ?_, fun ⟨hm, hu⟩ ↦ by simp [hm, hu]⟩
  have hm0 : m = 0 := by
    rcases Int.lt_trichotomy m 0 with hneg | hzero | hpos
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.neg_nonneg.2 hneg.le)
      have hk_pos : 0 < k := by omega
      have hm_eq : m = -(k : ℤ) := by omega
      rw [hm_eq, zpow_neg, zpow_natCast, inv_eq_iff_eq_inv] at h
      have huK : algebraMap R K (u : R) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 u.ne_zero
      have h1 : algebraMap R K ((u : R) * ϖ ^ k) = algebraMap R K (1 : R) := by
        rw [map_mul, map_pow, map_one, h, mul_inv_cancel₀ huK]
      have h2 : (u : R) * ϖ ^ k = 1 := IsFractionRing.injective R K h1
      have h_unit_pow : IsUnit (ϖ ^ k) := IsUnit.of_mul_eq_one (u : R) (by rw [mul_comm]; exact h2)
      have h_unit_ϖ : IsUnit ϖ := (isUnit_pow_iff hk_pos.ne').1 h_unit_pow
      exact absurd h_unit_ϖ hϖ_nu
    · exact hzero
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hpos.le
      have hk_pos : 0 < k := by omega
      rw [hk, zpow_natCast, ← map_pow] at h
      have h2 : ϖ ^ k = (u : R) := IsFractionRing.injective R K h
      have h_unit_pow : IsUnit (ϖ ^ k) := h2 ▸ u.isUnit
      have h_unit_ϖ : IsUnit ϖ := (isUnit_pow_iff hk_pos.ne').1 h_unit_pow
      exact absurd h_unit_ϖ hϖ_nu
  subst hm0
  rw [zpow_zero, ← map_one (algebraMap R K)] at h
  have hu1 : (u : R) = 1 := (IsFractionRing.injective R K h).symm
  exact ⟨rfl, Units.ext hu1⟩

/-- DVR specialization of `zpow_eq_unit_iff_of_not_isUnit` for an irreducible uniformizer `ϖ`. -/
theorem zpow_uniformizer_eq_unit_iff {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {ϖ : R} (hϖ : Irreducible ϖ) (m : ℤ) (u : Rˣ) :
    (algebraMap R K ϖ) ^ m = algebraMap R K (u : R) ↔ m = 0 ∧ u = 1 :=
  zpow_eq_unit_iff_of_not_isUnit hϖ.ne_zero hϖ.not_isUnit m u

/-- **Vertical-divisor vanishing & integral extension of a rigidified generic line-bundle
isomorphism (`integral-similitude-addendum.md` §3 eq. (B)):**
On a scheme `X` over `Spec R` (`R` an integral domain with fraction field `K`, e.g. a DVR with
uniformizer `ϖ`) with zero section `e : Spec R ⟶ X`, let `Q : New.LineBundle X ι` be a line bundle
(representing `[a]^* L ⊗ L^{-N}`) trivialized on a chart `i₀` containing `e`. If a global frame
`s_R` of `Q` over `X` represents the vertical-divisor twist `ϖ ^ (-m) · s_K` of a generic section
`s_K` normalized to `1` at `e_K = Spec(K) → Spec(R) → X`, then **`m = 0`** and
**`s_R i₀ (CommRingCat.of R) e = 1`**, so `s_K` itself extends to a rigidified integral frame of
`Q` over `X` (zero separability of `[a]` and zero `p ∤ N` required). -/
theorem rigidified_vertical_divisor_eq_zero_and_eq_one
    {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{0}} {ι : Type} (Q : New.LineBundle X ι)
    {e : Spec (CommRingCat.of R) ⟶ X} {i₀ : ι} (he : New.LandsIn e (Q.opens i₀))
    {ϖ : R} (hϖ_ne : ϖ ≠ 0) (hϖ_nu : ¬IsUnit ϖ) {m : ℤ}
    {s_R : ι → New.PointFn X} (hs_frame : Q.IsFrame s_R)
    (h_gen_zero : s_R i₀ (CommRingCat.of K) (New.specMap (algebraMap R K) ≫ e) =
      (algebraMap R K ϖ) ^ (-m)) :
    m = 0 ∧ s_R i₀ (CommRingCat.of R) e = 1 := by
  have h_unit : IsUnit (s_R i₀ (CommRingCat.of R) e) :=
    hs_frame.2 i₀ (CommRingCat.of R) e he
  let u : Rˣ := h_unit.unit
  have h_reg :
      s_R i₀ (CommRingCat.of K) (New.specMap (algebraMap R K) ≫ e) =
        algebraMap R K (u : R) := by
    have h1 := hs_frame.1.1 i₀ (CommRingCat.ofHom (algebraMap R K)) e he
    simpa [u, New.specMap] using h1
  have h_eq : (algebraMap R K ϖ) ^ (-m) = algebraMap R K (u : R) :=
    h_gen_zero.symm.trans h_reg
  obtain ⟨hneg, hu1⟩ := (zpow_eq_unit_iff_of_not_isUnit hϖ_ne hϖ_nu (-m) u).1 h_eq
  have hm0 : m = 0 := by omega
  have hs1 : s_R i₀ (CommRingCat.of R) e = 1 := by
    have : (u : R) = 1 := congrArg Units.val hu1
    simpa [u] using this
  exact ⟨hm0, hs1⟩

/-- **Uniqueness of the rigidified integral frame (`integral-similitude-addendum.md` §3 eq. (B)):**
On a scheme `X` over `Spec R` whose global regular functions come from `R` (e.g. an abelian scheme
over `Spec R` with geometrically integral fibres) with section `e : Spec R ⟶ X`
(`e ≫ X ↘ Spec R = 𝟙`), any two global frames `s₁, s₂` of `Q : New.LineBundle X ι` agreeing at the
rigidified zero fibre `e` are identical at every ring-valued point landing in each chart
`Q.opens i`. -/
theorem rigidified_frame_unique_of_const_globalSections
    {R : Type} [CommRing R] {X : Scheme.{0}} [X.Over (Spec (CommRingCat.of R))]
    {ι : Type} (Q : New.LineBundle X ι)
    {e : Spec (CommRingCat.of R) ⟶ X} (he_sec : e ≫ X ↘ Spec (CommRingCat.of R) = 𝟙 _)
    {i₀ : ι} (he : New.LandsIn e (Q.opens i₀))
    (h_const : ∀ g : Γ(X, ⊤), ∃ c : R,
      ∀ (A : CommRingCat) (t : Spec A ⟶ X),
        New.PointFn.ofSection g A t = algebraMap R (New.PointFn X) c A t)
    {s₁ s₂ : ι → New.PointFn X} (hs₁ : Q.IsFrame s₁) (hs₂ : Q.IsFrame s₂)
    (h_zero : s₁ i₀ (CommRingCat.of R) e = s₂ i₀ (CommRingCat.of R) e) :
    ∀ (i : ι) (A : CommRingCat) (t : Spec A ⟶ X),
      New.LandsIn t (Q.opens i) → s₁ i A t = s₂ i A t := by
  classical
  -- On each chart `Q.opens i`, define the pointwise ratio `f i = s₁ i / s₂ i`.
  let f : ι → New.PointFn X := fun i A t ↦
    if ht : New.LandsIn t (Q.opens i) then
      s₁ i A t * (((hs₂.2 i A t ht).unit⁻¹ : Aˣ) : A)
    else 0
  have hf_eq (i : ι) (A : CommRingCat) (t : Spec A ⟶ X) (ht : New.LandsIn t (Q.opens i)) :
      f i A t * s₂ i A t = s₁ i A t := by
    simp only [f, dite_eq_left ht, mul_assoc]
    have hmul : (((hs₂.2 i A t ht).unit⁻¹ : Aˣ) : A) * s₂ i A t = 1 := by
      simp
    rw [hmul, mul_one]
  have hf_reg (i : ι) : (f i).IsRegularOn (Q.opens i) := by
    intro A B φ t ht
    have ht' : New.LandsIn (Spec.map φ ≫ t) (Q.opens i) := ht.comp (Spec.map φ)
    have h1 := hs₁.1.1 i φ t ht
    have h2 := hs₂.1.1 i φ t ht
    have huB : IsUnit (s₂ i B (Spec.map φ ≫ t)) := hs₂.2 i B (Spec.map φ ≫ t) ht'
    apply huB.mul_right_cancel
    rw [hf_eq i B (Spec.map φ ≫ t) ht', h1, h2, ← map_mul, hf_eq i A t ht]
  have hf_agree (i j : ι) (A : CommRingCat) (t s : Spec A ⟶ X)
      (hts : t ≫ 𝟙 X = s ≫ 𝟙 X) (_ : New.LandsIn (t ≫ 𝟙 X) (⊤ : X.Opens))
      (hi : New.LandsIn t (Q.opens i)) (hj : New.LandsIn s (Q.opens j)) :
      f i A t = f j A s := by
    have hts' : t = s := by simpa using hts
    subst hts'
    have hu : IsUnit (s₂ i A t) := hs₂.2 i A t hi
    apply hu.mul_right_cancel
    rw [hf_eq i A t hi, hs₁.1.2 i j A t hi hj, hs₂.1.2 i j A t hi hj]
    linear_combination Q.transition i j A t * (hf_eq j A t hj).symm
  obtain ⟨g, hg⟩ := New.PointFn.exists_ofSection_glue (𝟙 X) Q.isOpenCover f
    (fun i ↦ (hf_reg i).mono inf_le_right) hf_agree
  obtain ⟨c, hc⟩ := h_const g
  have hf_val (i : ι) (A : CommRingCat) (t : Spec A ⟶ X) (ht : New.LandsIn t (Q.opens i)) :
      f i A t = algebraMap R (New.PointFn X) c A t := by
    have h1 := hg i A t New.landsIn_top ht
    have h2 := hc A (t ≫ 𝟙 X)
    simpa using h1.symm.trans h2
  have hc_eval_e : algebraMap R (New.PointFn X) c (CommRingCat.of R) e = c := by
    change (Spec.preimage (e ≫ X ↘ Spec (CommRingCat.of R))).hom c = c
    rw [he_sec]
    have h_id : Spec.preimage (𝟙 (Spec (CommRingCat.of R))) = 𝟙 (CommRingCat.of R) := by
      apply Spec.map_injective
      simp
    rw [h_id]
    rfl
  have hc_one : c = 1 := by
    have h_at_e := hf_eq i₀ (CommRingCat.of R) e he
    rw [hf_val i₀ (CommRingCat.of R) e he, hc_eval_e, h_zero] at h_at_e
    exact (hs₂.2 i₀ (CommRingCat.of R) e he).mul_right_cancel (by simpa using h_at_e)
  intro i A t ht
  have h1 := hf_eq i A t ht
  rw [hf_val i A t ht, hc_one, map_one] at h1
  simpa using h1.symm

/-- **Local frame ratio `(D)` (`integral-similitude-addendum.md` §5 eq. (D)):**
Separates the rigidified local generator `ε` (represented by `f ∈ K[[X]]`, `f(0) = 1`) from any
global theta section `φ ε` (which may vanish at `0`, so no theta-null division is ever used):
if the integral isomorphism `[a]^* L ≅ L^{⊗ N}` sends `[a]^* s` to `g · s^{⊗ N}` with
`g ∈ R[[X]]` satisfying `g(0) = 1`, then `g` is automatically a unit in `R[[X]]`, and the
constant-one generic comparison `(C)` yields `f(a z) = f(z)^N · g(T(z))` with `g ∈ R[[X]]ˣ`. -/
theorem local_frame_ratio_unit_of_rigidified_similitude
    {R K : Type*} [CommRing R] [CommRing K] (φ : R →+* K) {X : Type*}
    {f : MvPowerSeries X K} {a_diag : X → K} {N : ℕ}
    {T : X → MvPowerSeries X K} {g : MvPowerSeries X R}
    (hg0 : MvPowerSeries.constantCoeff g = 1)
    (h_sim : MvPowerSeries.rescale a_diag f = f ^ N * (MvPowerSeries.map φ g).subst T) :
    IsUnit g ∧ MvPowerSeries.constantCoeff (MvPowerSeries.map φ g) = 1 ∧
      MvPowerSeries.rescale a_diag f = f ^ N * (MvPowerSeries.map φ g).subst T := by
  refine ⟨MvPowerSeries.isUnit_iff_constantCoeff.2 (by rw [hg0]; exact isUnit_one), ?_, h_sim⟩
  rw [MvPowerSeries.constantCoeff_map, hg0, map_one]

end IntegralSimilitudeExtension

/-! ## §10. Constructive split-CM norm-similitude sequence `a_j → e, N_j = h_j² p^{2j} → 0` & power-one conversion (`integral-similitude-addendum.md` §5) -/

section SplitCMNormSimilitudeLimit

open IsDedekindDomain HeightOneSpectrum

/-- For any CM field `E`, prime `p`, and finite place `v` of `E`, the `p`-multiplicity at `star v`
equals the `p`-multiplicity at `v`. -/
private lemma multiplicity_star_span_natCast {E : Type} [Field E] [NumberField E]
    [NumberField.IsCMField E] {p : ℕ} [hp : Fact p.Prime] (v : New.FinPlace E) :
    multiplicity (star v).asIdeal (Ideal.span {(p : 𝓞 E)}) =
      multiplicity v.asIdeal (Ideal.span {(p : 𝓞 E)}) := by
  have hp_ne : (p : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hval : (star v).intValuation (p : 𝓞 E) = v.intValuation (p : 𝓞 E) := by
    rw [← (star v).valuation_of_algebraMap (K := E), ← v.valuation_of_algebraMap (K := E)]
    simpa using New.valuation_star v (p : E)
  rw [(star v).intValuation_eq_exp_neg_multiplicity hp_ne,
    v.intValuation_eq_exp_neg_multiplicity hp_ne] at hval
  have h_int : -(multiplicity (star v).asIdeal (Ideal.span {(p : 𝓞 E)}) : ℤ) =
      -(multiplicity v.asIdeal (Ideal.span {(p : 𝓞 E)}) : ℤ) :=
    WithZero.exp_injective hval
  omega

/-- Membership in `(star v).asIdeal ^ k` is conjugate to membership in `v.asIdeal ^ k`. -/
private lemma star_mem_star_pow_iff {E : Type} [Field E] [NumberField E]
    [NumberField.IsCMField E] (v : New.FinPlace E) (x : 𝓞 E) (k : ℕ) :
    star x ∈ (star v).asIdeal ^ k ↔ x ∈ v.asIdeal ^ k := by
  rw [← (star v).intValuation_le_pow_iff_mem, ← v.intValuation_le_pow_iff_mem,
    ← (star v).valuation_of_algebraMap (K := E), ← v.valuation_of_algebraMap (K := E)]
  change (star v).valuation E (star (x : E)) ≤ _ ↔ v.valuation E (x : E) ≤ _
  rw [New.valuation_star]

/-- **Constructive split-CM norm-similitude sequence (`integral-similitude-addendum.md` §5):**
Let `E` be ANY CM field and `p` ANY rational prime admitting a conjugate-disjoint CM-half
`S_pos ⊆ finPlacesAbove E p` (`∀ v ∈ finPlacesAbove E p, v ∈ S_pos ∨ star v ∈ S_pos` and
`∀ v ∈ S_pos, star v ∉ S_pos`; this holds whenever every place of `E⁺` above `p` splits in `E`,
in particular whenever `p` splits completely in `E`, with zero unramifiedness hypothesis over `ℚ`).
Then for every `j : ℕ`, there exist an algebraic integer `a : 𝓞 E` and `h : ℕ` with:
1. `0 < h`, `¬(p ∣ h)`, and `h ≡ 1 [MOD p ^ j]`;
2. exact rational norm `(a : E) * star (a : E) = ((h ^ 2 * p ^ (2 * j) : ℕ) : E)`;
3. `a → 1` on `S_pos`: `∀ v ∈ S_pos, v.valuation E ((a : E) - 1) ≤ v.valuation E ((p : E) ^ j)`;
4. `a → 0` on `star '' S_pos`:
   `∀ v ∈ S_pos, (star v).valuation E (a : E) ≤ (star v).valuation E ((p : E) ^ (2 * j))`. -/
theorem exists_integral_normSimilitude_approx_idempotent {E : Type} [Field E] [NumberField E]
    [NumberField.IsCMField E] {p : ℕ} [hp : Fact p.Prime]
    (S_pos : Finset (New.FinPlace E))
    (hS_sub : ∀ v ∈ S_pos, v ∈ New.finPlacesAbove E p)
    (hS_cover : ∀ v ∈ New.finPlacesAbove E p, v ∈ S_pos ∨ star v ∈ S_pos)
    (hS_disj : ∀ v ∈ S_pos, star v ∉ S_pos)
    (j : ℕ) :
    ∃ (a : 𝓞 E) (h : ℕ),
      0 < h ∧ ¬(p ∣ h) ∧ h ≡ 1 [MOD p ^ j] ∧
      (a : E) * star (a : E) = ((h ^ 2 * p ^ (2 * j) : ℕ) : E) ∧
      (∀ v ∈ S_pos, v.valuation E ((a : E) - 1) ≤ v.valuation E ((p : E) ^ j)) ∧
      (∀ v ∈ S_pos, (star v).valuation E (a : E) ≤ (star v).valuation E ((p : E) ^ (2 * j))) := by
  classical
  by_cases hj0 : j = 0
  · subst hj0
    refine ⟨1, 1, Nat.one_pos, hp.out.not_dvd_one, by simp [Nat.ModEq], by simp,
      fun v _ ↦ by
        rw [show ((1 : 𝓞 E) : E) - 1 = 0 by simp, map_zero]
        exact _root_.zero_le,
      fun v _ ↦ by
        rw [mul_zero, pow_zero, show ((1 : 𝓞 E) : E) = 1 from rfl]⟩
  have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
  have hp_ne_O : (p : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hp_ne_E : (p : E) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  -- Define `e v = ord_v(p) > 0` for `v ∈ finPlacesAbove E p`.
  let e : New.FinPlace E → ℕ := fun v ↦ multiplicity v.asIdeal (Ideal.span {(p : 𝓞 E)})
  have he_star (v : New.FinPlace E) : e (star v) = e v := multiplicity_star_span_natCast v
  have he_pos {v : New.FinPlace E} (hv : v ∈ New.finPlacesAbove E p) : 0 < e v := by
    have hmem : (p : 𝓞 E) ∈ v.asIdeal := (New.mem_finPlacesAbove_iff hp.out).1 hv
    have hle : v.intValuation (p : 𝓞 E) ≤ WithZero.exp (-(1 : ℤ)) :=
      (v.intValuation_le_pow_iff_mem (p : 𝓞 E) 1).2 (by simpa using hmem)
    rw [v.intValuation_eq_exp_neg_multiplicity hp_ne_O] at hle
    have hle' : -(e v : ℤ) ≤ -1 := WithZero.exp_le_exp.1 hle
    omega
  have hval_p (v : New.FinPlace E) (k : ℕ) :
      v.valuation E ((p : E) ^ k) = WithZero.exp (-((k * e v : ℕ) : ℤ)) := by
    have h1 : v.valuation E (p : E) = WithZero.exp (-(e v : ℤ)) := by
      have hcoe : (p : E) = algebraMap (𝓞 E) E (p : 𝓞 E) := rfl
      rw [hcoe, v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hp_ne_O]
    rw [map_pow, h1, ← WithZero.exp_nsmul]
    congr 1
    push_cast
    ring
  let S_neg : Finset (New.FinPlace E) := S_pos.image star
  have hS_pos_neg_disj : Disjoint S_pos S_neg := by
    rw [Finset.disjoint_left]
    intro v hv_pos hv_neg
    obtain ⟨w, hw_pos, hw_eq⟩ := Finset.mem_image.1 hv_neg
    have hstar : star v = w := by rw [← hw_eq, star_star]
    exact hS_disj v hv_pos (hstar ▸ hw_pos)
  let I₁ : Ideal (𝓞 E) := ∏ v ∈ S_pos, v.asIdeal ^ (2 * j * e v)
  let I₂ : Ideal (𝓞 E) := ∏ v ∈ S_neg, v.asIdeal ^ (3 * j * e v)
  have h_cop : IsCoprime I₁ I₂ := by
    refine IsCoprime.prod_left fun v hv ↦ IsCoprime.prod_right fun w hw ↦ ?_
    have hne : v ≠ w := fun heq ↦ Finset.disjoint_left.1 hS_pos_neg_disj hv (heq ▸ hw)
    have hne_ideal : v.asIdeal ≠ w.asIdeal := fun heq ↦ hne (HeightOneSpectrum.ext heq)
    have h_max_cop : IsCoprime v.asIdeal w.asIdeal := by
      rw [Ideal.isCoprime_iff_sup_eq]
      exact v.isMaximal.coprime_of_ne w.isMaximal hne_ideal
    exact (h_max_cop.pow_left).pow_right
  -- From `I₁ ⊔ I₂ = ⊤`, obtain `x ∈ I₁` and `y ∈ I₂` with `x + y = 1`.
  have h_sup : I₁ ⊔ I₂ = ⊤ := Ideal.isCoprime_iff_sup_eq.1 h_cop
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (h_sup.symm ▸ Submodule.mem_top : (1 : 𝓞 E) ∈ I₁ ⊔ I₂)
  -- Put `b = y + p^j * x`: then `b - 1 ∈ I₁` and `b - p^j ∈ I₂`.
  let b : 𝓞 E := y + (p : 𝓞 E) ^ j * x
  have hb_sub_one : b - 1 ∈ I₁ := by
    have h_eq : b - 1 = ((p : 𝓞 E) ^ j - 1) * x := by
      dsimp only [b]
      linear_combination hxy
    rw [h_eq]
    exact I₁.mul_mem_left _ hx
  have hb_sub_pj : b - (p : 𝓞 E) ^ j ∈ I₂ := by
    have h_eq : b - (p : 𝓞 E) ^ j = (1 - (p : 𝓞 E) ^ j) * y := by
      dsimp only [b]
      linear_combination (p : 𝓞 E) ^ j * hxy
    rw [h_eq]
    exact I₂.mul_mem_left _ hy
  -- `b ≠ 0` because `finPlacesAbove E p` is nonempty (pick any `w ∈ finPlacesAbove E p`).
  have hb_ne_O : b ≠ 0 := by
    have h_exists_w : (New.finPlacesAbove E p).Nonempty := by
      have hne_top : Ideal.span {(p : 𝓞 E)} ≠ ⊤ := by
        intro htop
        have hunit : IsUnit (p : 𝓞 E) := Ideal.span_singleton_eq_top.1 htop
        have h1 : (p : ℤ) ∣ 1 := by
          obtain ⟨u, hu⟩ := hunit
          have hnorm : Algebra.norm ℤ (p : 𝓞 E) * Algebra.norm ℤ ((u⁻¹ : (𝓞 E)ˣ) : 𝓞 E) = 1 := by
            rw [← map_mul, ← hu, Units.mul_inv, map_one]
          have hnorm_p : Algebra.norm ℤ (p : 𝓞 E) = (p : ℤ) ^ Module.finrank ℤ (𝓞 E) := by
            simpa [Algebra.algebraMap_eq_smul_one] using
              Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 E) (p : ℤ)
          rw [hnorm_p] at hnorm
          have hrank_pos : 0 < Module.finrank ℤ (𝓞 E) := by
            rw [RingOfIntegers.rank]
            exact Module.finrank_pos
          have hd : (p : ℤ) ^ Module.finrank ℤ (𝓞 E) ∣ 1 := ⟨_, hnorm.symm⟩
          exact (dvd_pow_self (p : ℤ) hrank_pos.ne').trans hd
        exact hp.out.not_dvd_one (Int.natCast_dvd_natCast.1 h1)
      obtain ⟨P, hP_max, hP_le⟩ := Ideal.exists_le_maximal _ hne_top
      have hP_ne : P ≠ ⊥ := fun h0 ↦ hp_ne_O (by simpa [h0] using hP_le (Ideal.subset_span rfl))
      let w : New.FinPlace E := ⟨P, hP_max.isPrime, hP_ne⟩
      exact ⟨w, (New.mem_finPlacesAbove_iff hp.out).2 (hP_le (Ideal.subset_span rfl))⟩
    obtain ⟨w₀, hw₀⟩ := h_exists_w
    have hv₀ : ∃ v ∈ S_pos, True := by
      rcases hS_cover w₀ hw₀ with h1 | h2
      · exact ⟨w₀, h1, trivial⟩
      · exact ⟨star w₀, h2, trivial⟩
    obtain ⟨v₀, hv₀_pos, -⟩ := hv₀
    intro hb0
    have hI₁_le : I₁ ≤ v₀.asIdeal ^ (2 * j * e v₀) := Ideal.prod_le_inf.trans (Finset.inf_le hv₀_pos)
    have hpow_le : v₀.asIdeal ^ (2 * j * e v₀) ≤ v₀.asIdeal :=
      Ideal.pow_le_self (by have := he_pos (hS_sub v₀ hv₀_pos); positivity)
    have h_neg1 : (-1 : 𝓞 E) ∈ v₀.asIdeal := by
      simpa [hb0] using hpow_le (hI₁_le hb_sub_one)
    exact v₀.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ (by simpa using v₀.asIdeal.neg_mem h_neg1) isUnit_one)
  have hstarb_ne_O : star b ≠ 0 := by simpa using hb_ne_O
  have hb_ne_E : (b : E) ≠ 0 := fun h0 ↦ hb_ne_O (RingOfIntegers.ext h0)
  have hstarb_ne_E : star (b : E) ≠ 0 := star_ne_zero.2 hb_ne_E
  -- Local valuation estimates for `c = p^j * b / star b` at `v ∈ S_pos` and `star v ∈ S_neg`.
  let c : E := (p : E) ^ j * (b : E) / star (b : E)
  have hc_pos (v : New.FinPlace E) (hv : v ∈ S_pos) :
      v.valuation E (c - 1) ≤ v.valuation E ((p : E) ^ (2 * j)) ∧ v.valuation E c ≤ 1 := by
    have hv_above : v ∈ New.finPlacesAbove E p := hS_sub v hv
    have hev : 0 < e v := he_pos hv_above
    have h_b1_mem : b - 1 ∈ v.asIdeal ^ (2 * j * e v) :=
      (Ideal.prod_le_inf.trans (Finset.inf_le hv)) hb_sub_one
    have hstarv_neg : star v ∈ S_neg := Finset.mem_image_of_mem star hv
    have h_bpj_mem : b - (p : 𝓞 E) ^ j ∈ (star v).asIdeal ^ (3 * j * e (star v)) :=
      (Ideal.prod_le_inf.trans (Finset.inf_le hstarv_neg)) hb_sub_pj
    have h_starb_pj_mem : star b - (p : 𝓞 E) ^ j ∈ v.asIdeal ^ (3 * j * e v) := by
      have h1 : star (b - (p : 𝓞 E) ^ j) ∈ (star (star v)).asIdeal ^ (3 * j * e (star v)) :=
        (star_mem_star_pow_iff (star v) (b - (p : 𝓞 E) ^ j) _).2 h_bpj_mem
      simpa [star_star, he_star, star_sub, star_pow] using h1
    have h_num_val :
        v.valuation E ((p : E) ^ j * (b : E) - star (b : E)) ≤
          WithZero.exp (-((3 * j * e v : ℕ) : ℤ)) := by
      have h_id : (p : E) ^ j * (b : E) - star (b : E) =
          (p : E) ^ j * ((b : E) - 1) - (star (b : E) - (p : E) ^ j) := by ring
      rw [h_id]
      have h_t1 : v.valuation E ((p : E) ^ j * ((b : E) - 1)) ≤
          WithZero.exp (-((3 * j * e v : ℕ) : ℤ)) := by
        rw [map_mul, hval_p v j]
        have h_b1_v : v.valuation E ((b : E) - 1) ≤ WithZero.exp (-((2 * j * e v : ℕ) : ℤ)) := by
          have hcoe : (b : E) - 1 = algebraMap (𝓞 E) E (b - 1) := by simp
          rw [hcoe, v.valuation_of_algebraMap]
          exact (v.intValuation_le_pow_iff_mem _ _).2 h_b1_mem
        calc WithZero.exp (-((j * e v : ℕ) : ℤ)) * v.valuation E ((b : E) - 1)
            ≤ WithZero.exp (-((j * e v : ℕ) : ℤ)) * WithZero.exp (-((2 * j * e v : ℕ) : ℤ)) :=
                mul_le_mul' le_rfl h_b1_v
          _ = WithZero.exp (-((3 * j * e v : ℕ) : ℤ)) := by
                rw [← WithZero.exp_add]; congr 1; push_cast; ring
      have h_t2 : v.valuation E (star (b : E) - (p : E) ^ j) ≤
          WithZero.exp (-((3 * j * e v : ℕ) : ℤ)) := by
        have hcoe : star (b : E) - (p : E) ^ j = algebraMap (𝓞 E) E (star b - (p : 𝓞 E) ^ j) := by
          simp
        rw [hcoe, v.valuation_of_algebraMap]
        exact (v.intValuation_le_pow_iff_mem _ _).2 h_starb_pj_mem
      exact (v.valuation E).map_sub _ _ |>.trans (max_le h_t1 h_t2)
    have h_den_val : v.valuation E (star (b : E)) = WithZero.exp (-((j * e v : ℕ) : ℤ)) := by
      have h_lt : v.valuation E (star (b : E) - (p : E) ^ j) < v.valuation E ((p : E) ^ j) := by
        rw [hval_p v j]
        have h_t2 : v.valuation E (star (b : E) - (p : E) ^ j) ≤
            WithZero.exp (-((3 * j * e v : ℕ) : ℤ)) := by
          have hcoe : star (b : E) - (p : E) ^ j =
              algebraMap (𝓞 E) E (star b - (p : 𝓞 E) ^ j) := by simp
          rw [hcoe, v.valuation_of_algebraMap]
          exact (v.intValuation_le_pow_iff_mem _ _).2 h_starb_pj_mem
        refine h_t2.trans_lt (WithZero.exp_lt_exp.2 ?_)
        exact Int.neg_lt_neg (Int.ofNat_lt.2 (by nlinarith))
      have h_add := (v.valuation E).map_add_eq_of_lt_left h_lt
      have h_eq : (p : E) ^ j + (star (b : E) - (p : E) ^ j) = star (b : E) := by ring
      rw [h_eq, hval_p v j] at h_add
      exact h_add
    have h_sub : v.valuation E (c - 1) ≤ v.valuation E ((p : E) ^ (2 * j)) := by
      have h_c1 : c - 1 = ((p : E) ^ j * (b : E) - star (b : E)) / star (b : E) := by
        dsimp only [c]; field_simp [hstarb_ne_E]
      rw [h_c1, map_div₀, h_den_val, hval_p v (2 * j)]
      calc v.valuation E ((p : E) ^ j * (b : E) - star (b : E)) /
              WithZero.exp (-((j * e v : ℕ) : ℤ))
          ≤ WithZero.exp (-((3 * j * e v : ℕ) : ℤ)) /
              WithZero.exp (-((j * e v : ℕ) : ℤ)) := by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              exact mul_le_mul' h_num_val le_rfl
        _ = WithZero.exp (-((2 * j * e v : ℕ) : ℤ)) := by
              rw [← WithZero.exp_sub]; congr 1; push_cast; ring
    have h_le_one : v.valuation E c ≤ 1 := by
      have h_eq : c = (c - 1) + 1 := by ring
      rw [h_eq]
      refine ((v.valuation E).map_add _ _).trans (max_le ?_ (by simp))
      exact h_sub.trans (by
        rw [hval_p v (2 * j), ← WithZero.exp_zero]
        exact WithZero.exp_le_exp.2 (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)))
    exact ⟨h_sub, h_le_one⟩
  have hc_neg (v : New.FinPlace E) (hv : v ∈ S_pos) :
      (star v).valuation E c ≤ (star v).valuation E ((p : E) ^ (2 * j)) ∧
        (star v).valuation E c ≤ 1 := by
    have hv_above : v ∈ New.finPlacesAbove E p := hS_sub v hv
    have hev : 0 < e v := he_pos hv_above
    have hstarv_neg : star v ∈ S_neg := Finset.mem_image_of_mem star hv
    have h_bpj_mem : b - (p : 𝓞 E) ^ j ∈ (star v).asIdeal ^ (3 * j * e (star v)) :=
      (Ideal.prod_le_inf.trans (Finset.inf_le hstarv_neg)) hb_sub_pj
    have h_b1_mem : b - 1 ∈ v.asIdeal ^ (2 * j * e v) :=
      (Ideal.prod_le_inf.trans (Finset.inf_le hv)) hb_sub_one
    have h_starb_1_mem : star b - 1 ∈ (star v).asIdeal ^ (2 * j * e v) := by
      have h1 : star (b - 1) ∈ (star v).asIdeal ^ (2 * j * e v) :=
        (star_mem_star_pow_iff v (b - 1) _).2 h_b1_mem
      simpa [star_sub] using h1
    have h_b_val : (star v).valuation E (b : E) ≤ WithZero.exp (-((j * e v : ℕ) : ℤ)) := by
      have h_eq : (b : E) = (b : E) - (p : E) ^ j + (p : E) ^ j := by ring
      rw [h_eq]
      refine ((star v).valuation E).map_add _ _ |>.trans (max_le ?_ ?_)
      · have hcoe : (b : E) - (p : E) ^ j = algebraMap (𝓞 E) E (b - (p : 𝓞 E) ^ j) := by simp
        rw [hcoe, (star v).valuation_of_algebraMap]
        refine ((star v).intValuation_le_pow_iff_mem _ _).2 h_bpj_mem |>.trans ?_
        rw [he_star]
        exact WithZero.exp_le_exp.2 (Int.neg_le_neg (Int.ofNat_le.2 (by nlinarith)))
      · rw [hval_p (star v) j, he_star]
    have h_starb_val : (star v).valuation E (star (b : E)) = 1 := by
      have h_lt : (star v).valuation E (star (b : E) - 1) < (star v).valuation E 1 := by
        rw [map_one]
        have hcoe : star (b : E) - 1 = algebraMap (𝓞 E) E (star b - 1) := by simp
        rw [hcoe, (star v).valuation_of_algebraMap]
        refine ((star v).intValuation_le_pow_iff_mem _ _).2 h_starb_1_mem |>.trans_lt ?_
        rw [← WithZero.exp_zero]
        exact WithZero.exp_lt_exp.2 (neg_lt_zero.2 (Int.natCast_pos.2 (by positivity)))
      have h_add := ((star v).valuation E).map_add_eq_of_lt_left h_lt
      have h_eq : (1 : E) + (star (b : E) - 1) = star (b : E) := by ring
      rw [h_eq, map_one] at h_add
      exact h_add
    have h_c_val : (star v).valuation E c ≤ (star v).valuation E ((p : E) ^ (2 * j)) := by
      dsimp only [c]
      rw [map_div₀, map_mul, h_starb_val, _root_.div_one, hval_p (star v) j,
        hval_p (star v) (2 * j), he_star]
      calc WithZero.exp (-((j * e v : ℕ) : ℤ)) * (star v).valuation E (b : E)
          ≤ WithZero.exp (-((j * e v : ℕ) : ℤ)) * WithZero.exp (-((j * e v : ℕ) : ℤ)) :=
              mul_le_mul' le_rfl h_b_val
        _ = WithZero.exp (-((2 * j * e v : ℕ) : ℤ)) := by
              rw [← WithZero.exp_add]; congr 1; push_cast; ring
    have h_le_one : (star v).valuation E c ≤ 1 :=
      h_c_val.trans (by
        rw [hval_p (star v) (2 * j), ← WithZero.exp_zero]
        exact WithZero.exp_le_exp.2 (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)))
    exact ⟨h_c_val, h_le_one⟩
  -- Clear denominators away from `p` using `m = absNorm (Ideal.span {star b})`, stripping its `p`-part.
  let m : ℕ := (Ideal.span {star b}).absNorm
  have hfin_quot : Finite (𝓞 E ⧸ Ideal.span {star b}) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (Ideal.span_singleton_eq_bot.not.2 hstarb_ne_O)
  have hm_ne : m ≠ 0 := (Ideal.absNorm_ne_zero_iff (Ideal.span {star b})).2 hfin_quot
  have hm_mem : (m : 𝓞 E) ∈ Ideal.span {star b} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← nsmul_one]
    have hcard : Nat.card (𝓞 E ⧸ Ideal.span {star b}) = m := by
      dsimp only [m]
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rw [← hcard]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (addOrderOf_dvd_natCard _)
  obtain ⟨q_int, hq_int⟩ := Ideal.mem_span_singleton.1 hm_mem
  let r : ℕ := multiplicity p m
  let d : ℕ := m / p ^ r
  have hpr_dvd : p ^ r ∣ m := pow_multiplicity_dvd p m
  have hm_eq : p ^ r * d = m := Nat.mul_div_cancel' hpr_dvd
  have hd_ne : d ≠ 0 := fun h0 ↦ hm_ne (by rw [← hm_eq, h0, mul_zero])
  have hp_ndvd_d : ¬(p ∣ d) := by
    intro hpd
    have h_succ : p ^ (r + 1) ∣ m := by
      rw [← hm_eq, pow_succ]
      exact mul_dvd_mul_left (p ^ r) hpd
    have h_le : r + 1 ≤ multiplicity p m :=
      (multiplicity_dvd_iff_le hm_ne).1 h_succ
    omega
  have hcop_d : Nat.Coprime d (p ^ j) := (hp.out.coprime_iff_not_dvd.2 hp_ndvd_d).symm.pow_right j
  -- Pick positive `u` with `u * d ≡ 1 [MOD p^j]`.
  let u : ℕ := (ZMod.val ((d : ZMod (p ^ j))⁻¹)) + p ^ j
  have hu_pos : 0 < u := Nat.add_pos_right _ (pow_pos hp.out.pos j)
  have hu_mod : u * d ≡ 1 [MOD p ^ j] := by
    have : NeZero (p ^ j) := ⟨pow_ne_zero j hp.out.ne_zero⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast [u]
    have hunit : IsUnit (d : ZMod (p ^ j)) := (ZMod.isUnit_iff_coprime d (p ^ j)).2 hcop_d
    rw [ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, add_zero,
      ZMod.inv_mul_of_unit _ hunit]
  let h : ℕ := u * d
  have hh_pos : 0 < h := Nat.mul_pos hu_pos (Nat.pos_of_ne_zero hd_ne)
  have hh_mod : h ≡ 1 [MOD p ^ j] := hu_mod
  have hp_ndvd_h : ¬(p ∣ h) := by
    intro hph
    have h_dvd_pj : p ∣ p ^ j := dvd_pow_self p hj0
    have h_mod_p : h ≡ 1 [MOD p] := hh_mod.of_dvd h_dvd_pj
    have h_zero_mod : h % p = 0 := Nat.mod_eq_zero_of_dvd hph
    have h_one_mod : 1 % p = 1 := Nat.mod_eq_of_lt hp.out.one_lt
    change h % p = 1 % p at h_mod_p
    omega
  -- Put `a_E = h * c`: prove `a_E` is integral at every finite place, hence in `𝓞 E`.
  let a_E : E := (h : E) * c
  have ha_adele : (algebraMap E (𝔸f E) a_E) ∈ New.Ô E := by
    rw [New.mem_Ô]
    intro w
    change Valued.v (algebraMap E (New.LocField w) a_E) ≤ 1
    rw [New.v_algebraMap_eq_valuation]
    by_cases hw_p : w ∈ New.finPlacesAbove E p
    · have hc_le : w.valuation E c ≤ 1 := by
        rcases hS_cover w hw_p with hw_pos | hstar_pos
        · exact (hc_pos w hw_pos).2
        · simpa [star_star] using (hc_neg (star w) hstar_pos).2
      have hh_le : w.valuation E (h : E) ≤ 1 := by
        have hcoe : (h : E) = algebraMap (𝓞 E) E (h : 𝓞 E) := rfl
        rw [hcoe, w.valuation_of_algebraMap]
        exact w.intValuation_le_one _
      simpa [a_E, map_mul] using mul_le_one' hh_le hc_le
    · -- Away from `p`, `p` is a `w`-unit and `m * c = p^j * b * q_int ∈ 𝓞 E`.
      have hp_not_mem : (p : 𝓞 E) ∉ w.asIdeal := by
        intro hmem
        exact hw_p ((New.mem_finPlacesAbove_iff hp.out).2 hmem)
      have hp_val : w.valuation E (p : E) = 1 := by
        have hcoe : (p : E) = algebraMap (𝓞 E) E (p : 𝓞 E) := rfl
        rw [hcoe, w.valuation_of_algebraMap, w.intValuation_eq_one_iff]
        exact hp_not_mem
      have h_mc_int : (m : E) * c = algebraMap (𝓞 E) E ((p : 𝓞 E) ^ j * b * q_int) := by
        have hq_E : (m : E) = star (b : E) * (q_int : E) := by
          have h1 := congrArg (algebraMap (𝓞 E) E) hq_int
          simpa using h1
        dsimp only [c]
        rw [hq_E]
        have hcoe : algebraMap (𝓞 E) E ((p : 𝓞 E) ^ j * b * q_int) =
            (p : E) ^ j * (b : E) * (q_int : E) := by simp
        rw [hcoe]
        field_simp [hstarb_ne_E]
      have h_dc_eq : (d : E) * c = ((p : E) ^ r)⁻¹ * ((m : E) * c) := by
        have hm_E : (m : E) = (p : E) ^ r * (d : E) := by exact_mod_cast hm_eq.symm
        rw [hm_E]
        field_simp [pow_ne_zero r hp_ne_E]
      have ha_eq : a_E = (u : E) * ((d : E) * c) := by
        dsimp only [a_E, h]
        push_cast
        ring
      rw [ha_eq, h_dc_eq, h_mc_int, map_mul, map_mul, map_inv₀, map_pow, hp_val, one_pow, inv_one,
        one_mul]
      have hu_le : w.valuation E (u : E) ≤ 1 := by
        have hcoe : (u : E) = algebraMap (𝓞 E) E (u : 𝓞 E) := rfl
        rw [hcoe, w.valuation_of_algebraMap]
        exact w.intValuation_le_one _
      have hmc_le : w.valuation E (algebraMap (𝓞 E) E ((p : 𝓞 E) ^ j * b * q_int)) ≤ 1 := by
        rw [w.valuation_of_algebraMap]
        exact w.intValuation_le_one _
      exact mul_le_one' hu_le hmc_le
  let a : 𝓞 E := ⟨a_E, New.algebraMap_mem_Ô.1 ha_adele⟩
  refine ⟨a, h, hh_pos, hp_ndvd_h, hh_mod, ?_, ?_, ?_⟩
  · -- Exact rational norm: `a * star a = h^2 * p^(2j)`.
    change a_E * star a_E = ((h ^ 2 * p ^ (2 * j) : ℕ) : E)
    dsimp only [a_E, c]
    rw [star_mul', star_div₀, star_mul', star_pow, star_natCast, star_natCast, star_star]
    push_cast
    have hpow : (p : E) ^ (2 * j) = (p : E) ^ j * (p : E) ^ j := by rw [two_mul, pow_add]
    rw [hpow]
    field_simp [hb_ne_E, hstarb_ne_E]
  · -- `a ≡ 1 (mod p^j)` on `S_pos`.
    intro v hv
    change v.valuation E (a_E - 1) ≤ v.valuation E ((p : E) ^ j)
    have h_decomp : a_E - 1 = (h : E) * (c - 1) + ((h : E) - 1) := by dsimp only [a_E]; ring
    rw [h_decomp]
    refine ((v.valuation E).map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      have hh_le : v.valuation E (h : E) ≤ 1 := by
        have hcoe : (h : E) = algebraMap (𝓞 E) E (h : 𝓞 E) := rfl
        rw [hcoe, v.valuation_of_algebraMap]
        exact v.intValuation_le_one _
      have h_2j_le_j : v.valuation E ((p : E) ^ (2 * j)) ≤ v.valuation E ((p : E) ^ j) := by
        rw [hval_p v (2 * j), hval_p v j]
        exact WithZero.exp_le_exp.2 (Int.neg_le_neg (Int.ofNat_le.2 (by nlinarith)))
      exact (mul_le_mul' hh_le ((hc_pos v hv).1.trans h_2j_le_j)).trans (by simp)
    · have h_dvd : p ^ j ∣ h - 1 := by
        have h1 : 1 ≤ h := hh_pos
        have h2 : p ^ j ∣ h - 1 := (Nat.modEq_iff_dvd' h1).1 hh_mod.symm
        exact h2
      obtain ⟨t, ht⟩ := h_dvd
      have h_eq : (h : E) - 1 = (p : E) ^ j * (t : E) := by
        have h1 : h = p ^ j * t + 1 := by omega
        have h2 : (h : E) = (p : E) ^ j * (t : E) + 1 := by exact_mod_cast h1
        linear_combination h2
      rw [h_eq, map_mul]
      have ht_le : v.valuation E (t : E) ≤ 1 := by
        have hcoe : (t : E) = algebraMap (𝓞 E) E (t : 𝓞 E) := rfl
        rw [hcoe, v.valuation_of_algebraMap]
        exact v.intValuation_le_one _
      exact (mul_le_mul' le_rfl ht_le).trans (by simp)
  · -- `a ≡ 0 (mod p^(2j))` on `star '' S_pos`.
    intro v hv
    change (star v).valuation E a_E ≤ (star v).valuation E ((p : E) ^ (2 * j))
    dsimp only [a_E]
    rw [map_mul]
    have hh_le : (star v).valuation E (h : E) ≤ 1 := by
      have hcoe : (h : E) = algebraMap (𝓞 E) E (h : 𝓞 E) := rfl
      rw [hcoe, (star v).valuation_of_algebraMap]
      exact (star v).intValuation_le_one _
    exact (mul_le_mul' hh_le (hc_neg v hv).1).trans (by simp)

/-- **Constructive `p`-adic convergence of the split-CM norm-similitude sequence
(`integral-similitude-addendum.md` §5):**
At any prime `p` admitting a conjugate-disjoint CM-half `S_pos ⊆ finPlacesAbove E p` and any
`p`-adic place `ιₚ : ℂ →+* ℂ_[p]`, constructs explicit sequences `a : ℕ → 𝓞 E` and `N : ℕ → ℕ`
with `(a j : E) * star (a j : E) = N j` such that:
- `ιₚ (Φ τ (a j)) → 1` whenever `placeOfEmb (ιₚ ∘ Φ τ) ∈ S_pos`,
- `ιₚ (Φ τ (a j)) → 0` whenever `placeOfEmb (ιₚ ∘ Φ τ) ∈ star '' S_pos`, and
- `(N j : ℂ_[p]) → 0` in `ℂ_[p]`. -/
theorem exists_normSimilitude_seq_tendsto {E : Type} [Field E] [CMType E] {p : ℕ}
    [hp : Fact p.Prime] [New.PadicPlace p]
    (S_pos : Finset (New.FinPlace E))
    (hS_sub : ∀ v ∈ S_pos, v ∈ New.finPlacesAbove E p)
    (hS_cover : ∀ v ∈ New.finPlacesAbove E p, v ∈ S_pos ∨ star v ∈ S_pos)
    (hS_disj : ∀ v ∈ S_pos, star v ∉ S_pos) :
    ∃ (a : ℕ → 𝓞 E) (N : ℕ → ℕ),
      (∀ j, (a j : E) * star (a j : E) = (N j : E)) ∧
      (∀ τ : NumberField.InfinitePlace E,
        New.placeOfEmb (p := p) (New.ιₚ.comp (New.Φ τ)) ∈ S_pos →
        Filter.Tendsto (fun j ↦ New.ιₚ (New.Φ τ (a j : E))) Filter.atTop (nhds 1)) ∧
      (∀ τ : NumberField.InfinitePlace E,
        star (New.placeOfEmb (p := p) (New.ιₚ.comp (New.Φ τ))) ∈ S_pos →
        Filter.Tendsto (fun j ↦ New.ιₚ (New.Φ τ (a j : E))) Filter.atTop (nhds 0)) ∧
      Filter.Tendsto (fun j ↦ (N j : ℂ_[p])) Filter.atTop (nhds 0) := by
  choose a h hh_pos _ _ ha_norm ha_pos ha_neg using
    fun j : ℕ ↦ exists_integral_normSimilitude_approx_idempotent S_pos hS_sub hS_cover hS_disj j
  let N : ℕ → ℕ := fun j ↦ h j ^ 2 * p ^ (2 * j)
  have hp_norm_lt : ‖(p : ℂ_[p])‖ < 1 := by
    have h_nat : (p : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (p : ℚ_[p]) := by simp
    rw [h_nat, norm_algebraMap', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)
  have hp_norm_nn : 0 ≤ ‖(p : ℂ_[p])‖ := norm_nonneg _
  refine ⟨a, N, ha_norm, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun j ↦ norm_nonneg _) (fun j ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hp_norm_nn hp_norm_lt)
    let σ : E →+* ℂ_[p] := New.ιₚ.comp (New.Φ τ)
    have h_val := ha_pos j (New.placeOfEmb (p := p) σ) hτ
    have h_le : ‖σ ((a j : E) - 1)‖ ≤ ‖σ ((p : E) ^ j)‖ := by
      have h_eqv := New.isEquiv_placeOfEmb (p := p) σ ((a j : E) - 1) ((p : E) ^ j)
      simpa [← NNReal.coe_le_coe] using h_eqv.2 h_val
    simpa [σ, map_sub, map_one, map_pow, map_natCast, norm_pow] using h_le
  · refine squeeze_zero_norm (fun j ↦ ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hp_norm_nn hp_norm_lt).comp
        (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
          fun n ↦ ⟨n, by omega⟩))
    let σ : E →+* ℂ_[p] := New.ιₚ.comp (New.Φ τ)
    have h_val := ha_neg j (star (New.placeOfEmb (p := p) σ)) hτ
    rw [star_star] at h_val
    have h_le : ‖σ (a j : E)‖ ≤ ‖σ ((p : E) ^ (2 * j))‖ := by
      have h_eqv := New.isEquiv_placeOfEmb (p := p) σ (a j : E) ((p : E) ^ (2 * j))
      simpa [← NNReal.coe_le_coe] using h_eqv.2 h_val
    simpa [σ, map_pow, map_natCast, norm_pow] using h_le
  · refine squeeze_zero_norm (fun j ↦ ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hp_norm_nn hp_norm_lt).comp
        (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
          fun n ↦ ⟨n, by omega⟩))
    have h_h_le : ‖((h j : ℕ) : ℂ_[p])‖ ≤ 1 := by
      simpa using New.norm_le_one_of_isIntegral (F := ℂ_[p]) (algebraMap ℚ ℂ_[p])
        (isIntegral_natCast (h j))
    dsimp only [N]
    push_cast
    rw [norm_mul, norm_pow, norm_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) h_h_le) (by positivity)).trans
      (by simp)

/-- **Split-level power-one conversion (`integral-similitude-addendum.md` §5, `f ∈ O_Cp[[X]]ˣ` and
`f^M A_D = f A_D`):**
Combines the constructive split-CM norm-similitude sequence `exists_normSimilitude_seq_tendsto`
with `New.JetModuleCriterion.{exists_integral_unit_of_similitude_limit,
jetFrameLattice_pow_eq_of_similitude_limit}`: if at a prime `p` with conjugate-disjoint CM-half
`S_pos` every formal tangent coordinate `x : X` selects an infinite place `τ x` inducing a place in
`S_pos`, and the rigidified local frame `f` (`f(0) = 1`) satisfies the integral similitude identity
`(D)` (`f(a • z) = f(z)^N · g_a(T(z))`, `g_a ∈ (valRingCp p)[[X]]`) for every integral CM norm
similitude `a ∈ 𝓞 E` (`a * star a = N`), then `f = g₀(T(z))` for an integral unit
`g₀ ∈ (valRingCp p)[[X]]` with `g₀(0) = 1`, and for EVERY `d : ℕ` and `M ≥ 1`:
`jetFrameLattice d (f ^ M) T = jetFrameLattice d f T` (`f^M A_d = f A_d`). -/
theorem exists_integral_frame_unit_and_jetLattice_pow_eq_of_splitCM_similitudes
    {E : Type} [Field E] [CMType E] {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (S_pos : Finset (New.FinPlace E))
    (hS_sub : ∀ v ∈ S_pos, v ∈ New.finPlacesAbove E p)
    (hS_cover : ∀ v ∈ New.finPlacesAbove E p, v ∈ S_pos ∨ star v ∈ S_pos)
    (hS_disj : ∀ v ∈ S_pos, star v ∉ S_pos)
    {X : Type} [Fintype X] (τ : X → NumberField.InfinitePlace E)
    (hτ_pos : ∀ x : X, New.placeOfEmb (p := p) (New.ιₚ.comp (New.Φ (τ x))) ∈ S_pos)
    {f : MvPowerSeries X ℂ_[p]} (hf1 : MvPowerSeries.constantCoeff f = 1)
    {T T_inv : X → MvPowerSeries X ℂ_[p]}
    (hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0)
    (hTinv0 : ∀ i, MvPowerSeries.constantCoeff (T_inv i) = 0)
    (h_T_Tinv : ∀ i, (T i).subst T_inv = MvPowerSeries.X i)
    (h_Tinv_T : ∀ i, (T_inv i).subst T = MvPowerSeries.X i)
    (h_sim : ∀ (a : 𝓞 E) (N : ℕ), (a : E) * star (a : E) = (N : E) →
      ∃ g : MvPowerSeries X (New.valRingCp p),
        MvPowerSeries.rescale (fun x ↦ New.ιₚ (New.Φ (τ x) (a : E))) f =
          f ^ N * (New.seriesToCp g).subst T) :
    (∃ g₀ : MvPowerSeries X (New.valRingCp p),
      MvPowerSeries.constantCoeff g₀ = 1 ∧
      f = (New.seriesToCp g₀).subst T) ∧
    ∀ (d M : ℕ), 1 ≤ M →
      New.JetModuleCriterion.jetFrameLattice (R := New.valRingCp p) d (f ^ M) hT0 =
        New.JetModuleCriterion.jetFrameLattice (R := New.valRingCp p) d f hT0 := by
  obtain ⟨a, N, ha_norm, ha_pos, -, hN_zero⟩ :=
    exists_normSimilitude_seq_tendsto S_pos hS_sub hS_cover hS_disj
  choose g hg using fun j ↦ h_sim (a j) (N j) (ha_norm j)
  refine ⟨New.JetModuleCriterion.exists_integral_unit_of_similitude_limit hf1 hT0 hTinv0
      h_T_Tinv h_Tinv_T (fun x ↦ ha_pos (τ x) (hτ_pos x)) hN_zero hg,
    fun d M hM ↦ New.JetModuleCriterion.jetFrameLattice_pow_eq_of_similitude_limit d M hM hf1 hT0
      hTinv0 h_T_Tinv h_Tinv_T (fun x ↦ ha_pos (τ x) (hτ_pos x)) hN_zero hg⟩

/-- Composing a CM embedding `Φ τ` with complex conjugation conjugates the induced `p`-adic place. -/
lemma placeOfEmb_comp_conj {E : Type} [Field E] [CMType E] {p : ℕ} [Fact p.Prime]
    [New.PadicPlace p] (τ : NumberField.InfinitePlace E) :
    New.placeOfEmb (p := p) (New.ιₚ.comp ((starRingEnd ℂ).comp (New.Φ τ))) =
      star (New.placeOfEmb (p := p) (New.ιₚ.comp (New.Φ τ))) := by
  apply HeightOneSpectrum.ext
  ext x
  rw [New.mem_placeOfEmb, New.mem_star_place, New.mem_placeOfEmb]
  have h1 : (starRingEnd ℂ) (New.Φ τ (x : E)) = New.Φ τ ((star x : 𝓞 E) : E) := by
    have hcoe : ((star x : 𝓞 E) : E) = star (x : E) := rfl
    rw [hcoe, New.map_star_complex]
    rfl
  simp only [RingHom.comp_apply, h1]

/-- For any CM field `E` with `[HasPrimitiveRoot5040 E]` (in particular every tower field `P.E s`),
every finite place of `E` above `2` is split over `E⁺` (`star v ≠ v`), because `ω + star ω = 1`
and `ω * star ω = 2` (`HasPrimitiveRoot5040.exists_add_star_eq_one_mul_star_eq_two`). -/
lemma finPlacesAbove_two_isSplit {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
    [New.HasPrimitiveRoot5040 E] {v : New.FinPlace E} (hv : v ∈ New.finPlacesAbove E 2) :
    v.IsSplit := by
  intro hstar
  obtain ⟨ω, hsum, hprod⟩ := New.HasPrimitiveRoot5040.exists_add_star_eq_one_mul_star_eq_two (E := E)
  have h2_mem : (2 : 𝓞 E) ∈ v.asIdeal := (New.mem_finPlacesAbove_iff Nat.prime_two).1 hv
  have hprod_mem : ω * star ω ∈ v.asIdeal := by rwa [hprod]
  have h_both : ω ∈ v.asIdeal ∧ star ω ∈ v.asIdeal := by
    rcases v.isPrime.mem_or_mem hprod_mem with hω | hsω
    · exact ⟨hω, by simpa [hstar] using (New.mem_star_place (w := v) (x := ω)).1 (by rwa [hstar])⟩
    · have hω : ω ∈ v.asIdeal := by
        have h1 : star (star ω) ∈ (star v).asIdeal := (New.mem_star_place).2 (by simpa using hsω)
        simpa [hstar] using h1
      exact ⟨hω, hsω⟩
  have h1_mem : (1 : 𝓞 E) ∈ v.asIdeal := by
    rw [← hsum]
    exact v.asIdeal.add_mem h_both.1 h_both.2
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)

/-- **Extending any conjugate-disjoint set of places above `p` to a full CM-half:**
If every place in `finPlacesAbove E p` is split over `E⁺` (`star v ≠ v`), then any subset
`S₀ ⊆ finPlacesAbove E p` satisfying `∀ v ∈ S₀, star v ∉ S₀` extends to a conjugate-disjoint
CM-half `S_pos ⊇ S₀` covering `finPlacesAbove E p`. -/
theorem exists_conjugateDisjoint_half_superset {E : Type} [Field E] [NumberField E]
    [NumberField.IsCMField E] {p : ℕ} [hp : Fact p.Prime]
    (hsplit : ∀ v ∈ New.finPlacesAbove E p, v.IsSplit)
    (S₀ : Finset (New.FinPlace E))
    (hS₀_sub : ∀ v ∈ S₀, v ∈ New.finPlacesAbove E p)
    (hS₀_disj : ∀ v ∈ S₀, star v ∉ S₀) :
    ∃ S_pos : Finset (New.FinPlace E),
      S₀ ⊆ S_pos ∧
      (∀ v ∈ S_pos, v ∈ New.finPlacesAbove E p) ∧
      (∀ v ∈ New.finPlacesAbove E p, v ∈ S_pos ∨ star v ∈ S_pos) ∧
      (∀ v ∈ S_pos, star v ∉ S_pos) := by
  classical
  have h_star_mem {v : New.FinPlace E} (hv : v ∈ New.finPlacesAbove E p) :
      star v ∈ New.finPlacesAbove E p := by
    rw [New.mem_finPlacesAbove_iff hp.out] at hv ⊢
    rw [New.mem_star_place, star_natCast]
    exact hv
  suffices h_gen : ∀ T : Finset (New.FinPlace E),
      (∀ v ∈ T, v ∈ New.finPlacesAbove E p) →
      ∃ S_pos : Finset (New.FinPlace E),
        S₀ ⊆ S_pos ∧
        (∀ v ∈ S_pos, v ∈ New.finPlacesAbove E p) ∧
        (∀ v ∈ T, v ∈ S_pos ∨ star v ∈ S_pos) ∧
        (∀ v ∈ S_pos, star v ∉ S_pos) from
    h_gen (New.finPlacesAbove E p) fun _ hv ↦ hv
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨S₀, Finset.Subset.refl _, hS₀_sub, fun _ h ↦ absurd h (Finset.notMem_empty _), hS₀_disj⟩
  | insert w T _ ih =>
    intro hT
    obtain ⟨S, hS₀_le, hS_sub, hT_cov, hS_disj⟩ :=
      ih fun v hv ↦ hT v (Finset.mem_insert_of_mem hv)
    have hw_above : w ∈ New.finPlacesAbove E p := hT w (Finset.mem_insert_self w T)
    by_cases hw_cov : w ∈ S ∨ star w ∈ S
    · refine ⟨S, hS₀_le, hS_sub, fun v hv ↦ ?_, hS_disj⟩
      rcases Finset.mem_insert.1 hv with rfl | hvT
      · exact hw_cov
      · exact hT_cov v hvT
    · push Not at hw_cov
      refine ⟨insert w S, hS₀_le.trans (Finset.subset_insert w S), fun v hv ↦ ?_, fun v hv ↦ ?_,
        fun v hv hstar_v ↦ ?_⟩
      · rcases Finset.mem_insert.1 hv with rfl | hvS
        · exact hw_above
        · exact hS_sub v hvS
      · rcases Finset.mem_insert.1 hv with rfl | hvT
        · exact Or.inl (Finset.mem_insert_self v S)
        · rcases hT_cov v hvT with h1 | h2
          · exact Or.inl (Finset.mem_insert_of_mem h1)
          · exact Or.inr (Finset.mem_insert_of_mem h2)
      · rcases Finset.mem_insert.1 hv with hvw | hvS
        · subst hvw
          rcases Finset.mem_insert.1 hstar_v with heq | hmem
          · exact hsplit v hw_above heq
          · exact hw_cov.2 hmem
        · rcases Finset.mem_insert.1 hstar_v with heq | hmem
          · exact hw_cov.2 (by rw [← heq, star_star]; exact hvS)
          · exact hS_disj v hvS hmem

/-- **Intrinsic split-prime power-one conversion (no explicit `S_pos` choice needed):**
Whenever every place of `E` above `p` is split over `E⁺` (`∀ v ∈ finPlacesAbove E p, v.IsSplit`,
which holds automatically at `p = 2` on every `P.E s` by `finPlacesAbove_two_isSplit` and at every
completely split prime) and no two tangent coordinates induce conjugate places, the integral
similitude identity `(D)` for all `a ∈ 𝓞 E` with `a * star a = N` implies `f ∈ (valRingCp p)[[T]]ˣ`
and `jetFrameLattice d (f ^ M) T = jetFrameLattice d f T` (`f^M A_d = f A_d`) for every `M ≥ 1`. -/
theorem exists_integral_frame_unit_and_jetLattice_pow_eq_of_isSplit
    {E : Type} [Field E] [CMType E] {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (hsplit : ∀ v ∈ New.finPlacesAbove E p, v.IsSplit)
    {X : Type} [Fintype X] (τ : X → NumberField.InfinitePlace E)
    (hτ_disj : ∀ x y : X,
      star (New.placeOfEmb (p := p) (New.ιₚ.comp (New.Φ (τ x)))) ≠
        New.placeOfEmb (p := p) (New.ιₚ.comp (New.Φ (τ y))))
    {f : MvPowerSeries X ℂ_[p]} (hf1 : MvPowerSeries.constantCoeff f = 1)
    {T T_inv : X → MvPowerSeries X ℂ_[p]}
    (hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0)
    (hTinv0 : ∀ i, MvPowerSeries.constantCoeff (T_inv i) = 0)
    (h_T_Tinv : ∀ i, (T i).subst T_inv = MvPowerSeries.X i)
    (h_Tinv_T : ∀ i, (T_inv i).subst T = MvPowerSeries.X i)
    (h_sim : ∀ (a : 𝓞 E) (N : ℕ), (a : E) * star (a : E) = (N : E) →
      ∃ g : MvPowerSeries X (New.valRingCp p),
        MvPowerSeries.rescale (fun x ↦ New.ιₚ (New.Φ (τ x) (a : E))) f =
          f ^ N * (New.seriesToCp g).subst T) :
    (∃ g₀ : MvPowerSeries X (New.valRingCp p),
      MvPowerSeries.constantCoeff g₀ = 1 ∧
      f = (New.seriesToCp g₀).subst T) ∧
    ∀ (d M : ℕ), 1 ≤ M →
      New.JetModuleCriterion.jetFrameLattice (R := New.valRingCp p) d (f ^ M) hT0 =
        New.JetModuleCriterion.jetFrameLattice (R := New.valRingCp p) d f hT0 := by
  classical
  let S₀ : Finset (New.FinPlace E) :=
    Finset.univ.image fun x : X ↦ New.placeOfEmb (p := p) (New.ιₚ.comp (New.Φ (τ x)))
  have hS₀_sub : ∀ v ∈ S₀, v ∈ New.finPlacesAbove E p := by
    intro v hv
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hv
    exact (New.mem_finPlacesAbove_iff hp.out).2
      (New.natCast_mem_placeOfEmb (p := p) (New.ιₚ.comp (New.Φ (τ x))))
  have hS₀_disj : ∀ v ∈ S₀, star v ∉ S₀ := by
    intro v hv hstar
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hstar
    exact hτ_disj x y hy.symm
  obtain ⟨S_pos, hS₀_le, hS_sub, hS_cover, hS_disj⟩ :=
    exists_conjugateDisjoint_half_superset hsplit S₀ hS₀_sub hS₀_disj
  exact exists_integral_frame_unit_and_jetLattice_pow_eq_of_splitCM_similitudes S_pos hS_sub
    hS_cover hS_disj τ (fun x ↦ hS₀_le (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
    hf1 hT0 hTinv0 h_T_Tinv h_Tinv_T h_sim

end SplitCMNormSimilitudeLimit

/-! ## §11. Stage-independent uniform Gaussian rate & named cited-input reduction of `HasIntegralVacuum` -/

section UniformGaussianRateAndCitedInputs

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Stage- and `Aut(ℂ)`-independent conjugate-uniform Gaussian rate (`lead-c 21:11 UTC`,
`conjugate-mean-assembly.md` §3 eq. (3), `actual-conjugate-presentation-verification.md` §2 eq. (3)):**
`a_*(P) = π / (16 * [k : ℚ]² * |discr P.F| * √(max_{v : InfinitePlace k} ς_v(δ)))`.
Strictly positive, independent of stage `s` and `σ : ℂ ≃+* ℂ`, and satisfies
`a_*(P) ≤ π / √(max_v ς_v(δ)) ≤ π * Im (Φ τ (WeilData.j : P.E s))` at every stage `s` and place `τ`. -/
def uniformGaussianRate (P : Parameters k) : ℝ :=
  Real.pi /
    (16 * (Module.finrank ℚ k : ℝ) ^ 2 * ((NumberField.discr P.F).natAbs : ℝ) *
      Real.sqrt
        (Finset.univ.sup' Finset.univ_nonempty
          fun v : NumberField.InfinitePlace k ↦ (v.embedding (P.δ : k)).re))

/-- Positivity of `uniformGaussianRate P` for every totally real `k`. -/
lemma uniformGaussianRate_pos (P : Parameters k) : 0 < uniformGaussianRate P := by
  have hsup_pos :
      0 < Finset.univ.sup' Finset.univ_nonempty
        fun v : NumberField.InfinitePlace k ↦ (v.embedding (P.δ : k)).re := by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace k))
    exact (P.δ_totPos v₀.embedding).trans_le
      (Finset.le_sup' (fun v : NumberField.InfinitePlace k ↦ (v.embedding (P.δ : k)).re)
        (Finset.mem_univ v₀))
  have hd_pos : (0 : ℝ) < (Module.finrank ℚ k : ℝ) := Nat.cast_pos.2 Module.finrank_pos
  have hdisc_pos : (0 : ℝ) < ((NumberField.discr P.F).natAbs : ℝ) :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero P.F))
  exact div_pos Real.pi_pos (by positivity)

/-- **Unconditional per-place lower bound on `π · Im (Φ τ WeilData.j)` for EVERY stage `s`:**
`uniformGaussianRate P ≤ π * Im (Φ τ (WeilData.j : P.E s))`. -/
lemma uniformGaussianRate_le (P : Parameters k) (s : ℕ) (τ : NumberField.InfinitePlace (P.E s)) :
    uniformGaussianRate P ≤ Real.pi * (New.Φ τ (WeilData.j : P.E s)).im := by
  rw [P.phi_weilData_j τ, Complex.div_ofReal_im, Complex.I_im, mul_one_div]
  have hτ_pos : 0 < ((P.placeRow s τ).embedding (P.δ : k)).re :=
    P.δ_totPos (P.placeRow s τ).embedding
  have hle_sup : ((P.placeRow s τ).embedding (P.δ : k)).re ≤
      Finset.univ.sup' Finset.univ_nonempty
        fun v : NumberField.InfinitePlace k ↦ (v.embedding (P.δ : k)).re :=
    Finset.le_sup' (fun v : NumberField.InfinitePlace k ↦ (v.embedding (P.δ : k)).re)
      (Finset.mem_univ (P.placeRow s τ))
  have h_fac_ge : (1 : ℝ) ≤
      16 * (Module.finrank ℚ k : ℝ) ^ 2 * ((NumberField.discr P.F).natAbs : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Module.finrank ℚ k : ℝ) := Nat.one_le_cast.2 Module.finrank_pos
    have h2 : (1 : ℝ) ≤ ((NumberField.discr P.F).natAbs : ℝ) :=
      Nat.one_le_cast.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero P.F))
    nlinarith
  have h_denom_le : Real.sqrt ((P.placeRow s τ).embedding (P.δ : k)).re ≤
      16 * (Module.finrank ℚ k : ℝ) ^ 2 * ((NumberField.discr P.F).natAbs : ℝ) *
        Real.sqrt (Finset.univ.sup' Finset.univ_nonempty
          fun v : NumberField.InfinitePlace k ↦ (v.embedding (P.δ : k)).re) := by
    calc Real.sqrt ((P.placeRow s τ).embedding (P.δ : k)).re
        ≤ Real.sqrt (Finset.univ.sup' Finset.univ_nonempty
            fun v : NumberField.InfinitePlace k ↦ (v.embedding (P.δ : k)).re) :=
          Real.sqrt_le_sqrt hle_sup
      _ = 1 * Real.sqrt (Finset.univ.sup' Finset.univ_nonempty
            fun v : NumberField.InfinitePlace k ↦ (v.embedding (P.δ : k)).re) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h_fac_ge (Real.sqrt_nonneg _)
  exact div_le_div_of_nonneg_left Real.pi_pos.le (Real.sqrt_pos.2 hτ_pos) h_denom_le

/-- **Unconditional `L²`-to-torsion bound at the stage-independent `uniformGaussianRate P`:**
for every stage `s`, every `lam : ℂ` with `‖lam‖ ≤ exp h_L2`, and every finite adelic point `y`,
`‖lam * vacElem (finVec y)‖ ≤ exp (h_L2 + (g_s + 1/2) * log (1 / (1 - exp (-uniformGaussianRate P / 4))))`. -/
theorem norm_smul_vacElem_le_uniformGaussianRate (P : Parameters k) (s : ℕ)
    {lam : ℂ} {h_L2 : ℝ} (hlam : ‖lam‖ ≤ Real.exp h_L2) (y : Unit → 𝔸f (P.E s)) :
    ‖lam * (stdSpace (P.E s) Unit).vacElem (finVec y)‖ ≤
      Real.exp (h_L2 + ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
        Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))) :=
  norm_smul_vacElem_le_of_gaussianRate hlam (uniformGaussianRate_pos P)
    (uniformGaussianRate_le P s) y

/-- Explicit stage-independent Gaussian-shell slope constant `([k : ℚ] + 1) * log (1 / (1 - exp (-a_*(P)/4)))`. -/
def gaussianShellConst (P : Parameters k) : ℝ :=
  ((Module.finrank ℚ k : ℝ) + 1) *
    Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))

/-- For every totally real `k` and stage `s`, `Core.numInfPlaces (P.E s) ≤ [k : ℚ] * P.q₁ s`. -/
lemma numInfPlaces_E_le_finrank_mul_q₁ (P : Parameters k) (s : ℕ) :
    Core.numInfPlaces (P.E s) ≤ Module.finrank ℚ k * P.q₁ s := by
  have h_ab : Module.finrank (abelianSubfield k) k ≤ Module.finrank ℚ k := by
    have h_mul := Module.finrank_mul_finrank ℚ (abelianSubfield k) k
    have h_pos : 0 < Module.finrank ℚ (abelianSubfield k) := Module.finrank_pos
    nlinarith
  have h_q₁ : towerDeg s * P.q₀.totient ≤ P.q₁ s := by
    rw [Parameters.q₁, mul_comm]
    exact Nat.mul_le_mul_right _ P.q₀.totient_le
  rw [P.numInfPlaces_E s]
  exact Nat.mul_le_mul h_ab h_q₁

/-- The Gaussian shell term at stage `s` is unconditionally bounded by
`gaussianShellConst P * P.q₁ s ^ 2` for every totally real `k`. -/
lemma gaussianShell_le (P : Parameters k) (s : ℕ) :
    ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
        Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))) ≤
      gaussianShellConst P * (P.q₁ s : ℝ) ^ 2 := by
  have h_sub_pos : 0 < 1 - Real.exp (-uniformGaussianRate P / 4) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith [uniformGaussianRate_pos P]))
  have h_sub_lt : 1 - Real.exp (-uniformGaussianRate P / 4) < 1 :=
    sub_lt_self 1 (Real.exp_pos _)
  have h_log_nn : 0 ≤ Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))) :=
    Real.log_nonneg ((one_le_div h_sub_pos).2 h_sub_lt.le)
  have hq₁_ge : (1 : ℝ) ≤ (P.q₁ s : ℝ) := Nat.one_le_cast.2 (NeZero.pos (P.q₁ s))
  have hq₁_le_sq : (P.q₁ s : ℝ) ≤ (P.q₁ s : ℝ) ^ 2 := by nlinarith
  have hg_le : (Core.numInfPlaces (P.E s) : ℝ) ≤ (Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ) := by
    exact_mod_cast numInfPlaces_E_le_finrank_mul_q₁ P s
  have h_coef : (Core.numInfPlaces (P.E s) : ℝ) + 1 / 2 ≤
      ((Module.finrank ℚ k : ℝ) + 1) * (P.q₁ s : ℝ) ^ 2 := by
    have hk_nn : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
    nlinarith
  dsimp only [gaussianShellConst]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h_coef h_log_nn

/-- Unconditional 2-torsion nonvanishing on `(M : ERH.ThetaModel P s).F_vac` (why Field 5 of
`ERH.ThetaModel` needs only `p`-integrality and no 2-torsion nonvanishing hypothesis). -/
theorem exists_twoTorsion_F_vac_ne_zero {P : Parameters k} {s : ℕ} (M : ERH.ThetaModel P s) :
    ∃ γ₂ : Unit → P.E s, (2 : ℕ) • γ₂ ∈ idealLattice (P.E s) Unit ∧
      ratShift γ₂ M.F_vac 0 ≠ 0 :=
  exists_twoTorsion_smul_vacElem_ne_zero M.ha_ne

/-- **Valuation-preserving & primitivity-preserving structure-free discharge of the stage-`s`
`HasIntegralVacuum` witness for EVERY totally real `k`, directly from `ERH.ThetaModel` Field 5
(`torsion_readings`) + Pazuki/Moret–Bailly mean `L²` slope over ANY coefficient number field `K`:**
Outputs the balanced scalar `c = ι_K' η * a ≠ 0` (`η ∈ (𝓞 K')ˣ`, so `‖ιₚ (ι_K' η)‖ = 1` at EVERY
prime `p` and EVERY `[PadicPlace p]`) satisfying `p`-integrality, the uniform all-conjugate
archimedean bound `exp (C_vac * q₁^2)`, exact `p`-adic norm preservation
`‖ιₚ (c * V₁.vacElem (finVec x))‖ = ‖ιₚ (a * V₁.vacElem (finVec x))‖`, and direct unit-reading
primitivity transfer `(∃ γ, ‖ιₚ (ratShift γ F_vac 0)‖ = 1) → ∃ x, ‖ιₚ (c * V₁.vacElem (finVec x))‖ = 1`. -/
theorem exists_balanced_vacuumScale_preserving_norm_of_mean_L2 (P : Parameters k) (s : ℕ)
    (K : Type*) [Field K] [NumberField K] (ι_K : K →ₐ[ℚ] ℂ)
    {a : ℂ} (ha_ne : a ≠ 0)
    (h_torsion_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
      ‖ιₚ (ratShift γ (a • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ 1)
    {C_F h_F : ℝ} (h_F_le : h_F ≤ C_F * (P.q₁ s : ℝ) ^ 2)
    (h_L2 : NumberField.InfinitePlace K → ℝ)
    (h_slope :
      (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * h_L2 w) / Module.finrank ℚ K ≤
        h_F / 2 + (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi))
    (h_torsion_arch : ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
      ‖σ (ratShift γ (a • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤
        Real.exp (h_L2 (NumberField.InfinitePlace.mk (σ.toRingHom.comp ι_K.toRingHom)) +
          ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))))) :
    let C_vac : ℕ :=
      ⌈max C_F 0 / 2 + (Module.finrank ℚ k : ℝ) / 4 * Real.log (2 * Real.pi) +
        1 + gaussianShellConst P⌉₊
    ∃ c ≠ (0 : ℂ),
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
      (∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
        ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤
          Real.exp ((C_vac : ℝ) * (P.q₁ s : ℝ) ^ 2)) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ =
          ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        (∃ γ : Unit → P.E s,
          ‖ιₚ (ratShift γ (a • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ = 1) →
        ∃ x : Unit → 𝔸f (P.E s),
          ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ = 1) := by
  classical
  intro C_vac
  -- Embed `K` into `New.Ω` via `IsAlgClosed.lift` so `exists_balanced_thetaSection` applies.
  let emb : K →ₐ[ℚ] New.Ω := IsAlgClosed.lift
  let K_Ω : IntermediateField ℚ New.Ω := emb.fieldRange
  let eK : K ≃ₐ[ℚ] K_Ω := emb.equivFieldRange
  have : NumberField K_Ω :=
    { to_charZero := inferInstance
      to_finiteDimensional := eK.toLinearEquiv.finiteDimensional }
  let ι_Ω : K_Ω →ₐ[ℚ] ℂ := ι_K.comp eK.symm.toAlgHom
  let placeMap : NumberField.InfinitePlace K_Ω ≃ NumberField.InfinitePlace K :=
    { toFun w := NumberField.InfinitePlace.mk (w.embedding.comp eK.toAlgHom.toRingHom)
      invFun w := NumberField.InfinitePlace.mk (w.embedding.comp eK.symm.toAlgHom.toRingHom)
      left_inv w := by
        dsimp only
        rw [← w.mk_embedding]
        rcases NumberField.InfinitePlace.mk_eq_iff.1
            (NumberField.InfinitePlace.mk_embedding
              (NumberField.InfinitePlace.mk (w.embedding.comp eK.toAlgHom.toRingHom))) with h | h
        · rw [NumberField.InfinitePlace.mk_eq_iff]
          left
          ext x
          have hx := RingHom.congr_fun h (eK.symm x)
          simpa using hx
        · rw [NumberField.InfinitePlace.mk_eq_iff]
          right
          ext x
          have hx := RingHom.congr_fun h (eK.symm x)
          simpa [NumberField.ComplexEmbedding.conjugate] using hx
      right_inv w := by
        dsimp only
        rw [← w.mk_embedding]
        rcases NumberField.InfinitePlace.mk_eq_iff.1
            (NumberField.InfinitePlace.mk_embedding
              (NumberField.InfinitePlace.mk (w.embedding.comp eK.symm.toAlgHom.toRingHom))) with h | h
        · rw [NumberField.InfinitePlace.mk_eq_iff]
          left
          ext x
          have hx := RingHom.congr_fun h (eK x)
          simpa using hx
        · rw [NumberField.InfinitePlace.mk_eq_iff]
          right
          ext x
          have hx := RingHom.congr_fun h (eK x)
          simpa [NumberField.ComplexEmbedding.conjugate] using hx }
  have h_mult (w : NumberField.InfinitePlace K_Ω) : (placeMap w).mult = w.mult := by
    have h_isReal : (placeMap w).IsReal ↔ w.IsReal := by
      change (NumberField.InfinitePlace.mk (w.embedding.comp eK.toAlgHom.toRingHom)).IsReal ↔
        w.IsReal
      rw [NumberField.InfinitePlace.isReal_mk_iff, NumberField.ComplexEmbedding.isReal_iff,
        NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
      constructor
      · intro h
        ext x
        simpa [NumberField.ComplexEmbedding.conjugate] using RingHom.congr_fun h (eK.symm x)
      · intro h
        ext x
        simpa [NumberField.ComplexEmbedding.conjugate] using RingHom.congr_fun h (eK x)
    simp only [NumberField.InfinitePlace.mult, h_isReal]
  have h_finrank : Module.finrank ℚ K_Ω = Module.finrank ℚ K := eK.symm.toLinearEquiv.finrank_eq
  let h_Ω : NumberField.InfinitePlace K_Ω → ℝ := fun w ↦ h_L2 (placeMap w)
  have h_slope_Ω :
      (∑ w : NumberField.InfinitePlace K_Ω, (w.mult : ℝ) * h_Ω w) / Module.finrank ℚ K_Ω ≤
        h_F / 2 + (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi) := by
    have h_sum_eq :
        ∑ w : NumberField.InfinitePlace K_Ω, (w.mult : ℝ) * h_Ω w =
          ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * h_L2 w := by
      refine Fintype.sum_equiv placeMap _ _ fun w ↦ ?_
      simp [h_Ω, h_mult w]
    rw [h_sum_eq, h_finrank]
    exact h_slope
  have h_place_eq (σ : ℂ ≃+* ℂ) :
      placeMap (NumberField.InfinitePlace.mk (σ.toRingHom.comp ι_Ω.toRingHom)) =
        NumberField.InfinitePlace.mk (σ.toRingHom.comp ι_K.toRingHom) := by
    change NumberField.InfinitePlace.mk
        ((NumberField.InfinitePlace.mk (σ.toRingHom.comp ι_Ω.toRingHom)).embedding.comp
          eK.toAlgHom.toRingHom) =
      NumberField.InfinitePlace.mk (σ.toRingHom.comp ι_K.toRingHom)
    rcases NumberField.InfinitePlace.mk_eq_iff.1
        (NumberField.InfinitePlace.mk_embedding
          (NumberField.InfinitePlace.mk (σ.toRingHom.comp ι_Ω.toRingHom))) with h | h
    · rw [NumberField.InfinitePlace.mk_eq_iff]
      left
      ext x
      have hx := RingHom.congr_fun h (eK x)
      simpa [ι_Ω] using hx
    · rw [NumberField.InfinitePlace.mk_eq_iff]
      right
      ext x
      have hx := RingHom.congr_fun h (eK x)
      simpa [ι_Ω, NumberField.ComplexEmbedding.conjugate] using hx
  have h_F_ne : a • entireTheta (stdSpace (P.E s) Unit).vacElem ≠ 0 :=
    smul_ne_zero ha_ne (stdSpace (P.E s) Unit).entireTheta_vacElem_ne_zero
  have h_F_theta : IsThetaFunction (idealLattice (P.E s) Unit)
      (a • entireTheta (stdSpace (P.E s) Unit).vacElem) :=
    (stdSpace (P.E s) Unit).isThetaFunction_iff.2 ⟨a, rfl⟩
  have h_cubical : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
      ∃ (N : ℕ) (ζ b : ℂ), N ≠ 0 ∧ ‖ιₚ ζ‖ = 1 ∧ ‖ιₚ b‖ ≤ 1 ∧
        (ratShift γ (a • entireTheta (stdSpace (P.E s) Unit).vacElem) 0) ^ (N ^ 2) = ζ * b :=
    fun p _ _ γ ↦ ⟨1, 1, ratShift γ (a • entireTheta (stdSpace (P.E s) Unit).vacElem) 0,
      one_ne_zero, by simp, h_torsion_int p γ, by simp⟩
  have h_torsion_Ω (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s) :
      ‖σ (ratShift γ (a • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤
        Real.exp (h_Ω (NumberField.InfinitePlace.mk (σ.toRingHom.comp ι_Ω.toRingHom)) +
          ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))) := by
    simpa only [h_Ω, h_place_eq σ] using h_torsion_arch σ γ
  -- Budget bound via `gaussianShell_le` and `h_F_le`.
  have hq₁_ge : (1 : ℝ) ≤ (P.q₁ s : ℝ) := Nat.one_le_cast.2 (NeZero.pos (P.q₁ s))
  have hq₁_sq_ge : (1 : ℝ) ≤ (P.q₁ s : ℝ) ^ 2 := by nlinarith
  have hq₁_le_sq : (P.q₁ s : ℝ) ≤ (P.q₁ s : ℝ) ^ 2 := by nlinarith
  have h_log2pi_nn : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.pi_gt_three])
  have h_hF_le : h_F / 2 ≤ (max C_F 0 / 2) * (P.q₁ s : ℝ) ^ 2 := by
    have h2 : C_F * (P.q₁ s : ℝ) ^ 2 ≤ max C_F 0 * (P.q₁ s : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    linarith
  have h_2pi_le :
      (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi) ≤
        ((Module.finrank ℚ k : ℝ) / 4 * Real.log (2 * Real.pi)) * (P.q₁ s : ℝ) ^ 2 := by
    have hg_le : (Core.numInfPlaces (P.E s) : ℝ) ≤ (Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ) := by
      exact_mod_cast numInfPlaces_E_le_finrank_mul_q₁ P s
    have h_step : (Core.numInfPlaces (P.E s) : ℝ) ≤ (Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ) ^ 2 := by
      have hk_nn : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      nlinarith
    have h_div : (Core.numInfPlaces (P.E s) : ℝ) / 4 ≤
        (Module.finrank ℚ k : ℝ) / 4 * (P.q₁ s : ℝ) ^ 2 := by linarith
    have h_mul := mul_le_mul_of_nonneg_right h_div h_log2pi_nn
    linarith
  have h_shell := gaussianShell_le P s
  have h_ceil :
      max C_F 0 / 2 + (Module.finrank ℚ k : ℝ) / 4 * Real.log (2 * Real.pi) +
          1 + gaussianShellConst P ≤ (C_vac : ℝ) :=
    Nat.le_ceil _
  have h_budget :
      h_F / 2 + (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi) + 1 +
          ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))) ≤
        (C_vac : ℝ) * (P.q₁ s : ℝ) ^ 2 := by
    have h_sum_le :
        h_F / 2 + (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi) + 1 +
            ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
              Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))) ≤
          (max C_F 0 / 2 + (Module.finrank ℚ k : ℝ) / 4 * Real.log (2 * Real.pi) +
            1 + gaussianShellConst P) * (P.q₁ s : ℝ) ^ 2 := by
      nlinarith
    exact h_sum_le.trans (mul_le_mul_of_nonneg_right h_ceil (sq_nonneg _))
  obtain ⟨K', hNF', _, ι_K', η, -, _, _, hF'_int, hF'_norm, hF'_arch⟩ :=
    exists_balanced_thetaSection P s C_vac K_Ω ι_Ω h_F_ne h_F_theta h_cubical
      h_Ω zero_lt_one h_slope_Ω h_torsion_Ω h_budget
  let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  let c_η : ℂ := ι_K' ((η : 𝓞 K') : K')
  have hc_η_ne : c_η ≠ 0 := (map_ne_zero ι_K').2 (by exact_mod_cast η.ne_zero)
  have hη_padic (p : ℕ) [Fact p.Prime] [PadicPlace p] : ‖ιₚ c_η‖ = 1 :=
    norm_padic_unit_eq_one ι_K'.toRingHom p η
  let c : ℂ := c_η * a
  have hc_ne : c ≠ 0 := mul_ne_zero hc_η_ne ha_ne
  have h_mem : c • V₁.vacElem ∈ V₁.finitePart := V₁.finitePart.smul_mem c V₁.vacElem_mem_finitePart
  have h_et : entireTheta (c • V₁.vacElem) = c_η • (a • entireTheta V₁.vacElem) := by
    rw [← entireThetaHom_apply, map_smul, entireThetaHom_apply, mul_smul]
  have h_range_eq : Set.range (fun x : Unit → 𝔸f (P.E s) ↦ c * V₁.vacElem (finVec x)) =
      Set.range (fun γ : Unit → P.E s ↦ ratShift γ (c_η • (a • entireTheta V₁.vacElem)) 0) := by
    simpa only [h_et, Space.smul_apply] using
      V₁.range_apply_finVec_eq_range_ratShift_entireTheta h_mem
  refine ⟨c, hc_ne, fun p _ _ x ↦ ?_, fun σ x ↦ ?_, fun p _ _ x ↦ ?_, fun p _ _ ⟨γ, hγ⟩ ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := h_range_eq.subset ⟨x, rfl⟩
    dsimp only at hγ
    change ‖ιₚ (c * V₁.vacElem (finVec x))‖ ≤ 1
    rw [← hγ]
    exact hF'_int p γ
  · obtain ⟨γ, hγ⟩ := h_range_eq.subset ⟨x, rfl⟩
    dsimp only at hγ
    change ‖σ (c * V₁.vacElem (finVec x))‖ ≤ Real.exp ((C_vac : ℝ) * (P.q₁ s : ℝ) ^ 2)
    rw [← hγ]
    exact hF'_arch σ γ
  · change ‖ιₚ ((c_η * a) * V₁.vacElem (finVec x))‖ = ‖ιₚ (a * V₁.vacElem (finVec x))‖
    rw [mul_assoc, map_mul, norm_mul, hη_padic p, one_mul]
  · obtain ⟨x, hx⟩ := h_range_eq.symm.subset ⟨γ, rfl⟩
    dsimp only at hx
    refine ⟨x, ?_⟩
    change ‖ιₚ (c * V₁.vacElem (finVec x))‖ = 1
    rw [hx, hF'_norm p γ, hγ]

/-- **Structure-free discharge of the stage-`s` `HasIntegralVacuum` witness for EVERY totally real
`k`, directly from `ERH.ThetaModel` Field 5 (`torsion_readings`) + Pazuki/Moret–Bailly mean `L²`
slope over ANY coefficient number field `K` (including `K : IntermediateField ℚ ℂ`):**
Projection of `exists_balanced_vacuumScale_preserving_norm_of_mean_L2` onto the two current
`HasIntegralVacuum` clauses. -/
theorem exists_balanced_vacuumScale_of_mean_L2 (P : Parameters k) (s : ℕ)
    (K : Type*) [Field K] [NumberField K] (ι_K : K →ₐ[ℚ] ℂ)
    {a : ℂ} (ha_ne : a ≠ 0)
    (h_torsion_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
      ‖ιₚ (ratShift γ (a • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ 1)
    {C_F h_F : ℝ} (h_F_le : h_F ≤ C_F * (P.q₁ s : ℝ) ^ 2)
    (h_L2 : NumberField.InfinitePlace K → ℝ)
    (h_slope :
      (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * h_L2 w) / Module.finrank ℚ K ≤
        h_F / 2 + (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi))
    (h_torsion_arch : ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
      ‖σ (ratShift γ (a • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤
        Real.exp (h_L2 (NumberField.InfinitePlace.mk (σ.toRingHom.comp ι_K.toRingHom)) +
          ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))))) :
    let C_vac : ℕ :=
      ⌈max C_F 0 / 2 + (Module.finrank ℚ k : ℝ) / 4 * Real.log (2 * Real.pi) +
        1 + gaussianShellConst P⌉₊
    ∃ c ≠ (0 : ℂ),
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
      ∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
        ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤
          Real.exp ((C_vac : ℝ) * (P.q₁ s : ℝ) ^ 2) := by
  obtain ⟨c, hc_ne, h_int, h_arch, -, -⟩ :=
    exists_balanced_vacuumScale_preserving_norm_of_mean_L2 P s K ι_K ha_ne h_torsion_int h_F_le
      h_L2 h_slope h_torsion_arch
  exact ⟨c, hc_ne, h_int, h_arch⟩

/-- **Direct consumer of `ERH.ThetaModel` Field 5 + Pazuki/Moret–Bailly mean `L²` slope +
quadratic Faltings height `h_F s ≤ C_F * q₁(s)²` (e.g. Colmez-free Steinitz finiteness):**
produces the exact `New.Parameters.HasIntegralVacuum` witness across all stages `s` with explicit
constant `C_vac = ⌈max C_F 0 / 2 + [k : ℚ] / 4 * log (2π) + 1 + gaussianShellConst P⌉₊`,
preserving EVERY `p`-adic valuation and threading unit-reading primitivity identically via
`norm_padic_unit_eq_one`. -/
theorem exists_vacuumScale_of_thetaModel_and_mean_L2 {P : Parameters k}
    (M : ∀ s : ℕ, ERH.ThetaModel P s) {C_F : ℝ} (h_F : ℕ → ℝ)
    (h_F_le : ∀ s, h_F s ≤ C_F * (P.q₁ s : ℝ) ^ 2)
    (h_L2 : ∀ s, NumberField.InfinitePlace (M s).K → ℝ)
    (h_slope : ∀ s,
      (∑ w : NumberField.InfinitePlace (M s).K, (w.mult : ℝ) * h_L2 s w) /
          Module.finrank ℚ (M s).K ≤
        h_F s / 2 + (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi))
    (h_torsion : ∀ (s : ℕ) (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
      ‖σ (ratShift γ (M s).F_vac 0)‖ ≤
        Real.exp (h_L2 s (NumberField.InfinitePlace.mk (σ.toRingHom.comp (M s).K.val.toRingHom)) +
          ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))))) :
    let C_vac : ℕ :=
      ⌈max C_F 0 / 2 + (Module.finrank ℚ k : ℝ) / 4 * Real.log (2 * Real.pi) +
        1 + gaussianShellConst P⌉₊
    ∀ s : ℕ, ∃ c ≠ (0 : ℂ),
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
      (∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
        ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤
          Real.exp ((C_vac : ℝ) * (P.q₁ s : ℝ) ^ 2)) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ =
          ‖ιₚ ((M s).a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        (∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (M s).F_vac 0)‖ = 1) →
        ∃ x : Unit → 𝔸f (P.E s),
          ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ = 1) :=
  fun s ↦ exists_balanced_vacuumScale_preserving_norm_of_mean_L2 P s (M s).K (M s).K.val (M s).ha_ne
    (M s).torsion_readings (h_F_le s) (h_L2 s) (h_slope s) (h_torsion s)

end UniformGaussianRateAndCitedInputs

/-! ## §12. Concrete `ThetaDictionary` Appell–Humbert norm-similitude power law & obstructions (`integral-similitude-addendum.md` §§2, 4–6; consolidated from `VacuumSimilitude.lean` & `IntegralSimilitude.lean`) -/

section AppellHumbertSimilitude

section MultiplierPowerLaw

variable {E n : Type} [Field E] [CMType E] [WeilData E]

/-- **Rational-vector finite semicharacter power law (`integral-similitude-addendum.md` §§2, 4):**
for any `a : E` with `a * star a = (N : E)` and any `γ : n → E`,
`stdLattice.semichar (finiteImage (a • γ)) = stdLattice.semichar (finiteImage γ) ^ N`
(direct specialisation of `New.stdLattice.semichar_smul_of_star_mul_eq_natCast`). -/
theorem semichar_finiteImage_smul_eq_pow [Fintype n] {a : E} {N : ℕ}
    (hN : a * star a = (N : E)) (γ : n → E) :
    stdLattice.semichar (finiteImage (a • γ)) = stdLattice.semichar (finiteImage γ) ^ N := by
  have h_fin : finiteImage (a • γ) = (algebraMap E (𝔸f E) a) • finiteImage γ := by
    rw [map_smul, ← algebraMap_smul (𝔸f E)]
  have hN_adele : star (algebraMap E (𝔸f E) a) * algebraMap E (𝔸f E) a = (N : 𝔸f E) := by
    rw [star_algebraMap_finAdele, ← map_mul, mul_comm, hN, map_natCast]
  rw [h_fin]
  exact stdLattice.semichar_smul_of_star_mul_eq_natCast hN_adele (finiteImage γ)

omit [WeilData E] in
/-- Diagonal CM action `z ↦ (w, i) ↦ Φ w a * z (w, i)` of `a : E` on `ℂ^(Φ × n)`. -/
def cmDiag [Fintype n] (a : E) :
    (NumberField.InfinitePlace E × n → ℂ) →L[ℂ] (NumberField.InfinitePlace E × n → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun z x := Φ x.1 a * z x
      map_add' z₁ z₂ := funext fun x ↦ mul_add _ _ _
      map_smul' c z := funext fun x ↦ by simp [mul_left_comm] }

omit [WeilData E] in
@[simp]
lemma cmDiag_apply [Fintype n] (a : E) (z : NumberField.InfinitePlace E × n → ℂ)
    (x : NumberField.InfinitePlace E × n) :
    cmDiag a z x = Φ x.1 a * z x := rfl

lemma cmDiag_realImage [Fintype n] (a : E) (γ : n → E) :
    cmDiag a (realImage γ) = realImage (a • γ) := by
  ext x
  simp only [cmDiag_apply, realImage_apply, Pi.smul_apply, smul_eq_mul, map_mul, mul_div_assoc]

omit [WeilData E] in
/-- **Hermitian and Gaussian metric scaling under a CM norm similitude (`integral-similitude-addendum.md`
§2 eq. (C) and Gaussian metric cancellation line 80):**
if `a * star a = (N : E)`, then `fockForm (cmDiag a u) (cmDiag a z) = N * fockForm u z`. -/
theorem fockForm_cmDiag_eq_mul [Fintype n] {a : E} {N : ℕ} (hN : a * star a = (N : E))
    (u z : NumberField.InfinitePlace E × n → ℂ) :
    fockForm (NumberField.InfinitePlace E × n) (cmDiag a u) (cmDiag a z) =
      (N : ℂ) * fockForm (NumberField.InfinitePlace E × n) u z := by
  simp only [fockForm_apply, dotProduct, Pi.star_apply, cmDiag_apply, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h_norm : star (Φ x.1 a) * Φ x.1 a = (N : ℂ) := by
    have h1 : Φ x.1 (star a * a) = (N : ℂ) := by rw [mul_comm, hN, map_natCast]
    simpa [map_mul, map_star_complex] using h1
  calc star (Φ x.1 a) * star (u x) * (Φ x.1 a * z x)
      = (star (Φ x.1 a) * Φ x.1 a) * (star (u x) * z x) := by ring
    _ = (N : ℂ) * (star (u x) * z x) := by rw [h_norm]

/-- The native Appell–Humbert multiplier
`j(γ, z) = semichar (finiteImage γ)⁻¹ * exp (H(γ, z) + H(γ, γ) / 2)` of `ThetaDictionary.signedShift`
on `ℂ^(Φ × n)` (`integral-similitude-addendum.md` §1 eq. (A)). -/
def ahMultiplier [Fintype n] (γ : n → E) (z : NumberField.InfinitePlace E × n → ℂ) : ℂ :=
  (stdLattice.semichar (finiteImage γ))⁻¹ *
    Complex.exp (fockForm (NumberField.InfinitePlace E × n) (realImage γ) z +
      fockForm (NumberField.InfinitePlace E × n) (realImage γ) (realImage γ) / 2)

/-- **Exact Appell–Humbert multiplier power law (`integral-similitude-addendum.md` §2 eq. (C)):**
for every `a : E` with `a * star a = (N : E)`, every `γ : n → E`, and every `z : ℂ^(Φ × n)`,
`ahMultiplier (a • γ) (cmDiag a z) = (ahMultiplier γ z) ^ N` (exact including signs, constant-one
lift on the universal cover, zero `a ≡ 1 [MOD 2]` or separability hypothesis). -/
theorem ahMultiplier_smul_cmDiag_eq_pow [Fintype n] {a : E} {N : ℕ}
    (hN : a * star a = (N : E)) (γ : n → E) (z : NumberField.InfinitePlace E × n → ℂ) :
    ahMultiplier (a • γ) (cmDiag a z) = ahMultiplier γ z ^ N := by
  simp only [ahMultiplier, mul_pow, inv_pow, ← Complex.exp_nat_mul]
  rw [semichar_finiteImage_smul_eq_pow hN γ, ← cmDiag_realImage a γ,
    fockForm_cmDiag_eq_mul hN (realImage γ) z,
    fockForm_cmDiag_eq_mul hN (realImage γ) (realImage γ)]
  congr 2
  ring

private lemma mul_exp_neg_eq_iff (s t a b : ℂ) (hs : s ≠ 0) :
    s * (Complex.exp (-t) * a) = b ↔ a = s⁻¹ * Complex.exp t * b := by
  constructor
  · intro h
    calc a = s⁻¹ * Complex.exp t * (s * (Complex.exp (-t) * a)) := by
          have h1 : s⁻¹ * Complex.exp t * (s * (Complex.exp (-t) * a)) =
              (s⁻¹ * s) * (Complex.exp t * Complex.exp (-t)) * a := by ring
          rw [h1, inv_mul_cancel₀ hs, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
            one_mul, one_mul]
      _ = s⁻¹ * Complex.exp t * b := by rw [h]
  · intro h
    rw [h]
    have h1 : s * (Complex.exp (-t) * (s⁻¹ * Complex.exp t * b)) =
        (s * s⁻¹) * (Complex.exp (-t) * Complex.exp t) * b := by ring
    rw [h1, mul_inv_cancel₀ hs, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_mul, one_mul]

/-- `IsThetaFunction Y F` is equivalent to `Differentiable ℂ F` together with the Appell–Humbert
functional equation `F (z + realImage γ) = ahMultiplier γ z * F z` for every `γ ∈ Y`. -/
theorem isThetaFunction_iff_ahMultiplier [Fintype n]
    {Y : AddSubgroup (n → E)} {F : (NumberField.InfinitePlace E × n → ℂ) → ℂ} :
    IsThetaFunction Y F ↔
      Differentiable ℂ F ∧
        ∀ γ ∈ Y, ∀ z : NumberField.InfinitePlace E × n → ℂ,
          F (z + realImage γ) = ahMultiplier γ z * F z := by
  have h_pt (γ : n → E) (z : NumberField.InfinitePlace E × n → ℂ) :
      signedShift γ F z = F z ↔ F (z + realImage γ) = ahMultiplier γ z * F z := by
    have h_lhs : signedShift γ F z = stdLattice.semichar (finiteImage γ) *
        (Complex.exp (-(fockForm (NumberField.InfinitePlace E × n) (realImage γ) z +
          fockForm (NumberField.InfinitePlace E × n) (realImage γ) (realImage γ) / 2)) *
          F (z + realImage γ)) := by
      rw [signedShift_apply, Pi.smul_apply, smul_eq_mul, ratShift, thetaShift_apply_apply]
    rw [h_lhs, ahMultiplier]
    exact mul_exp_neg_eq_iff (stdLattice.semichar (finiteImage γ))
      (fockForm (NumberField.InfinitePlace E × n) (realImage γ) z +
        fockForm (NumberField.InfinitePlace E × n) (realImage γ) (realImage γ) / 2)
      (F (z + realImage γ)) (F z) (semichar_ne_zero _)
  constructor
  · intro hF
    exact ⟨hF.differentiable, fun γ hγ z ↦ (h_pt γ z).1 (congrFun (hF.signedShift_eq γ hγ) z)⟩
  · rintro ⟨hdiff, h_ah⟩
    exact ⟨hdiff, fun γ hγ ↦ funext fun z ↦ (h_pt γ z).2 (h_ah γ hγ z)⟩

/-- **Generic analytic pullback identity (`integral-similitude-addendum.md` §2 eqs. (B)–(C)):**
for any function `f` transforming by `ahMultiplier` on `idealLattice E n` and any integral norm
similitude `a : 𝓞 E` with `(a : E) * star (a : E) = (N : E)`, `f (cmDiag a z)` and `f z ^ N` share
the exact multiplier `(ahMultiplier γ z) ^ N`, their quotient is strictly `idealLattice E n`-periodic,
and the Hermitian/Gaussian metric factor `exp (-H(z, z) / 2)` cancels identically. -/
theorem isPeriodic_div_pow_of_normSimilitude [Fintype n] {a : 𝓞 E} {N : ℕ}
    (hN : (a : E) * star (a : E) = (N : E))
    {f : (NumberField.InfinitePlace E × n → ℂ) → ℂ}
    (hf : ∀ γ ∈ idealLattice E n, ∀ z : NumberField.InfinitePlace E × n → ℂ,
      f (z + realImage γ) = ahMultiplier γ z * f z) :
    (∀ γ ∈ idealLattice E n, ∀ z : NumberField.InfinitePlace E × n → ℂ,
      f (cmDiag (a : E) (z + realImage γ)) = ahMultiplier γ z ^ N * f (cmDiag (a : E) z)) ∧
    (∀ γ ∈ idealLattice E n, ∀ z : NumberField.InfinitePlace E × n → ℂ,
      f (cmDiag (a : E) (z + realImage γ)) / f (z + realImage γ) ^ N =
        f (cmDiag (a : E) z) / f z ^ N) ∧
    (∀ z : NumberField.InfinitePlace E × n → ℂ,
      (Complex.exp (-fockForm (NumberField.InfinitePlace E × n)
            (cmDiag (a : E) z) (cmDiag (a : E) z) / 2) *
          f (cmDiag (a : E) z)) /
        (Complex.exp (-fockForm (NumberField.InfinitePlace E × n) z z / 2) * f z) ^ N =
        f (cmDiag (a : E) z) / f z ^ N) := by
  have ha_mem : algebraMap E (𝔸f E) (a : E) ∈ Ô E := algebraMap_mem_Ô.2 a.2
  have h_pull (γ : n → E) (hγ : γ ∈ idealLattice E n) (z : NumberField.InfinitePlace E × n → ℂ) :
      f (cmDiag (a : E) (z + realImage γ)) = ahMultiplier γ z ^ N * f (cmDiag (a : E) z) := by
    have haγ : (a : E) • γ ∈ idealLattice E n := smul_mem_idealLattice ha_mem hγ
    rw [map_add, cmDiag_realImage, hf ((a : E) • γ) haγ (cmDiag (a : E) z),
      ahMultiplier_smul_cmDiag_eq_pow hN γ z]
  refine ⟨h_pull, fun γ hγ z ↦ ?_, fun z ↦ ?_⟩
  · rw [h_pull γ hγ z, hf γ hγ z, mul_pow]
    have h_ah_ne : ahMultiplier γ z ≠ 0 :=
      mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _)
    exact mul_div_mul_left _ _ (pow_ne_zero N h_ah_ne)
  · rw [fockForm_cmDiag_eq_mul hN z z, mul_pow, ← Complex.exp_nat_mul]
    have h_exp_eq : Complex.exp (-((N : ℂ) * fockForm (NumberField.InfinitePlace E × n) z z) / 2) =
        Complex.exp ((N : ℕ) * (-fockForm (NumberField.InfinitePlace E × n) z z / 2)) := by
      congr 1; ring
    rw [h_exp_eq]
    exact mul_div_mul_left _ _ (Complex.exp_ne_zero _)

/-- Every rational vector `γ : n → E` has a nonzero natural multiple in `idealLattice E n`
(i.e. every rational point is a torsion point of `ℂ^(Φ × n) / realLattice E n`). -/
theorem exists_nat_pos_smul_mem_idealLattice [Finite n] (γ : n → E) :
    ∃ N : ℕ, N ≠ 0 ∧ (N : E) • γ ∈ idealLattice E n := by
  obtain ⟨N, hN, hN_mem⟩ := New.exists_forall_mul_mem_Ô (New.finiteImage γ)
  refine ⟨N, hN, ?_⟩
  rw [New.mem_idealLattice, map_smul, ← algebraMap_smul (𝔸f E)]
  intro i
  simpa [Pi.smul_apply, smul_eq_mul] using hN_mem i

/-- **Exact rigidified `[a]^* L ≅ L^{⊗ N}` torsion-power identity (`integral-similitude-addendum.md`
§§2–4 & `theta-dictionary.md` §3.4 D3(iii), ZERO theta-null division):**
For any CM norm similitude `a : E` with `a * star a = (N : E)`, any `γ : n → E`, and ANY function
`F : (InfinitePlace E × n → ℂ) → ℂ` (without assuming `F 0 ≠ 0`),
`(ratShift γ F 0) ^ N = (semichar (finiteImage (a • γ)))⁻¹ * (F (realImage γ) ^ N / ahMultiplier (a • γ) 0)`.
Identifies `(ratShift γ F 0) ^ N` up to a root of unity with the exact rigidified `[a]^* L ≅ L^{⊗ N}`
evaluation of `F ^ N` at `γ`. -/
theorem ratShift_zero_pow_eq_semichar_inv_mul_div_ahMultiplier [Fintype n] {a : E} {N : ℕ}
    (hN : a * star a = (N : E)) (F : (NumberField.InfinitePlace E × n → ℂ) → ℂ) (γ : n → E) :
    (ratShift γ F 0) ^ N =
      (stdLattice.semichar (finiteImage (a • γ)))⁻¹ *
        (F (realImage γ) ^ N / ahMultiplier (a • γ) 0) := by
  have h_fock :
      fockForm (NumberField.InfinitePlace E × n) (realImage (a • γ)) (realImage (a • γ)) =
        (N : ℂ) * fockForm (NumberField.InfinitePlace E × n) (realImage γ) (realImage γ) := by
    rw [← cmDiag_realImage a γ]
    exact fockForm_cmDiag_eq_mul hN (realImage γ) (realImage γ)
  have h_rs : ratShift γ F 0 =
      Complex.exp (-(fockForm (NumberField.InfinitePlace E × n) (realImage γ) (realImage γ) / 2)) *
        F (realImage γ) := by
    simp [ratShift, RealComplexForm.thetaShift_apply]
  have h_ah0 : ahMultiplier (a • γ) 0 =
      (stdLattice.semichar (finiteImage (a • γ)))⁻¹ *
        Complex.exp (fockForm (NumberField.InfinitePlace E × n) (realImage (a • γ))
          (realImage (a • γ)) / 2) := by
    simp [ahMultiplier]
  have h_semi_ne : stdLattice.semichar (finiteImage (a • γ)) ≠ 0 := by
    intro h0
    have hnorm := (stdLattice.isOfFinOrder_semichar (finiteImage (a • γ))).norm_eq_one
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  rw [h_rs, mul_pow, ← Complex.exp_nat_mul, h_ah0, h_fock]
  have h_exp :
      Complex.exp ((N : ℂ) * -(fockForm (NumberField.InfinitePlace E × n) (realImage γ)
          (realImage γ) / 2)) =
        (Complex.exp ((N : ℂ) * fockForm (NumberField.InfinitePlace E × n) (realImage γ)
          (realImage γ) / 2))⁻¹ := by
    rw [← Complex.exp_neg]
    congr 1
    ring
  rw [h_exp]
  field_simp [h_semi_ne]

/-- **Field 5 torsion-reading integrality directly from rigidified `[a]^* L ≅ L^{⊗ N}` evaluation at
EVERY prime `p` (including `p ∣ N`; `theta-dictionary.md` §3.4 D3(iii)):**
If `a * star a = (N : E)` (`N ≠ 0`) and `‖ιₚ (F (realImage γ) ^ N / ahMultiplier (a • γ) 0)‖ ≤ 1`,
then `‖ιₚ (ratShift γ F 0)‖ ≤ 1`. -/
theorem norm_ratShift_zero_le_one_of_similitude_ahMultiplier_le_one [Fintype n] {p : ℕ}
    [Fact p.Prime] [PadicPlace p] {a : E} {N : ℕ} (hN_ne : N ≠ 0) (hN : a * star a = (N : E))
    {F : (NumberField.InfinitePlace E × n → ℂ) → ℂ} {γ : n → E}
    (h_eval : ‖ιₚ (F (realImage γ) ^ N / ahMultiplier (a • γ) 0)‖ ≤ 1) :
    ‖ιₚ (ratShift γ F 0)‖ ≤ 1 := by
  have h1 : ‖ιₚ (stdLattice.semichar (finiteImage (a • γ)))‖ = 1 :=
    ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder
      (stdLattice.isOfFinOrder_semichar (finiteImage (a • γ)))).norm_eq_one
  have hζ : ‖ιₚ ((stdLattice.semichar (finiteImage (a • γ)))⁻¹)‖ = 1 := by
    rw [map_inv₀, norm_inv, h1, inv_one]
  exact norm_le_one_of_pow_eq_unit_mul hN_ne hζ h_eval
    (ratShift_zero_pow_eq_semichar_inv_mul_div_ahMultiplier hN F γ)

end MultiplierPowerLaw

open scoped Pointwise in
/-- **Unified integral-frame module invariance (`integral-similitude-addendum.md` §5 display (11) &
`physical-column-gauge-covariance.md` §5):**
multiplying a formal frame `f` by a unit `w` preserves `((w * f) ^ M) • A = (f ^ M) • A`, and when
`f` itself is a unit (as at split level primes via
`exists_integral_frame_unit_and_jetLattice_pow_eq_of_isSplit`),
`((w * f) ^ M) • A = (f ^ M) • A = f • A = A`. -/
theorem pow_smul_eq_of_isUnit {σ R M_mod : Type*} [CommRing R] [AddCommGroup M_mod]
    [Module (MvPowerSeries σ R) M_mod] (A : Submodule (MvPowerSeries σ R) M_mod)
    {f w : MvPowerSeries σ R} (hw : IsUnit w) (M : ℕ) :
    ((w * f) ^ M) • A = (f ^ M) • A ∧
      (IsUnit f → ((w * f) ^ M) • A = A ∧ (f ^ M) • A = f • A) := by
  have h_unit_smul {u : MvPowerSeries σ R} (hu : IsUnit u)
      (B : Submodule (MvPowerSeries σ R) M_mod) : u • B = B := by
    obtain ⟨u', rfl⟩ := hu
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact B.smul_mem _ hy
    · intro hx
      refine ⟨u'⁻¹.val • x, B.smul_mem _ hx, ?_⟩
      change u'.val • (u'⁻¹.val • x) = x
      rw [smul_smul, u'.mul_inv, one_smul]
  have h1 : ((w * f) ^ M) • A = (f ^ M) • A := by
    rw [mul_pow, mul_smul, h_unit_smul (hw.pow M)]
  refine ⟨h1, fun hf ↦ ?_⟩
  rw [h1, h_unit_smul (hf.pow M), h_unit_smul hf]
  exact ⟨rfl, rfl⟩

/-- **Negative control: nonintegral quadratic analytic regauging**
(`physical-column-gauge-covariance.md` §5 line 125):
for any prime `p` and `1 ≤ A`, `exp(p^(-A) z^2)` has degree-2 coefficient of `p`-adic norm
`p ^ A > 1`, so nonintegral quadratic regauging breaks `valRingCp p[[z]]`. -/
theorem norm_coeff_two_expSubst_quadratic_gt_one {p : ℕ} [Fact p.Prime] {A : ℕ} (hA : 1 ≤ A) :
    let q : MvPowerSeries Unit ℂ_[p] := ((p : ℂ_[p])⁻¹ ^ A) • (MvPowerSeries.X () ^ 2)
    MvPowerSeries.coeff (Finsupp.single () 2) (New.expSubst q) = (p : ℂ_[p])⁻¹ ^ A ∧
      ‖MvPowerSeries.coeff (Finsupp.single () 2) (New.expSubst q)‖ = (p : ℝ) ^ A ∧
      1 < ‖MvPowerSeries.coeff (Finsupp.single () 2) (New.expSubst q)‖ := by
  intro q
  have hq0 : MvPowerSeries.constantCoeff q = 0 := by simp [q]
  have h_coeff : MvPowerSeries.coeff (Finsupp.single () 2) (New.expSubst q) = (p : ℂ_[p])⁻¹ ^ A := by
    rw [New.expSubst, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hq0)]
    have h_pow_coeff (n : ℕ) :
        MvPowerSeries.coeff (Finsupp.single () 2) (q ^ n) =
          if n = 1 then (p : ℂ_[p])⁻¹ ^ A else 0 := by
      have hq_pow : q ^ n = (((p : ℂ_[p])⁻¹ ^ A) ^ n) • (MvPowerSeries.X () ^ (2 * n)) := by
        rw [smul_pow, ← pow_mul, ← pow_mul]
      have hX_pow : (MvPowerSeries.X () : MvPowerSeries Unit ℂ_[p]) ^ (2 * n) =
          MvPowerSeries.monomial (Finsupp.single () (2 * n)) 1 := by
        rw [MvPowerSeries.X, MvPowerSeries.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
          mul_one]
      rw [hq_pow, hX_pow, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial]
      split_ifs with h1 h2 h2
      · subst h2; simp
      · exfalso
        have h_eq := Finsupp.ext_iff.1 h1 ()
        simp at h_eq
        omega
      · exfalso
        subst h2
        exact h1 (by simp)
      · simp
    rw [finsum_eq_single _ 1]
    · have h1 := h_pow_coeff 1
      simp only [↓reduceIte] at h1
      rw [PowerSeries.coeff_exp, Nat.factorial_one, h1]
      simp
    · intro n hn
      simp [h_pow_coeff, hn]
  have h_norm : ‖MvPowerSeries.coeff (Finsupp.single () 2) (New.expSubst q)‖ = (p : ℝ) ^ A := by
    rw [h_coeff, norm_pow, norm_inv, norm_p_eq_inv, inv_inv]
  have h_gt : (1 : ℝ) < (p : ℝ) ^ A := by
    have hp_gt : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
    exact one_lt_pow₀ hp_gt (by omega)
  exact ⟨h_coeff, h_norm, h_norm ▸ h_gt⟩

/-- **Norm-1 polarization without native characteristic is insufficient
(`integral-similitude-addendum.md` §6):**
over any field `K` containing `i` with `i ^ 2 = -1` and `(2 : K) ≠ 0`, `[i](x, y) = (-x, i * y)`
preserves `y ^ 2 = x ^ 3 - x` and has norm `i * (-i) = 1`, yet sends `P = (1, 0)` to
`(-1, 0) ≠ (1, 0)` (so `[i]^* 𝒪(P) = 𝒪((-1, 0)) ≇ 𝒪(P)` despite `i · ī = 1`). -/
theorem elliptic_normOne_pointShift_obstruction {K : Type*} [Field K] {i : K}
    (hi : i ^ 2 = -1) (h2 : (2 : K) ≠ 0) :
    let onCurve : K × K → Prop := fun p ↦ p.2 ^ 2 = p.1 ^ 3 - p.1
    let actI : K × K → K × K := fun p ↦ (-p.1, i * p.2)
    i * (-i) = 1 ∧
    onCurve (1, 0) ∧
    (∀ p, onCurve p → onCurve (actI p)) ∧
    actI (1, 0) = (-1, 0) ∧
    actI (1, 0) ≠ (1, 0) := by
  refine ⟨by linear_combination -hi, by norm_num, fun p hp ↦ ?_, by simp, ?_⟩
  · dsimp only
    rw [mul_pow, hi]
    linear_combination -hp
  · intro h_eq
    have hx : (-1 : K) = 1 := congrArg Prod.fst h_eq
    exact h2 (by linear_combination -hx)

end AppellHumbertSimilitude

/-! ## §13. Full `C₂^d ⋊ Gal(L/ℚ)` pointed bottom CM-type transitivity, Colmez height & fixed-bottom Faltings-height discharge of `HasIntegralVacuum` (`finish-line.md` Items 8 & 17; `criterion-determined-colmez-height-erh-1.md` Theorem 1 eqs. (1)–(3))

Reuses `New.Parameters.signFlipAut` (`FrobeniusPatternAverage.lean`, zero duplicated Kummer
parity or sign-flip proofs). -/

section KummerTransitivityAndColmezHeight

private lemma exists_aut_sign_flip_of_params
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (ε : (k →ₐ[ℚ] ℂ) → ℤˣ) :
    ∃ σ : ℂ ≃+* ℂ,
      (∀ x : galoisClosureC k, σ (x : ℂ) = (x : ℂ)) ∧
      ∀ ψ : k →ₐ[ℚ] ℂ,
        σ (Complex.I * Real.sqrt (ψ (P.δ : k)).re) =
          ((ε ψ : ℤ) : ℂ) * (Complex.I * Real.sqrt (ψ (P.δ : k)).re) := by
  let L := galoisClosureC P.F
  let τ : Gal(L / ℚ) := P.signFlipAut (fun v ↦ ε (Parameters.realPlaceEquivAlgHom v))
  let f₁ : L →+* ℂ := L.val.toRingHom
  let f₂ : L →+* ℂ := L.val.toRingHom.comp τ.toRingHom
  obtain ⟨σ, hσ⟩ := New.exists_ringEquiv_extend (L := ℂ) rfl f₁ f₂ f₁.injective f₂.injective
  refine ⟨σ, fun x ↦ ?_, fun ψ ↦ ?_⟩
  · have hx := hσ (P.galoisInclK x)
    have hfix := P.signFlipAut_galoisInclK (fun v ↦ ε (Parameters.realPlaceEquivAlgHom v)) x
    have hcoe : ((P.galoisInclK x : L) : ℂ) = (x : ℂ) := rfl
    simpa [f₁, f₂, τ, hfix, hcoe] using hx
  · let v : InfinitePlace k := Parameters.realPlaceEquivAlgHom.symm ψ
    have hv_emb : v.embedding = ψ.toRingHom :=
      congrArg AlgHom.toRingHom (Parameters.realPlaceEquivAlgHom.apply_symm_apply ψ)
    have hσr := hσ (P.rootNegDelta v)
    have hflip := P.signFlipAut_rootNegDelta (fun w ↦ ε (Parameters.realPlaceEquivAlgHom w)) v
    have hεv : ε (Parameters.realPlaceEquivAlgHom v) = ε ψ := by simp [v]
    have hcoe : (P.rootNegDelta v : ℂ) = Complex.I * Real.sqrt (ψ (P.δ : k)).re := by
      rw [P.coe_rootNegDelta, hv_emb]; rfl
    have hval : f₂ (P.rootNegDelta v) = ((ε ψ : ℤ) : ℂ) * (P.rootNegDelta v : ℂ) := by
      change ((τ (P.rootNegDelta v) : L) : ℂ) = _
      rw [show τ (P.rootNegDelta v) = _ from hflip, hεv]
      simp [zsmul_eq_mul]
    rw [← hcoe]
    exact hσr.trans hval

/-- **Full `C₂^d ⋊ Gal(L/ℚ)` transitivity on ALL `d · 2^d` pointed bottom CM types `(ε, ψ)` of
`F = k(√−δ)` (`criterion-determined-colmez-height-erh-1.md` Theorem 1, `finish-line.md` Item 8):**
for any two sign vectors `ε₁, ε₂ : (k →ₐ[ℚ] ℂ) → ℤˣ` and any two embeddings `ψ₁, ψ₂ : k →ₐ[ℚ] ℂ`,
there exists `σ : ℂ ≃+* ℂ` sending `ψ₁ ↦ ψ₂` and transporting the entire CM type `ε₁` to `ε₂`
(proved via `New.Parameters.signFlipAut` in `FrobeniusPatternAverage.lean`). -/
theorem exists_aut_transitive_pointed_bottom_cmTypes
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k)
    (ε₁ ε₂ : (k →ₐ[ℚ] ℂ) → ℤˣ) (ψ₁ ψ₂ : k →ₐ[ℚ] ℂ) :
    ∃ σ : ℂ ≃+* ℂ,
      (∀ x : k, σ (ψ₁ x) = ψ₂ x) ∧
      ∀ ψ : k →ₐ[ℚ] ℂ,
        let ψ' : k →ₐ[ℚ] ℂ := (σ.toRingHom.comp ψ.toRingHom).toRatAlgHom
        σ (((ε₁ ψ : ℤ) : ℂ) * (Complex.I * Real.sqrt (ψ (P.δ : k)).re)) =
          ((ε₂ ψ' : ℤ) : ℂ) * (Complex.I * Real.sqrt (ψ' (P.δ : k)).re) := by
  classical
  -- Step 1: Move `ψ₁` to `ψ₂` via `σ₀ : ℂ ≃+* ℂ`.
  obtain ⟨σ₀, hσ₀⟩ := New.exists_ringEquiv_extend (L := ℂ) rfl ψ₁.toRingHom ψ₂.toRingHom
    ψ₁.injective ψ₂.injective
  let perm₀ : Equiv.Perm (k →ₐ[ℚ] ℂ) :=
    { toFun := fun ψ ↦ (σ₀.toRingHom.comp ψ.toRingHom).toRatAlgHom
      invFun := fun ψ ↦ (σ₀.symm.toRingHom.comp ψ.toRingHom).toRatAlgHom
      left_inv := fun ψ ↦ AlgHom.ext fun x ↦ by simp
      right_inv := fun ψ ↦ AlgHom.ext fun x ↦ by simp }
  let r (ψ : k →ₐ[ℚ] ℂ) : ℂ := Complex.I * Real.sqrt (ψ (P.δ : k)).re
  have hr_sq (ψ : k →ₐ[ℚ] ℂ) : r ψ ^ 2 = -ψ (P.δ : k) := by
    have h_im : (ψ (P.δ : k)).im = 0 := by
      have h_conj : starRingEnd ℂ (ψ (P.δ : k)) = ψ (P.δ : k) :=
        RingHom.congr_fun
          (NumberField.ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal ψ.toRingHom))
          (P.δ : k)
      have h1 := congrArg Complex.im h_conj
      simp only [Complex.conj_im] at h1
      linarith
    have h_real : ψ (P.δ : k) = ((ψ (P.δ : k)).re : ℂ) := Complex.ext rfl h_im
    have hpos : 0 ≤ (ψ (P.δ : k)).re := (P.δ_totPos ψ.toRingHom).le
    rw [h_real]
    simp only [r, mul_pow, Complex.I_sq, neg_one_mul]
    norm_cast
    rw [Real.sq_sqrt hpos]
  have h_sign₀ (ψ : k →ₐ[ℚ] ℂ) : ∃ s : ℤˣ, σ₀ (r ψ) = ((s : ℤ) : ℂ) * r (perm₀ ψ) := by
    have hsq : σ₀ (r ψ) ^ 2 = r (perm₀ ψ) ^ 2 := by
      rw [← map_pow, hr_sq ψ, map_neg, hr_sq (perm₀ ψ)]
      rfl
    have h0 : (σ₀ (r ψ) - r (perm₀ ψ)) * (σ₀ (r ψ) + r (perm₀ ψ)) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.1 h0 with h1 | h2
    · exact ⟨1, by simp [sub_eq_zero.1 h1]⟩
    · exact ⟨-1, by simp [eq_neg_of_add_eq_zero_left h2]⟩
  choose s₀ hs₀ using h_sign₀
  -- Step 2: Correct all `d` signs independently via `P.signFlipAut` fixing `galoisClosureC k`.
  let ε_corr : (k →ₐ[ℚ] ℂ) → ℤˣ := fun φ ↦
    ε₂ φ * (ε₁ (perm₀.symm φ))⁻¹ * (s₀ (perm₀.symm φ))⁻¹
  obtain ⟨σ₁, hσ₁_L, hσ₁_r⟩ := exists_aut_sign_flip_of_params P ε_corr
  let σ : ℂ ≃+* ℂ := σ₀.trans σ₁
  have hσ_fix_k (ψ : k →ₐ[ℚ] ℂ) (x : k) : σ (ψ x) = (perm₀ ψ) x := by
    change σ₁ (σ₀ (ψ x)) = σ₀ (ψ x)
    exact hσ₁_L (toGaloisClosureC k (perm₀ ψ).toRingHom x)
  have hσ_perm (ψ : k →ₐ[ℚ] ℂ) : (σ.toRingHom.comp ψ.toRingHom).toRatAlgHom = perm₀ ψ :=
    AlgHom.ext fun x ↦ hσ_fix_k ψ x
  refine ⟨σ, fun x ↦ ?_, fun ψ ↦ ?_⟩
  · rw [hσ_fix_k ψ₁ x]
    exact hσ₀ x
  · dsimp only
    rw [hσ_perm ψ]
    have h_int_map (u : ℤˣ) (z : ℂ) : σ₀ (((u : ℤ) : ℂ) * z) = ((u : ℤ) : ℂ) * σ₀ z := by
      rw [map_mul, map_intCast]
    have h_int_map₁ (u : ℤˣ) (z : ℂ) : σ₁ (((u : ℤ) : ℂ) * z) = ((u : ℤ) : ℂ) * σ₁ z := by
      rw [map_mul, map_intCast]
    change σ₁ (σ₀ (((ε₁ ψ : ℤ) : ℂ) * r ψ)) = ((ε₂ (perm₀ ψ) : ℤ) : ℂ) * r (perm₀ ψ)
    rw [h_int_map, hs₀ ψ, h_int_map₁, h_int_map₁, hσ₁_r (perm₀ ψ)]
    have h_prod_u : ε₁ ψ * s₀ ψ * ε_corr (perm₀ ψ) = ε₂ (perm₀ ψ) := by
      simp only [ε_corr, Equiv.symm_apply_apply]
      rcases Int.units_eq_one_or (ε₁ ψ) with h1 | h1 <;>
        rcases Int.units_eq_one_or (s₀ ψ) with h2 | h2 <;>
        rcases Int.units_eq_one_or (ε₂ (perm₀ ψ)) with h3 | h3 <;>
        simp [h1, h2, h3]
    have h_units :
        ((ε₁ ψ : ℤ) : ℂ) * (((s₀ ψ : ℤ) : ℂ) * (((ε_corr (perm₀ ψ) : ℤ) : ℂ) * r (perm₀ ψ))) =
          ((((ε₁ ψ * s₀ ψ * ε_corr (perm₀ ψ) : ℤˣ) : ℤ) : ℂ)) * r (perm₀ ψ) := by
      push_cast; ring
    rw [h_units, h_prod_u]

private def unitsIntEquivBool : ℤˣ ≃ Bool where
  toFun u := decide (u = 1)
  invFun b := if b then 1 else -1
  left_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  right_inv b := by cases b <;> decide

private local instance fintypeUnitsInt : Fintype ℤˣ :=
  Fintype.ofEquiv Bool unitsIntEquivBool.symm

private lemma card_unitsInt : Fintype.card ℤˣ = 2 :=
  (Fintype.card_congr unitsIntEquivBool).trans Fintype.card_bool

open scoped Classical in
/-- **Constancy of conjugation-invariant bottom CM-type Faltings heights (`finish-line.md` Items 8
& 17; feeds `exists_vacuumScale_of_thetaModel_and_fixedBottomFaltingsHeight` → `ERH.main`'s `h_vac`):**
By `New.Parameters.signFlipAut`, any conjugation-invariant bottom CM-type Faltings height
`h_Fal : ((k →ₐ[ℚ] ℂ) → ℤˣ) → ℝ` is identically equal to its average `h_bar` across all `2^d` bottom
CM types; combined with Steinitz additivity `h_F s = [P.E s : P.F] * h_Fal Φ_F`, this supplies
the quadratic Faltings-height bound `h_F s ≤ max h_bar 0 * P.q₁ s ^ 2` directly for
`exists_vacuumScale_of_thetaModel_and_mean_L2`. -/
theorem totalFaltingsHeight_eq_avg_of_conjugation_invariant
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k)
    (h_Fal : ((k →ₐ[ℚ] ℂ) → ℤˣ) → ℝ)
    (h_conj : ∀ (ε₁ ε₂ : (k →ₐ[ℚ] ℂ) → ℤˣ),
      (∃ σ : ℂ ≃+* ℂ,
        (∀ x : galoisClosureC k, σ (x : ℂ) = (x : ℂ)) ∧
        ∀ ψ : k →ₐ[ℚ] ℂ,
          σ (((ε₁ ψ : ℤ) : ℂ) * (Complex.I * Real.sqrt (ψ (P.δ : k)).re)) =
            ((ε₂ ψ : ℤ) : ℂ) * (Complex.I * Real.sqrt (ψ (P.δ : k)).re)) →
      h_Fal ε₁ = h_Fal ε₂)
    (ε₀ : (k →ₐ[ℚ] ℂ) → ℤˣ) :
    (∀ ε : (k →ₐ[ℚ] ℂ) → ℤˣ, h_Fal ε = h_Fal ε₀) ∧
    (∑ ε : (k →ₐ[ℚ] ℂ) → ℤˣ, h_Fal ε) / (2 : ℝ) ^ Module.finrank ℚ k = h_Fal ε₀ := by
  have h_const (ε : (k →ₐ[ℚ] ℂ) → ℤˣ) : h_Fal ε = h_Fal ε₀ := by
    obtain ⟨σ, hσ_L, hσ_r⟩ := exists_aut_sign_flip_of_params P (fun ψ ↦ ε₀ ψ * (ε ψ)⁻¹)
    refine h_conj ε ε₀ ⟨σ, hσ_L, fun ψ ↦ ?_⟩
    rw [map_mul, map_intCast, hσ_r ψ]
    have h1 : ((ε ψ : ℤ) : ℂ) * (((ε₀ ψ * (ε ψ)⁻¹ : ℤˣ) : ℤ) : ℂ) = ((ε₀ ψ : ℤ) : ℂ) := by
      have hu : ε ψ * (ε₀ ψ * (ε ψ)⁻¹) = ε₀ ψ := by
        rw [mul_comm (ε₀ ψ), ← mul_assoc, mul_inv_cancel, one_mul]
      exact_mod_cast congrArg (fun u : ℤˣ ↦ (u : ℤ)) hu
    rw [← mul_assoc, h1]
  refine ⟨h_const, ?_⟩
  have h_card : Fintype.card ((k →ₐ[ℚ] ℂ) → ℤˣ) = 2 ^ Module.finrank ℚ k := by
    rw [Fintype.card_fun, card_unitsInt, AlgHom.card ℚ k ℂ]
  have h2_ne : ((2 : ℝ) ^ Module.finrank ℚ k) ≠ 0 := by positivity
  calc (∑ ε : (k →ₐ[ℚ] ℂ) → ℤˣ, h_Fal ε) / (2 : ℝ) ^ Module.finrank ℚ k
      = (∑ _ε : (k →ₐ[ℚ] ℂ) → ℤˣ, h_Fal ε₀) / (2 : ℝ) ^ Module.finrank ℚ k := by
        congr 1; exact Finset.sum_congr rfl fun ε _ ↦ h_const ε
    _ = ((Fintype.card ((k →ₐ[ℚ] ℂ) → ℤˣ) : ℝ) * h_Fal ε₀) / (2 : ℝ) ^ Module.finrank ℚ k := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = h_Fal ε₀ := by
        rw [h_card, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ h2_ne]

open scoped Classical in
/-- **Constructive discharge of `New.Parameters.HasIntegralVacuum` directly from `ERH.ThetaModel`
Field 5 + a single fixed bottom average Faltings height `h_bar` + Steinitz additivity
(`h_F s = [P.E s : P.F] * h_Fal ε₀`):**
replaces `exists_physicalVacuumDescentStage_of_fixedBottomFaltingsHeight` with zero private input
structures, consuming `M : ∀ s, ERH.ThetaModel P s` (Field 5 only) via
`exists_vacuumScale_of_thetaModel_and_mean_L2` → `ERH.main`'s `h_vac`. -/
theorem exists_vacuumScale_of_thetaModel_and_fixedBottomFaltingsHeight
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k)
    (M : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_Fal : ((k →ₐ[ℚ] ℂ) → ℤˣ) → ℝ)
    (h_conj : ∀ (ε₁ ε₂ : (k →ₐ[ℚ] ℂ) → ℤˣ),
      (∃ σ : ℂ ≃+* ℂ,
        (∀ x : galoisClosureC k, σ (x : ℂ) = (x : ℂ)) ∧
        ∀ ψ : k →ₐ[ℚ] ℂ,
          σ (((ε₁ ψ : ℤ) : ℂ) * (Complex.I * Real.sqrt (ψ (P.δ : k)).re)) =
            ((ε₂ ψ : ℤ) : ℂ) * (Complex.I * Real.sqrt (ψ (P.δ : k)).re)) →
      h_Fal ε₁ = h_Fal ε₂)
    (ε₀ : (k →ₐ[ℚ] ℂ) → ℤˣ)
    (h_L2 : ∀ s, NumberField.InfinitePlace (M s).K → ℝ)
    (h_slope : ∀ s,
      (∑ w : NumberField.InfinitePlace (M s).K, (w.mult : ℝ) * h_L2 s w) /
          Module.finrank ℚ (M s).K ≤
        ((Module.finrank P.F (P.E s) : ℝ) * h_Fal ε₀) / 2 +
          (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi))
    (h_torsion : ∀ (s : ℕ) (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
      ‖σ (ratShift γ (M s).F_vac 0)‖ ≤
        Real.exp (h_L2 s (NumberField.InfinitePlace.mk (σ.toRingHom.comp (M s).K.val.toRingHom)) +
          ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))))) :
    let h_bar : ℝ := (∑ ε : (k →ₐ[ℚ] ℂ) → ℤˣ, h_Fal ε) / (2 : ℝ) ^ Module.finrank ℚ k
    let C_vac : ℕ :=
      ⌈max h_bar 0 / 2 + (Module.finrank ℚ k : ℝ) / 4 * Real.log (2 * Real.pi) +
        1 + gaussianShellConst P⌉₊
    ∀ s : ℕ, ∃ c ≠ (0 : ℂ),
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
      (∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
        ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤
          Real.exp ((C_vac : ℝ) * (P.q₁ s : ℝ) ^ 2)) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ =
          ‖ιₚ ((M s).a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        (∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (M s).F_vac 0)‖ = 1) →
        ∃ x : Unit → 𝔸f (P.E s),
          ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ = 1) := by
  intro h_bar C_vac
  have h_eq : h_bar = h_Fal ε₀ :=
    (totalFaltingsHeight_eq_avg_of_conjugation_invariant P h_Fal h_conj ε₀).2
  have h_finrank_le (s : ℕ) : (Module.finrank P.F (P.E s) : ℝ) ≤ (P.q₁ s : ℝ) ^ 2 := by
    have h_card_E : Core.numInfPlaces (P.E s) = Module.finrank ℚ k * Module.finrank P.F (P.E s) := by
      have h1 : Module.finrank ℚ (P.E s) = 2 * Core.numInfPlaces (P.E s) := by
        simpa [Core.numInfPlaces, mul_comm] using
          (NumberField.InfinitePlace.sum_mult_eq (K := P.E s)).symm
      have h2 : Module.finrank ℚ (P.E s) = Module.finrank ℚ P.F * Module.finrank P.F (P.E s) :=
        (Module.finrank_mul_finrank ℚ P.F (P.E s)).symm
      have h3 : Module.finrank ℚ P.F = 2 * Module.finrank ℚ k := by
        rw [← Module.finrank_mul_finrank ℚ k P.F, P.finrank_k_F, mul_comm]
      have h4 : 2 * Core.numInfPlaces (P.E s) = 2 * (Module.finrank ℚ k * Module.finrank P.F (P.E s)) := by
        rw [← h1, h2, h3, mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left two_pos h4
    have h_le1 : Module.finrank P.F (P.E s) ≤ P.q₁ s := by
      have h4 := numInfPlaces_E_le_finrank_mul_q₁ P s
      rw [h_card_E] at h4
      exact Nat.le_of_mul_le_mul_left h4 Module.finrank_pos
    have hq₁_ge : (1 : ℝ) ≤ (P.q₁ s : ℝ) := Nat.one_le_cast.2 (NeZero.pos (P.q₁ s))
    have h_r : (Module.finrank P.F (P.E s) : ℝ) ≤ (P.q₁ s : ℝ) := by exact_mod_cast h_le1
    nlinarith
  have h_F_le (s : ℕ) :
      (Module.finrank P.F (P.E s) : ℝ) * h_Fal ε₀ ≤ max h_bar 0 * (P.q₁ s : ℝ) ^ 2 := by
    rw [← h_eq]
    calc (Module.finrank P.F (P.E s) : ℝ) * h_bar
        ≤ (Module.finrank P.F (P.E s) : ℝ) * max h_bar 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
      _ ≤ (P.q₁ s : ℝ) ^ 2 * max h_bar 0 :=
          mul_le_mul_of_nonneg_right (h_finrank_le s) (le_max_right _ _)
      _ = max h_bar 0 * (P.q₁ s : ℝ) ^ 2 := mul_comm _ _
  simpa only [C_vac, max_eq_left (le_max_right h_bar 0)] using
    exists_vacuumScale_of_thetaModel_and_mean_L2 M
      (fun s ↦ (Module.finrank P.F (P.E s) : ℝ) * h_Fal ε₀) h_F_le h_L2 h_slope h_torsion

private lemma differentIdeal_map_algEquiv {L : Type*} [Field L] [NumberField L]
    (σ : L ≃ₐ[ℚ] L) :
    (differentIdeal ℤ (𝓞 L)).map (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom =
      differentIdeal ℤ (𝓞 L) := by
  open scoped nonZeroDivisors in
  have h_imp (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L) (ha : a ∈ differentIdeal ℤ (𝓞 L)) :
      NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv a ∈ differentIdeal ℤ (𝓞 L) := by
    let τInt : 𝓞 L ≃+* 𝓞 L := NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv
    have h_coe : (differentIdeal ℤ (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L) =
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 L)⁰ L))⁻¹ :=
      coeIdeal_differentIdeal ℤ ℚ L (𝓞 L)
    have h_mem_inv : (algebraMap (𝓞 L) L a : L) ∈
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 L)⁰ L))⁻¹ := by
      rw [← h_coe, FractionalIdeal.mem_coeIdeal]
      exact ⟨a, ha, rfl⟩
    suffices h_mem_τ : (algebraMap (𝓞 L) L (τInt a) : L) ∈
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 L)⁰ L))⁻¹ by
      rw [← h_coe, FractionalIdeal.mem_coeIdeal] at h_mem_τ
      obtain ⟨b, hb, hba⟩ := h_mem_τ
      exact (NumberField.RingOfIntegers.coe_injective hba) ▸ hb
    rw [FractionalIdeal.mem_inv_iff (by
      intro h0
      have h1 := congrArg Inv.inv h0
      rw [inv_zero, ← h_coe, FractionalIdeal.coeIdeal_eq_zero] at h1
      exact differentIdeal_ne_bot h1)]
    intro y hy
    have h_y' : τ.symm y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 L)⁰ L) := by
      rw [FractionalIdeal.mem_dual (by simp)] at hy ⊢
      intro z hz
      have h_τz : τ z ∈ (1 : FractionalIdeal (𝓞 L)⁰ L) := by
        rw [FractionalIdeal.mem_one_iff] at hz ⊢
        obtain ⟨u, rfl⟩ := hz
        exact ⟨τInt u, rfl⟩
      have h_tr : Algebra.trace ℚ L (τ z * y) = Algebra.trace ℚ L (z * τ.symm y) := by
        have h1 : τ (z * τ.symm y) = τ z * y := by rw [map_mul, τ.apply_symm_apply]
        rw [← h1, Algebra.trace_eq_of_algEquiv]
      change Algebra.trace ℚ L (τ.symm y * z) ∈ (algebraMap ℤ ℚ).range
      rw [mul_comm, ← h_tr]
      simpa [Algebra.traceForm_apply, mul_comm] using hy (τ z) h_τz
    rw [FractionalIdeal.mem_inv_iff (by
      intro h0
      have h1 := congrArg Inv.inv h0
      rw [inv_zero, ← h_coe, FractionalIdeal.coeIdeal_eq_zero] at h1
      exact differentIdeal_ne_bot h1)] at h_mem_inv
    have h_prod : (algebraMap (𝓞 L) L a : L) * τ.symm y ∈ (1 : FractionalIdeal (𝓞 L)⁰ L) :=
      h_mem_inv (τ.symm y) h_y'
    rw [FractionalIdeal.mem_one_iff] at h_prod ⊢
    obtain ⟨u, hu⟩ := h_prod
    refine ⟨τInt u, ?_⟩
    have h1 := congrArg τ hu
    rw [map_mul, τ.apply_symm_apply] at h1
    exact h1
  let σInt : 𝓞 L ≃+* 𝓞 L := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact h_imp σ a ha
  · intro b hb
    have h_pre : σInt.symm b ∈ differentIdeal ℤ (𝓞 L) := h_imp σ.symm b hb
    have h_eq : σInt (σInt.symm b) = b := σInt.apply_symm_apply b
    rw [← h_eq]
    exact Ideal.mem_map_of_mem σInt.toRingHom h_pre

private lemma absNorm_map_ringEquiv {L : Type*} [Field L] [NumberField L]
    (e : 𝓞 L ≃+* 𝓞 L) (I : Ideal (𝓞 L)) :
    (I.map e.toRingHom).absNorm = I.absNorm := by
  have hq : (𝓞 L ⧸ I) ≃+* (𝓞 L ⧸ I.map e.toRingHom) :=
    Ideal.quotientEquiv I (I.map e.toRingHom) e rfl
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot, Submodule.cardQuot,
    AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
  exact (Nat.card_congr hq.toEquiv).symm

open scoped Classical in
/-- **Unconditional half-relative-different ideal `I_half` & exact tower-shift norm identity
(`native-marked-height-verification.md` §4 eqs. (6)–(8), `native-model-verification.md` §1 eq. (1)):**
for EVERY totally real `k`, EVERY `P : Parameters k`, and EVERY stage `s : ℕ`, there exists a
nonzero integral ideal `I_half : Ideal (𝓞 (P.E s))` such that:
1. `I_half * I_half.map (starRingEnd (𝓞 (P.E s))) = differentIdeal (𝓞 P.F) (𝓞 (P.E s))`
   (so `J := (I_half : FractionalIdeal _)⁻¹` satisfies `J * J̄ = 𝔇_{E/F}⁻¹` in eq. (6));
2. `I_half.absNorm ^ 2 = (differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm`; and
3. `2 * (log (I_half.absNorm) / [P.E s : ℚ]) = log (rootDiscr (P.E s) / rootDiscr P.F)` —
   proving the pure algebraic-number-theory core of the `h_shift` equation unconditionally in Lean. -/
theorem exists_halfRelDifferent_ideal
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) :
    ∃ I_half : Ideal (𝓞 (P.E s)),
      I_half ≠ ⊥ ∧
      I_half * I_half.map (starRingEnd (𝓞 (P.E s))) = differentIdeal (𝓞 P.F) (𝓞 (P.E s)) ∧
      I_half.absNorm ^ 2 = (differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm ∧
      2 * (Real.log (I_half.absNorm : ℝ) / (Module.finrank ℚ (P.E s) : ℝ)) =
        Real.log (NumberField.rootDiscr (P.E s) / NumberField.rootDiscr P.F) := by
  let E := P.E s
  let D_rel : Ideal (𝓞 E) := differentIdeal (𝓞 P.F) (𝓞 E)
  have hD_ne : D_rel ≠ ⊥ := differentIdeal_ne_bot
  let conjE_alg : E ≃ₐ[ℚ] E := (IsCMField.complexConj E).restrictScalars ℚ
  let conjF_alg : P.F ≃ₐ[ℚ] P.F := (IsCMField.complexConj P.F).restrictScalars ℚ
  let conjE : 𝓞 E ≃+* 𝓞 E := NumberField.RingOfIntegers.mapRingEquiv conjE_alg.toRingEquiv
  let conjF : 𝓞 P.F ≃+* 𝓞 P.F := NumberField.RingOfIntegers.mapRingEquiv conjF_alg.toRingEquiv
  have hconjE_eq : conjE.toRingHom = starRingEnd (𝓞 E) := by
    ext x
    change IsCMField.complexConj E x.val = (star x : 𝓞 E).val
    rw [New.coe_star_ringOfIntegers]
    rfl
  have hconj_comm : conjE.toRingHom.comp (algebraMap (𝓞 P.F) (𝓞 E)) =
      (algebraMap (𝓞 P.F) (𝓞 E)).comp conjF.toRingHom := by
    ext x
    change ((conjE.toRingHom (algebraMap (𝓞 P.F) (𝓞 E) x) : 𝓞 E) : E) =
      (((algebraMap (𝓞 P.F) (𝓞 E)) (conjF.toRingHom x) : 𝓞 E) : E)
    rw [hconjE_eq]
    change ((star (algebraMap (𝓞 P.F) (𝓞 E) x) : 𝓞 E) : E) =
      algebraMap P.F E (IsCMField.complexConj P.F x.val)
    rw [New.coe_star_ringOfIntegers]
    exact (New.map_star_CM (algebraMap P.F E) x.val).symm
  -- Step 1: Complex conjugation preserves `D_rel = differentIdeal (𝓞 P.F) (𝓞 E)`.
  have hD_conj : D_rel.map conjE.toRingHom = D_rel := by
    have h_tower : differentIdeal ℤ (𝓞 E) =
        (differentIdeal ℤ (𝓞 P.F)).map (algebraMap (𝓞 P.F) (𝓞 E)) * D_rel :=
      (differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.F) (𝓞 E)).trans (mul_comm _ _)
    have h_absE : (differentIdeal ℤ (𝓞 E)).map conjE.toRingHom = differentIdeal ℤ (𝓞 E) :=
      differentIdeal_map_algEquiv conjE_alg
    have h_absF : (differentIdeal ℤ (𝓞 P.F)).map conjF.toRingHom = differentIdeal ℤ (𝓞 P.F) :=
      differentIdeal_map_algEquiv conjF_alg
    have h_mapF : ((differentIdeal ℤ (𝓞 P.F)).map (algebraMap (𝓞 P.F) (𝓞 E))).map conjE.toRingHom =
        (differentIdeal ℤ (𝓞 P.F)).map (algebraMap (𝓞 P.F) (𝓞 E)) := by
      rw [Ideal.map_map, hconj_comm, ← Ideal.map_map, h_absF]
    have h_mul_eq : (differentIdeal ℤ (𝓞 P.F)).map (algebraMap (𝓞 P.F) (𝓞 E)) *
        D_rel.map conjE.toRingHom =
        (differentIdeal ℤ (𝓞 P.F)).map (algebraMap (𝓞 P.F) (𝓞 E)) * D_rel := by
      calc (differentIdeal ℤ (𝓞 P.F)).map (algebraMap (𝓞 P.F) (𝓞 E)) * D_rel.map conjE.toRingHom
          = ((differentIdeal ℤ (𝓞 P.F)).map (algebraMap (𝓞 P.F) (𝓞 E))).map conjE.toRingHom *
              D_rel.map conjE.toRingHom := by rw [h_mapF]
        _ = ((differentIdeal ℤ (𝓞 P.F)).map (algebraMap (𝓞 P.F) (𝓞 E)) * D_rel).map
              conjE.toRingHom := (Ideal.map_mul _ _ _).symm
        _ = (differentIdeal ℤ (𝓞 E)).map conjE.toRingHom := by rw [← h_tower]
        _ = differentIdeal ℤ (𝓞 E) := h_absE
        _ = (differentIdeal ℤ (𝓞 P.F)).map (algebraMap (𝓞 P.F) (𝓞 E)) * D_rel := h_tower
    have hF_ne : (differentIdeal ℤ (𝓞 P.F)).map (algebraMap (𝓞 P.F) (𝓞 E)) ≠ ⊥ := by
      intro hbot
      have h0 : differentIdeal ℤ (𝓞 E) = ⊥ := by rw [h_tower, hbot, bot_mul]
      exact differentIdeal_ne_bot h0
    exact mul_left_cancel₀ hF_ne h_mul_eq
  -- Step 2: Factor `D_rel` by prime ideals and split disjointly by `P.betaFInE s ∈ 𝔭` vs `star ∈ 𝔭`.
  let S : Multiset (Ideal (𝓞 E)) := UniqueFactorizationMonoid.normalizedFactors D_rel
  have hS_prod : S.prod = D_rel :=
    associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors hD_ne)
  let I_half : Ideal (𝓞 E) := (S.filter (fun 𝔭 ↦ P.betaFInE s ∈ 𝔭)).prod
  have h_inv_map (I : Ideal (𝓞 E)) : (I.map conjE.toRingHom).map conjE.toRingHom = I := by
    rw [Ideal.map_map]
    have h_id : conjE.toRingHom.comp conjE.toRingHom = RingHom.id (𝓞 E) := by
      rw [hconjE_eq]
      ext x
      change ((star (star x) : 𝓞 E) : E) = (x : E)
      rw [star_star]
    rw [h_id, Ideal.map_id]
  have h_mem_conj (𝔭 : Ideal (𝓞 E)) (x : 𝓞 E) :
      star x ∈ 𝔭.map conjE.toRingHom ↔ x ∈ 𝔭 := by
    constructor
    · intro h
      have h1 : conjE (star x) ∈ (𝔭.map conjE.toRingHom).map conjE.toRingHom :=
        Ideal.mem_map_of_mem conjE.toRingHom h
      rw [h_inv_map] at h1
      simpa [show conjE (star x) = x by
        change conjE.toRingHom (star x) = x; rw [hconjE_eq]; exact star_star x] using h1
    · intro h
      have h1 : conjE x ∈ 𝔭.map conjE.toRingHom := Ideal.mem_map_of_mem conjE.toRingHom h
      simpa [show conjE x = star x by change conjE.toRingHom x = star x; rw [hconjE_eq]; rfl] using h1
  let mapConjHom : Ideal (𝓞 E) →* Ideal (𝓞 E) :=
    { toFun := Ideal.map conjE.toRingHom
      map_one' := by
        rw [Ideal.one_eq_top]
        refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (Submodule.mem_top : (1 : 𝓞 E) ∈ ⊤)) ?_
        rw [map_one]
        exact isUnit_one
      map_mul' := fun I J ↦ Ideal.map_mul _ I J }
  have hS_map : S.map (Ideal.map conjE.toRingHom) = S := by
    have h_prime_map : ∀ 𝔭 ∈ S.map (Ideal.map conjE.toRingHom), Irreducible 𝔭 := by
      intro 𝔭 h𝔭
      obtain ⟨𝔮, h𝔮S, rfl⟩ := Multiset.mem_map.1 h𝔭
      have h𝔮_prime : Prime 𝔮 := UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮S
      have h𝔮_isPrime : 𝔮.IsPrime := Ideal.isPrime_of_prime h𝔮_prime
      have h𝔮_ne : 𝔮 ≠ ⊥ := h𝔮_prime.ne_zero
      exact (Ideal.prime_of_isPrime (fun hbot ↦ h𝔮_ne (by
        have h1 : (𝔮.map conjE.toRingHom).map conjE.toRingHom = (⊥ : Ideal (𝓞 E)).map conjE.toRingHom :=
          congrArg (Ideal.map conjE.toRingHom) hbot
        rwa [h_inv_map, Ideal.map_bot] at h1)) (Ideal.map_isPrime_of_equiv conjE)).irreducible
    have h_prod_map : (S.map (Ideal.map conjE.toRingHom)).prod = D_rel := by
      have h_hom : mapConjHom S.prod = (S.map mapConjHom).prod := map_multiset_prod mapConjHom S
      change (S.map mapConjHom).prod = D_rel
      rw [← h_hom]
      change D_rel.map conjE.toRingHom = D_rel at hD_conj
      rwa [hS_prod]
    have h_rel := UniqueFactorizationMonoid.factors_unique
      h_prime_map
      (fun 𝔭 h𝔭 ↦ (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔭 h𝔭).irreducible)
      (by rw [h_prod_map, hS_prod]; exact Associated.refl _)
    have h_eq : (Associated : Ideal (𝓞 E) → Ideal (𝓞 E) → Prop) = Eq := by
      funext a b; exact propext associated_iff_eq
    rw [h_eq, Multiset.rel_eq] at h_rel
    exact h_rel
  have hI_conj : I_half.map conjE.toRingHom =
      (S.filter (fun 𝔭 ↦ star (P.betaFInE s) ∈ 𝔭)).prod := by
    change mapConjHom (S.filter (fun 𝔭 ↦ P.betaFInE s ∈ 𝔭)).prod = _
    rw [map_multiset_prod]
    congr 1
    have h_filt : (S.filter (fun 𝔭 ↦ P.betaFInE s ∈ 𝔭)).map (Ideal.map conjE.toRingHom) =
        (S.map (Ideal.map conjE.toRingHom)).filter (fun 𝔭 ↦ star (P.betaFInE s) ∈ 𝔭) := by
      rw [Multiset.filter_map]
      congr 1
      refine Multiset.filter_congr fun 𝔭 _ ↦ ?_
      exact (h_mem_conj 𝔭 (P.betaFInE s)).symm
    change (S.filter (fun 𝔭 ↦ P.betaFInE s ∈ 𝔭)).map (Ideal.map conjE.toRingHom) = _
    rw [h_filt, hS_map]
  have h_dichot (𝔭 : Ideal (𝓞 E)) (h𝔭 : 𝔭 ∈ S) :
      star (P.betaFInE s) ∈ 𝔭 ↔ P.betaFInE s ∉ 𝔭 := by
    have h𝔭_prime : Prime 𝔭 := UniqueFactorizationMonoid.prime_of_normalized_factor 𝔭 h𝔭
    have h𝔭_isPrime : 𝔭.IsPrime := Ideal.isPrime_of_prime h𝔭_prime
    have h𝔭_ne : 𝔭 ≠ ⊥ := h𝔭_prime.ne_zero
    let w : FinPlace E := ⟨𝔭, h𝔭_isPrime, h𝔭_ne⟩
    have hw_dvd_rel : w.asIdeal ∣ D_rel := by
      rw [← hS_prod]; exact Multiset.dvd_prod h𝔭
    have hw_dvd_off : w.asIdeal ∣ P.offHostDifferent s :=
      hw_dvd_rel.trans (dvd_mul_left D_rel _)
    have h_or := P.betaFInE_mem_or_star_mem_of_dvd_offHostDifferent hw_dvd_off
    constructor
    · intro hstar hmem
      rw [P.star_betaFInE, 𝔭.sub_mem_iff_left hmem] at hstar
      exact h𝔭_isPrime.one_notMem hstar
    · intro hnot
      exact h_or.resolve_left hnot
  have hI_prod : I_half * I_half.map (starRingEnd (𝓞 E)) = D_rel := by
    rw [← hconjE_eq, hI_conj]
    have h_filt_eq : S.filter (fun 𝔭 ↦ star (P.betaFInE s) ∈ 𝔭) =
        S.filter (fun 𝔭 ↦ P.betaFInE s ∉ 𝔭) :=
      Multiset.filter_congr fun 𝔭 h𝔭 ↦ h_dichot 𝔭 h𝔭
    rw [h_filt_eq, ← Multiset.prod_add, Multiset.filter_add_not, hS_prod]
  have hI_ne : I_half ≠ ⊥ := fun hbot ↦ hD_ne (by rw [← hI_prod, hbot, bot_mul])
  have hI_norm_sq : I_half.absNorm ^ 2 = D_rel.absNorm := by
    have h1 := congrArg Ideal.absNorm hI_prod
    rw [map_mul, ← hconjE_eq, absNorm_map_ringEquiv conjE I_half, ← sq] at h1
    exact h1
  -- Step 3: Exact tower-discriminant identity `2 * log(Nm(I_half)) / [E : ℚ] = log(rd_E / rd_F)`.
  have h_log_shift :
      2 * (Real.log (I_half.absNorm : ℝ) / (Module.finrank ℚ E : ℝ)) =
        Real.log (NumberField.rootDiscr E / NumberField.rootDiscr P.F) := by
    have h_tower_disc :=
      NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow P.F (𝓞 P.F) E (𝓞 E)
    have h_D_pos : (0 : ℝ) < (D_rel.absNorm : ℝ) :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hD_ne))
    have h_dF_pos : (0 : ℝ) < ((NumberField.discr P.F).natAbs : ℝ) :=
      Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero P.F))
    have h_fin_F : (Module.finrank ℚ P.F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have h_fin_mul : (Module.finrank ℚ E : ℝ) =
        (Module.finrank ℚ P.F : ℝ) * (Module.finrank P.F E : ℝ) := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ P.F E).symm
    have h_log_rd (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] :
        Real.log (NumberField.rootDiscr L) =
          Real.log ((NumberField.discr L).natAbs : ℝ) / (Module.finrank ℚ L : ℝ) := by
      have hdisc := New.abs_discr_eq_rootDiscr_pow (K := L)
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ← pow_mul, mul_comm _ 2,
        ← New.finrank_eq_two_mul_card_infinitePlace] at hdisc
      have h_fin : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
      rw [hdisc, Real.log_pow, mul_div_cancel_left₀ _ h_fin]
    have h_log_tower :
        Real.log ((NumberField.discr E).natAbs : ℝ) =
          2 * Real.log (I_half.absNorm : ℝ) +
            (Module.finrank P.F E : ℝ) * Real.log ((NumberField.discr P.F).natAbs : ℝ) := by
      have hcast : ((NumberField.discr E).natAbs : ℝ) =
          (D_rel.absNorm : ℝ) * ((NumberField.discr P.F).natAbs : ℝ) ^ Module.finrank P.F E := by
        exact_mod_cast h_tower_disc
      have hnorm : (D_rel.absNorm : ℝ) = (I_half.absNorm : ℝ) ^ 2 := by exact_mod_cast hI_norm_sq.symm
      rw [hcast, Real.log_mul h_D_pos.ne' (pow_pos h_dF_pos _).ne', hnorm, Real.log_pow,
        Real.log_pow, Nat.cast_ofNat]
    rw [Real.log_div (New.rootDiscr_pos (K := E)).ne' (New.rootDiscr_pos (K := P.F)).ne',
      h_log_rd E, h_log_rd P.F, h_log_tower]
    have h_mul_eq : (2 * Real.log (I_half.absNorm : ℝ) +
        (Module.finrank P.F E : ℝ) * Real.log ((NumberField.discr P.F).natAbs : ℝ)) /
          (Module.finrank ℚ E : ℝ) -
        Real.log ((NumberField.discr P.F).natAbs : ℝ) / (Module.finrank ℚ P.F : ℝ) =
      2 * (Real.log (I_half.absNorm : ℝ) / (Module.finrank ℚ E : ℝ)) := by
      rw [h_fin_mul]
      have h_fin_FE : (Module.finrank P.F E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
      field_simp [h_fin_F, h_fin_FE]
      ring
    exact h_mul_eq.symm
  exact ⟨I_half, hI_ne, hI_prod, hI_norm_sq, h_log_shift⟩

open scoped Classical in
/-- **Criterion-determined Colmez marked height (`native-marked-height-verification.md` §§3–6
eqs. (4)–(13), `criterion-determined-colmez-height-erh-1.md` Theorem 1, `finish-line.md` Item 8):**
By `exists_aut_transitive_pointed_bottom_cmTypes`, any conjugation-invariant marked bottom height
`h_mark : ((k →ₐ[ℚ] ℂ) → ℤˣ) → (k →ₐ[ℚ] ℂ) → ℝ` is identically constant across all `d · 2^d`
pointed bottom CM types of `F = k(√−δ)`. Combined with:
* literal published Yuan–Zhang Cor. 2.6 (`h_bar - 2^(-d) ∑_{ε, ψ} h_mark ε ψ = -log |D_k| / 4`),
* literal published Yuan–Zhang Theorem 1.1 at `s = 0`,
* our unconditionally proved `s = 0 ↔ 1` reflection `P.averagedColmez_reflection_quadChar`
  (`HeckeThetaFold.lean:4824`), and
* ANY half-relative-different ideal `I_half : Ideal (𝓞 (P.E s))` satisfying eq. (6)
  `I_half * I_half.map (starRingEnd _) = differentIdeal (𝓞 P.F) (𝓞 (P.E s))` (unconditionally
  supplied for every `(k, P, s)` by `exists_halfRelDifferent_ideal` — deriving the tower shift
  `h_shift` from the actual ideal norm `log Nm(I_half) / [E : ℚ]` rather than assuming it!),
together with the explicit non-primitive direction content penalty `c_cont : ℝ` (`c_cont = 0` for
primitive generators of the saturated eigenline `Lie(A)^τ`, `c_cont = log Nm(C_τ)/[K:ℚ]` in general
per `native-marked-height-verification.md` §6 eqs. (12)–(13)), proves:
1. `2 * h_mark ε ψ = log (rootDiscr P.F / (2π)) - P.colmezConst` (eq. (5));
2. `2 * h_E = -log (P.bigOmega s) + 2 * c_cont` (eqs. (8), (10), (12));
3. `exp (-2 * h_E) = P.bigOmega s * exp (-2 * c_cont)` (which equals `P.bigOmega s` at `c_cont = 0`). -/
theorem markedHeight_eq_of_conjugation_invariant
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k)
    (h_mark : ((k →ₐ[ℚ] ℂ) → ℤˣ) → (k →ₐ[ℚ] ℂ) → ℝ)
    (h_conj : ∀ (ε₁ ε₂ : (k →ₐ[ℚ] ℂ) → ℤˣ) (ψ₁ ψ₂ : k →ₐ[ℚ] ℂ),
      (∃ σ : ℂ ≃+* ℂ,
        (∀ x : k, σ (ψ₁ x) = ψ₂ x) ∧
        ∀ ψ : k →ₐ[ℚ] ℂ,
          let ψ' : k →ₐ[ℚ] ℂ := (σ.toRingHom.comp ψ.toRingHom).toRatAlgHom
          σ (((ε₁ ψ : ℤ) : ℂ) * (Complex.I * Real.sqrt (ψ (P.δ : k)).re)) =
            ((ε₂ ψ' : ℤ) : ℂ) * (Complex.I * Real.sqrt (ψ' (P.δ : k)).re)) →
      h_mark ε₁ ψ₁ = h_mark ε₂ ψ₂)
    {h_bar : ℝ}
    (h_yz : h_bar - (∑ ε : (k →ₐ[ℚ] ℂ) → ℤˣ, ∑ ψ : k →ₐ[ℚ] ℂ, h_mark ε ψ) /
        (2 : ℝ) ^ Module.finrank ℚ k =
      -Real.log ((NumberField.discr k).natAbs : ℝ) / 4)
    (h_yz_thm1 : h_bar =
      -(1 / 2 : ℝ) * (logDeriv (New.entireRayHeckeL k P.quadChar) 0).re -
        (1 / 4 : ℝ) * Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)))
    (ε : (k →ₐ[ℚ] ℂ) → ℤˣ) (ψ : k →ₐ[ℚ] ℂ) (s : ℕ)
    {I_half : Ideal (𝓞 (P.E s))}
    (hI_half : I_half * I_half.map (starRingEnd (𝓞 (P.E s))) =
      differentIdeal (𝓞 P.F) (𝓞 (P.E s)))
    (c_cont : ℝ) :
    let h_E : ℝ := h_mark ε ψ + Real.log (I_half.absNorm : ℝ) / (Module.finrank ℚ (P.E s) : ℝ) +
      c_cont
    2 * h_mark ε ψ = Real.log (NumberField.rootDiscr P.F / (2 * Real.pi)) - P.colmezConst ∧
    2 * h_E = -Real.log (P.bigOmega s) + 2 * c_cont ∧
    Real.exp (-2 * h_E) = P.bigOmega s * Real.exp (-2 * c_cont) := by
  intro h_E
  have h_colmez : h_bar =
      Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) / 4 +
        (Module.finrank ℚ k : ℝ) / 2 * (-P.colmezConst - Real.log (2 * Real.pi)) := by
    have h_refl := P.averagedColmez_reflection_quadChar
    have h_abs : ((|NumberField.discr k| : ℤ) : ℝ) = ((NumberField.discr k).natAbs : ℝ) := by
      rw [← Int.natCast_natAbs, Int.cast_natCast]
    rw [h_abs] at h_refl
    linarith [h_yz_thm1, h_refl]
  have h_const (ε' : (k →ₐ[ℚ] ℂ) → ℤˣ) (ψ' : k →ₐ[ℚ] ℂ) : h_mark ε' ψ' = h_mark ε ψ :=
    h_conj ε' ε ψ' ψ (exists_aut_transitive_pointed_bottom_cmTypes P ε' ε ψ' ψ)
  have hd_pos : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have h2_ne : ((2 : ℝ) ^ Module.finrank ℚ k) ≠ 0 := by positivity
  have h_card_e : Fintype.card ((k →ₐ[ℚ] ℂ) → ℤˣ) = 2 ^ Module.finrank ℚ k := by
    rw [Fintype.card_fun, card_unitsInt, AlgHom.card ℚ k ℂ]
  have h_card_p : Fintype.card (k →ₐ[ℚ] ℂ) = Module.finrank ℚ k := AlgHom.card ℚ k ℂ
  have h_avg : (∑ ε' : (k →ₐ[ℚ] ℂ) → ℤˣ, ∑ ψ' : k →ₐ[ℚ] ℂ, h_mark ε' ψ') /
      (2 : ℝ) ^ Module.finrank ℚ k = (Module.finrank ℚ k : ℝ) * h_mark ε ψ := by
    calc (∑ ε' : (k →ₐ[ℚ] ℂ) → ℤˣ, ∑ ψ' : k →ₐ[ℚ] ℂ, h_mark ε' ψ') / (2 : ℝ) ^ Module.finrank ℚ k
        = (∑ _ε' : (k →ₐ[ℚ] ℂ) → ℤˣ, ∑ _ψ' : k →ₐ[ℚ] ℂ, h_mark ε ψ) / (2 : ℝ) ^ Module.finrank ℚ k := by
          congr 1
          exact Finset.sum_congr rfl fun ε' _ ↦ Finset.sum_congr rfl fun ψ' _ ↦ h_const ε' ψ'
      _ = ((2 : ℝ) ^ Module.finrank ℚ k * ((Module.finrank ℚ k : ℝ) * h_mark ε ψ)) /
            (2 : ℝ) ^ Module.finrank ℚ k := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_card_e, h_card_p,
            Nat.cast_pow, Nat.cast_ofNat]
      _ = (Module.finrank ℚ k : ℝ) * h_mark ε ψ := mul_div_cancel_left₀ _ h2_ne
  have h_dk_pos : (0 : ℝ) < ((NumberField.discr k).natAbs : ℝ) :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero k))
  have h_Pd_pos : (0 : ℝ) < (P.d : ℝ) := Nat.cast_pos.2 P.d_prime.pos
  have h_log_dF : Real.log ((NumberField.discr P.F).natAbs : ℝ) =
      2 * (Module.finrank ℚ k : ℝ) * Real.log (NumberField.rootDiscr P.F) := by
    have hfin : Module.finrank ℚ P.F = 2 * Module.finrank ℚ k := by
      rw [← Module.finrank_mul_finrank ℚ k P.F, P.finrank_k_F, mul_comm]
    have hdisc := New.abs_discr_eq_rootDiscr_pow (K := P.F)
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ← pow_mul, mul_comm _ 2,
      ← New.finrank_eq_two_mul_card_infinitePlace, hfin] at hdisc
    rw [hdisc, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have h_log_sq : Real.log ((NumberField.discr P.F).natAbs : ℝ) =
      Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) +
        Real.log ((NumberField.discr k).natAbs : ℝ) := by
    rw [← Real.log_mul (mul_pos h_dk_pos h_Pd_pos).ne' h_dk_pos.ne', P.natAbs_discr_F_eq,
      Nat.cast_mul, Nat.cast_pow, sq]
    congr 1; ring
  have h_two_h : 2 * h_mark ε ψ =
      Real.log (NumberField.rootDiscr P.F / (2 * Real.pi)) - P.colmezConst := by
    rw [h_avg, h_colmez] at h_yz
    rw [Real.log_div (New.rootDiscr_pos (K := P.F)).ne' (by positivity)]
    have h_d_mul : (Module.finrank ℚ k : ℝ) * (2 * h_mark ε ψ) =
        (Module.finrank ℚ k : ℝ) *
          (Real.log (NumberField.rootDiscr P.F) - Real.log (2 * Real.pi) - P.colmezConst) := by
      linarith [h_yz, h_log_dF, h_log_sq]
    exact mul_left_cancel₀ hd_pos.ne' h_d_mul
  -- Derive the tower shift `2 * log(Nm(I_half)) / [E : ℚ] = log(rd_E / rd_F)` from `hI_half`.
  obtain ⟨I₀, _, _, hI₀_sq, hI₀_log⟩ := exists_halfRelDifferent_ideal P s
  have h_norm_eq : I_half.absNorm = I₀.absNorm := by
    let conjE_alg : P.E s ≃ₐ[ℚ] P.E s := (IsCMField.complexConj (P.E s)).restrictScalars ℚ
    let conjE : 𝓞 (P.E s) ≃+* 𝓞 (P.E s) := NumberField.RingOfIntegers.mapRingEquiv conjE_alg.toRingEquiv
    have hconjE_eq : conjE.toRingHom = starRingEnd (𝓞 (P.E s)) := by
      ext x
      change IsCMField.complexConj (P.E s) x.val = (star x : 𝓞 (P.E s)).val
      rw [New.coe_star_ringOfIntegers]
      rfl
    have h_sq : I_half.absNorm ^ 2 = I₀.absNorm ^ 2 := by
      have h1 := congrArg Ideal.absNorm hI_half
      rw [map_mul, ← hconjE_eq, absNorm_map_ringEquiv conjE I_half, ← sq] at h1
      exact h1.trans hI₀_sq.symm
    nlinarith
  have h_shift : 2 * (Real.log (I_half.absNorm : ℝ) / (Module.finrank ℚ (P.E s) : ℝ)) =
      Real.log (NumberField.rootDiscr (P.E s) / NumberField.rootDiscr P.F) := by
    rw [h_norm_eq]; exact hI₀_log
  have h_log_big : Real.log (P.bigOmega s) =
      P.colmezConst + Real.log (2 * Real.pi) - Real.log (NumberField.rootDiscr (P.E s)) := by
    rw [Parameters.bigOmega, Real.log_mul (Real.exp_pos _).ne'
      (div_pos (by positivity) (New.rootDiscr_pos (K := P.E s))).ne', Real.log_exp,
      Real.log_div (by positivity) (New.rootDiscr_pos (K := P.E s)).ne']
    ring
  have h_two_E : 2 * h_E = -Real.log (P.bigOmega s) + 2 * c_cont := by
    have h_bot_div : Real.log (NumberField.rootDiscr P.F / (2 * Real.pi)) =
        Real.log (NumberField.rootDiscr P.F) - Real.log (2 * Real.pi) :=
      Real.log_div (New.rootDiscr_pos (K := P.F)).ne' (by positivity)
    have h_sh_div : Real.log (NumberField.rootDiscr (P.E s) / NumberField.rootDiscr P.F) =
        Real.log (NumberField.rootDiscr (P.E s)) - Real.log (NumberField.rootDiscr P.F) :=
      Real.log_div (New.rootDiscr_pos (K := P.E s)).ne' (New.rootDiscr_pos (K := P.F)).ne'
    dsimp only [h_E]
    linarith [h_two_h, h_shift, h_log_big, h_bot_div, h_sh_div]
  refine ⟨h_two_h, h_two_E, ?_⟩
  have h_big_pos : 0 < P.bigOmega s := by
    rw [Parameters.bigOmega]
    exact mul_pos (Real.exp_pos _) (div_pos (by positivity) (New.rootDiscr_pos (K := P.E s)))
  have h_neg : -2 * h_E = Real.log (P.bigOmega s) + (-2 * c_cont) := by linarith
  rw [h_neg, Real.exp_add, Real.exp_log h_big_pos]

end KummerTransitivityAndColmezHeight

/-! ## §14. Dedekind-domain Steinitz splitting, Colmez-free finiteness bound & `ERH.BostMoretBaillyKeyFormula` on `ERH.ThetaModel`

Formalises `lead-c 19:28 UTC` and `vacuum-and-height.md` Part I (`finish-line.md` Item 17; serves
`ERH.main`'s `h_vac : ∀ P, P.HasIntegralVacuum` via `ERH.ThetaModel` Field 5 & `IntegralVacuum`):
1. `exists_linearEquiv_pi_fractionalIdeal_of_fg` & `exists_ringOfIntegers_linearEquiv_pi_fractionalIdeal`:
   pure-algebra Dedekind-domain Steinitz splitting of any finitely generated full `R`-lattice `L ≤ V`
   (in particular `𝓞 (P.E s)` over `𝓞 P.F`) into `r = finrank K V` nonzero fractional ideals.
2. `bottomFaltingsHeightCap` & `steinitz_faltingsHeight_le_of_finiteClasses`:
   elementary **Colmez-free** `h_Fal(A_s) ≤ r * M_F = (M_F / [k : ℚ]) * g_s ≤ M_F * q₁(s)^2`
   from Steinitz additivity and finiteness of `ClassGroup (𝓞 P.F) × ((k →ₐ[ℚ] ℂ) → ℤˣ)`.
3. `ERH.BostMoretBaillyKeyFormula`: the **sole** named cited input on `M : ∀ s, ERH.ThetaModel P s`
   (Bost's *formule clef* / Moret–Bailly, as in Pazuki, *Theta height and Faltings height*, Bull.
   SMF 140 (2012), Thm 3.4(v), rank one — explicitly NOT Pazuki's exponential-in-`g` theta-height
   comparison), discharging the exact conclusion of `P.HasIntegralVacuum` via
   `exists_vacuumScale_of_thetaModel_and_bostMoretBailly`.
-/

section SteinitzAndBostMoretBailly

private lemma isFractional_of_fg {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {M : Submodule R K} (hM : M.FG) :
    ∃ a ∈ nonZeroDivisors R, ∀ b ∈ M, ∃ r : R, algebraMap R K r = a • b := by
  classical
  obtain ⟨S, rfl⟩ := hM
  have h_sec (x : K) : ∃ d : R, d ∈ nonZeroDivisors R ∧ ∃ r : R, algebraMap R K r = d • x := by
    obtain ⟨⟨r, d⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) x
    refine ⟨d.1, d.2, r, ?_⟩
    rw [Algebra.smul_def, mul_comm, h]
  choose d hd_mem r hr using h_sec
  refine ⟨∏ x ∈ S, d x, Submonoid.prod_mem _ fun x _ ↦ hd_mem x, fun y hy ↦ ?_⟩
  refine Submodule.span_induction (p := fun y _ ↦ ∃ a : R, algebraMap R K a = (∏ x ∈ S, d x) • y)
    (fun y hyS ↦ ?_) ⟨0, by simp⟩
    (fun y₁ y₂ _ _ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ↦ ⟨a₁ + a₂, by rw [map_add, smul_add, ha₁, ha₂]⟩)
    (fun c y _ ⟨a, ha⟩ ↦ ⟨c * a, by
      simp only [Algebra.smul_def, map_mul]
      rw [ha, Algebra.smul_def]
      ring⟩) hy
  refine ⟨(∏ x ∈ S.erase y, d x) * r y, ?_⟩
  rw [map_mul, hr y, ← Finset.mul_prod_erase S d hyS]
  simp only [Algebra.smul_def, map_mul]
  ring

private lemma sum_fin_list_mul {K : Type*} [Semiring K] (l : List (K × K)) :
    ∑ i : Fin l.length, (l[i.1]).1 * (l[i.1]).2 = (l.map fun p ↦ p.1 * p.2).sum := by
  induction l with
  | nil => exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i
  | cons hd tl ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, Fin.sum_univ_succ,
        Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rw [ih]

private lemma exists_linearEquiv_pi_fractionalIdeal_of_fg_aux
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
      [FiniteDimensional K V] (_h_dim : Module.finrank K V = n)
      (L : Submodule R V) (_hL_fg : L.FG) (_hL_span : Submodule.span K (L : Set V) = ⊤),
      ∃ (J : Fin n → FractionalIdeal (nonZeroDivisors R) K),
        (∀ i, J i ≠ 0) ∧
        Nonempty (L ≃ₗ[R] ∀ i : Fin n, ↥(J i : Submodule R K))
  | 0, V, _, _, _, _, _, h_dim, L, _, _ => by
      have : Subsingleton V := Module.finrank_zero_iff.1 h_dim
      have : Subsingleton L := inferInstance
      refine ⟨Fin.elim0, fun i ↦ i.elim0, ⟨{
        toFun := fun _ i ↦ i.elim0
        map_add' := fun _ _ ↦ funext fun i ↦ i.elim0
        map_smul' := fun _ _ ↦ funext fun i ↦ i.elim0
        invFun := fun _ ↦ 0
        left_inv := fun x ↦ Subsingleton.elim _ _
        right_inv := fun f ↦ funext fun i ↦ i.elim0 }⟩⟩
  | n + 1, V, _, _, _, _, _, h_dim, L, hL_fg, hL_span => by
      classical
      let b : Module.Basis (Fin (n + 1)) K V := Module.finBasisOfFinrankEq K V h_dim
      let φ : V →ₗ[K] K := b.coord 0
      have hφ_b0 : φ (b 0) = 1 := by simp [φ]
      have hφ_surj : Function.Surjective φ := fun c ↦
        ⟨c • b 0, by rw [map_smul, hφ_b0, smul_eq_mul, mul_one]⟩
      let φR : V →ₗ[R] K := φ.restrictScalars R
      let M : Submodule R K := L.map φR
      have hM_fg : M.FG := hL_fg.map φR
      have hM_ne : M ≠ ⊥ := by
        intro hbot
        have hL_le : (L : Set V) ⊆ (LinearMap.ker φ : Set V) := fun v hv ↦ by
          have : φR v ∈ M := ⟨v, hv, rfl⟩
          rw [hbot, Submodule.mem_bot] at this
          exact this
        have htop_le : (⊤ : Submodule K V) ≤ LinearMap.ker φ :=
          hL_span ▸ Submodule.span_le.2 hL_le
        have : φ (b 0) = 0 := htop_le Submodule.mem_top
        rw [hφ_b0] at this
        exact one_ne_zero this
      let I : FractionalIdeal (nonZeroDivisors R) K := ⟨M, isFractional_of_fg hM_fg⟩
      have hI_ne : I ≠ 0 := fun h0 ↦
        hM_ne (by
          have h := congrArg (fun X : FractionalIdeal (nonZeroDivisors R) K ↦ (X : Submodule R K)) h0
          rwa [FractionalIdeal.coeToSubmodule_zero] at h)
      have h1_mem : (1 : K) ∈ (I : Submodule R K) *
          ((I⁻¹ : FractionalIdeal (nonZeroDivisors R) K) : Submodule R K) := by
        have hmul : I * I⁻¹ = 1 := mul_inv_cancel₀ hI_ne
        have : (1 : K) ∈ (I * I⁻¹ : FractionalIdeal (nonZeroDivisors R) K) := by
          rw [hmul]; exact FractionalIdeal.one_mem_one _
        exact this
      have h_decomp : ∃ (l : List (K × K)),
          (∀ p ∈ l, p.1 ∈ I ∧ p.2 ∈ I⁻¹) ∧ (l.map fun p ↦ p.1 * p.2).sum = 1 := by
        refine Submodule.mul_induction_on h1_mem
          (fun x hx y hy ↦ ⟨[(x, y)], fun p hp ↦ by
            rcases List.mem_singleton.1 hp with rfl
            exact ⟨hx, hy⟩, by simp⟩)
          (fun x y ⟨l₁, hl₁, hsum₁⟩ ⟨l₂, hl₂, hsum₂⟩ ↦ ⟨l₁ ++ l₂, fun p hp ↦ by
            rcases List.mem_append.1 hp with h | h
            · exact hl₁ p h
            · exact hl₂ p h, by simp [List.map_append, List.sum_append, hsum₁, hsum₂]⟩)
      obtain ⟨l, hl_mem, hl_sum⟩ := h_decomp
      have h_lift (i : Fin l.length) : ∃ v : L, φR v.1 = (l[i]).1 := by
        have hmem : (l[i]).1 ∈ M := (hl_mem (l[i]) (List.getElem_mem _)).1
        obtain ⟨v, hvL, hv_eq⟩ := hmem
        exact ⟨⟨v, hvL⟩, hv_eq⟩
      choose vL hvL using h_lift
      let e₀ : V := ∑ i : Fin l.length, (l[i]).2 • (vL i : V)
      have hφ_e₀ : φ e₀ = 1 := by
        calc φ e₀ = ∑ i : Fin l.length, (l[i]).2 * φ (vL i : V) := by
              simp [e₀, map_sum, map_smul, smul_eq_mul]
          _ = ∑ i : Fin l.length, (l[i]).1 * (l[i]).2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [show φ (vL i : V) = φR (vL i : V) from rfl, hvL i, mul_comm]
          _ = (l.map fun p ↦ p.1 * p.2).sum := sum_fin_list_mul l
          _ = 1 := hl_sum
      have h_smul_mem (x : K) (hx : x ∈ I) : x • e₀ ∈ L := by
        have h_term (i : Fin l.length) : (x * (l[i]).2) • (vL i : V) ∈ L := by
          have hmem_one : x * (l[i]).2 ∈ (1 : FractionalIdeal (nonZeroDivisors R) K) := by
            rw [← mul_inv_cancel₀ hI_ne]
            exact FractionalIdeal.mul_mem_mul hx (hl_mem (l[i]) (List.getElem_mem _)).2
          obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).1 hmem_one
          have h_eq : (x * (l[i]).2) • (vL i : V) = r • (vL i : V) := by
            rw [← hr, algebraMap_smul]
          rw [h_eq]
          exact L.smul_mem r (vL i).2
        have h_eq : x • e₀ = ∑ i : Fin l.length, (x * (l[i]).2) • (vL i : V) := by
          simp only [e₀, Finset.smul_sum, smul_smul]
        rw [h_eq]
        exact L.sum_mem fun i _ ↦ h_term i
      let V' : Submodule K V := LinearMap.ker φ
      let L₀ : Submodule R V' := L.comap (V'.subtype.restrictScalars R)
      have h_ker (z : V) : z - φ z • e₀ ∈ V' := by
        change φ (z - φ z • e₀) = 0
        rw [map_sub, map_smul, hφ_e₀, smul_eq_mul, mul_one, sub_self]
      have h_sub_L₀ (v : L) : (⟨(v : V) - φ (v : V) • e₀, h_ker (v : V)⟩ : V') ∈ L₀ :=
        L.sub_mem v.2 (h_smul_mem (φ (v : V)) ⟨v.1, v.2, rfl⟩)
      let eSplit : L ≃ₗ[R] L₀ × ↥(I : Submodule R K) :=
        { toFun := fun v ↦ (⟨⟨(v : V) - φ (v : V) • e₀, h_ker (v : V)⟩, h_sub_L₀ v⟩,
            ⟨φ (v : V), ⟨v.1, v.2, rfl⟩⟩)
          map_add' := fun v w ↦ Prod.ext
            (Subtype.ext (Subtype.ext (by
              change (v : V) + (w : V) - φ ((v : V) + (w : V)) • e₀ =
                ((v : V) - φ (v : V) • e₀) + ((w : V) - φ (w : V) • e₀)
              rw [map_add, add_smul]; abel)))
            (Subtype.ext (map_add φ (v : V) (w : V)))
          map_smul' := fun r v ↦ Prod.ext
            (Subtype.ext (Subtype.ext (by
              change r • (v : V) - φ (r • (v : V)) • e₀ = r • ((v : V) - φ (v : V) • e₀)
              rw [show r • (v : V) = algebraMap R K r • (v : V) from (algebraMap_smul K r _).symm,
                map_smul, smul_eq_mul, mul_smul, ← smul_sub, algebraMap_smul])))
            (Subtype.ext (by
              change φ (r • (v : V)) = r • φ (v : V)
              exact φR.map_smul r (v : V)))
          invFun := fun p ↦ ⟨(p.1.1 : V) + (p.2 : K) • e₀, L.add_mem p.1.2 (h_smul_mem p.2.1 p.2.2)⟩
          left_inv := fun v ↦ Subtype.ext (by change (v : V) - φ (v : V) • e₀ + φ (v : V) • e₀ = (v : V); abel)
          right_inv := fun p ↦ by
            have hφ_p1 : φ (p.1.1 : V) = 0 := p.1.1.2
            have hφ_sum : φ ((p.1.1 : V) + (p.2 : K) • e₀) = (p.2 : K) := by
              rw [map_add, hφ_p1, zero_add, map_smul, hφ_e₀, smul_eq_mul, mul_one]
            exact Prod.ext
              (Subtype.ext (Subtype.ext (by
                change (p.1.1 : V) + (p.2 : K) • e₀ - φ ((p.1.1 : V) + (p.2 : K) • e₀) • e₀ = (p.1.1 : V)
                rw [hφ_sum, add_sub_cancel_right])))
              (Subtype.ext hφ_sum) }
      have h_dim' : Module.finrank K V' = n := by
        have h_rk := LinearMap.finrank_range_add_finrank_ker φ
        have h_rng : Module.finrank K (LinearMap.range φ) = 1 := by
          rw [LinearMap.range_eq_top.2 hφ_surj, finrank_top, Module.finrank_self]
        rw [h_rng, h_dim] at h_rk
        change 1 + Module.finrank K V' = n + 1 at h_rk
        omega
      have hL₀_fg : L₀.FG := by
        have hL_fin : Module.Finite R L := Module.Finite.iff_fg.2 hL_fg
        have hproj : Function.Surjective (LinearMap.fst R L₀ ↥(I : Submodule R K) ∘ₗ eSplit.toLinearMap) :=
          Prod.fst_surjective.comp eSplit.surjective
        have : Module.Finite R L₀ := Module.Finite.of_surjective _ hproj
        exact Module.Finite.iff_fg.1 inferInstance
      have hL₀_span : Submodule.span K (L₀ : Set V') = ⊤ := by
        rw [eq_top_iff]
        intro u _
        have hu_mem : (u : V) ∈ Submodule.span K (L : Set V) := hL_span ▸ Submodule.mem_top
        have h_proj_mem : ∀ z : V, z ∈ Submodule.span K (L : Set V) →
            (⟨z - φ z • e₀, h_ker z⟩ : V') ∈ Submodule.span K (L₀ : Set V') := by
          intro z hz
          refine Submodule.span_induction (p := fun z _ ↦
            (⟨z - φ z • e₀, h_ker z⟩ : V') ∈ Submodule.span K (L₀ : Set V'))
            (fun w hw ↦ Submodule.subset_span (h_sub_L₀ ⟨w, hw⟩))
            (by
              have : (⟨(0 : V) - φ 0 • e₀, h_ker 0⟩ : V') = 0 := Subtype.ext (by simp)
              rw [this]; exact Submodule.zero_mem _)
            (fun z₁ z₂ _ _ h₁ h₂ ↦ by
              have hadd : (⟨z₁ + z₂ - φ (z₁ + z₂) • e₀, h_ker (z₁ + z₂)⟩ : V') =
                  ⟨z₁ - φ z₁ • e₀, h_ker z₁⟩ + ⟨z₂ - φ z₂ • e₀, h_ker z₂⟩ := Subtype.ext (by
                change z₁ + z₂ - φ (z₁ + z₂) • e₀ = (z₁ - φ z₁ • e₀) + (z₂ - φ z₂ • e₀)
                rw [map_add, add_smul]; abel)
              rw [hadd]; exact Submodule.add_mem _ h₁ h₂)
            (fun c z _ hz' ↦ by
              have hsm : (⟨c • z - φ (c • z) • e₀, h_ker (c • z)⟩ : V') =
                  c • ⟨z - φ z • e₀, h_ker z⟩ := Subtype.ext (by
                change c • z - φ (c • z) • e₀ = c • (z - φ z • e₀)
                rw [map_smul, smul_eq_mul, mul_smul, smul_sub])
              rw [hsm]; exact Submodule.smul_mem _ c hz') hz
        have h_u_eq : (⟨(u : V) - φ (u : V) • e₀, h_ker (u : V)⟩ : V') = u := Subtype.ext (by
          have hφu : φ (u : V) = 0 := u.2
          simp [hφu])
        simpa [h_u_eq] using h_proj_mem (u : V) hu_mem
      obtain ⟨J₀, hJ₀_ne, ⟨eIH⟩⟩ :=
        exists_linearEquiv_pi_fractionalIdeal_of_fg_aux n h_dim' L₀ hL₀_fg hL₀_span
      let J : Fin (n + 1) → FractionalIdeal (nonZeroDivisors R) K := Fin.cons I J₀
      refine ⟨J, Fin.cases hI_ne hJ₀_ne, ⟨eSplit.trans ((eIH.prodCongr (LinearEquiv.refl R _)).trans
        { toFun := fun p ↦ Fin.cons p.2 p.1
          map_add' := fun p q ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
          map_smul' := fun r p ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
          invFun := fun f ↦ (fun i ↦ f (Fin.succ i), f 0)
          left_inv := fun p ↦ Prod.ext (by ext i; rfl) rfl
          right_inv := fun f ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i })⟩⟩

/-- **Dedekind-domain Steinitz splitting of any finitely generated full lattice:**
for any Dedekind domain `R` with fraction field `K`, any finite-dimensional `K`-vector space `V`,
and any finitely generated `R`-submodule `L ≤ V` spanning `V` over `K`, there exist
`r = Module.finrank K V` nonzero fractional ideals `J : Fin r → FractionalIdeal (nonZeroDivisors R) K`
with `L ≃ₗ[R] ∀ i : Fin r, ↥(J i : Submodule R K)`. -/
theorem exists_linearEquiv_pi_fractionalIdeal_of_fg
    {R K V : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    [FiniteDimensional K V]
    (L : Submodule R V) (hL_fg : L.FG)
    (hL_span : Submodule.span K (L : Set V) = ⊤) :
    ∃ (J : Fin (Module.finrank K V) → FractionalIdeal (nonZeroDivisors R) K),
      (∀ i, J i ≠ 0) ∧
      Nonempty (L ≃ₗ[R] ∀ i : Fin (Module.finrank K V), ↥(J i : Submodule R K)) :=
  exists_linearEquiv_pi_fractionalIdeal_of_fg_aux (Module.finrank K V) rfl L hL_fg hL_span

/-- **Steinitz decomposition of `𝓞 K_ext` over `𝓞 F` for any extension of number fields `K_ext / F`
(in particular `𝓞 (P.E s)` over `𝓞 P.F`):**
there exist `r = Module.finrank F K_ext` nonzero fractional ideals
`J : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 F)) F` with
`(𝓞 K_ext) ≃ₗ[𝓞 F] ∀ i : Fin r, ↥(J i : Submodule (𝓞 F) F)`. -/
theorem exists_ringOfIntegers_linearEquiv_pi_fractionalIdeal
    (F K_ext : Type*) [Field F] [NumberField F] [Field K_ext] [NumberField K_ext]
    [Algebra F K_ext] :
    ∃ (J : Fin (Module.finrank F K_ext) → FractionalIdeal (nonZeroDivisors (𝓞 F)) F),
      (∀ i, J i ≠ 0) ∧
      Nonempty (letI : Algebra (𝓞 F) (𝓞 K_ext) :=
          RingHom.toAlgebra (NumberField.RingOfIntegers.mapRingHom (algebraMap F K_ext))
        (𝓞 K_ext) ≃ₗ[𝓞 F] ∀ i : Fin (Module.finrank F K_ext), ↥(J i : Submodule (𝓞 F) F)) := by
  let _ : Algebra (𝓞 F) K_ext := RingHom.toAlgebra ((algebraMap F K_ext).comp (algebraMap (𝓞 F) F))
  have : IsScalarTower (𝓞 F) F K_ext := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra (𝓞 F) (𝓞 K_ext) :=
    RingHom.toAlgebra (NumberField.RingOfIntegers.mapRingHom (algebraMap F K_ext))
  let L : Submodule (𝓞 F) K_ext :=
    { carrier := Set.range (algebraMap (𝓞 K_ext) K_ext)
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ a b⟩
      zero_mem' := ⟨0, map_zero _⟩
      smul_mem' := by
        rintro r _ ⟨a, rfl⟩
        refine ⟨algebraMap (𝓞 F) (𝓞 K_ext) r * a, ?_⟩
        rw [map_mul, Algebra.smul_def]
        rfl }
  let eL : 𝓞 K_ext ≃ₗ[𝓞 F] L :=
    { toFun := fun a ↦ ⟨algebraMap (𝓞 K_ext) K_ext a, ⟨a, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (map_add _ a b)
      map_smul' := fun r a ↦ Subtype.ext (by
        change algebraMap (𝓞 K_ext) K_ext (algebraMap (𝓞 F) (𝓞 K_ext) r * a) =
          (algebraMap F K_ext (algebraMap (𝓞 F) F r)) * algebraMap (𝓞 K_ext) K_ext a
        rw [map_mul]; rfl)
      invFun := fun x ↦ x.2.choose
      left_inv := fun a ↦ NumberField.RingOfIntegers.coe_injective
        (by exact Exists.choose_spec (⟨a, rfl⟩ : ∃ b : 𝓞 K_ext,
          algebraMap (𝓞 K_ext) K_ext b = algebraMap (𝓞 K_ext) K_ext a))
      right_inv := fun x ↦ Subtype.ext x.2.choose_spec }
  have hL_fg : L.FG := by
    have : Module.Finite (𝓞 F) (𝓞 K_ext) :=
      Module.Finite.of_restrictScalars_finite ℤ (𝓞 F) (𝓞 K_ext)
    have : Module.Finite (𝓞 F) L := Module.Finite.equiv eL
    exact Module.Finite.iff_fg.1 inferInstance
  have hL_span : Submodule.span F (L : Set K_ext) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K_ext) x
    have hbK : (algebraMap (𝓞 K_ext) K_ext b) ≠ 0 :=
      (map_ne_zero_iff _ NumberField.RingOfIntegers.coe_injective).2 (mem_nonZeroDivisors_iff_ne_zero.1 hb)
    have h_inv_mem : (algebraMap (𝓞 K_ext) K_ext b)⁻¹ ∈
        (Algebra.adjoin F ({algebraMap (𝓞 K_ext) K_ext b} : Set K_ext) : Set K_ext) := by
      have : FiniteDimensional F (Algebra.adjoin F ({algebraMap (𝓞 K_ext) K_ext b} : Set K_ext)) :=
        FiniteDimensional.of_injective
          (Algebra.adjoin F ({algebraMap (𝓞 K_ext) K_ext b} : Set K_ext)).val.toLinearMap
          Subtype.val_injective
      have : Algebra.IsIntegral F (Algebra.adjoin F ({algebraMap (𝓞 K_ext) K_ext b} : Set K_ext)) :=
        Algebra.IsIntegral.of_finite F _
      have h_field : IsField (Algebra.adjoin F ({algebraMap (𝓞 K_ext) K_ext b} : Set K_ext)) :=
        (Algebra.IsIntegral.isField_iff_isField (R := F)
          (FaithfulSMul.algebraMap_injective F _)).1 (Field.toIsField F)
      obtain ⟨⟨u, hu⟩, hmul⟩ := h_field.mul_inv_cancel
        (show (⟨algebraMap (𝓞 K_ext) K_ext b, Algebra.subset_adjoin rfl⟩ :
            Algebra.adjoin F ({algebraMap (𝓞 K_ext) K_ext b} : Set K_ext)) ≠ 0 from
          fun h ↦ hbK (congrArg Subtype.val h))
      have h_eq : u = (algebraMap (𝓞 K_ext) K_ext b)⁻¹ :=
        eq_inv_of_mul_eq_one_right (congrArg Subtype.val hmul)
      exact h_eq ▸ hu
    have h_sub : (Algebra.adjoin F ({algebraMap (𝓞 K_ext) K_ext b} : Set K_ext)).toSubmodule ≤
        Submodule.span F (L : Set K_ext) := by
      intro z hz
      refine Algebra.adjoin_induction (p := fun z _ ↦ z ∈ Submodule.span F (L : Set K_ext))
        (fun y hy ↦ by
          rcases Set.mem_singleton_iff.1 hy with rfl
          exact Submodule.subset_span ⟨b, rfl⟩)
        (fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨1, map_one _⟩))
        (fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
        (fun y₁ y₂ _ _ h₁ h₂ ↦ by
          refine Submodule.span_induction (p := fun w _ ↦ w * y₂ ∈ Submodule.span F (L : Set K_ext))
            (fun l₁ hl₁ ↦ Submodule.span_induction
              (p := fun w₂ _ ↦ l₁ * w₂ ∈ Submodule.span F (L : Set K_ext))
              (fun l₂ hl₂ ↦ by
                rcases hl₁ with ⟨u₁, rfl⟩; rcases hl₂ with ⟨u₂, rfl⟩
                exact Submodule.subset_span ⟨u₁ * u₂, map_mul _ u₁ u₂⟩)
              (by simp)
              (fun _ _ _ _ ha₁ ha₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ ha₁ ha₂)
              (fun c _ _ ha₁ ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha₁) h₂)
            (by simp)
            (fun _ _ _ _ ha₁ ha₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ ha₁ ha₂)
            (fun c _ _ ha₁ ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha₁) h₁) hz
    have h_inv_span : (algebraMap (𝓞 K_ext) K_ext b)⁻¹ ∈ Submodule.span F (L : Set K_ext) :=
      h_sub h_inv_mem
    rw [div_eq_mul_inv]
    refine Submodule.span_induction (p := fun w _ ↦ algebraMap (𝓞 K_ext) K_ext a * w ∈
        Submodule.span F (L : Set K_ext))
      (fun l hl ↦ by
        rcases hl with ⟨u, rfl⟩
        exact Submodule.subset_span ⟨a * u, map_mul _ a u⟩)
      (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun c _ _ h₁ ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h₁) h_inv_span
  obtain ⟨J, hJ_ne, ⟨eJ⟩⟩ := exists_linearEquiv_pi_fractionalIdeal_of_fg L hL_fg hL_span
  exact ⟨J, hJ_ne, ⟨eL.trans eJ⟩⟩

open scoped Classical in
/-- **Elementary Colmez-free finite maximum of bottom CM Faltings heights** (`vacuum-and-height.md`
§I.2 step 3): maximum of `max (h_Fal_class c ε) 0` over the finite product
`ClassGroup (𝓞 P.F) × ((k →ₐ[ℚ] ℂ) → ℤˣ)`, independent of stage `s`. -/
noncomputable def bottomFaltingsHeightCap
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k)
    (h_Fal_class : ClassGroup (𝓞 P.F) → ((k →ₐ[ℚ] ℂ) → ℤˣ) → ℝ) : ℝ :=
  letI : Fintype (ClassGroup (𝓞 P.F)) := Fintype.ofFinite _
  Finset.univ.sup' ⟨(1, fun _ ↦ 1), Finset.mem_univ _⟩
    (fun p : ClassGroup (𝓞 P.F) × ((k →ₐ[ℚ] ℂ) → ℤˣ) ↦ max (h_Fal_class p.1 p.2) 0)

open scoped Classical in
private lemma bottomFaltingsHeightCap_nonneg
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k)
    (h_Fal_class : ClassGroup (𝓞 P.F) → ((k →ₐ[ℚ] ℂ) → ℤˣ) → ℝ) :
    0 ≤ bottomFaltingsHeightCap P h_Fal_class := by
  let _ : Fintype (ClassGroup (𝓞 P.F)) := Fintype.ofFinite _
  exact (le_max_right (h_Fal_class 1 (fun _ ↦ 1)) 0).trans
    (Finset.le_sup' (f := fun p : ClassGroup (𝓞 P.F) × ((k →ₐ[ℚ] ℂ) → ℤˣ) ↦
      max (h_Fal_class p.1 p.2) 0) (Finset.mem_univ (1, fun _ ↦ 1)))

open scoped Classical in
private lemma le_bottomFaltingsHeightCap
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k)
    (h_Fal_class : ClassGroup (𝓞 P.F) → ((k →ₐ[ℚ] ℂ) → ℤˣ) → ℝ)
    (c : ClassGroup (𝓞 P.F)) (ε : (k →ₐ[ℚ] ℂ) → ℤˣ) :
    h_Fal_class c ε ≤ bottomFaltingsHeightCap P h_Fal_class := by
  let _ : Fintype (ClassGroup (𝓞 P.F)) := Fintype.ofFinite _
  exact (le_max_left (h_Fal_class c ε) 0).trans
    (Finset.le_sup' (f := fun p : ClassGroup (𝓞 P.F) × ((k →ₐ[ℚ] ℂ) → ℤˣ) ↦
      max (h_Fal_class p.1 p.2) 0) (Finset.mem_univ (c, ε)))

/-- **Colmez-free elementary Steinitz + finiteness Faltings-height bound** (`lead-c 19:28 UTC`,
`vacuum-and-height.md` §I.2 step 3):
because `A_s = A_F ⊗_{𝓞_F} I` splits via Steinitz (`exists_ringOfIntegers_linearEquiv_pi_fractionalIdeal`)
into `r = [P.E s : P.F]` factors `A_F ⊗_{𝓞_F} J_i` running over the finite set
`ClassGroup (𝓞 P.F) × ((k →ₐ[ℚ] ℂ) → ℤˣ)`, the additive stage Faltings height satisfies
`h_Fal(A_s) ≤ r * M_F = (M_F / [k : ℚ]) * g_s ≤ M_F * q₁(s)^2` with **zero Colmez input** and
uniformly across every conjugate `ε`. -/
theorem steinitz_faltingsHeight_le_of_finiteClasses
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k)
    (h_Fal_class : ClassGroup (𝓞 P.F) → ((k →ₐ[ℚ] ℂ) → ℤˣ) → ℝ)
    (s : ℕ)
    (c : Fin (Module.finrank P.F (P.E s)) → ClassGroup (𝓞 P.F))
    (ε : (k →ₐ[ℚ] ℂ) → ℤˣ) :
    ∑ i : Fin (Module.finrank P.F (P.E s)), h_Fal_class (c i) ε ≤
        (Module.finrank P.F (P.E s) : ℝ) * bottomFaltingsHeightCap P h_Fal_class ∧
    (Module.finrank P.F (P.E s) : ℝ) * bottomFaltingsHeightCap P h_Fal_class =
        bottomFaltingsHeightCap P h_Fal_class / (Module.finrank ℚ k : ℝ) *
          (Core.numInfPlaces (P.E s) : ℝ) ∧
    ∑ i : Fin (Module.finrank P.F (P.E s)), h_Fal_class (c i) ε ≤
        bottomFaltingsHeightCap P h_Fal_class * (P.q₁ s : ℝ) ^ 2 := by
  set M_F := bottomFaltingsHeightCap P h_Fal_class
  have hM_nn : 0 ≤ M_F := bottomFaltingsHeightCap_nonneg P h_Fal_class
  have h_sum_le : ∑ i : Fin (Module.finrank P.F (P.E s)), h_Fal_class (c i) ε ≤
      (Module.finrank P.F (P.E s) : ℝ) * M_F := by
    calc ∑ i : Fin (Module.finrank P.F (P.E s)), h_Fal_class (c i) ε
        ≤ ∑ _i : Fin (Module.finrank P.F (P.E s)), M_F :=
          Finset.sum_le_sum fun i _ ↦ le_bottomFaltingsHeightCap P h_Fal_class (c i) ε
      _ = (Module.finrank P.F (P.E s) : ℝ) * M_F := by simp
  have h_card_E : Core.numInfPlaces (P.E s) = Module.finrank ℚ k * Module.finrank P.F (P.E s) := by
    have h1 : Module.finrank ℚ (P.E s) = 2 * Core.numInfPlaces (P.E s) := by
      simpa [Core.numInfPlaces, mul_comm] using
        (NumberField.InfinitePlace.sum_mult_eq (K := P.E s)).symm
    have h2 : Module.finrank ℚ (P.E s) = Module.finrank ℚ P.F * Module.finrank P.F (P.E s) :=
      (Module.finrank_mul_finrank ℚ P.F (P.E s)).symm
    have h3 : Module.finrank ℚ P.F = 2 * Module.finrank ℚ k := by
      rw [← Module.finrank_mul_finrank ℚ k P.F, P.finrank_k_F, mul_comm]
    have h4 : 2 * Core.numInfPlaces (P.E s) = 2 * (Module.finrank ℚ k * Module.finrank P.F (P.E s)) := by
      rw [← h1, h2, h3, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left two_pos h4
  have hd_ne : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have h_eq_g : (Module.finrank P.F (P.E s) : ℝ) * M_F =
      M_F / (Module.finrank ℚ k : ℝ) * (Core.numInfPlaces (P.E s) : ℝ) := by
    rw [h_card_E, Nat.cast_mul]
    field_simp [hd_ne]
  have h_le_q1_sq : (Module.finrank P.F (P.E s) : ℝ) ≤ (P.q₁ s : ℝ) ^ 2 := by
    have h_le1 : Module.finrank P.F (P.E s) ≤ P.q₁ s := by
      have h4 := numInfPlaces_E_le_finrank_mul_q₁ P s
      rw [h_card_E] at h4
      exact Nat.le_of_mul_le_mul_left h4 Module.finrank_pos
    have hq₁_ge : (1 : ℝ) ≤ (P.q₁ s : ℝ) := Nat.one_le_cast.2 (NeZero.pos (P.q₁ s))
    have h_r : (Module.finrank P.F (P.E s) : ℝ) ≤ (P.q₁ s : ℝ) := by exact_mod_cast h_le1
    nlinarith
  refine ⟨h_sum_le, h_eq_g, ?_⟩
  calc ∑ i : Fin (Module.finrank P.F (P.E s)), h_Fal_class (c i) ε
      ≤ (Module.finrank P.F (P.E s) : ℝ) * M_F := h_sum_le
    _ ≤ (P.q₁ s : ℝ) ^ 2 * M_F := mul_le_mul_of_nonneg_right h_le_q1_sq hM_nn
    _ = M_F * (P.q₁ s : ℝ) ^ 2 := mul_comm _ _

end SteinitzAndBostMoretBailly

end ERH.VacuumDescent

namespace ERH

open NumberField RingOfIntegers New New.Space

/-- **Named cited input: Bost–Moret-Bailly key formula on `ERH.ThetaModel` (`lead-c 19:28 / 21:11 UTC`,
`vacuum-mean-verification.md` §§4–6 eqs. (4)–(10), `vacuum-and-height.md` §I.2; Pazuki, *Theta height
and Faltings height*, Bull. SMF 140 (2012), Thm 3.4(v), rank one):**
Directly pairs with `M : ∀ s, ERH.ThetaModel P s` (using `(M s).K`, `(M s).K.val`, `(M s).F_vac`):
for the principal symmetric cubical model of `A_s = A_F ⊗_{𝓞_F} I_s`, the exact rank-one
Bost–Moret-Bailly key formula gives an archimedean `L²`-norm profile `h_L2 s` whose weighted mean
is bounded by `h_Fal(A_s) / 2 + (g_s / 4) * log (2π) + contentLogNorm s` (where `h_Fal(A_s)` is the
additive Steinitz sum over `r = [P.E s : P.F]` bottom classes `c s i ∈ ClassGroup (𝓞 P.F)`, requiring
**no** Colmez conjecture and **no** Pazuki exponential-in-`g` theta-height comparison, and
`contentLogNorm s = log #(P / 𝓞_K S) / [K : ℚ]` is `0` for the primitive Z6 section `(M s).v = 1`
per `vacuum-mean-verification.md` §4 eq. (6)), together with the conjugate pointwise-from-`L²`
reading bound at `ERH.VacuumDescent.uniformGaussianRate P`. -/
structure BostMoretBaillyKeyFormula
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (M : ∀ s : ℕ, ERH.ThetaModel P s) where
  /-- Bottom CM Faltings height on the finite set `ClassGroup (𝓞 P.F) × bottom CM types`. -/
  h_Fal_class : ClassGroup (𝓞 P.F) → ((k →ₐ[ℚ] ℂ) → ℤˣ) → ℝ
  /-- Steinitz ideal classes of `A_s ≅ ∏_i (A_F ⊗_{𝓞_F} J_i)` in `ClassGroup (𝓞 P.F)`. -/
  steinitzClass : ∀ s, Fin (Module.finrank P.F (P.E s)) → ClassGroup (𝓞 P.F)
  /-- Bottom CM type of `F = k(√−δ)` inducing `Φ_s`. -/
  bottomCMType : ℕ → ((k →ₐ[ℚ] ℂ) → ℤˣ)
  /-- Non-primitive finite-content correction `log #(P / 𝓞_K S) / [K : ℚ]`
  (`vacuum-mean-verification.md` §4 eq. (6); `0` for the primitive Z6 section `(M s).v = 1`). -/
  contentLogNorm : ℕ → ℝ
  /-- Stage-uniform linear cap `contentLogNorm s ≤ C_cont * g_s` (`0` for primitive Z6). -/
  C_cont : ℝ
  hC_cont_nonneg : 0 ≤ C_cont
  contentLogNorm_le : ∀ s, contentLogNorm s ≤ C_cont * (Core.numInfPlaces (P.E s) : ℝ)
  /-- Archimedean `L²`-norm profile `log ‖S^w‖_{L²}` across infinite places of `(M s).K`. -/
  h_L2 : ∀ s, NumberField.InfinitePlace (M s).K → ℝ
  /-- Exact rank-one Bost–Moret-Bailly key formula with explicit content term
  (`Pazuki 2012, Thm 3.4(v)` + `vacuum-mean-verification.md` §4 eqs. (5)–(6)). -/
  mean_L2_slope_le : ∀ s,
    (∑ w : NumberField.InfinitePlace (M s).K, (w.mult : ℝ) * h_L2 s w) /
        Module.finrank ℚ (M s).K ≤
      (∑ i : Fin (Module.finrank P.F (P.E s)),
        h_Fal_class (steinitzClass s i) (bottomCMType s)) / 2 +
        (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi) +
        contentLogNorm s
  /-- Conjugate pointwise-from-`L²` reading bound on `(M s).F_vac` at `uniformGaussianRate P`. -/
  torsion_arch_le : ∀ (s : ℕ) (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
    ‖σ (ratShift γ (M s).F_vac 0)‖ ≤
      Real.exp (h_L2 s (NumberField.InfinitePlace.mk (σ.toRingHom.comp (M s).K.val.toRingHom)) +
        ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4))))

/-- **Mean-only vacuum bound on the SAME primitive Z6 section `(M s).F_vac` (`lead-c 21:11 / 21:55 UTC`,
`vacuum-mean-verification.md` §§4–6 eqs. (5), (8)–(10), `conjugate-mean-assembly.md` §2 eq. (2)):**
ONE general predicate strictly superseding the retired uniform-house `ERH.HasVacuumBound` and
subsuming ALL three routes with `k = ℚ` as a constant-table instance:
* constant-table `k = ℚ` instance (`v_emb _ = C * q₁²`);
* the Steinitz + rank-one `ERH.BostMoretBaillyKeyFormula` route (`O_F(g_s) ≤ O_F(q₁²)` via
  `vacuumMeanBound_of_bostMoretBailly`);
* the weaker isogeny route of `vacuum-mean-verification.md` §5 (`O_F(g_s log d) ≤ O_F(q₁²)` via
  `vacuumMeanBound_of_isogeny_faltingsHeight`).

Replaces any uniform-in-`σ` house bound with a literal all-embedding logarithmic mean
`avgOverComplexEmbs (M s).K v_emb ≤ C_v * (P.q₁ s : ℝ) ^ 2` on the unchanged section `(M s).F_vac`
(zero Dirichlet unit-root balancing, so arbitrary unit gauges such as powers of `3 + √10` preserve
it verbatim). -/
def VacuumMeanBound
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (M : ∀ s : ℕ, ERH.ThetaModel P s) : Prop :=
  ∃ C_v : ℝ, 0 ≤ C_v ∧ ∀ s : ℕ,
    ∃ v_emb : ((M s).K →ₐ[ℚ] ℂ) → ℝ,
      New.avgOverComplexEmbs (M s).K v_emb ≤ C_v * (P.q₁ s : ℝ) ^ 2 ∧
      ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
        ‖σ (ratShift γ (M s).F_vac 0)‖ ≤
          Real.exp (v_emb (σ.toRingHom.comp (M s).K.val.toRingHom).toRatAlgHom +
            ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
              Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4))))

end ERH

namespace ERH.VacuumDescent

open NumberField RingOfIntegers New New.Space

/-- **Mean-only discharge of `ERH.VacuumMeanBound P M` directly from `ERH.BostMoretBaillyKeyFormula`
(`lead-c 21:11 UTC`, `vacuum-mean-verification.md` §§4–6 eqs. (5)–(10)):**
keeps the **exact same** primitive section `(M s).F_vac` with **zero** Dirichlet unit-root balancing,
proving the sharper linear-in-`g_s` mean bound `avg v_emb ≤ C_lin * g_s` and hence
`ERH.VacuumMeanBound P M` with `C_v = C_lin * [k : ℚ]`. -/
theorem vacuumMeanBound_of_bostMoretBailly
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {M : ∀ s : ℕ, ERH.ThetaModel P s}
    (B : ERH.BostMoretBaillyKeyFormula P M) :
    ERH.VacuumMeanBound P M := by
  set M_F : ℝ := bottomFaltingsHeightCap P B.h_Fal_class
  have hM_nn : 0 ≤ M_F := bottomFaltingsHeightCap_nonneg P B.h_Fal_class
  have hd_pos : (0 : ℝ) < (Module.finrank ℚ k : ℝ) := Nat.cast_pos.2 Module.finrank_pos
  have h2pi_ge : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  let C_lin : ℝ := M_F / (2 * (Module.finrank ℚ k : ℝ)) + Real.log (2 * Real.pi) / 4 + B.C_cont
  have hClin_nn : 0 ≤ C_lin := by
    have h1 : 0 ≤ M_F / (2 * (Module.finrank ℚ k : ℝ)) := by positivity
    have h2 : 0 ≤ Real.log (2 * Real.pi) / 4 := div_nonneg (Real.log_nonneg h2pi_ge) (by norm_num)
    have h3 : 0 ≤ B.C_cont := B.hC_cont_nonneg
    dsimp only [C_lin]
    linarith
  refine ⟨C_lin * (Module.finrank ℚ k : ℝ), mul_nonneg hClin_nn hd_pos.le, fun s ↦ ?_⟩
  let v_emb : ((M s).K →ₐ[ℚ] ℂ) → ℝ :=
    fun emb ↦ B.h_L2 s (NumberField.InfinitePlace.mk emb.toRingHom)
  refine ⟨v_emb, ?_, fun σ γ ↦ B.torsion_arch_le s σ γ⟩
  have h_avg_eq : New.avgOverComplexEmbs (M s).K v_emb =
      (∑ w : NumberField.InfinitePlace (M s).K, (w.mult : ℝ) * B.h_L2 s w) /
        Module.finrank ℚ (M s).K := by
    rw [New.avgOverComplexEmbs_eq_of]
    exact avgOverComplexEmbsOf_comp_mk_eq (K := (M s).K) (B.h_L2 s)
  have h_st := steinitz_faltingsHeight_le_of_finiteClasses P B.h_Fal_class s
    (B.steinitzClass s) (B.bottomCMType s)
  have h_sum_g :
      (∑ i : Fin (Module.finrank P.F (P.E s)),
        B.h_Fal_class (B.steinitzClass s i) (B.bottomCMType s)) ≤
      M_F / (Module.finrank ℚ k : ℝ) * (Core.numInfPlaces (P.E s) : ℝ) :=
    h_st.1.trans_eq h_st.2.1
  have h_slope := B.mean_L2_slope_le s
  have h_cont := B.contentLogNorm_le s
  have h_g_le : (Core.numInfPlaces (P.E s) : ℝ) ≤ (Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ) ^ 2 := by
    have h1 : (Core.numInfPlaces (P.E s) : ℝ) ≤ (Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ) := by
      exact_mod_cast numInfPlaces_E_le_finrank_mul_q₁ P s
    have hq1 : (1 : ℝ) ≤ (P.q₁ s : ℝ) := Nat.one_le_cast.2 (NeZero.pos (P.q₁ s))
    nlinarith
  rw [h_avg_eq]
  calc (∑ w : NumberField.InfinitePlace (M s).K, (w.mult : ℝ) * B.h_L2 s w) /
          Module.finrank ℚ (M s).K
      ≤ (M_F / (Module.finrank ℚ k : ℝ) * (Core.numInfPlaces (P.E s) : ℝ)) / 2 +
          (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi) +
          B.C_cont * (Core.numInfPlaces (P.E s) : ℝ) := by linarith
    _ = C_lin * (Core.numInfPlaces (P.E s) : ℝ) := by dsimp only [C_lin]; ring
    _ ≤ C_lin * ((Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h_g_le hClin_nn
    _ = C_lin * (Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ) ^ 2 := by ring

/-- **All-embedding rank-`r` averaged squared-log vacuum bounds (`vacuum-mean-verification.md` §6
eqs. (8)–(10), `conjugate-mean-assembly.md` §3 eqs. (4)–(5)):**
from `ERH.VacuumMeanBound P M`, for every stage `s` and rank `r : ℕ`, supplies the embedding-dependent
table `v_emb : ((M s).K →ₐ[ℚ] ℂ) → ℝ` bounding every `σ`-conjugate of `(M s).F_vac` (with zero
maximum over `σ` and zero positive-part truncation!) whose literal embedding averages satisfy BOTH:
* direct Hilbert-norm path (eq. (9)): `avg (2 r v_η + (2 g_s r + 1) Γ_*) ≤ 2 r C_v q₁² + (2 g_s r + 1) Γ_*`;
* conservative two-space `norm_map_smul_vac_sq_le` path (eq. (10)):
  `avg (2 r v_η + (4 g_s r + r + 1) Γ_*) ≤ 2 r C_v q₁² + (4 g_s r + r + 1) Γ_*`. -/
theorem avgOverComplexEmbs_log_sq_kernel_le_of_vacuumMeanBound
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {M : ∀ s : ℕ, ERH.ThetaModel P s}
    (hV : ERH.VacuumMeanBound P M) :
    ∃ C_v : ℝ, 0 ≤ C_v ∧ ∀ (s r : ℕ),
      let g_s : ℝ := (Core.numInfPlaces (P.E s) : ℝ)
      let Γ : ℝ := Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))
      ∃ v_emb : ((M s).K →ₐ[ℚ] ℂ) → ℝ,
        (∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
          ‖σ (ratShift γ (M s).F_vac 0)‖ ^ r ≤
            Real.exp ((r : ℝ) * (v_emb (σ.toRingHom.comp (M s).K.val.toRingHom).toRatAlgHom +
              (g_s + 1 / 2) * Γ))) ∧
        New.avgOverComplexEmbs (M s).K (fun η ↦ 2 * (r : ℝ) * v_emb η + (2 * g_s * r + 1) * Γ) ≤
          2 * (r : ℝ) * C_v * (P.q₁ s : ℝ) ^ 2 + (2 * g_s * r + 1) * Γ ∧
        New.avgOverComplexEmbs (M s).K
            (fun η ↦ 2 * (r : ℝ) * v_emb η + (4 * g_s * r + r + 1) * Γ) ≤
          2 * (r : ℝ) * C_v * (P.q₁ s : ℝ) ^ 2 + (4 * g_s * r + r + 1) * Γ := by
  obtain ⟨C_v, hCv_nn, h_stage⟩ := hV
  refine ⟨C_v, hCv_nn, fun s r ↦ ?_⟩
  intro g_s Γ
  obtain ⟨v_emb, hv_avg, hv_arch⟩ := h_stage s
  refine ⟨v_emb, fun σ γ ↦ ?_, ?_, ?_⟩
  · calc ‖σ (ratShift γ (M s).F_vac 0)‖ ^ r
        ≤ Real.exp (v_emb (σ.toRingHom.comp (M s).K.val.toRingHom).toRatAlgHom +
            (g_s + 1 / 2) * Γ) ^ r := pow_le_pow_left₀ (norm_nonneg _) (hv_arch σ γ) r
      _ = Real.exp ((r : ℝ) * (v_emb (σ.toRingHom.comp (M s).K.val.toRingHom).toRatAlgHom +
            (g_s + 1 / 2) * Γ)) := (Real.exp_nat_mul _ r).symm
  · have h_eq : New.avgOverComplexEmbs (M s).K
        (fun η ↦ 2 * (r : ℝ) * v_emb η + (2 * g_s * r + 1) * Γ) =
        2 * (r : ℝ) * New.avgOverComplexEmbs (M s).K v_emb + (2 * g_s * r + 1) * Γ := by
      calc New.avgOverComplexEmbs (M s).K
              (fun η ↦ 2 * (r : ℝ) * v_emb η + (2 * g_s * r + 1) * Γ)
          = New.avgOverComplexEmbs (M s).K
              ((fun η ↦ 2 * (r : ℝ) * v_emb η) + (fun _ ↦ (2 * g_s * r + 1) * Γ)) := rfl
        _ = New.avgOverComplexEmbs (M s).K (fun η ↦ 2 * (r : ℝ) * v_emb η) +
              New.avgOverComplexEmbs (M s).K (fun _ ↦ (2 * g_s * r + 1) * Γ) :=
            New.avgOverComplexEmbs_add _ _ _
        _ = 2 * (r : ℝ) * New.avgOverComplexEmbs (M s).K v_emb + (2 * g_s * r + 1) * Γ := by
            rw [New.avgOverComplexEmbs_const_mul, New.avgOverComplexEmbs_const]
    rw [h_eq]
    have hr : (0 : ℝ) ≤ 2 * (r : ℝ) := by positivity
    nlinarith
  · have h_eq : New.avgOverComplexEmbs (M s).K
        (fun η ↦ 2 * (r : ℝ) * v_emb η + (4 * g_s * r + r + 1) * Γ) =
        2 * (r : ℝ) * New.avgOverComplexEmbs (M s).K v_emb + (4 * g_s * r + r + 1) * Γ := by
      calc New.avgOverComplexEmbs (M s).K
              (fun η ↦ 2 * (r : ℝ) * v_emb η + (4 * g_s * r + r + 1) * Γ)
          = New.avgOverComplexEmbs (M s).K
              ((fun η ↦ 2 * (r : ℝ) * v_emb η) + (fun _ ↦ (4 * g_s * r + r + 1) * Γ)) := rfl
        _ = New.avgOverComplexEmbs (M s).K (fun η ↦ 2 * (r : ℝ) * v_emb η) +
              New.avgOverComplexEmbs (M s).K (fun _ ↦ (4 * g_s * r + r + 1) * Γ) :=
            New.avgOverComplexEmbs_add _ _ _
        _ = 2 * (r : ℝ) * New.avgOverComplexEmbs (M s).K v_emb + (4 * g_s * r + r + 1) * Γ := by
            rw [New.avgOverComplexEmbs_const_mul, New.avgOverComplexEmbs_const]
    rw [h_eq]
    have hr : (0 : ℝ) ≤ 2 * (r : ℝ) := by positivity
    nlinarith

/-- **Explicit CMA (3) Gaussian-shell log bound (`conjugate-mean-assembly.md` §3 eq. (3),
`source-profile-plan.md` §3.6):** for every `a > 0` (in particular `a = uniformGaussianRate P`),
`log (1 / (1 - exp (-a / 4))) ≤ log (1 + 4 / a)`. -/
lemma gaussianShell_log_le {a : ℝ} (ha : 0 < a) :
    Real.log (1 / (1 - Real.exp (-a / 4))) ≤ Real.log (1 + 4 / a) := by
  have hexp_pos : 0 < Real.exp (a / 4) := Real.exp_pos _
  have h1 : 1 + a / 4 ≤ Real.exp (a / 4) := by linarith [Real.add_one_le_exp (a / 4)]
  have h2 : Real.exp (-a / 4) ≤ 1 / (1 + a / 4) := by
    rw [show (-a / 4 : ℝ) = -(a / 4) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) h1
  have h3 : 1 - 1 / (1 + a / 4) ≤ 1 - Real.exp (-a / 4) := by linarith
  have h_eq : 1 - 1 / (1 + a / 4) = a / (a + 4) := by
    have h4 : a + 4 ≠ 0 := by linarith
    have h5 : 1 + a / 4 ≠ 0 := by linarith
    field_simp [h4, h5]
    ring
  have h_sub_pos : 0 < 1 - Real.exp (-a / 4) := by
    have : 0 < a / (a + 4) := div_pos ha (by linarith)
    linarith
  have h_inv_le : 1 / (1 - Real.exp (-a / 4)) ≤ 1 + 4 / a := by
    have h4 : a / (a + 4) ≤ 1 - Real.exp (-a / 4) := h_eq ▸ h3
    have h5 : (1 - Real.exp (-a / 4))⁻¹ ≤ (a / (a + 4))⁻¹ :=
      inv_anti₀ (div_pos ha (by linarith)) h4
    have h6 : (a / (a + 4))⁻¹ = 1 + 4 / a := by field_simp [ha.ne']
    rwa [one_div, ← h6]
  exact Real.log_le_log (one_div_pos.2 h_sub_pos) h_inv_le

/-- **Normal-closure lift of `ERH.VacuumMeanBound P M` (`source-profile-plan.md` §§3.1, 3.5,
`conjugate-mean-assembly.md` §2):**
enlarges each stage field `(M s).K` to its Galois closure `K := New.galoisClosureC (M s).K`
(`[NumberField K]`, `[IsGalois ℚ K]`) and pulls back `v_emb` along `IntermediateField.inclusion`,
preserving `avgOverComplexEmbs` exactly via `New.avgOverComplexEmbs_comap` and supplying the
`IsGalois ℚ K` normal-field vacuum table directly for `ERH.HasConjugateDatum`. -/
theorem exists_normal_vacuumMeanBound
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {M : ∀ s : ℕ, ERH.ThetaModel P s}
    (hV : ERH.VacuumMeanBound P M) :
    ∃ C_v : ℝ, 0 ≤ C_v ∧ ∀ s : ℕ,
      ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (_ : IsGalois ℚ K)
        (v_emb : (K →ₐ[ℚ] ℂ) → ℝ),
        (M s).K ≤ K ∧
        New.avgOverComplexEmbs K v_emb ≤ C_v * (P.q₁ s : ℝ) ^ 2 ∧
        ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
          ‖σ (ratShift γ (M s).F_vac 0)‖ ≤
            Real.exp (v_emb (σ.toRingHom.comp K.val.toRingHom).toRatAlgHom +
              ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
                Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))) := by
  obtain ⟨C_v, hCv_nn, h_stage⟩ := hV
  refine ⟨C_v, hCv_nn, fun s ↦ ?_⟩
  obtain ⟨v₀, hv₀_avg, hv₀_arch⟩ := h_stage s
  let K : IntermediateField ℚ ℂ := New.galoisClosureC (M s).K
  have hle : (M s).K ≤ K := fun z hz ↦ New.mem_galoisClosureC (M s).K (M s).K.val.toRingHom ⟨z, hz⟩
  let v_emb : (K →ₐ[ℚ] ℂ) → ℝ := fun ψ ↦ v₀ (ψ.comp (IntermediateField.inclusion hle))
  refine ⟨K, inferInstance, inferInstance, v_emb, hle, ?_, fun σ γ ↦ ?_⟩
  · rw [New.avgOverComplexEmbs_comap hle v₀]
    exact hv₀_avg
  · have h_comp :
        (σ.toRingHom.comp K.val.toRingHom).toRatAlgHom.comp (IntermediateField.inclusion hle) =
          (σ.toRingHom.comp (M s).K.val.toRingHom).toRatAlgHom :=
      AlgHom.ext fun _ ↦ rfl
    simpa only [v_emb, h_comp] using hv₀_arch σ γ

/-- **Direct discharge of the current `New.Parameters.HasIntegralVacuum` witness from mean-only
`ERH.VacuumMeanBound P M` (`lead-c 21:55 & 21:56 UTC`):**
symmetrizes `v_emb` under complex conjugation (`h_sym w = (v_emb w + v_emb w̄) / 2`, preserving
the literal embedding average and using `‖σ z‖ = ‖(conj ∘ σ) z‖` via geometric mean) and invokes
`exists_vacuumScale_of_thetaModel_and_mean_L2`. Directly supersedes `ERH.HasVacuumBound` in
`IntegralVacuum.hasIntegralVacuum_of_thetaModel_and_vacuumBound` so `ERH.HasVacuumBound` can be
deleted with zero consumer breakage. -/
theorem exists_vacuumScale_of_thetaModel_and_vacuumMeanBound
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} (M : ∀ s : ℕ, ERH.ThetaModel P s)
    (hV : ERH.VacuumMeanBound P M) :
    ∃ C_vac : ℕ, ∀ s : ℕ, ∃ c ≠ (0 : ℂ),
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
      (∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
        ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤
          Real.exp ((C_vac : ℝ) * (P.q₁ s : ℝ) ^ 2)) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ =
          ‖ιₚ ((M s).a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        (∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (M s).F_vac 0)‖ = 1) →
        ∃ x : Unit → 𝔸f (P.E s),
          ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ = 1) := by
  classical
  obtain ⟨C_v, hCv_nn, h_stage⟩ := hV
  choose v_emb hv_avg hv_arch using h_stage
  let conjEmb (s : ℕ) : ((M s).K →ₐ[ℚ] ℂ) ≃ ((M s).K →ₐ[ℚ] ℂ) :=
    { toFun := fun φ ↦ ((starRingEnd ℂ).comp φ.toRingHom).toRatAlgHom
      invFun := fun φ ↦ ((starRingEnd ℂ).comp φ.toRingHom).toRatAlgHom
      left_inv := fun φ ↦ AlgHom.ext fun x ↦ by
        change starRingEnd ℂ (starRingEnd ℂ (φ x)) = φ x; simp
      right_inv := fun φ ↦ AlgHom.ext fun x ↦ by
        change starRingEnd ℂ (starRingEnd ℂ (φ x)) = φ x; simp }
  let h_sym (s : ℕ) (w : NumberField.InfinitePlace (M s).K) : ℝ :=
    (v_emb s w.embedding.toRatAlgHom + v_emb s (conjEmb s w.embedding.toRatAlgHom)) / 2
  have h_sym_mk (s : ℕ) (φ : (M s).K →ₐ[ℚ] ℂ) :
      h_sym s (NumberField.InfinitePlace.mk φ.toRingHom) =
        (v_emb s φ + v_emb s (conjEmb s φ)) / 2 := by
    dsimp only [h_sym]
    rcases NumberField.InfinitePlace.mk_eq_iff.1
        (NumberField.InfinitePlace.mk_embedding
          (NumberField.InfinitePlace.mk φ.toRingHom)) with heq | heq
    · have hφ : (NumberField.InfinitePlace.mk φ.toRingHom).embedding.toRatAlgHom = φ :=
        AlgHom.ext fun x ↦ RingHom.congr_fun heq x
      rw [hφ]
    · have hφ : (NumberField.InfinitePlace.mk φ.toRingHom).embedding.toRatAlgHom = conjEmb s φ :=
        AlgHom.ext fun x ↦ by
          have hx := congrArg (starRingEnd ℂ) (RingHom.congr_fun heq x)
          simpa [NumberField.ComplexEmbedding.conjugate, conjEmb] using hx
      have h_inv : conjEmb s (conjEmb s φ) = φ := (conjEmb s).left_inv φ
      rw [hφ, h_inv, add_comm]
  have h_slope (s : ℕ) :
      (∑ w : NumberField.InfinitePlace (M s).K, (w.mult : ℝ) * h_sym s w) /
          Module.finrank ℚ (M s).K ≤
        (2 * C_v * (P.q₁ s : ℝ) ^ 2) / 2 +
          (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi) := by
    have h_eq1 : (∑ w : NumberField.InfinitePlace (M s).K, (w.mult : ℝ) * h_sym s w) /
        Module.finrank ℚ (M s).K = New.avgOverComplexEmbs (M s).K (v_emb s) := by
      rw [← avgOverComplexEmbsOf_comp_mk_eq (K := (M s).K) (h_sym s), New.avgOverComplexEmbs_eq_of]
      have h_fun : (fun φ : (M s).K →ₐ[ℚ] ℂ ↦ h_sym s (NumberField.InfinitePlace.mk φ.toRingHom)) =
          fun φ ↦ (v_emb s φ + v_emb s (conjEmb s φ)) / 2 := funext (h_sym_mk s)
      rw [h_fun, New.avgOverComplexEmbsOf, New.avgOverComplexEmbsOf]
      have h_sum_conj : ∑ φ : (M s).K →ₐ[ℚ] ℂ, v_emb s (conjEmb s φ) =
          ∑ φ : (M s).K →ₐ[ℚ] ℂ, v_emb s φ :=
        Equiv.sum_comp (conjEmb s) (v_emb s)
      have h_sum : ∑ φ : (M s).K →ₐ[ℚ] ℂ, (v_emb s φ + v_emb s (conjEmb s φ)) / 2 =
          ∑ φ : (M s).K →ₐ[ℚ] ℂ, v_emb s φ := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, h_sum_conj]
        ring
      rw [h_sum]
    have h2pi_ge : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h_pi_nn : 0 ≤ (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi) :=
      mul_nonneg (by positivity) (Real.log_nonneg h2pi_ge)
    rw [h_eq1]
    linarith [hv_avg s, h_pi_nn]
  have h_torsion (s : ℕ) (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s) :
      ‖σ (ratShift γ (M s).F_vac 0)‖ ≤
        Real.exp (h_sym s (NumberField.InfinitePlace.mk (σ.toRingHom.comp (M s).K.val.toRingHom)) +
          ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))) := by
    let shell : ℝ := ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
      Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))
    let φ : (M s).K →ₐ[ℚ] ℂ := (σ.toRingHom.comp (M s).K.val.toRingHom).toRatAlgHom
    let σ_conj : ℂ ≃+* ℂ :=
      { toFun := fun z ↦ starRingEnd ℂ (σ z)
        invFun := fun z ↦ σ.symm (starRingEnd ℂ z)
        left_inv := fun z ↦ by simp
        right_inv := fun z ↦ by simp
        map_mul' := fun a b ↦ by simp
        map_add' := fun a b ↦ by simp }
    have h1 : ‖σ (ratShift γ (M s).F_vac 0)‖ ≤ Real.exp (v_emb s φ + shell) := hv_arch s σ γ
    have h2 : ‖σ (ratShift γ (M s).F_vac 0)‖ ≤ Real.exp (v_emb s (conjEmb s φ) + shell) := by
      have h_norm : ‖σ_conj (ratShift γ (M s).F_vac 0)‖ = ‖σ (ratShift γ (M s).F_vac 0)‖ := by
        change ‖starRingEnd ℂ (σ (ratShift γ (M s).F_vac 0))‖ = ‖σ (ratShift γ (M s).F_vac 0)‖
        exact Complex.norm_conj _
      have h_emb : (σ_conj.toRingHom.comp (M s).K.val.toRingHom).toRatAlgHom = conjEmb s φ :=
        AlgHom.ext fun _ ↦ rfl
      rw [← h_norm, ← h_emb]
      exact hv_arch s σ_conj γ
    have h_sq : ‖σ (ratShift γ (M s).F_vac 0)‖ ^ 2 ≤
        Real.exp ((v_emb s φ + v_emb s (conjEmb s φ)) / 2 + shell) ^ 2 := by
      calc ‖σ (ratShift γ (M s).F_vac 0)‖ ^ 2
          = ‖σ (ratShift γ (M s).F_vac 0)‖ * ‖σ (ratShift γ (M s).F_vac 0)‖ := sq _
        _ ≤ Real.exp (v_emb s φ + shell) * Real.exp (v_emb s (conjEmb s φ) + shell) :=
            mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (2 * ((v_emb s φ + v_emb s (conjEmb s φ)) / 2 + shell)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = Real.exp ((v_emb s φ + v_emb s (conjEmb s φ)) / 2 + shell) ^ 2 := by
            rw [sq, ← Real.exp_add]; congr 1; ring
    have h_le := (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).1 h_sq
    simpa only [← h_sym_mk s φ, show φ.toRingHom = σ.toRingHom.comp (M s).K.val.toRingHom from rfl]
      using h_le
  exact ⟨_, exists_vacuumScale_of_thetaModel_and_mean_L2 M (C_F := 2 * C_v)
    (fun s ↦ 2 * C_v * (P.q₁ s : ℝ) ^ 2) (fun _ ↦ le_rfl) h_sym h_slope h_torsion⟩

/-- **Exact discharge of `New.Parameters.HasIntegralVacuum` from `ERH.ThetaModel` Field 5 + the
single named cited input `ERH.BostMoretBaillyKeyFormula`** (`lead-c 19:28 UTC`, `finish-line.md`
Item 17; serves `ERH.main`'s current uniform-house `h_vac : ∀ P, P.HasIntegralVacuum`):
combines the elementary Colmez-free Steinitz + finiteness bound
`steinitz_faltingsHeight_le_of_finiteClasses`, `ERH.ThetaModel.torsion_readings` (Field 5),
`ERH.BostMoretBaillyKeyFormula` (Pazuki 2012 Thm 3.4(v), rank one, with explicit content cap
`B.C_cont`), and `exists_vacuumScale_of_thetaModel_and_mean_L2` (Dirichlet unit-root balancing) to
produce the uniform-house `P.HasIntegralVacuum` witness. (For consumers requiring only the
all-embedding mean on the unchanged primitive section `(M s).F_vac`, use
`vacuumMeanBound_of_bostMoretBailly` above.) -/
theorem exists_vacuumScale_of_thetaModel_and_bostMoretBailly
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} (M : ∀ s : ℕ, ERH.ThetaModel P s)
    (B : ERH.BostMoretBaillyKeyFormula P M) :
    let C_vac : ℕ :=
      ⌈(bottomFaltingsHeightCap P B.h_Fal_class + 2 * B.C_cont * (Module.finrank ℚ k : ℝ)) / 2 +
        (Module.finrank ℚ k : ℝ) / 4 * Real.log (2 * Real.pi) +
        1 + gaussianShellConst P⌉₊
    ∀ s : ℕ, ∃ c ≠ (0 : ℂ),
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
      (∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
        ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤
          Real.exp ((C_vac : ℝ) * (P.q₁ s : ℝ) ^ 2)) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ =
          ‖ιₚ ((M s).a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        (∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (M s).F_vac 0)‖ = 1) →
        ∃ x : Unit → 𝔸f (P.E s),
          ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ = 1) := by
  intro C_vac
  have hM_nn : 0 ≤ bottomFaltingsHeightCap P B.h_Fal_class :=
    bottomFaltingsHeightCap_nonneg P B.h_Fal_class
  have hC_nn : 0 ≤ bottomFaltingsHeightCap P B.h_Fal_class +
      2 * B.C_cont * (Module.finrank ℚ k : ℝ) := by
    have := B.hC_cont_nonneg; positivity
  have h_bound (s : ℕ) :
      (∑ i : Fin (Module.finrank P.F (P.E s)),
          B.h_Fal_class (B.steinitzClass s i) (B.bottomCMType s)) + 2 * B.contentLogNorm s ≤
        (bottomFaltingsHeightCap P B.h_Fal_class + 2 * B.C_cont * (Module.finrank ℚ k : ℝ)) *
          (P.q₁ s : ℝ) ^ 2 := by
    have h_st := (steinitz_faltingsHeight_le_of_finiteClasses P B.h_Fal_class s
      (B.steinitzClass s) (B.bottomCMType s)).2.2
    have h_g_le : (Core.numInfPlaces (P.E s) : ℝ) ≤
        (Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ) ^ 2 := by
      have h1 : (Core.numInfPlaces (P.E s) : ℝ) ≤ (Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ) := by
        exact_mod_cast numInfPlaces_E_le_finrank_mul_q₁ P s
      have hq1 : (1 : ℝ) ≤ (P.q₁ s : ℝ) := Nat.one_le_cast.2 (NeZero.pos (P.q₁ s))
      nlinarith
    have h_c1 : B.contentLogNorm s ≤ B.C_cont * (Core.numInfPlaces (P.E s) : ℝ) :=
      B.contentLogNorm_le s
    have h_c2 : B.C_cont * (Core.numInfPlaces (P.E s) : ℝ) ≤
        B.C_cont * ((Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left h_g_le B.hC_cont_nonneg
    linarith
  have h_slope (s : ℕ) :
      (∑ w : NumberField.InfinitePlace (M s).K, (w.mult : ℝ) * B.h_L2 s w) /
          Module.finrank ℚ (M s).K ≤
        ((∑ i : Fin (Module.finrank P.F (P.E s)),
            B.h_Fal_class (B.steinitzClass s i) (B.bottomCMType s)) + 2 * B.contentLogNorm s) / 2 +
          (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi) := by
    linarith [B.mean_L2_slope_le s]
  simpa [C_vac, max_eq_left hC_nn] using
    exists_vacuumScale_of_thetaModel_and_mean_L2 M
      (C_F := bottomFaltingsHeightCap P B.h_Fal_class + 2 * B.C_cont * (Module.finrank ℚ k : ℝ))
      (fun s ↦ (∑ i : Fin (Module.finrank P.F (P.E s)),
        B.h_Fal_class (B.steinitzClass s i) (B.bottomCMType s)) + 2 * B.contentLogNorm s)
      h_bound B.h_L2 h_slope B.torsion_arch_le

/-- **Conservative two-space rank-`n` vacuum transport from ANY rank-1 torsion-reading bound
(`vacuum-mean-verification.md` §6 eq. (10), `conjugate-mean-assembly.md` §3,
`source-profile-plan.md` §3.5):**
Given ANY CM field `E`, any scalar `a : ℂ`, any embedding-dependent rank-1 torsion-reading bound
`M₁ ≥ 0` on `σ (ratShift γ (a • entireTheta vacElem) 0)`, and ANY two-space per-place jet
conjugation `hΛ : V.IsJetConjugationToPi V' σ₁ e s₀ t (mulLeft b ∘ adeleMap φE) Λ` into a target
`(E', CMType E', WeilData E')` with `‖σ z‖ = ‖σ₁ z‖`, unit finite multiplier `b : (Ô E')ˣ`, and
Gaussian rate `a_rate > 0`, bounds every finite-Heisenberg and finite-Weil translate of the
**unchanged** rank-`n` scaled vacuum `a ^ card n • V.vacElem` by
`M₁ ^ card n * (1 / (1 - exp (-a_rate / 4))) ^ (numInfPlaces E * card n + 1 / 2)`
via `Space.IsJetConjugationToPi.map_apply_finVec` + `ScalesTranslationsTo.norm_map_smul_vac_sq_le`
with **zero** Dirichlet unit-root balancing and **zero** uniform-house hypothesis. -/
theorem norm_map_smul_vacElem_le_of_torsion_bound
    {E E' : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
    (φE : E ≃+* E') {σ σ₁ : ℂ ≃+* ℂ} (hσ₁_norm : ∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖)
    (e : NumberField.InfinitePlace E ≃ NumberField.InfinitePlace E')
    (b : (Ô E')ˣ) {a : ℂ} {M₁ : ℝ} (hM₁_nn : 0 ≤ M₁)
    (h_torsion : ∀ γ : Unit → E,
      ‖σ (ratShift γ (a • entireTheta (stdSpace E Unit).vacElem) 0)‖ ≤ M₁)
    {a_rate : ℝ} (ha_rate : 0 < a_rate)
    (hw_rate : ∀ w : NumberField.InfinitePlace E', a_rate ≤ Real.pi * (Φ w (WeilData.j : E')).im)
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space E n ε) [hV_std : V.IsStd] (V' : Space E' n ε) [V'.IsStd]
    {s₀ : NumberField.InfinitePlace E → ℂ} {t : NumberField.InfinitePlace E' → ℂ}
    {Λ : 𝒮 V →ₛₗ[(σ₁ : ℂ →+* ℂ)] 𝒮 V'}
    (hΛ : V.IsJetConjugationToPi V' (σ₁ : ℂ →+* ℂ) e s₀ t
      ((AddMonoidHom.mulLeft b.val.val).comp (adeleMap φE.toRingHom).toAddMonoidHom) Λ)
    (x : n → 𝔸f E) (g : Gf E n) (y : n → 𝔸 E') :
    ‖Λ (V.ϱ (finVec x) (V.ω (1, g) (a ^ Fintype.card n • V.vacElem))) y‖ ≤
      M₁ ^ Fintype.card n *
        Real.exp (((Core.numInfPlaces E : ℝ) * Fintype.card n + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-a_rate / 4)))) := by
  obtain rfl : ε = 1 := hV_std.signs_eq_one
  let φAf : 𝔸f E ≃+* 𝔸f E' :=
    { toFun := adeleMap φE.toRingHom
      invFun := adeleMap φE.symm.toRingHom
      left_inv := fun z ↦ by rw [adeleMap_adeleMap]; simp
      right_inv := fun z ↦ by rw [adeleMap_adeleMap]; simp
      map_mul' := map_mul (adeleMap φE.toRingHom)
      map_add' := map_add (adeleMap φE.toRingHom) }
  have hφ_int (z : 𝔸f E) : φAf z ∈ Ô E' ↔ z ∈ Ô E := adeleMap_mem_Ô (f := φE.toRingHom)
  have hφ_star (z : 𝔸f E) : φAf (star z) = star (φAf z) := adeleMap_star (f := φE.toRingHom) z
  let β : 𝔸f E →+ 𝔸f E' := (AddMonoidHom.mulLeft b.val.val).comp (adeleMap φE.toRingHom).toAddMonoidHom
  obtain ⟨hβ_mem, hβ_surj, hβ_refl, hβ_mat⟩ :=
    ERH.PhysicalTransport.unit_finMultiplier_lattice_hyps (n := n) φAf hφ_int b
  let gfMap : Gf E n → Gf E' n := fun h ↦
    ⟨⟨h.val.val.map φAf, h.val.inv.map φAf,
      by rw [← Matrix.map_mul, h.val.val_inv]; exact Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij],
      by rw [← Matrix.map_mul, h.val.inv_val]; exact Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩, by
      have hh := h.2
      change (h.val.val.map φAf).conjTranspose * (1 : Matrix n n (𝔸f E')) * (h.val.val.map φAf) = 1
      have h_ct : (h.val.val.map φAf).conjTranspose = h.val.val.conjTranspose.map φAf := by
        ext i j; simp [Matrix.conjTranspose_apply, hφ_star]
      rw [h_ct, Matrix.mul_one, ← Matrix.map_mul]
      have hh1 : h.val.val.conjTranspose * h.val.val = 1 := by
        have h' : h.val.val.conjTranspose * 1 * h.val.val = 1 := hh
        simpa [Matrix.mul_one] using h'
      rw [hh1]
      exact Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩
  have h_one_comp (z : n → 𝔸f E) :
      ⇑((AddMonoidHom.mulLeft ((1 : unitary (𝔸f E'))⁻¹).val).comp β) ∘ z = β ∘ z := by
    ext i; simp [β]
  have hM : ∀ v : n → 𝔸f E', ‖Λ (a ^ Fintype.card n • V.vacElem) (finVec v)‖ ≤ M₁ ^ Fintype.card n := by
    intro v
    let x' : n → 𝔸f E := fun i ↦ φAf.symm (b⁻¹.val.val * v i)
    have hβx' : β ∘ x' = v := by
      funext i
      change b.val.val * φAf (φAf.symm (b⁻¹.val.val * v i)) = v i
      rw [φAf.apply_symm_apply, ← mul_assoc, ← Subring.coe_mul, b.mul_inv, Subring.coe_one, one_mul]
    rw [← hβx', ← hΛ.map_apply_finVec (V.finitePart.smul_mem _ Space.vacElem_mem_finitePart) x']
    change ‖σ₁ ((a ^ Fintype.card n • V.vacElem) (finVec x'))‖ ≤ M₁ ^ Fintype.card n
    rw [← hσ₁_norm]
    have h_prod : (a ^ Fintype.card n • V.vacElem) (finVec x') =
        ∏ i : n, a * (stdSpace E Unit).vacElem (finVec fun _ : Unit ↦ x' i) := by
      simp [vacElem_apply_eq_prod_lineTheta, hV_std.point_eq_one,
        finVec, signedSpace, vecAtPoint, Finset.prod_mul_distrib]
    rw [h_prod, map_prod, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
    gcongr with i _
    have h_mem1 : a • (stdSpace E Unit).vacElem ∈ (stdSpace E Unit).finitePart :=
      (stdSpace E Unit).finitePart.smul_mem a Space.vacElem_mem_finitePart
    obtain ⟨γ, hγ⟩ :=
      ((stdSpace E Unit).range_apply_finVec_eq_range_ratShift_entireTheta h_mem1).le
        ⟨fun _ : Unit ↦ x' i, rfl⟩
    have h_eq : a * (stdSpace E Unit).vacElem (finVec fun _ : Unit ↦ x' i) =
        ratShift γ (a • entireTheta (stdSpace E Unit).vacElem) 0 := by
      calc a * (stdSpace E Unit).vacElem (finVec fun _ : Unit ↦ x' i)
          = (a • (stdSpace E Unit).vacElem) (finVec fun _ : Unit ↦ x' i) := by simp
        _ = ratShift γ (entireTheta (a • (stdSpace E Unit).vacElem)) 0 := hγ.symm
        _ = ratShift γ (a • entireTheta (stdSpace E Unit).vacElem) 0 := by
              rw [← entireThetaHom_apply, map_smul, entireThetaHom_apply]
    rw [h_eq]
    exact h_torsion γ
  have h_sq := hΛ.scalesTranslations.norm_map_smul_vac_sq_le 1
    (fun z hz ↦ by rw [h_one_comp]; exact hβ_mem z hz)
    (fun z hz ↦ by
      obtain ⟨w, hw, hβw⟩ := hβ_surj z hz
      exact ⟨w, hw, by rw [h_one_comp]; exact hβw⟩)
    (fun z hz ↦ hβ_refl z (by simpa [β, φAf] using (h_one_comp z ▸ hz)))
    (φ := gfMap) (fun h z ↦ hβ_mat h (gfMap h) (fun _ _ ↦ rfl) z)
    (a ^ Fintype.card n) hM ha_rate hw_rate x g y
  have h_sub_pos : 0 < 1 - Real.exp (-a_rate / 4) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have h_card : Fintype.card (NumberField.InfinitePlace E') = Core.numInfPlaces E :=
    Fintype.card_congr e.symm
  have h_rhs :
      (M₁ ^ Fintype.card n) ^ 2 *
          (1 / (1 - Real.exp (-a_rate / 4)) ^ (2 * (Fintype.card (NumberField.InfinitePlace E') * Fintype.card n) + 1)) =
        (M₁ ^ Fintype.card n *
          Real.exp (((Core.numInfPlaces E : ℝ) * Fintype.card n + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-a_rate / 4))))) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, h_card]
    congr 1
    have h_base_pos : 0 < 1 / (1 - Real.exp (-a_rate / 4)) := one_div_pos.2 h_sub_pos
    have h_exp : Real.exp ((2 : ℕ) * (((Core.numInfPlaces E : ℝ) * Fintype.card n + 1 / 2) *
        Real.log (1 / (1 - Real.exp (-a_rate / 4))))) =
        (1 / (1 - Real.exp (-a_rate / 4))) ^ (2 * (Core.numInfPlaces E * Fintype.card n) + 1) := by
      have h_mul : (2 : ℕ) * (((Core.numInfPlaces E : ℝ) * Fintype.card n + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-a_rate / 4)))) =
          ((2 * (Core.numInfPlaces E * Fintype.card n) + 1 : ℕ) : ℝ) *
            Real.log (1 / (1 - Real.exp (-a_rate / 4))) := by push_cast; ring
      rw [h_mul, Real.exp_nat_mul, Real.exp_log h_base_pos]
    rw [h_exp, one_div_pow]
  rw [h_rhs] at h_sq
  exact le_of_sq_le_sq h_sq (mul_nonneg (pow_nonneg hM₁_nn _) (Real.exp_nonneg _))

/-- **Full `source-profile-plan.md` §§3.1, 3.5 & `vacuum-mean-verification.md` §6 eq. (10)
normal-field vacuum transport theorem directly from `ERH.VacuumMeanBound P M`:**
For any `M : ∀ s, ERH.ThetaModel P s` satisfying `ERH.VacuumMeanBound P M`, supplies `C_v ≥ 0`
and at every stage `s` the normal Galois closure `K := galoisClosureC (M s).K` (`[NumberField K]`,
`[IsGalois ℚ K]`) with embedding table `v_emb : (K →ₐ[ℚ] ℂ) → ℝ` (`avgOverComplexEmbs K v_emb ≤
C_v * q₁²`) such that for EVERY automorphism `σ`, EVERY conjugate target `(E', W', φE, σ₁, e, b)`
meeting the uniform Gaussian rate `uniformGaussianRate P ≤ a_rate`, and EVERY rank-`n` two-space
jet conjugation `Λ`, every translate of the **unchanged primitive section**
`(M s).a ^ card n • V.vacElem` satisfies the exact eq. (10) bound
`exp (card n * v_emb (σ|K) + (2 * g_s * card n + card n / 2 + 1 / 2) * Γ_*)`
(squared log `2 r v_η + (4 g_s r + r + 1) Γ_*`) with **zero** unit-root balancing and **zero**
`PrescribedVacuumBoundInput`. -/
theorem exists_normal_vacuumMeanBound_transport
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {M : ∀ s : ℕ, ERH.ThetaModel P s}
    (hV : ERH.VacuumMeanBound P M) :
    ∃ C_v : ℝ, 0 ≤ C_v ∧ ∀ s : ℕ,
      ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (_ : IsGalois ℚ K)
        (v_emb : (K →ₐ[ℚ] ℂ) → ℝ),
        (M s).K ≤ K ∧
        New.avgOverComplexEmbs K v_emb ≤ C_v * (P.q₁ s : ℝ) ^ 2 ∧
        ∀ (σ : ℂ ≃+* ℂ)
          (E' : Type) [Field E'] [CMType E'] [WeilData E']
          (φE : P.E s ≃+* E') (σ₁ : ℂ ≃+* ℂ)
          (_ : ∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖)
          (e : P.Φ s ≃ NumberField.InfinitePlace E')
          (b : (Ô E')ˣ)
          {a_rate : ℝ} (_ : uniformGaussianRate P ≤ a_rate)
          (_ : ∀ w : NumberField.InfinitePlace E', a_rate ≤ Real.pi * (Φ w (WeilData.j : E')).im)
          {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
          (V : Space (P.E s) n ε) [V.IsStd] (V' : Space E' n ε) [V'.IsStd]
          {s₀ : P.Φ s → ℂ} {t : NumberField.InfinitePlace E' → ℂ}
          {Λ : 𝒮 V →ₛₗ[(σ₁ : ℂ →+* ℂ)] 𝒮 V'}
          (_ : V.IsJetConjugationToPi V' (σ₁ : ℂ →+* ℂ) e s₀ t
            ((AddMonoidHom.mulLeft b.val.val).comp (adeleMap φE.toRingHom).toAddMonoidHom) Λ)
          (x : n → 𝔸f (P.E s)) (g : Gf (P.E s) n) (y : n → 𝔸 E'),
          ‖Λ (V.ϱ (finVec x) (V.ω (1, g) ((M s).a ^ Fintype.card n • V.vacElem))) y‖ ≤
            Real.exp ((Fintype.card n : ℝ) * v_emb (σ.toRingHom.comp K.val.toRingHom).toRatAlgHom +
              (2 * (Core.numInfPlaces (P.E s) : ℝ) * Fintype.card n +
                (Fintype.card n : ℝ) / 2 + 1 / 2) *
                Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))) := by
  obtain ⟨C_v, hCv_nn, h_stage⟩ := exists_normal_vacuumMeanBound hV
  refine ⟨C_v, hCv_nn, fun s ↦ ?_⟩
  obtain ⟨K, hNK, hGK, v_emb, hle, havg, harch⟩ := h_stage s
  refine ⟨K, hNK, hGK, v_emb, hle, havg, fun σ E' _ _ _ φE σ₁ hσ₁ e b a_rate ha_ge hw n _ _ ε V _ V' _ s₀ t Λ hΛ x g y ↦ ?_⟩
  have ha_pos : 0 < a_rate := lt_of_lt_of_le (uniformGaussianRate_pos P) ha_ge
  let Γ_u : ℝ := Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))
  let Γ_t : ℝ := Real.log (1 / (1 - Real.exp (-a_rate / 4)))
  have hΓ_le : Γ_t ≤ Γ_u := by
    have h1 : 0 < 1 - Real.exp (-uniformGaussianRate P / 4) :=
      sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith [uniformGaussianRate_pos P]))
    have h2 : Real.exp (-a_rate / 4) ≤ Real.exp (-uniformGaussianRate P / 4) :=
      Real.exp_le_exp.2 (by linarith)
    have h3 : 1 - Real.exp (-uniformGaussianRate P / 4) ≤ 1 - Real.exp (-a_rate / 4) := by linarith
    have h4 : 0 < 1 - Real.exp (-a_rate / 4) := lt_of_lt_of_le h1 h3
    exact Real.log_le_log (one_div_pos.2 h4) (one_div_le_one_div_of_le h1 h3)
  have h_raw := norm_map_smul_vacElem_le_of_torsion_bound φE hσ₁ e b (Real.exp_nonneg _)
    (fun γ ↦ harch σ γ) ha_pos hw V V' hΛ x g y
  calc ‖Λ (V.ϱ (finVec x) (V.ω (1, g) ((M s).a ^ Fintype.card n • V.vacElem))) y‖
      ≤ Real.exp (v_emb (σ.toRingHom.comp K.val.toRingHom).toRatAlgHom +
            ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) * Γ_u) ^ Fintype.card n *
          Real.exp (((Core.numInfPlaces (P.E s) : ℝ) * Fintype.card n + 1 / 2) * Γ_t) := h_raw
    _ = Real.exp ((Fintype.card n : ℝ) *
            (v_emb (σ.toRingHom.comp K.val.toRingHom).toRatAlgHom +
              ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) * Γ_u) +
          ((Core.numInfPlaces (P.E s) : ℝ) * Fintype.card n + 1 / 2) * Γ_t) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ Real.exp ((Fintype.card n : ℝ) * v_emb (σ.toRingHom.comp K.val.toRingHom).toRatAlgHom +
          (2 * (Core.numInfPlaces (P.E s) : ℝ) * Fintype.card n +
            (Fintype.card n : ℝ) / 2 + 1 / 2) * Γ_u) := by
        refine Real.exp_le_exp.2 ?_
        have h_nn : 0 ≤ (Core.numInfPlaces (P.E s) : ℝ) * Fintype.card n + 1 / 2 := by positivity
        have h_mul : ((Core.numInfPlaces (P.E s) : ℝ) * Fintype.card n + 1 / 2) * Γ_t ≤
            ((Core.numInfPlaces (P.E s) : ℝ) * Fintype.card n + 1 / 2) * Γ_u :=
          mul_le_mul_of_nonneg_left hΓ_le h_nn
        linarith

/-- **Eventual quadratic-allowance closure for the conservative vacuum mean across ALL positive cell
ranks `r ≥ 1` (`vacuum-mean-consumer-audit.md` §4 eqs. (5)–(7)):**
Given ANY linear-in-`g_E` embedding-mean bound `avgOverComplexEmbs K v_emb ≤ C_lin * g_E`
(`C_lin ≥ 0`, as supplied for the primitive section by `ERH.BostMoretBaillyKeyFormula` via
`C_lin = M_F / (2 [k : ℚ]) + log (2π) / 4 + C_cont`), with
`C_F := [k : ℚ] * (C_lin + 2 * Γ_u) + Γ_u`, the conservative rank-`r` vacuum exponent
`A0^cons(η, r) := r * v_emb η + (2 * g_E * r + r / 2 + 1 / 2) * Γ_u` satisfies:
1. `avgOverComplexEmbs K (A0^cons · r) ≤ C_F * (P.q₁ s) * r` (eq. (5)) for all `r ≥ 1`;
2. whenever `C_F / 64 ≤ P.q₁ s` and `64 ≤ B_const` (in particular `B_const = P.constantBound`),
   `avgOverComplexEmbs K (A0^cons · r) ≤ B_const * (P.q₁ s * r + 1) ^ 2` (eqs. (6)–(7))
   simultaneously for every cell rank `r ≥ 1`. -/
theorem avgOverComplexEmbs_conservative_vacuum_le_allowance
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ)
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (v_emb : (K →ₐ[ℚ] ℂ) → ℝ) {C_lin : ℝ} (hClin_nn : 0 ≤ C_lin)
    (h_avg : New.avgOverComplexEmbs K v_emb ≤ C_lin * (Core.numInfPlaces (P.E s) : ℝ)) :
    let Γ_u : ℝ := Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))
    let C_F : ℝ := (Module.finrank ℚ k : ℝ) * (C_lin + 2 * Γ_u) + Γ_u
    ∀ (r : ℕ), 1 ≤ r →
      New.avgOverComplexEmbs K (fun η ↦
        (r : ℝ) * v_emb η +
          (2 * (Core.numInfPlaces (P.E s) : ℝ) * r + (r : ℝ) / 2 + 1 / 2) * Γ_u) ≤
        C_F * (P.q₁ s : ℝ) * (r : ℝ) ∧
      ∀ {B_const : ℝ}, 64 ≤ B_const → C_F / 64 ≤ (P.q₁ s : ℝ) →
        New.avgOverComplexEmbs K (fun η ↦
          (r : ℝ) * v_emb η +
            (2 * (Core.numInfPlaces (P.E s) : ℝ) * r + (r : ℝ) / 2 + 1 / 2) * Γ_u) ≤
          B_const * ((P.q₁ s : ℝ) * (r : ℝ) + 1) ^ 2 := by
  intro Γ_u C_F r hr
  have h_sub_pos : 0 < 1 - Real.exp (-uniformGaussianRate P / 4) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith [uniformGaussianRate_pos P]))
  have hΓ_nn : 0 ≤ Γ_u :=
    Real.log_nonneg ((one_le_div h_sub_pos).2 (sub_lt_self 1 (Real.exp_pos _)).le)
  have hg_le : (Core.numInfPlaces (P.E s) : ℝ) ≤ (Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ) := by
    exact_mod_cast numInfPlaces_E_le_finrank_mul_q₁ P s
  have hq1_ge : (1 : ℝ) ≤ (P.q₁ s : ℝ) := Nat.one_le_cast.2 (NeZero.pos (P.q₁ s))
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.2 hr
  have h_eq : New.avgOverComplexEmbs K (fun η ↦
      (r : ℝ) * v_emb η +
        (2 * (Core.numInfPlaces (P.E s) : ℝ) * r + (r : ℝ) / 2 + 1 / 2) * Γ_u) =
      (r : ℝ) * New.avgOverComplexEmbs K v_emb +
        (2 * (Core.numInfPlaces (P.E s) : ℝ) * r + (r : ℝ) / 2 + 1 / 2) * Γ_u := by
    calc New.avgOverComplexEmbs K (fun η ↦
            (r : ℝ) * v_emb η +
              (2 * (Core.numInfPlaces (P.E s) : ℝ) * r + (r : ℝ) / 2 + 1 / 2) * Γ_u)
        = New.avgOverComplexEmbs K ((fun η ↦ (r : ℝ) * v_emb η) +
            (fun _ ↦ (2 * (Core.numInfPlaces (P.E s) : ℝ) * r + (r : ℝ) / 2 + 1 / 2) * Γ_u)) := rfl
      _ = New.avgOverComplexEmbs K (fun η ↦ (r : ℝ) * v_emb η) +
            New.avgOverComplexEmbs K
              (fun _ ↦ (2 * (Core.numInfPlaces (P.E s) : ℝ) * r + (r : ℝ) / 2 + 1 / 2) * Γ_u) :=
          New.avgOverComplexEmbs_add K _ _
      _ = (r : ℝ) * New.avgOverComplexEmbs K v_emb +
            (2 * (Core.numInfPlaces (P.E s) : ℝ) * r + (r : ℝ) / 2 + 1 / 2) * Γ_u := by
          rw [New.avgOverComplexEmbs_const_mul, New.avgOverComplexEmbs_const]
  have h_lin : New.avgOverComplexEmbs K (fun η ↦
      (r : ℝ) * v_emb η +
        (2 * (Core.numInfPlaces (P.E s) : ℝ) * r + (r : ℝ) / 2 + 1 / 2) * Γ_u) ≤
      C_F * (P.q₁ s : ℝ) * (r : ℝ) := by
    rw [h_eq]
    have h1 : (r : ℝ) * New.avgOverComplexEmbs K v_emb ≤
        (r : ℝ) * (C_lin * ((Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ))) := by
      have h_inner : New.avgOverComplexEmbs K v_emb ≤
          C_lin * ((Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ)) :=
        h_avg.trans (mul_le_mul_of_nonneg_left hg_le hClin_nn)
      exact mul_le_mul_of_nonneg_left h_inner (by linarith)
    have h2 : (2 * (Core.numInfPlaces (P.E s) : ℝ) * (r : ℝ) + (r : ℝ) / 2 + 1 / 2) * Γ_u ≤
        (2 * ((Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ)) * (r : ℝ) + (P.q₁ s : ℝ) * (r : ℝ)) * Γ_u := by
      refine mul_le_mul_of_nonneg_right ?_ hΓ_nn
      have h_g : 2 * (Core.numInfPlaces (P.E s) : ℝ) * (r : ℝ) ≤
          2 * ((Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ)) * (r : ℝ) := by nlinarith
      have h_r : (r : ℝ) / 2 + 1 / 2 ≤ (P.q₁ s : ℝ) * (r : ℝ) := by nlinarith
      linarith
    have h_cf_eq : (r : ℝ) * (C_lin * ((Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ))) +
        (2 * ((Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ)) * (r : ℝ) + (P.q₁ s : ℝ) * (r : ℝ)) * Γ_u =
        C_F * (P.q₁ s : ℝ) * (r : ℝ) := by
      dsimp only [C_F]; ring
    linarith
  refine ⟨h_lin, fun {B_const} hB hq_ge ↦ ?_⟩
  have hCF_le : C_F ≤ 64 * (P.q₁ s : ℝ) := by linarith
  have h_qr_nn : 0 ≤ (P.q₁ s : ℝ) * (r : ℝ) := by positivity
  have h_r_le_qr : (r : ℝ) ≤ (P.q₁ s : ℝ) * (r : ℝ) := by nlinarith
  have h_sq1 : C_F * (P.q₁ s : ℝ) * (r : ℝ) ≤ 64 * ((P.q₁ s : ℝ) * (r : ℝ)) ^ 2 := by
    have h1 : C_F * ((P.q₁ s : ℝ) * (r : ℝ)) ≤ (64 * (P.q₁ s : ℝ)) * ((P.q₁ s : ℝ) * (r : ℝ)) :=
      mul_le_mul_of_nonneg_right hCF_le h_qr_nn
    have h2 : (64 * (P.q₁ s : ℝ)) * ((P.q₁ s : ℝ) * (r : ℝ)) ≤
        64 * ((P.q₁ s : ℝ) * (r : ℝ)) ^ 2 := by nlinarith
    linarith
  have h_sq2 : 64 * ((P.q₁ s : ℝ) * (r : ℝ)) ^ 2 ≤ B_const * ((P.q₁ s : ℝ) * (r : ℝ) + 1) ^ 2 := by
    have h_step : ((P.q₁ s : ℝ) * (r : ℝ)) ^ 2 ≤ ((P.q₁ s : ℝ) * (r : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  linarith

/-- **Tower-scale lower bound `q₀ * x¹¹ ≤ q₁(s)` (`vacuum-mean-consumer-audit.md` §4,
GoldbachResearch PR 1501):** from `x ≤ m²` (`Data.m_sq_mem_Icc.1`) and `m²² = 2^s`
(`Data.m_pow_eq_two_pow_towerExp`), `q₁(s) = q₀ * towerDeg s ≥ q₀ * 2^s = q₀ * m²² ≥ q₀ * x¹¹`. -/
lemma q₀_mul_x_pow_eleven_le_q₁_of_sq_le
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {x : ℝ} {m : ℕ}
    (hx_nn : 0 ≤ x) (hx_le : x ≤ (m : ℝ) ^ 2) (hm_eq : m ^ 22 = 2 ^ s) :
    (P.q₀ : ℝ) * x ^ 11 ≤ (P.q₁ s : ℝ) := by
  have hx11 : x ^ 11 ≤ (2 ^ s : ℕ) := by
    calc x ^ 11 ≤ ((m : ℝ) ^ 2) ^ 11 := pow_le_pow_left₀ hx_nn hx_le 11
      _ = ((m ^ 22 : ℕ) : ℝ) := by rw [← pow_mul]; push_cast; rfl
      _ = ((2 ^ s : ℕ) : ℝ) := by rw [hm_eq]
  have h2_le_td : (2 ^ s : ℕ) ≤ New.towerDeg s := by
    dsimp only [New.towerDeg]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h_td : x ^ 11 ≤ (New.towerDeg s : ℝ) :=
    hx11.trans (by exact_mod_cast h2_le_td)
  calc (P.q₀ : ℝ) * x ^ 11 ≤ (P.q₀ : ℝ) * (New.towerDeg s : ℝ) :=
        mul_le_mul_of_nonneg_left h_td (Nat.cast_nonneg _)
    _ = (P.q₁ s : ℝ) := by rw [Parameters.q₁, Nat.cast_mul]

/-- **Explicit main-scale eventual-allowance threshold `x ≥ max(1, (C_F / (64 q₀))^(1/11))`
(`vacuum-mean-consumer-audit.md` §4 eqs. (5)–(7) & line 100, GoldbachResearch PR 1501):**
Under `x ≤ m²` (`Data.m_sq_mem_Icc.1`), `m²² = 2^s` (`Data.m_pow_eq_two_pow_towerExp`), and
`64 ≤ B_const` (`Data.le_constantBound.1`), the fixed-base threshold
`max 1 ((C_F / (64 * P.q₀)) ^ (1/11)) ≤ x` yields `C_F / 64 ≤ P.q₁ s` and closes
`avgOverComplexEmbs K (A0^cons · r) ≤ B_const * (P.q₁ s * r + 1) ^ 2` simultaneously for every
positive cell rank `r ≥ 1` (covering all three `FirstFactors` ranks uniformly). -/
theorem avgOverComplexEmbs_conservative_vacuum_le_allowance_of_x_ge
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ)
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (v_emb : (K →ₐ[ℚ] ℂ) → ℝ) {C_lin : ℝ} (hClin_nn : 0 ≤ C_lin)
    (h_avg : New.avgOverComplexEmbs K v_emb ≤ C_lin * (Core.numInfPlaces (P.E s) : ℝ))
    {x : ℝ} {m : ℕ} (hx_le : x ≤ (m : ℝ) ^ 2) (hm_eq : m ^ 22 = 2 ^ s)
    {B_const : ℝ} (hB : 64 ≤ B_const) :
    let Γ_u : ℝ := Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))
    let C_F : ℝ := (Module.finrank ℚ k : ℝ) * (C_lin + 2 * Γ_u) + Γ_u
    max 1 ((C_F / (64 * (P.q₀ : ℝ))) ^ ((1 : ℝ) / 11)) ≤ x →
      C_F / 64 ≤ (P.q₁ s : ℝ) ∧
      ∀ (r : ℕ), 1 ≤ r →
        New.avgOverComplexEmbs K (fun η ↦
          (r : ℝ) * v_emb η +
            (2 * (Core.numInfPlaces (P.E s) : ℝ) * r + (r : ℝ) / 2 + 1 / 2) * Γ_u) ≤
          B_const * ((P.q₁ s : ℝ) * (r : ℝ) + 1) ^ 2 := by
  intro Γ_u C_F hx_ge
  have hx1 : (1 : ℝ) ≤ x := (le_max_left _ _).trans hx_ge
  have hx_nn : 0 ≤ x := zero_le_one.trans hx1
  have h_sub_pos : 0 < 1 - Real.exp (-uniformGaussianRate P / 4) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith [uniformGaussianRate_pos P]))
  have hΓ_nn : 0 ≤ Γ_u :=
    Real.log_nonneg ((one_le_div h_sub_pos).2 (sub_lt_self 1 (Real.exp_pos _)).le)
  have hCF_nn : 0 ≤ C_F := by
    have hk_nn : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
    dsimp only [C_F]
    positivity
  have hq0_pos : (0 : ℝ) < (P.q₀ : ℝ) := Nat.cast_pos.2 (NeZero.pos P.q₀)
  have h_rpow_le : (C_F / (64 * (P.q₀ : ℝ))) ^ ((1 : ℝ) / 11) ≤ x :=
    (le_max_right _ _).trans hx_ge
  have h_div_le : C_F / (64 * (P.q₀ : ℝ)) ≤ x ^ 11 := by
    have h_ratio_nn : 0 ≤ C_F / (64 * (P.q₀ : ℝ)) := by positivity
    have h_pow := Real.rpow_le_rpow (Real.rpow_nonneg h_ratio_nn _) h_rpow_le (by norm_num : (0 : ℝ) ≤ 11)
    rw [← Real.rpow_mul h_ratio_nn] at h_pow
    have h_one : ((1 : ℝ) / 11) * 11 = 1 := by norm_num
    rw [h_one, Real.rpow_one, show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h_pow
    exact h_pow
  have h_cf64_le : C_F / 64 ≤ (P.q₁ s : ℝ) := by
    have h1 : C_F / 64 ≤ (P.q₀ : ℝ) * x ^ 11 := by
      have h2 := mul_le_mul_of_nonneg_left h_div_le hq0_pos.le
      have h_eq : (P.q₀ : ℝ) * (C_F / (64 * (P.q₀ : ℝ))) = C_F / 64 := by
        field_simp [hq0_pos.ne']
      rwa [h_eq] at h2
    exact h1.trans (q₀_mul_x_pow_eleven_le_q₁_of_sq_le P s hx_nn hx_le hm_eq)
  exact ⟨h_cf64_le, fun r hr ↦
    (avgOverComplexEmbs_conservative_vacuum_le_allowance P s K v_emb hClin_nn h_avg r hr).2
      hB h_cf64_le⟩

/-- **Weaker `O_F(g log d)` isogeny discharge of `ERH.VacuumMeanBound P M`
(`vacuum-mean-verification.md` §5):**
Even without the exact Steinitz product isomorphism `A_E^h ≅ A_F^{d h}` (`BostMoretBaillyKeyFormula`),
the classical isogeny bound `h_F(A_E) ≤ d * h_F(A_F) + (g / 2) * log d` (`d = [P.E s : P.F] ≤ P.q₁ s`)
still yields `ERH.VacuumMeanBound P M` directly on the unchanged primitive section `(M s).F_vac`
with `C_v = max h_F 0 / 2 + [k : ℚ] * (1 / 4 + log (2π) / 4 + C_cont)`. -/
theorem vacuumMeanBound_of_isogeny_faltingsHeight
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {M : ∀ s : ℕ, ERH.ThetaModel P s}
    (h_F C_cont : ℝ) (hC_cont_nn : 0 ≤ C_cont)
    (contentLogNorm : ℕ → ℝ)
    (h_content_le : ∀ s, contentLogNorm s ≤ C_cont * (Core.numInfPlaces (P.E s) : ℝ))
    (h_L2 : ∀ s, NumberField.InfinitePlace (M s).K → ℝ)
    (h_slope : ∀ s,
      (∑ w : NumberField.InfinitePlace (M s).K, (w.mult : ℝ) * h_L2 s w) /
          Module.finrank ℚ (M s).K ≤
        ((Module.finrank P.F (P.E s) : ℝ) * h_F +
          (Core.numInfPlaces (P.E s) : ℝ) / 2 * Real.log (Module.finrank P.F (P.E s) : ℝ)) / 2 +
          (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi) +
          contentLogNorm s)
    (h_torsion : ∀ (s : ℕ) (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
      ‖σ (ratShift γ (M s).F_vac 0)‖ ≤
        Real.exp (h_L2 s (NumberField.InfinitePlace.mk (σ.toRingHom.comp (M s).K.val.toRingHom)) +
          ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))))) :
    ERH.VacuumMeanBound P M := by
  have h2pi_ge : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hlog2pi_nn : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg h2pi_ge
  let C_v : ℝ := max h_F 0 / 2 +
    (Module.finrank ℚ k : ℝ) * (1 / 4 + Real.log (2 * Real.pi) / 4 + C_cont)
  have hCv_nn : 0 ≤ C_v := by
    have : (0 : ℝ) ≤ max h_F 0 := le_max_right _ _
    have : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
    dsimp only [C_v]
    positivity
  refine ⟨C_v, hCv_nn, fun s ↦ ?_⟩
  let v_emb : ((M s).K →ₐ[ℚ] ℂ) → ℝ :=
    fun emb ↦ h_L2 s (NumberField.InfinitePlace.mk emb.toRingHom)
  refine ⟨v_emb, ?_, h_torsion s⟩
  have h_avg_eq : New.avgOverComplexEmbs (M s).K v_emb =
      (∑ w : NumberField.InfinitePlace (M s).K, (w.mult : ℝ) * h_L2 s w) /
        Module.finrank ℚ (M s).K := by
    rw [New.avgOverComplexEmbs_eq_of]
    exact avgOverComplexEmbsOf_comp_mk_eq (K := (M s).K) (h_L2 s)
  have h_card_E : Core.numInfPlaces (P.E s) = Module.finrank ℚ k * Module.finrank P.F (P.E s) := by
    have h1 : Module.finrank ℚ (P.E s) = 2 * Core.numInfPlaces (P.E s) := by
      simpa [Core.numInfPlaces, mul_comm] using
        (NumberField.InfinitePlace.sum_mult_eq (K := P.E s)).symm
    have h2 : Module.finrank ℚ (P.E s) = Module.finrank ℚ P.F * Module.finrank P.F (P.E s) :=
      (Module.finrank_mul_finrank ℚ P.F (P.E s)).symm
    have h3 : Module.finrank ℚ P.F = 2 * Module.finrank ℚ k := by
      rw [← Module.finrank_mul_finrank ℚ k P.F, P.finrank_k_F, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left two_pos (by rw [← h1, h2, h3, mul_assoc])
  have hd_pos : 0 < Module.finrank P.F (P.E s) := Module.finrank_pos
  have hd_le_q1 : (Module.finrank P.F (P.E s) : ℝ) ≤ (P.q₁ s : ℝ) := by
    have h4 := numInfPlaces_E_le_finrank_mul_q₁ P s
    rw [h_card_E] at h4
    exact_mod_cast Nat.le_of_mul_le_mul_left h4 Module.finrank_pos
  have hq1_ge : (1 : ℝ) ≤ (P.q₁ s : ℝ) := Nat.one_le_cast.2 (NeZero.pos (P.q₁ s))
  have hd_le_sq : (Module.finrank P.F (P.E s) : ℝ) ≤ (P.q₁ s : ℝ) ^ 2 := by nlinarith
  have hg_le_q1 : (Core.numInfPlaces (P.E s) : ℝ) ≤ (Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ) := by
    exact_mod_cast numInfPlaces_E_le_finrank_mul_q₁ P s
  have hg_le_sq : (Core.numInfPlaces (P.E s) : ℝ) ≤ (Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ) ^ 2 := by
    have hk_nn : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
    nlinarith
  have hlog_d_le : Real.log (Module.finrank P.F (P.E s) : ℝ) ≤ (P.q₁ s : ℝ) := by
    have h1 : Real.log (Module.finrank P.F (P.E s) : ℝ) ≤ (Module.finrank P.F (P.E s) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Nat.cast_pos.2 hd_pos)
    linarith
  have hg_log_le : (Core.numInfPlaces (P.E s) : ℝ) * Real.log (Module.finrank P.F (P.E s) : ℝ) ≤
      (Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ) ^ 2 := by
    have h1 : (Core.numInfPlaces (P.E s) : ℝ) * Real.log (Module.finrank P.F (P.E s) : ℝ) ≤
        (Core.numInfPlaces (P.E s) : ℝ) * (P.q₁ s : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_d_le (Nat.cast_nonneg _)
    have h2 : (Core.numInfPlaces (P.E s) : ℝ) * (P.q₁ s : ℝ) ≤
        ((Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ)) * (P.q₁ s : ℝ) :=
      mul_le_mul_of_nonneg_right hg_le_q1 (by linarith)
    linarith [h1, h2, show ((Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ)) * (P.q₁ s : ℝ) =
      (Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ) ^ 2 by ring]
  have h_term1 : (Module.finrank P.F (P.E s) : ℝ) * h_F ≤ max h_F 0 * (P.q₁ s : ℝ) ^ 2 := by
    calc (Module.finrank P.F (P.E s) : ℝ) * h_F
        ≤ (Module.finrank P.F (P.E s) : ℝ) * max h_F 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
      _ ≤ (P.q₁ s : ℝ) ^ 2 * max h_F 0 :=
          mul_le_mul_of_nonneg_right hd_le_sq (le_max_right _ _)
      _ = max h_F 0 * (P.q₁ s : ℝ) ^ 2 := mul_comm _ _
  have h_term3 : (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi) ≤
      (Module.finrank ℚ k : ℝ) * (Real.log (2 * Real.pi) / 4) * (P.q₁ s : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hg_le_sq (div_nonneg hlog2pi_nn (by norm_num : (0 : ℝ) ≤ 4))
    linarith [h1]
  have h_term4 : contentLogNorm s ≤ (Module.finrank ℚ k : ℝ) * C_cont * (P.q₁ s : ℝ) ^ 2 := by
    calc contentLogNorm s
        ≤ C_cont * (Core.numInfPlaces (P.E s) : ℝ) := h_content_le s
      _ ≤ C_cont * ((Module.finrank ℚ k : ℝ) * (P.q₁ s : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hg_le_sq hC_cont_nn
      _ = (Module.finrank ℚ k : ℝ) * C_cont * (P.q₁ s : ℝ) ^ 2 := by ring
  rw [h_avg_eq]
  have h_sl := h_slope s
  dsimp only [C_v]
  linarith

/-- **Global-unit gauge invariance of `ERH.VacuumMeanBound` and finite `p`-adic content
(`vacuum-mean-verification.md` §4):**
Multiplying `(M s).F_vac` by ANY sequence of global algebraic units `u s ∈ (𝓞 (K_u s))ˣ`
(over arbitrary coefficient number subfields `K_u s : IntermediateField ℚ ℂ`)
1. preserves every `p`-adic torsion reading norm identically at every prime `p` and `[PadicPlace p]`,
2. preserves the mean-only archimedean bound over `(M s).K ⊔ K_u s` with the **EXACT SAME**
   constant `C_v` as `ERH.VacuumMeanBound P M` (because `avgOverComplexEmbs (K_u s) (log ‖· (u s)‖) = 0`
   by the product formula `avgOverComplexEmbsOf_log_norm_unit_eq_zero`). -/
theorem unit_rescaling_preserves_vacuumMeanBound
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {M : ∀ s : ℕ, ERH.ThetaModel P s}
    (hV : ERH.VacuumMeanBound P M)
    (K_u : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (K_u s)]
    (u : ∀ s, (𝓞 (K_u s))ˣ) :
    let uC : ℕ → ℂ := fun s ↦ ((u s : 𝓞 (K_u s)) : K_u s)
    (∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
      ‖ιₚ (ratShift γ (uC s • (M s).F_vac) 0)‖ = ‖ιₚ (ratShift γ (M s).F_vac 0)‖) ∧
    ∃ C_v : ℝ, 0 ≤ C_v ∧ ∀ s : ℕ,
      ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K'),
        (M s).K ≤ K' ∧ K_u s ≤ K' ∧
        ∃ v_emb' : (K' →ₐ[ℚ] ℂ) → ℝ,
          New.avgOverComplexEmbs K' v_emb' ≤ C_v * (P.q₁ s : ℝ) ^ 2 ∧
          ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
            ‖σ (ratShift γ (uC s • (M s).F_vac) 0)‖ ≤
              Real.exp (v_emb' (σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom +
                ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
                  Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))) := by
  intro uC
  refine ⟨fun s p _ _ γ ↦ ?_, ?_⟩
  · have h_unit : ‖ιₚ (uC s)‖ = 1 := norm_padic_unit_eq_one (K_u s).val.toRingHom p (u s)
    simp [map_smul, h_unit]
  · obtain ⟨C_v, hCv_nn, h_stage⟩ := hV
    refine ⟨C_v, hCv_nn, fun s ↦ ?_⟩
    obtain ⟨v_emb, hv_avg, hv_arch⟩ := h_stage s
    let K' : IntermediateField ℚ ℂ := (M s).K ⊔ K_u s
    have hNK' : NumberField K' :=
      { to_finiteDimensional := IntermediateField.finiteDimensional_sup (M s).K (K_u s) }
    let v_emb' : (K' →ₐ[ℚ] ℂ) → ℝ := fun ψ ↦
      v_emb (ψ.comp (IntermediateField.inclusion le_sup_left)) +
        Real.log ‖(ψ.comp (IntermediateField.inclusion le_sup_right)) ((u s : 𝓞 (K_u s)) : K_u s)‖
    refine ⟨K', hNK', le_sup_left, le_sup_right, v_emb', ?_, fun σ γ ↦ ?_⟩
    · have h_add : New.avgOverComplexEmbs K' v_emb' =
          New.avgOverComplexEmbs K' (fun ψ ↦ v_emb (ψ.comp (IntermediateField.inclusion le_sup_left))) +
          New.avgOverComplexEmbs K' (fun ψ ↦
            Real.log ‖(ψ.comp (IntermediateField.inclusion le_sup_right)) ((u s : 𝓞 (K_u s)) : K_u s)‖) :=
        New.avgOverComplexEmbs_add K' _ _
      rw [h_add, New.avgOverComplexEmbs_comap le_sup_left v_emb,
        New.avgOverComplexEmbs_comap le_sup_right
          (fun φ : K_u s →ₐ[ℚ] ℂ ↦ Real.log ‖φ ((u s : 𝓞 (K_u s)) : K_u s)‖),
        New.avgOverComplexEmbs_eq_of (F := K_u s), avgOverComplexEmbsOf_log_norm_unit_eq_zero (u s),
        add_zero]
      exact hv_avg
    · have h_u_ne : σ (uC s) ≠ 0 := by
        intro h0
        have : uC s = 0 := σ.injective (by simpa using h0)
        have : ((u s : 𝓞 (K_u s)) : K_u s) = 0 := Subtype.ext this
        exact (Units.ne_zero (u s)) (by exact_mod_cast this)
      have h_emb1 :
          (σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom.comp (IntermediateField.inclusion le_sup_left) =
            (σ.toRingHom.comp (M s).K.val.toRingHom).toRatAlgHom :=
        AlgHom.ext fun _ ↦ rfl
      have h_emb2 :
          ((σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom.comp
            (IntermediateField.inclusion le_sup_right)) ((u s : 𝓞 (K_u s)) : K_u s) = σ (uC s) := rfl
      have h_shift : ratShift γ (uC s • (M s).F_vac) 0 = uC s * ratShift γ (M s).F_vac 0 := by
        simp [map_smul]
      rw [h_shift, map_mul, norm_mul]
      calc ‖σ (uC s)‖ * ‖σ (ratShift γ (M s).F_vac 0)‖
          = Real.exp (Real.log ‖σ (uC s)‖) * ‖σ (ratShift γ (M s).F_vac 0)‖ := by
              rw [Real.exp_log (norm_pos_iff.2 h_u_ne)]
        _ ≤ Real.exp (Real.log ‖σ (uC s)‖) *
              Real.exp (v_emb (σ.toRingHom.comp (M s).K.val.toRingHom).toRatAlgHom +
                ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
                  Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))) :=
              mul_le_mul_of_nonneg_left (hv_arch σ γ) (Real.exp_nonneg _)
        _ = Real.exp (v_emb' (σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom +
              ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
                Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))) := by
              rw [← Real.exp_add]
              congr 1
              dsimp only [v_emb']
              rw [h_emb1, h_emb2]
              ring

/-- **Formal `u = 3 + √10` refutation of any stage-uniform house bound on primitive unit gauges
(`vacuum-mean-verification.md` §4):**
For ANY `M : ∀ s, ERH.ThetaModel P s` satisfying `ERH.VacuumMeanBound P M`, powers of the
fundamental unit `u₀ = 3 + √10 ∈ (𝓞 ℚ(√10))ˣ` (`Norm(u₀) = 3² - 10 = -1`) rescale `(M s).F_vac`
so that:
1. every finite `p`-adic torsion-reading norm is **identically preserved** (`≤ 1` and same content);
2. the mean-only bound over `(M s).K ⊔ ℚ(√10)` holds with the **EXACT SAME** constant `C_v`;
3. **NO** stage-uniform house constant `C : ℝ` can satisfy
   `∀ s σ γ, ‖σ (ratShift γ (uC s • (M s).F_vac) 0)‖ ≤ exp (C * (P.q₁ s) ^ 2)`.
Formally separates mean-only `ERH.VacuumMeanBound` from uniform-house `ERH.HasVacuumBound`. -/
theorem exists_unit_rescaling_preserves_mean_and_not_uniform_house
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {M : ∀ s : ℕ, ERH.ThetaModel P s}
    (hV : ERH.VacuumMeanBound P M) :
    ∃ (K₁₀ : IntermediateField ℚ ℂ) (_ : NumberField K₁₀) (u : ℕ → (𝓞 K₁₀)ˣ),
      let uC : ℕ → ℂ := fun s ↦ ((u s : 𝓞 K₁₀) : K₁₀)
      (∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
        ‖ιₚ (ratShift γ (uC s • (M s).F_vac) 0)‖ = ‖ιₚ (ratShift γ (M s).F_vac 0)‖) ∧
      (∃ C_v : ℝ, 0 ≤ C_v ∧ ∀ s : ℕ,
        ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K'),
          (M s).K ≤ K' ∧ K₁₀ ≤ K' ∧
          ∃ v_emb' : (K' →ₐ[ℚ] ℂ) → ℝ,
            New.avgOverComplexEmbs K' v_emb' ≤ C_v * (P.q₁ s : ℝ) ^ 2 ∧
            ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
              ‖σ (ratShift γ (uC s • (M s).F_vac) 0)‖ ≤
                Real.exp (v_emb' (σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom +
                  ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
                    Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))))) ∧
      ¬ ∃ C : ℝ, ∀ (s : ℕ) (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
          ‖σ (ratShift γ (uC s • (M s).F_vac) 0)‖ ≤ Real.exp (C * (P.q₁ s : ℝ) ^ 2) := by
  classical
  let s10 : ℂ := (Real.sqrt 10 : ℂ)
  have hs10_sq : s10 ^ 2 = (10 : ℂ) := by
    change ((Real.sqrt 10 : ℝ) : ℂ) ^ 2 = (10 : ℂ)
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  have hs10_intZ : IsIntegral ℤ s10 := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 10, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C 10 (by norm_num)
    · simp [hs10_sq]
  have hs10_intQ : IsIntegral ℚ s10 := hs10_intZ.tower_top
  let K₁₀ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({s10} : Set ℂ)
  have : FiniteDimensional ℚ K₁₀ := IntermediateField.adjoin.finiteDimensional hs10_intQ
  have : NumberField K₁₀ := ⟨⟩
  have hs10_mem : s10 ∈ K₁₀ := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton s10)
  let s10K : K₁₀ := ⟨s10, hs10_mem⟩
  have hs10K_int : IsIntegral ℤ s10K := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 10, Polynomial.monic_X_pow_sub_C 10 (by norm_num), ?_⟩
    apply Subtype.ext
    change K₁₀.val (Polynomial.eval₂ (algebraMap ℤ K₁₀) s10K (Polynomial.X ^ 2 - Polynomial.C 10)) = 0
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      map_sub, map_pow]
    have h10 : K₁₀.val (algebraMap ℤ K₁₀ 10) = (10 : ℂ) := by
      simpa using map_ofNat K₁₀.val 10
    change s10 ^ 2 - K₁₀.val (algebraMap ℤ K₁₀ 10) = 0
    rw [hs10_sq, h10, sub_self]
  let s10O : 𝓞 K₁₀ := ⟨s10K, hs10K_int⟩
  have hs10O_sq : s10O ^ 2 = (10 : 𝓞 K₁₀) := by
    apply Subtype.ext; apply Subtype.ext
    change s10 ^ 2 = (10 : ℂ)
    exact hs10_sq
  let u₀ : (𝓞 K₁₀)ˣ :=
    { val := 3 + s10O
      inv := s10O - 3
      val_inv := by
        calc (3 + s10O) * (s10O - 3) = s10O ^ 2 - 9 := by ring
          _ = 10 - 9 := by rw [hs10O_sq]
          _ = 1 := by norm_num
      inv_val := by
        calc (s10O - 3) * (3 + s10O) = s10O ^ 2 - 9 := by ring
          _ = 10 - 9 := by rw [hs10O_sq]
          _ = 1 := by norm_num }
  have hu₀_coe : ((u₀ : 𝓞 K₁₀) : ℂ) = ((3 + Real.sqrt 10 : ℝ) : ℂ) := by
    change (3 : ℂ) + (Real.sqrt 10 : ℂ) = _
    push_cast; rfl
  have hu₀_norm : 2 ≤ ‖((u₀ : 𝓞 K₁₀) : ℂ)‖ := by
    rw [hu₀_coe, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : (0 : ℝ) ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
    linarith
  choose γ_nz _ hγ_nz using fun s ↦ exists_twoTorsion_F_vac_ne_zero (M s)
  let N : ℕ → ℕ := fun s ↦
    ⌈Real.exp ((s : ℝ) * (P.q₁ s : ℝ) ^ 2) / ‖ratShift (γ_nz s) (M s).F_vac 0‖⌉₊ + 1
  let u : ℕ → (𝓞 K₁₀)ˣ := fun s ↦ u₀ ^ (N s)
  obtain ⟨h_padic, h_mean⟩ := unit_rescaling_preserves_vacuumMeanBound hV (fun _ ↦ K₁₀) u
  refine ⟨K₁₀, inferInstance, u, h_padic, h_mean, ?_⟩
  rintro ⟨C, hC⟩
  let s : ℕ := ⌈max C 0⌉₊ + 1
  have hCs : C < (s : ℝ) := by
    have h1 : max C 0 ≤ (⌈max C 0⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : C ≤ max C 0 := le_max_left _ _
    have h3 : (s : ℝ) = (⌈max C 0⌉₊ : ℝ) + 1 := by simp [s]
    linarith
  have hq1_pos : (0 : ℝ) < (P.q₁ s : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.2 (NeZero.pos (P.q₁ s)))
  have h_bound := hC s (RingEquiv.refl ℂ) (γ_nz s)
  have hz_pos : 0 < ‖ratShift (γ_nz s) (M s).F_vac 0‖ := norm_pos_iff.2 (hγ_nz s)
  have hu_pow_coe : (((u s : 𝓞 K₁₀) : K₁₀) : ℂ) = ((u₀ : 𝓞 K₁₀) : ℂ) ^ N s := by
    change (((u₀ ^ N s : (𝓞 K₁₀)ˣ) : 𝓞 K₁₀) : ℂ) = _
    simp
  have h_gt : Real.exp ((s : ℝ) * (P.q₁ s : ℝ) ^ 2) <
      ‖ratShift (γ_nz s) ((((u s : 𝓞 K₁₀) : K₁₀) : ℂ) • (M s).F_vac) 0‖ := by
    have h_shift : ratShift (γ_nz s) ((((u s : 𝓞 K₁₀) : K₁₀) : ℂ) • (M s).F_vac) 0 =
        (((u s : 𝓞 K₁₀) : K₁₀) : ℂ) * ratShift (γ_nz s) (M s).F_vac 0 := by
      simp [map_smul]
    rw [h_shift, norm_mul, hu_pow_coe, norm_pow]
    have h_lt_pow : (N s : ℝ) < (2 : ℝ) ^ N s := by
      exact_mod_cast Nat.lt_two_pow_self (n := N s)
    have h_pow_le : (2 : ℝ) ^ N s ≤ ‖((u₀ : 𝓞 K₁₀) : ℂ)‖ ^ N s :=
      pow_le_pow_left₀ (by norm_num) hu₀_norm (N s)
    have h_ceil : Real.exp ((s : ℝ) * (P.q₁ s : ℝ) ^ 2) / ‖ratShift (γ_nz s) (M s).F_vac 0‖ <
        (N s : ℝ) := by
      have h1 : Real.exp ((s : ℝ) * (P.q₁ s : ℝ) ^ 2) / ‖ratShift (γ_nz s) (M s).F_vac 0‖ ≤
          (⌈Real.exp ((s : ℝ) * (P.q₁ s : ℝ) ^ 2) / ‖ratShift (γ_nz s) (M s).F_vac 0‖⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h2 : (N s : ℝ) =
          (⌈Real.exp ((s : ℝ) * (P.q₁ s : ℝ) ^ 2) / ‖ratShift (γ_nz s) (M s).F_vac 0‖⌉₊ : ℝ) + 1 := by
        simp [N]
      linarith
    have h_ratio : Real.exp ((s : ℝ) * (P.q₁ s : ℝ) ^ 2) / ‖ratShift (γ_nz s) (M s).F_vac 0‖ <
        ‖((u₀ : 𝓞 K₁₀) : ℂ)‖ ^ N s := lt_of_lt_of_le (lt_trans h_ceil h_lt_pow) h_pow_le
    exact (div_lt_iff₀ hz_pos).1 h_ratio
  have h_exp_lt : Real.exp (C * (P.q₁ s : ℝ) ^ 2) < Real.exp ((s : ℝ) * (P.q₁ s : ℝ) ^ 2) :=
    Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right hCs hq1_pos)
  have h_refl : (RingEquiv.refl ℂ)
      (ratShift (γ_nz s) ((((u s : 𝓞 K₁₀) : K₁₀) : ℂ) • (M s).F_vac) 0) =
      ratShift (γ_nz s) ((((u s : 𝓞 K₁₀) : K₁₀) : ℂ) • (M s).F_vac) 0 := rfl
  rw [h_refl] at h_bound
  linarith

end ERH.VacuumDescent

