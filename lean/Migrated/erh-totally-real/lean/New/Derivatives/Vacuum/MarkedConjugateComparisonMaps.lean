import New.Derivatives.Vacuum.MarkedComparisonPeriodAction
import New.Derivatives.Vacuum.ComplementaryIsogenyKernel
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.MarkedCMScaleConstancy
import New.Derivatives.Vacuum.MarkedQuadraticConjugation
import New.Derivatives.Vacuum.MarkedScaledEndpoint
import New.Derivatives.Vacuum.MarkedTangentPeriodDatum
import New.Derivatives.Vacuum.TateReciprocityWeilData
import Lib.CM.Colmez.BaseChangeLieLattice
import Lib.CM.Colmez.CMSectionNeronFibre
import Lib.CM.Colmez.DivisorialPoints
import Lib.CM.Colmez.GenericHomLieLattice
import Lib.CM.Colmez.IsogenyPeriods
import Lib.General.Geometry.FrameModelCoefficients
import Lib.Shimura.AbelianScheme.CMKernelSpecialization
import Lib.Shimura.AbelianScheme.FiniteMultiplication
import Lib.Shimura.AbelianScheme.GlobalCMScalarIsogeny
import Lib.Shimura.AbelianScheme.LinearModelCoefficients

/-!
# Polarized Conjugate-Fibre Comparison Maps & Tangent Formula (`EF-PLAN-002` `C-CONJ-MAPS`)

Owned by `carbon-30` (`EF-PLAN-002 · C-CONJ-MAPS`, delivering to `carbon-5`).
Provides actual polarized comparison maps between conjugate fibres with exact `Pic` pullback
identities, generic-fibre tangent maps (`Lib.CM.Colmez.GenericHomTangent` + `GenericHomLieLattice`),
complex chain rule, prime-by-prime eigenline-ideal identification, and chosen-frame labelled-jet
conjugation directly on the frozen M1 `ERH.JointStageRealization P s` / M0
`ERH.canonicalCMStageOver` realization (ZERO constancy duplicates — scale constancy belongs
solely to `carbon-21`).

1. **§1 (`exists_nat_mul_eq_sum_mul_star`):** Elementary Artin sum-of-squares theorem for totally
   positive elements of any CM field `E`.
2. **§2 (`exists_complex_cmPolarized_isogeny_system`):** Unconditional complex `𝓞 (P.E s)`-linear
   comparison isogenies `(f, g, ψ_p, ψ'_p)` with exact `Pic(X)` pullback equality.
3. **§3 (`exists_numberField_cmPolarized_isogeny_system`):** Simultaneous spreading out and
   specialization onto a normal number field `L ≥ L_base ≥ R.field`.
4. **§4 (`genTangentMap`, `genTangentMapₗ`, `genTangentMap_mem_lieLattice`,
   `fderiv_chart_comp_genericHom_eq_mulVec`):** Thin wrapper around `Lib.CM.Colmez.GenericHomTangent`
   and `GenericHomLieLattice` (`map_genTangentMap_lieLattice_le`) plus the complex chain rule.
5. **§5 (`eigenScalar_span_eq_map_kernelIdeal`):** Dedekind-domain prime-by-prime moving-lemma
   identification using only primes `p ∈ 𝔨.absNorm.primeFactors`.
6. **§6 (`exists_cmPolarized_comparison_maps`):** Actual polarized comparison maps with exact
   eigenline tangent formula on any `MarkedPrincipalCMStage` and any Lie chart `w` (no `dual`,
   no `h_eig`).
7. **§7 (`JointStageRealization.{exists_cmPolarized_comparison_maps,
   exists_cmPolarized_comparison_maps_over, hasMarkedConjugateSectionAt_of_cmMarked_charts,
   rawOneSidedCMThetaConjugation_of_cmMarked_charts,
   rawOneSidedCMThetaConjugation_of_over_cmMarked_charts}`):** Direct specialization onto the
   frozen M1 `ERH.JointStageRealization P s` and endpoint compositum `ERH.canonicalCMStageOver`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space Matrix
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical nonZeroDivisors Matrix

namespace ERH.MarkedConjugateComparisonMaps

/-! ## §1. Elementary Artin Sum-of-Squares Theorem for CM Fields -/

section ArtinSumOfSquares

private structure Preordering (F : Type*) [Field F] where
  carrier : Set F
  zero_mem' : (0 : F) ∈ carrier
  one_mem' : (1 : F) ∈ carrier
  add_mem' : ∀ {a b}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  mul_mem' : ∀ {a b}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  sq_mem' : ∀ a : F, a * a ∈ carrier
  neg_one_not_mem' : (-1 : F) ∉ carrier

private lemma Preordering.inv_mem {F : Type*} [Field F] (P : Preordering F) {a : F}
    (ha : a ∈ P.carrier) : a⁻¹ ∈ P.carrier := by
  by_cases h0 : a = 0
  · subst h0; simpa using P.zero_mem'
  · have : a⁻¹ = a * (a⁻¹ * a⁻¹) := by field_simp [h0]
    rw [this]
    exact P.mul_mem' ha (P.sq_mem' a⁻¹)

private lemma Preordering.add_cone_mem_or_neg {F : Type*} [Field F] (P : Preordering F)
    (hmax : ∀ Q : Preordering F, P.carrier ⊆ Q.carrier → P.carrier = Q.carrier) (x : F) :
    x ∈ P.carrier ∨ -x ∈ P.carrier := by
  by_cases hx : x ∈ P.carrier
  · exact Or.inl hx
  · right
    let S : Set F := {y | ∃ a ∈ P.carrier, ∃ b ∈ P.carrier, y = a + x * b}
    have hPsub : P.carrier ⊆ S := fun a ha ↦ ⟨a, ha, 0, P.zero_mem', by ring⟩
    have hxS : x ∈ S := ⟨0, P.zero_mem', 1, P.one_mem', by ring⟩
    have hneg1 : (-1 : F) ∈ S := by
      by_contra hnot
      let Q : Preordering F :=
        { carrier := S
          zero_mem' := hPsub P.zero_mem'
          one_mem' := hPsub P.one_mem'
          add_mem' := by
            rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
            exact ⟨a₁ + a₂, P.add_mem' ha₁ ha₂, b₁ + b₂, P.add_mem' hb₁ hb₂, by ring⟩
          mul_mem' := by
            rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
            exact ⟨a₁ * a₂ + (x * x) * (b₁ * b₂),
              P.add_mem' (P.mul_mem' ha₁ ha₂) (P.mul_mem' (P.sq_mem' x) (P.mul_mem' hb₁ hb₂)),
              a₁ * b₂ + a₂ * b₁, P.add_mem' (P.mul_mem' ha₁ hb₂) (P.mul_mem' ha₂ hb₁), by ring⟩
          sq_mem' := fun a ↦ hPsub (P.sq_mem' a)
          neg_one_not_mem' := hnot }
      have hEq := hmax Q hPsub
      exact hx (hEq.symm ▸ hxS)
    obtain ⟨a, ha, b, hb, hab⟩ := hneg1
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0, mul_zero, add_zero] at hab
      exact P.neg_one_not_mem' (hab ▸ ha)
    have hnegx : -x = (1 + a) * b⁻¹ := by
      have : -x * b = 1 + a := by linear_combination hab
      rw [← this, mul_inv_cancel_right₀ hb0]
    rw [hnegx]
    exact P.mul_mem' (P.add_mem' P.one_mem' ha) (P.inv_mem hb)

private lemma Preordering.eq_zero_of_mem_and_neg_mem {F : Type*} [Field F] (P : Preordering F)
    {x : F} (hx : x ∈ P.carrier) (hnx : -x ∈ P.carrier) : x = 0 := by
  by_contra h0
  have h1 : (-1 : F) = (-x) * x * (x⁻¹ * x⁻¹) := by field_simp [h0]
  exact P.neg_one_not_mem' (h1 ▸ P.mul_mem' (P.mul_mem' hnx hx) (P.sq_mem' x⁻¹))

private lemma Preordering.natCast_mem {F : Type*} [Field F] (P : Preordering F) (n : ℕ) :
    (n : F) ∈ P.carrier := by
  induction n with
  | zero => simpa using P.zero_mem'
  | succ n ih => simpa using P.add_mem' ih P.one_mem'

private lemma Preordering.ratCast_mem_of_nonneg {F : Type*} [Field F] [CharZero F]
    (P : Preordering F) {q : ℚ} (hq : 0 ≤ q) : (q : F) ∈ P.carrier := by
  have hnum : (0 : ℤ) ≤ q.num := Rat.num_nonneg.2 hq
  have heq : (q : F) = ((q.num.toNat : F) * ((q.den : F)⁻¹)) := by
    rw [Rat.cast_def, div_eq_mul_inv]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hnum).symm
  rw [heq]
  exact P.mul_mem' (P.natCast_mem q.num.toNat) (P.inv_mem (P.natCast_mem q.den))

/-- Every maximal preordering on a finite-dimensional field over `ℚ` induces a ring homomorphism
`F →+* ℝ` that is nonnegative on the preordering. -/
private lemma Preordering.exists_real_ringHom_of_maximal
    {F : Type*} [Field F] [CharZero F] [FiniteDimensional ℚ F]
    (P : Preordering F)
    (hmax : ∀ Q : Preordering F, P.carrier ⊆ Q.carrier → P.carrier = Q.carrier) :
    ∃ φ : F →+* ℝ, ∀ x ∈ P.carrier, 0 ≤ φ x := by
  have htot : ∀ x : F, x ∈ P.carrier ∨ -x ∈ P.carrier := P.add_cone_mem_or_neg hmax
  -- Every algebraic element over `ℚ` is bounded above by a natural number in `P` (Cauchy root bound)
  have hbdd : ∀ x : F, ∃ N : ℕ, (N : F) - x ∈ P.carrier := by
    intro x
    by_cases hneg : -x ∈ P.carrier
    · exact ⟨0, by simpa [sub_eq_add_neg] using hneg⟩
    have hxP : x ∈ P.carrier := (htot x).resolve_right hneg
    have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    let p : Polynomial ℚ := minpoly ℚ x
    have hmon : p.Monic := minpoly.monic hint
    have hdeg_pos : 0 < p.natDegree := minpoly.natDegree_pos hint
    -- Choose `N : ℕ` strictly larger than `1 + ∑_{i < d} |p.coeff i|`
    let B : ℚ := 1 + ∑ i ∈ Finset.range p.natDegree, |p.coeff i|
    obtain ⟨N, hN⟩ := exists_nat_gt B
    have hN1 : (1 : ℚ) ≤ (N : ℚ) := by
      have h0 : (0 : ℚ) ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i| :=
        Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      linarith
    refine ⟨N, ?_⟩
    by_contra hnot
    have hx_gt : x - (N : F) ∈ P.carrier := by
      simpa [neg_sub] using (htot ((N : F) - x)).resolve_left hnot
    have hx_ge_one : x - 1 ∈ P.carrier := by
      have h1 : x - 1 = (x - (N : F)) + (((N : ℚ) - 1 : ℚ) : F) := by push_cast; ring
      rw [h1]
      exact P.add_mem' hx_gt (P.ratCast_mem_of_nonneg (sub_nonneg.2 hN1))
    -- Show `x^d - (N - 1) * x^{d-1} ∈ P` and `(N - 1) * x^{d-1} + ∑_{i<d} c_i x^i ∈ P`, contradiction!
    have hpow_mem : ∀ m : ℕ, x ^ m ∈ P.carrier := by
      intro m
      induction m with
      | zero => simpa using P.one_mem'
      | succ m ih => rw [pow_succ]; exact P.mul_mem' ih hxP
    have hpow_le : ∀ {a b : ℕ}, a ≤ b → x ^ b - x ^ a ∈ P.carrier := by
      intro a b hab
      induction hab with
      | refl => simpa using P.zero_mem'
      | @step k _ ih =>
        have hstep : x ^ (k + 1) - x ^ a = x ^ k * (x - 1) + (x ^ k - x ^ a) := by
          rw [pow_succ]; ring
        rw [hstep]
        exact P.add_mem' (P.mul_mem' (hpow_mem k) hx_ge_one) ih
    have hterm (i : ℕ) (hi : i < p.natDegree) :
        ((|p.coeff i| : ℚ) : F) * x ^ (p.natDegree - 1) + (p.coeff i : F) * x ^ i ∈ P.carrier := by
      have h1 : ((|p.coeff i| : ℚ) : F) * x ^ (p.natDegree - 1) + (p.coeff i : F) * x ^ i =
          ((|p.coeff i| : ℚ) : F) * (x ^ (p.natDegree - 1) - x ^ i) +
            ((|p.coeff i| + p.coeff i : ℚ) : F) * x ^ i := by
        push_cast; ring
      rw [h1]
      exact P.add_mem'
        (P.mul_mem' (P.ratCast_mem_of_nonneg (abs_nonneg _)) (hpow_le (Nat.le_sub_one_of_lt hi)))
        (P.mul_mem' (P.ratCast_mem_of_nonneg (by linarith [neg_abs_le (p.coeff i)])) (hpow_mem i))
    have hsum_mem :
        (∑ i ∈ Finset.range p.natDegree,
          (((|p.coeff i| : ℚ) : F) * x ^ (p.natDegree - 1) + (p.coeff i : F) * x ^ i)) ∈ P.carrier := by
      refine Finset.sum_induction _ (· ∈ P.carrier) (fun _ _ ha hb ↦ P.add_mem' ha hb)
        P.zero_mem' (fun i hi ↦ hterm i (Finset.mem_range.1 hi))
    have haeval : x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, (p.coeff i : F) * x ^ i = 0 := by
      have h0 := minpoly.aeval ℚ x
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
        hmon.coeff_natDegree, map_one, one_mul, add_comm] at h0
      simpa only [eq_ratCast] using h0
    have hcoeff_pos : (0 : ℚ) < (N : ℚ) - ∑ i ∈ Finset.range p.natDegree, |p.coeff i| := by
      dsimp only [B] at hN; linarith
    have hneg_pos : -(x ^ (p.natDegree - 1) *
        (((N : ℚ) - ∑ i ∈ Finset.range p.natDegree, |p.coeff i| : ℚ) : F)) ∈ P.carrier := by
      have hrew : -(x ^ (p.natDegree - 1) *
            (((N : ℚ) - ∑ i ∈ Finset.range p.natDegree, |p.coeff i| : ℚ) : F)) =
          x ^ (p.natDegree - 1) * (x - (N : F)) +
            (∑ i ∈ Finset.range p.natDegree,
              (((|p.coeff i| : ℚ) : F) * x ^ (p.natDegree - 1) + (p.coeff i : F) * x ^ i)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Rat.cast_sub, Rat.cast_sum, Rat.cast_natCast]
        have hxpow : x ^ (p.natDegree - 1) * x = x ^ p.natDegree := by
          rw [← pow_succ, Nat.sub_add_cancel hdeg_pos]
        linear_combination -haeval - hxpow
      rw [hrew]
      exact P.add_mem' (P.mul_mem' (hpow_mem _) hx_gt) hsum_mem
    have hpos_mem : x ^ (p.natDegree - 1) *
        (((N : ℚ) - ∑ i ∈ Finset.range p.natDegree, |p.coeff i| : ℚ) : F) ∈ P.carrier :=
      P.mul_mem' (hpow_mem _) (P.ratCast_mem_of_nonneg hcoeff_pos.le)
    have hzero := P.eq_zero_of_mem_and_neg_mem hpos_mem hneg_pos
    have hxn : x ≠ 0 := by
      intro h0
      rw [h0, zero_sub] at hx_ge_one
      exact P.neg_one_not_mem' hx_ge_one
    have hcn : ((((N : ℚ) - ∑ i ∈ Finset.range p.natDegree, |p.coeff i| : ℚ) : F)) ≠ 0 :=
      Rat.cast_ne_zero.2 hcoeff_pos.ne'
    exact mul_ne_zero (pow_ne_zero _ hxn) hcn hzero
  -- Dedekind cut `φ(x) = sSup { (q : ℝ) | x - (q : F) ∈ P }`
  let cut (x : F) : Set ℝ := {r : ℝ | ∃ q : ℚ, (q : ℝ) = r ∧ x - (q : F) ∈ P.carrier}
  have hcut_ne (x : F) : (cut x).Nonempty := by
    obtain ⟨N, hN⟩ := hbdd (-x)
    refine ⟨(-(N : ℚ) : ℝ), -(N : ℚ), rfl, ?_⟩
    simpa [sub_eq_add_neg, add_comm] using hN
  have hcut_bdd (x : F) : BddAbove (cut x) := by
    obtain ⟨N, hN⟩ := hbdd x
    refine ⟨(N : ℝ), ?_⟩
    rintro _ ⟨q, rfl, hq⟩
    by_contra hlt
    push Not at hlt
    have hqN : (N : ℚ) < q := by exact_mod_cast hlt
    have h1 : ((q - N : ℚ) : F) ∈ P.carrier := P.ratCast_mem_of_nonneg (sub_nonneg.2 hqN.le)
    have h2 : -(((q - N : ℚ) : F)) = ((N : F) - x) + (x - (q : F)) := by push_cast; ring
    have h0 := P.eq_zero_of_mem_and_neg_mem h1 (h2 ▸ P.add_mem' hN hq)
    exact (Rat.cast_ne_zero.2 (sub_ne_zero.2 hqN.ne')) h0
  let φfun (x : F) : ℝ := sSup (cut x)
  have hle_iff (x : F) (q : ℚ) : (q : ℝ) < φfun x → x - (q : F) ∈ P.carrier := by
    intro hlt
    obtain ⟨_, ⟨q', rfl, hq'⟩, hqq'⟩ := exists_lt_of_lt_csSup (hcut_ne x) hlt
    have hqlt : q < q' := by exact_mod_cast hqq'
    have hrew : x - (q : F) = (x - (q' : F)) + ((q' - q : ℚ) : F) := by push_cast; ring
    rw [hrew]
    exact P.add_mem' hq' (P.ratCast_mem_of_nonneg (sub_nonneg.2 hqlt.le))
  have hgt_iff (x : F) (q : ℚ) : φfun x < (q : ℝ) → (q : F) - x ∈ P.carrier := by
    intro hlt
    have hnot : x - (q : F) ∉ P.carrier := fun hmem ↦
      (not_lt_of_ge (le_csSup (hcut_bdd x) ⟨q, rfl, hmem⟩)) hlt
    simpa [neg_sub] using (htot (x - (q : F))).resolve_left hnot
  have hmem_of_nonneg (x : F) (hx : x ∈ P.carrier) : 0 ≤ φfun x :=
    le_csSup (hcut_bdd x) ⟨0, by simp, by simpa using hx⟩
  have hφ_rat (q : ℚ) : φfun (q : F) = (q : ℝ) := by
    apply le_antisymm
    · refine csSup_le (hcut_ne _) ?_
      rintro _ ⟨r, rfl, hr⟩
      by_contra hlt
      push Not at hlt
      have hqr : q < r := by exact_mod_cast hlt
      have h1 : ((r - q : ℚ) : F) ∈ P.carrier := P.ratCast_mem_of_nonneg (sub_nonneg.2 hqr.le)
      have h2 : -(((r - q : ℚ) : F)) = (q : F) - (r : F) := by push_cast; ring
      exact (Rat.cast_ne_zero.2 (sub_ne_zero.2 hqr.ne'))
        (P.eq_zero_of_mem_and_neg_mem h1 (h2 ▸ hr))
    · exact le_csSup (hcut_bdd _) ⟨q, rfl, by simp [P.zero_mem']⟩
  have hφ_add (x y : F) : φfun (x + y) = φfun x + φfun y := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (lt_add_of_pos_right (φfun x) (half_pos hε))
      obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (lt_add_of_pos_right (φfun y) (half_pos hε))
      have h1 := hgt_iff x q₁ hq₁_gt
      have h2 := hgt_iff y q₂ hq₂_gt
      have hsum : ((q₁ + q₂ : ℚ) : F) - (x + y) ∈ P.carrier := by
        have : ((q₁ + q₂ : ℚ) : F) - (x + y) = ((q₁ : F) - x) + ((q₂ : F) - y) := by push_cast; ring
        rw [this]; exact P.add_mem' h1 h2
      have hle : φfun (x + y) ≤ ((q₁ + q₂ : ℚ) : ℝ) := by
        refine csSup_le (hcut_ne _) ?_
        rintro _ ⟨r, rfl, hr⟩
        by_contra hlt
        push Not at hlt
        have hltq : q₁ + q₂ < r := by exact_mod_cast hlt
        have hp1 : ((r - (q₁ + q₂) : ℚ) : F) ∈ P.carrier := P.ratCast_mem_of_nonneg (sub_nonneg.2 hltq.le)
        have hp2 : -(((r - (q₁ + q₂) : ℚ) : F)) = (((q₁ + q₂ : ℚ) : F) - (x + y)) + ((x + y) - (r : F)) := by
          push_cast; ring
        exact (Rat.cast_ne_zero.2 (sub_ne_zero.2 hltq.ne'))
          (P.eq_zero_of_mem_and_neg_mem hp1 (hp2 ▸ P.add_mem' hsum hr))
      push_cast at hle
      linarith
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (sub_lt_self (φfun x) (half_pos hε))
      obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (sub_lt_self (φfun y) (half_pos hε))
      have h1 := hle_iff x q₁ hq₁_lt
      have h2 := hle_iff y q₂ hq₂_lt
      have hmem : (x + y) - ((q₁ + q₂ : ℚ) : F) ∈ P.carrier := by
        have : (x + y) - ((q₁ + q₂ : ℚ) : F) = (x - (q₁ : F)) + (y - (q₂ : F)) := by push_cast; ring
        rw [this]; exact P.add_mem' h1 h2
      have hle : ((q₁ + q₂ : ℚ) : ℝ) ≤ φfun (x + y) :=
        le_csSup (hcut_bdd _) ⟨q₁ + q₂, rfl, hmem⟩
      push_cast at hle
      linarith
  have hφ_neg (x : F) : φfun (-x) = -φfun x := by
    have h := hφ_add x (-x)
    rw [add_neg_cancel, show (0 : F) = ((0 : ℚ) : F) by simp, hφ_rat, Rat.cast_zero] at h
    linarith
  have hφ_mul_pos (x y : F) (hx : x ∈ P.carrier) (hy : y ∈ P.carrier) :
      φfun (x * y) = φfun x * φfun y := by
    have hx0 : 0 ≤ φfun x := hmem_of_nonneg x hx
    have hy0 : 0 ≤ φfun y := hmem_of_nonneg y hy
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ : ℝ := min 1 (ε / (φfun x + φfun y + 2))
      have hδ : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
      obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (lt_add_of_pos_right (φfun x) hδ)
      obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (lt_add_of_pos_right (φfun y) hδ)
      have hq₁0 : (0 : ℚ) ≤ q₁ := by exact_mod_cast (le_trans hx0 hq₁_gt.le)
      have h1 := hgt_iff x q₁ hq₁_gt
      have h2 := hgt_iff y q₂ hq₂_gt
      have hprod : ((q₁ * q₂ : ℚ) : F) - x * y ∈ P.carrier := by
        have : ((q₁ * q₂ : ℚ) : F) - x * y = (q₁ : F) * ((q₂ : F) - y) + ((q₁ : F) - x) * y := by
          push_cast; ring
        rw [this]
        exact P.add_mem' (P.mul_mem' (P.ratCast_mem_of_nonneg hq₁0) h2) (P.mul_mem' h1 hy)
      have hle : φfun (x * y) ≤ ((q₁ * q₂ : ℚ) : ℝ) := by
        have hsub : 0 ≤ φfun (((q₁ * q₂ : ℚ) : F) - x * y) := hmem_of_nonneg _ hprod
        rw [sub_eq_add_neg, hφ_add, hφ_neg, hφ_rat] at hsub
        linarith
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδ2 : δ * (φfun x + φfun y + 2) ≤ ε := by
        have hdenom : 0 < φfun x + φfun y + 2 := by linarith
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hdenom.le).trans
          (by rw [div_mul_cancel₀ _ hdenom.ne'])
      push_cast at hle
      nlinarith
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      by_cases h0 : φfun x = 0 ∨ φfun y = 0
      · have hxy0 : 0 ≤ φfun (x * y) := hmem_of_nonneg _ (P.mul_mem' hx hy)
        rcases h0 with h | h <;> rw [h] <;> linarith
      push Not at h0
      have hxpos : 0 < φfun x := lt_of_le_of_ne hx0 (Ne.symm h0.1)
      have hypos : 0 < φfun y := lt_of_le_of_ne hy0 (Ne.symm h0.2)
      let δ : ℝ := min (min (φfun x / 2) (φfun y / 2)) (ε / (φfun x + φfun y + 1))
      have hδ : 0 < δ := lt_min (lt_min (half_pos hxpos) (half_pos hypos))
        (div_pos hε (by linarith))
      obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (sub_lt_self (φfun x) hδ)
      obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (sub_lt_self (φfun y) hδ)
      have hq₁0 : (0 : ℚ) ≤ q₁ := by
        have h1 : δ ≤ φfun x / 2 := (min_le_left _ _).trans (min_le_left _ _)
        exact_mod_cast (show (0 : ℝ) ≤ q₁ by linarith)
      have h1 := hle_iff x q₁ hq₁_lt
      have h2 := hle_iff y q₂ hq₂_lt
      have hprod : x * y - ((q₁ * q₂ : ℚ) : F) ∈ P.carrier := by
        have : x * y - ((q₁ * q₂ : ℚ) : F) = (x - (q₁ : F)) * y + (q₁ : F) * (y - (q₂ : F)) := by
          push_cast; ring
        rw [this]
        exact P.add_mem' (P.mul_mem' h1 hy) (P.mul_mem' (P.ratCast_mem_of_nonneg hq₁0) h2)
      have hle : ((q₁ * q₂ : ℚ) : ℝ) ≤ φfun (x * y) := by
        have hsub : 0 ≤ φfun (x * y - ((q₁ * q₂ : ℚ) : F)) := hmem_of_nonneg _ hprod
        rw [sub_eq_add_neg, hφ_add, hφ_neg, hφ_rat] at hsub
        linarith
      have hδ2 : δ * (φfun x + φfun y + 1) ≤ ε := by
        have hdenom : 0 < φfun x + φfun y + 1 := by linarith
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hdenom.le).trans
          (by rw [div_mul_cancel₀ _ hdenom.ne'])
      push_cast at hle
      nlinarith
  have hφ_mul (x y : F) : φfun (x * y) = φfun x * φfun y := by
    rcases htot x with hx | hnx <;> rcases htot y with hy | hny
    · exact hφ_mul_pos x y hx hy
    · have := hφ_mul_pos x (-y) hx hny
      rw [mul_neg, hφ_neg, hφ_neg, mul_neg] at this; linarith
    · have := hφ_mul_pos (-x) y hnx hy
      rw [neg_mul, hφ_neg, hφ_neg, neg_mul] at this; linarith
    · have := hφ_mul_pos (-x) (-y) hnx hny
      rw [neg_mul_neg, hφ_neg, hφ_neg, neg_mul_neg] at this; exact this
  refine ⟨⟨⟨⟨φfun, by simpa using hφ_rat 1⟩, hφ_mul⟩, by simpa using hφ_rat 0, hφ_add⟩,
    hmem_of_nonneg⟩

/-- **Elementary Artin Sum-of-Squares Theorem for CM fields:**
Every totally positive element `r` of a CM field `E` (`star r = r` and `∀ i, 0 < (Φ i r).re`)
satisfies `(m : E) * r = ∑ c : Fin (n + 1), (b c : E) * star (b c : E)` for some `m ≠ 0` and
`b : Fin (n + 1) → 𝓞 E`. -/
theorem exists_nat_mul_eq_sum_mul_star {E : Type} [Field E] [CMType E] {r : E}
    (hstar : star r = r) (hpos : ∀ i : InfinitePlace E, 0 < (Φ i r).re) :
    ∃ (m n : ℕ) (b : Fin (n + 1) → 𝓞 E),
      m ≠ 0 ∧ (m : E) * r = ∑ c : Fin (n + 1), (b c : E) * star (b c : E) := by
  let F := maximalRealSubfield E
  let r₀ : F := ⟨r, mem_maximalRealSubfield_iff_star_eq.2 hstar⟩
  let sumSqSet : Set F := {x | ∃ (n : ℕ) (f : Fin n → F), x = ∑ i, f i * f i}
  have hSumSq_zero : (0 : F) ∈ sumSqSet := ⟨0, Fin.elim0, (Finset.sum_empty).symm⟩
  have hSumSq_one : (1 : F) ∈ sumSqSet := ⟨1, fun _ ↦ 1, by simp⟩
  have hSumSq_sq (a : F) : a * a ∈ sumSqSet := ⟨1, fun _ ↦ a, by simp⟩
  have hSumSq_add {a b : F} (ha : a ∈ sumSqSet) (hb : b ∈ sumSqSet) : a + b ∈ sumSqSet := by
    obtain ⟨n₁, f₁, rfl⟩ := ha
    obtain ⟨n₂, f₂, rfl⟩ := hb
    refine ⟨n₁ + n₂, Fin.append f₁ f₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> simp [Fin.append]
  have hSumSq_mul {a b : F} (ha : a ∈ sumSqSet) (hb : b ∈ sumSqSet) : a * b ∈ sumSqSet := by
    obtain ⟨n₁, f₁, rfl⟩ := ha
    obtain ⟨n₂, f₂, rfl⟩ := hb
    let e := finProdFinEquiv (m := n₁) (n := n₂)
    refine ⟨n₁ * n₂, fun k ↦ f₁ (e.symm k).1 * f₂ (e.symm k).2, ?_⟩
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hSumSq_pos : ∀ x ∈ sumSqSet, ∀ i : InfinitePlace E, 0 ≤ (Φ i (x : E)).re := by
    rintro x ⟨n, f, rfl⟩ i
    have hcoe : ((∑ j, f j * f j : F) : E) = ∑ j, ((f j * f j : F) : E) :=
      map_sum F.subtype _ _
    rw [hcoe, map_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hj_star : star ((f j : F) : E) = (f j : E) :=
      mem_maximalRealSubfield_iff_star_eq.1 (f j).2
    have him : (Φ i (f j : E)).im = 0 := by
      have hconj := map_star_complex (Φ i) (f j : E)
      rw [hj_star, Complex.star_def] at hconj
      have := congrArg Complex.im hconj
      simp only [Complex.conj_im] at this
      linarith
    have hmul : (Φ i (((f j * f j : F) : E))).re = (Φ i (f j : E)).re ^ 2 := by
      change (Φ i ((f j : E) * (f j : E))).re = _
      rw [map_mul, Complex.mul_re, him]
      ring
    rw [hmul]
    exact sq_nonneg _
  have hr₀_mem : r₀ ∈ sumSqSet := by
    by_contra hrnot
    let S₀ : Set F := {y | ∃ a ∈ sumSqSet, ∃ b ∈ sumSqSet, y = a - r₀ * b}
    have hneg1 : (-1 : F) ∉ S₀ := by
      rintro ⟨a, ha, b, hb, hab⟩
      obtain ⟨i₀⟩ : Nonempty (InfinitePlace E) := inferInstance
      have h1a_pos : 0 < (Φ i₀ (((1 + a : F) : E))).re := by
        have ha0 := hSumSq_pos a ha i₀
        have : (Φ i₀ (((1 + a : F) : E))).re = 1 + (Φ i₀ (a : E)).re := by
          change (Φ i₀ (1 + (a : E))).re = _; simp
        linarith
      have hb_ne : b ≠ 0 := by
        intro h0
        rw [h0, mul_zero, sub_zero] at hab
        have h1a0 : (1 + a : F) = 0 := by linear_combination -hab
        rw [h1a0] at h1a_pos
        simp at h1a_pos
      have hb_inv : b⁻¹ ∈ sumSqSet := by
        have : b⁻¹ = b * (b⁻¹ * b⁻¹) := by field_simp [hb_ne]
        rw [this]
        exact hSumSq_mul hb (hSumSq_sq b⁻¹)
      have hr_eq : r₀ = (1 + a) * b⁻¹ := by
        have : r₀ * b = 1 + a := by linear_combination hab
        rw [← this, mul_inv_cancel_right₀ hb_ne]
      exact hrnot (hr_eq ▸ hSumSq_mul (hSumSq_add hSumSq_one ha) hb_inv)
    let P₀ : Preordering F :=
      { carrier := S₀
        zero_mem' := ⟨0, hSumSq_zero, 0, hSumSq_zero, by ring⟩
        one_mem' := ⟨1, hSumSq_one, 0, hSumSq_zero, by ring⟩
        add_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          exact ⟨a₁ + a₂, hSumSq_add ha₁ ha₂, b₁ + b₂, hSumSq_add hb₁ hb₂, by ring⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          exact ⟨a₁ * a₂ + (r₀ * r₀) * (b₁ * b₂),
            hSumSq_add (hSumSq_mul ha₁ ha₂) (hSumSq_mul (hSumSq_sq r₀) (hSumSq_mul hb₁ hb₂)),
            a₁ * b₂ + a₂ * b₁, hSumSq_add (hSumSq_mul ha₁ hb₂) (hSumSq_mul ha₂ hb₁), by ring⟩
        sq_mem' := fun a ↦ ⟨a * a, hSumSq_sq a, 0, hSumSq_zero, by ring⟩
        neg_one_not_mem' := hneg1 }
    -- Zorn's lemma on preorderings containing `P₀`
    let Family : Set (Set F) := {T | P₀.carrier ⊆ T ∧ ∃ Q : Preordering F, Q.carrier = T}
    have hP₀_mem : P₀.carrier ∈ Family := ⟨Set.Subset.rfl, P₀, rfl⟩
    obtain ⟨Mset, hM_sub, hM_max⟩ := zorn_subset_nonempty Family (fun c hc hchain hne ↦ by
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
      · obtain ⟨s₀, hs₀⟩ := hne
        exact (hc hs₀).1.trans (Set.subset_sUnion_of_mem hs₀)
      · have hzero : (0 : F) ∈ ⋃₀ c := by
          obtain ⟨s₀, hs₀⟩ := hne
          obtain ⟨Q₀, rfl⟩ := (hc hs₀).2
          exact Set.mem_sUnion.2 ⟨Q₀.carrier, hs₀, Q₀.zero_mem'⟩
        have hone : (1 : F) ∈ ⋃₀ c := by
          obtain ⟨s₀, hs₀⟩ := hne
          obtain ⟨Q₀, rfl⟩ := (hc hs₀).2
          exact Set.mem_sUnion.2 ⟨Q₀.carrier, hs₀, Q₀.one_mem'⟩
        have hadd : ∀ {a b}, a ∈ ⋃₀ c → b ∈ ⋃₀ c → a + b ∈ ⋃₀ c := by
          rintro a b ⟨s₁, hs₁, ha⟩ ⟨s₂, hs₂, hb⟩
          rcases hchain.total hs₁ hs₂ with h12 | h21
          · obtain ⟨Q₂, rfl⟩ := (hc hs₂).2
            exact Set.mem_sUnion.2 ⟨Q₂.carrier, hs₂, Q₂.add_mem' (h12 ha) hb⟩
          · obtain ⟨Q₁, rfl⟩ := (hc hs₁).2
            exact Set.mem_sUnion.2 ⟨Q₁.carrier, hs₁, Q₁.add_mem' ha (h21 hb)⟩
        have hmul : ∀ {a b}, a ∈ ⋃₀ c → b ∈ ⋃₀ c → a * b ∈ ⋃₀ c := by
          rintro a b ⟨s₁, hs₁, ha⟩ ⟨s₂, hs₂, hb⟩
          rcases hchain.total hs₁ hs₂ with h12 | h21
          · obtain ⟨Q₂, rfl⟩ := (hc hs₂).2
            exact Set.mem_sUnion.2 ⟨Q₂.carrier, hs₂, Q₂.mul_mem' (h12 ha) hb⟩
          · obtain ⟨Q₁, rfl⟩ := (hc hs₁).2
            exact Set.mem_sUnion.2 ⟨Q₁.carrier, hs₁, Q₁.mul_mem' ha (h21 hb)⟩
        have hsq (a : F) : a * a ∈ ⋃₀ c := by
          obtain ⟨s₀, hs₀⟩ := hne
          obtain ⟨Q₀, rfl⟩ := (hc hs₀).2
          exact Set.mem_sUnion.2 ⟨Q₀.carrier, hs₀, Q₀.sq_mem' a⟩
        have hneg : (-1 : F) ∉ ⋃₀ c := by
          rintro ⟨s₀, hs₀, h1⟩
          obtain ⟨Q₀, rfl⟩ := (hc hs₀).2
          exact Q₀.neg_one_not_mem' h1
        exact ⟨⟨⋃₀ c, hzero, hone, hadd, hmul, hsq, hneg⟩, rfl⟩) P₀.carrier hP₀_mem
    obtain ⟨M, rfl⟩ := hM_max.prop.2
    have hM_maximal : ∀ Q : Preordering F, M.carrier ⊆ Q.carrier → M.carrier = Q.carrier :=
      fun Q hMQ ↦ (hM_max.eq_of_subset ⟨hM_sub.trans hMQ, Q, rfl⟩ hMQ)
    obtain ⟨φ, hφ_nonneg⟩ := M.exists_real_ringHom_of_maximal hM_maximal
    -- Extend `Complex.ofRealHom ∘ φ : F →+* ℂ` to `ψ : E →+* ℂ`
    let : Algebra F ℂ := (Complex.ofRealHom.comp φ).toAlgebra
    let ψ : E →ₐ[F] ℂ := IsAlgClosed.lift (R := F) (S := E) (M := ℂ)
    let w : InfinitePlace E := InfinitePlace.mk ψ.toRingHom
    have hw_re : (Φ w r).re = φ r₀ := by
      have hmk : InfinitePlace.mk (Φ w) = w := mk_Φ w
      have hcases := InfinitePlace.mk_eq_iff.1 hmk
      have hψr : ψ (r₀ : E) = (φ r₀ : ℂ) := ψ.commutes r₀
      change (Φ w (r₀ : E)).re = φ r₀
      rcases hcases with heq | heq
      · have h1 : Φ w (r₀ : E) = ψ (r₀ : E) := RingHom.congr_fun heq (r₀ : E)
        rw [h1, hψr, Complex.ofReal_re]
      · have h1 := congrArg (starRingEnd ℂ) (RingHom.congr_fun heq (r₀ : E))
        rw [ComplexEmbedding.conjugate_coe_eq, starRingEnd_self_apply] at h1
        rw [h1]
        change ((starRingEnd ℂ) (ψ (r₀ : E))).re = φ r₀
        rw [hψr, Complex.conj_ofReal, Complex.ofReal_re]
    have hnegr₀ : -r₀ ∈ M.carrier := hM_sub ⟨0, hSumSq_zero, 1, hSumSq_one, by ring⟩
    have hle0 : φ r₀ ≤ 0 := by
      have := hφ_nonneg (-r₀) hnegr₀
      rw [map_neg] at this
      linarith
    linarith [hpos w, hw_re]
  obtain ⟨n, f, hf⟩ := hr₀_mem
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hf
    have hr0 : r = 0 := congrArg Subtype.val hf
    obtain ⟨i₀⟩ : Nonempty (InfinitePlace E) := inferInstance
    simpa [hr0] using hpos i₀
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  -- Clear denominators of all `f c : F ⊆ E` by one positive integer `d : ℕ`
  have hden (c : Fin (n' + 1)) : ∃ d : ℕ, d ≠ 0 ∧ IsIntegral ℤ ((d : E) * (f c : E)) := by
    obtain ⟨a, d, hd, hdiv⟩ := IsFractionRing.div_surjective (A := 𝓞 E) (f c : E)
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    let N : ℕ := (Ideal.span {d}).absNorm
    have hN0 : N ≠ 0 := by simpa [N] using hd0
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (Ideal.span {d}).absNorm_mem
    refine ⟨N, hN0, ?_⟩
    have heq : (N : E) * (f c : E) = ((u * a : 𝓞 E) : E) := by
      have hdE : (d : E) ≠ 0 := (map_ne_zero_iff _ RingOfIntegers.coe_injective).2 hd0
      have hN_eq : (N : E) = (u : E) * (d : E) := by exact_mod_cast hu.symm
      rw [hN_eq, ← hdiv]
      change (u : E) * (d : E) * ((a : E) / (d : E)) = (u : E) * (a : E)
      field_simp [hdE]
    rw [heq]
    exact (u * a).2
  choose d hd0 hdi using hden
  let D : ℕ := ∏ c : Fin (n' + 1), d c
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ ↦ hd0 c
  let b : Fin (n' + 1) → 𝓞 E := fun c ↦
    ⟨(D : E) * (f c : E), by
      have hfac : D = (∏ j ∈ Finset.univ.erase c, d j) * d c :=
        (Finset.prod_erase_mul Finset.univ d (Finset.mem_univ c)).symm
      rw [hfac, Nat.cast_mul, mul_assoc]
      have hnat : IsIntegral ℤ ((∏ j ∈ Finset.univ.erase c, d j : ℕ) : E) := by
        simpa using (isIntegral_algebraMap (R := ℤ) (A := E) (x := ((∏ j ∈ Finset.univ.erase c, d j : ℕ) : ℤ)))
      exact hnat.mul (hdi c)⟩
  have hb_star (c : Fin (n' + 1)) : star (b c : E) = (b c : E) := by
    change star ((D : E) * (f c : E)) = (D : E) * (f c : E)
    rw [star_mul', star_natCast, mem_maximalRealSubfield_iff_star_eq.1 (f c).2, mul_comm]
  refine ⟨D * D, n', b, mul_ne_zero hD0 hD0, ?_⟩
  have hr_eq : r = ∑ c : Fin (n' + 1), (f c : E) * (f c : E) := by
    have := congrArg Subtype.val hf
    simpa using this
  rw [hr_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hb_star c]
  change ((D * D : ℕ) : E) * ((f c : E) * (f c : E)) = ((D : E) * (f c : E)) * ((D : E) * (f c : E))
  push_cast
  ring

end ArtinSumOfSquares

/-! ## §2. Prime-to-`p` Moving Lemma & Complex CM-Polarized Isogeny System -/

section ComplexCMIsogeny

open IsDedekindDomain HeightOneSpectrum Valued

/-- **Prime-to-`p` moving lemma for nonzero ideals of `𝓞 E`:**
For any nonzero ideal `𝔨 : Ideal (𝓞 E)` and any prime `p`, there exist a nonzero ideal `𝔮` and
nonzero `α : 𝓞 E` such that `p.Coprime 𝔮.absNorm` and `𝔨 * 𝔮 = Ideal.span {α}`. -/
theorem exists_coprime_mul_eq_span_singleton {E : Type} [Field E] [NumberField E]
    {𝔨 : Ideal (𝓞 E)} (h𝔨 : 𝔨 ≠ ⊥) (p : ℕ) [hp : Fact p.Prime] :
    ∃ (𝔮 : Ideal (𝓞 E)) (α : 𝓞 E),
      p.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} := by
  -- Collect all primes dividing `𝔨` together with all primes above `p`
  let S_k : Finset (HeightOneSpectrum (𝓞 E)) := (Ideal.finite_factors h𝔨).toFinset
  let S_p : Finset (HeightOneSpectrum (𝓞 E)) := finPlacesAbove E p
  let S : Finset (HeightOneSpectrum (𝓞 E)) := S_k ∪ S_p
  let e : HeightOneSpectrum (𝓞 E) → ℕ := fun w ↦ multiplicity w.asIdeal 𝔨
  have hS_cop : Pairwise fun w₁ w₂ : S ↦
      IsCoprime (w₁.1.asIdeal ^ (e w₁.1 + 1)) (w₂.1.asIdeal ^ (e w₂.1 + 1)) := by
    intro w₁ w₂ hne
    have hne' : w₁.1.asIdeal ≠ w₂.1.asIdeal := fun h ↦ hne (Subtype.ext (HeightOneSpectrum.ext h))
    exact (Ideal.isCoprime_iff_sup_eq.2 (w₁.1.isMaximal.coprime_of_ne w₂.1.isMaximal hne')).pow
  have hex (w : S) : ∃ a : 𝓞 E, a ∈ w.1.asIdeal ^ (e w.1) ∧ a ∉ w.1.asIdeal ^ (e w.1 + 1) := by
    have hlt : w.1.asIdeal ^ (e w.1 + 1) < w.1.asIdeal ^ (e w.1) := by
      refine lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ _)) fun heq ↦ ?_
      have hpow_ne : w.1.asIdeal ^ (e w.1) ≠ ⊥ := pow_ne_zero _ w.1.ne_bot
      have h1 : w.1.asIdeal ^ (e w.1) * w.1.asIdeal = w.1.asIdeal ^ (e w.1) * ⊤ := by
        rw [← pow_succ, heq, Ideal.mul_top]
      exact w.1.isMaximal.ne_top (mul_left_cancel₀ hpow_ne h1)
    exact IsConcreteLE.exists_of_lt hlt
  choose a ha_mem ha_nmem using hex
  obtain ⟨α, hα⟩ := Ideal.exists_forall_sub_mem_ideal hS_cop a
  have hα_mem_pow (w : HeightOneSpectrum (𝓞 E)) : α ∈ w.asIdeal ^ (e w) := by
    by_cases hw : w ∈ S
    · have hsub : α - a ⟨w, hw⟩ ∈ w.asIdeal ^ (e w + 1) := hα ⟨w, hw⟩
      have hle : w.asIdeal ^ (e w + 1) ≤ w.asIdeal ^ (e w) := Ideal.pow_le_pow_right (Nat.le_succ _)
      have : α = (α - a ⟨w, hw⟩) + a ⟨w, hw⟩ := by ring
      rw [this]
      exact Submodule.add_mem _ (hle hsub) (ha_mem ⟨w, hw⟩)
    · have hnot : ¬w.asIdeal ∣ 𝔨 := fun hdvd ↦
        hw (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hdvd))
      have he0 : e w = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ hnot (dvd_of_multiplicity_pos hpos)
      rw [he0, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  have hα_nmem_succ (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ S) : α ∉ w.asIdeal ^ (e w + 1) := by
    intro hmem
    have hsub : α - a ⟨w, hw⟩ ∈ w.asIdeal ^ (e w + 1) := hα ⟨w, hw⟩
    have : a ⟨w, hw⟩ = α - (α - a ⟨w, hw⟩) := by ring
    exact ha_nmem ⟨w, hw⟩ (this ▸ Submodule.sub_mem _ hmem hsub)
  -- `S_p` is nonempty since `p` is prime
  have hSp_ne : S_p.Nonempty := by
    have hne_top : (Ideal.span {(p : 𝓞 E)} : Ideal (𝓞 E)) ≠ ⊤ := by
      rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
      rintro ⟨c, hc⟩
      have hcE : algebraMap ℚ E (p : ℚ) * (c : E) = 1 := by
        have := congrArg ((↑) : 𝓞 E → E) hc.symm
        simpa using this
      have hnorm := congrArg (Algebra.norm ℚ) hcE
      rw [map_mul, map_one, Algebra.norm_algebraMap] at hnorm
      have hc_int : IsIntegral ℤ (Algebra.norm ℚ (c : E)) :=
        Algebra.isIntegral_norm ℚ c.2
      obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hc_int
      have hpm : (p : ℤ) ^ Module.finrank ℚ E * m = 1 := by
        exact_mod_cast (show ((p : ℚ) ^ Module.finrank ℚ E * (m : ℚ)) = 1 by
          rw [show (m : ℚ) = Algebra.norm ℚ (c : E) from hm]
          exact hnorm)
      have hpdvd1 : (p : ℤ) ∣ 1 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℚ) (M := E)).ne'
        rw [hk, pow_succ', mul_assoc] at hpm
        exact ⟨_, hpm.symm⟩
      exact hp.out.not_isUnit (isUnit_of_dvd_one (by exact_mod_cast hpdvd1))
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne_top
    have hM0 : M ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField E)
    refine ⟨⟨M, hM.isPrime, hM0⟩, (mem_finPlacesAbove_iff hp.out).2 ?_⟩
    exact hle (Ideal.subset_span rfl)
  have hα_ne : α ≠ 0 := by
    obtain ⟨w₀, hw₀⟩ := hSp_ne
    intro h0
    exact hα_nmem_succ w₀ (Finset.mem_union_right _ hw₀) (h0 ▸ Submodule.zero_mem _)
  have hα_mem_k : α ∈ 𝔨 := by
    rw [← Ideal.iInf_maxPowDividing_eq h𝔨, Ideal.mem_iInf]
    intro w
    rw [maxPowDividing_eq_pow_multiplicity h𝔨]
    exact hα_mem_pow w
  have hdvd : 𝔨 ∣ Ideal.span {α} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem 𝔨).2 hα_mem_k)
  obtain ⟨𝔮, h𝔮⟩ := hdvd
  refine ⟨𝔮, α, ?_, hα_ne, h𝔮.symm⟩
  rw [hp.out.coprime_iff_not_dvd]
  intro hpdvd
  have h𝔮_ne : 𝔮 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot] at h𝔮
    exact hα_ne (Ideal.span_singleton_eq_bot.1 h𝔮)
  -- Some prime ideal `w ∈ S_p` divides `𝔮` (if not, `𝔮 ⊔ (p) = ⊤`, so `p` is invertible mod `𝔮`,
  -- contradicting Cauchy's theorem on the finite additive group `𝓞 E ⧸ 𝔮`)
  have hp_le : ∃ w ∈ S_p, 𝔮 ≤ w.asIdeal := by
    by_contra hnone
    push Not at hnone
    have hcop_p : IsCoprime 𝔮 (Ideal.span {(p : 𝓞 E)}) := by
      refine Ideal.isCoprime_iff_sup_eq.2 ?_
      by_contra hntop
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hntop
      have hM0 : M ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField E)
      let w : HeightOneSpectrum (𝓞 E) := ⟨M, hM.isPrime, hM0⟩
      have hwSp : w ∈ S_p :=
        (mem_finPlacesAbove_iff hp.out).2 ((le_sup_right.trans hle) (Ideal.subset_span rfl))
      exact hnone w hwSp (le_sup_left.trans hle)
    obtain ⟨u, hu, v, hv, huv⟩ := Ideal.isCoprime_iff_exists.1 hcop_p
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hv
    have : Finite (𝓞 E ⧸ 𝔮) := Ideal.finiteQuotientOfFreeOfNeBot 𝔮 h𝔮_ne
    let : Fintype (𝓞 E ⧸ 𝔮) := Fintype.ofFinite _
    have hp_card : p ∣ Fintype.card (𝓞 E ⧸ 𝔮) := by
      rwa [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    obtain ⟨x, hx_ord⟩ := exists_prime_addOrderOf_dvd_card p hp_card
    have hpx : (p : 𝓞 E ⧸ 𝔮) * x = 0 := by
      rw [← nsmul_eq_mul, ← hx_ord, addOrderOf_nsmul_eq_zero]
    have hx0 : x = 0 := by
      have hu0 : Ideal.Quotient.mk 𝔮 u = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hu
      have h1 : (1 : 𝓞 E ⧸ 𝔮) = Ideal.Quotient.mk 𝔮 u + (p : 𝓞 E ⧸ 𝔮) * Ideal.Quotient.mk 𝔮 c := by
        have := congrArg (Ideal.Quotient.mk 𝔮) huv.symm
        simpa using this
      calc x = 1 * x := (one_mul x).symm
        _ = (Ideal.Quotient.mk 𝔮 u + (p : 𝓞 E ⧸ 𝔮) * Ideal.Quotient.mk 𝔮 c) * x := by rw [h1]
        _ = Ideal.Quotient.mk 𝔮 c * ((p : 𝓞 E ⧸ 𝔮) * x) := by rw [hu0, zero_add]; ring
        _ = 0 := by rw [hpx, mul_zero]
    rw [hx0, addOrderOf_zero] at hx_ord
    exact hp.out.ne_one hx_ord.symm
  obtain ⟨w, hwSp, hwq⟩ := hp_le
  have hmul_dvd : w.asIdeal ^ (e w + 1) ∣ Ideal.span {α} := by
    rw [h𝔮, pow_succ]
    exact mul_dvd_mul (pow_multiplicity_dvd w.asIdeal 𝔨) (Ideal.dvd_iff_le.2 hwq)
  exact hα_nmem_succ w (Finset.mem_union_right _ hwSp)
    ((Ideal.dvd_iff_le.1 hmul_dvd) (Ideal.subset_span rfl))

private lemma v_unit_ne_zero {E : Type} [Field E] [NumberField E] (u : (𝔸f E)ˣ)
    (w : HeightOneSpectrum (𝓞 E)) : v (u.val w) ≠ 0 := by
  intro h0
  have h1 : v ((u.val * u.inv) w) = 1 := by rw [u.val_inv]; simp
  change v (u.val w * u.inv w) = 1 at h1
  rw [map_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma v_algebraMap_ringOfIntegers {E : Type} [Field E] [NumberField E]
    (a : 𝓞 E) (w : HeightOneSpectrum (𝓞 E)) :
    v (algebraMap E (𝔸f E) (a : E) w) = w.intValuation a :=
  v_algebraMap_eq_intValuation a

/-- Any finite idele unit `u : (𝔸f E)ˣ` can be cleared by a nonzero `γ : 𝓞 E` so that
`t := algebraMap E (𝔸f E) γ * u.val ∈ Ô E` and its local valuations are given by a nonzero
integral ideal `𝔨 : Ideal (𝓞 E)`: `∀ w, v (t w) = .exp (-multiplicity w.asIdeal 𝔨)`. -/
private lemma exists_integral_idele_and_kernel {E : Type} [Field E] [NumberField E]
    (u : (𝔸f E)ˣ) :
    ∃ (γ : 𝓞 E) (𝔨 : Ideal (𝓞 E)),
      γ ≠ 0 ∧ 𝔨 ≠ ⊥ ∧
      algebraMap E (𝔸f E) (γ : E) * u.val ∈ Ô E ∧
      ∀ w : HeightOneSpectrum (𝓞 E),
        v ((algebraMap E (𝔸f E) (γ : E) * u.val) w) = .exp (-(multiplicity w.asIdeal 𝔨 : ℤ)) := by
  -- The set of finite places where `v (u.val w) > 1` is finite
  have hfin_bad : {w : HeightOneSpectrum (𝓞 E) | ¬v (u.val w) ≤ 1}.Finite :=
    u.val.2.subset fun w hw ↦ hw
  -- At each bad place `w`, pick `k w : ℕ` so that `v (u.val w) ≤ .exp (k w)`
  have hex_k (w : HeightOneSpectrum (𝓞 E)) : ∃ k : ℕ, v (u.val w) ≤ .exp (k : ℤ) := by
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.1 (v_unit_ne_zero u w)
    refine ⟨m.toAdd.toNat, ?_⟩
    rw [← hm]
    have hle : m.toAdd ≤ (m.toAdd.toNat : ℤ) := Int.self_le_toNat m.toAdd
    exact WithZero.coe_le_coe.2 (Multiplicative.ofAdd_le.2 hle)
  choose k hk using hex_k
  let N : ℕ := ∏ w ∈ hfin_bad.toFinset, (Ideal.absNorm w.asIdeal) ^ (k w)
  have hN_ne : N ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ ↦
      pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  have hγ_ne : (N : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hN_ne
  -- Check `t := algebraMap E (𝔸f E) (N : E) * u.val ∈ Ô E`
  let t : 𝔸f E := algebraMap E (𝔸f E) ((N : 𝓞 E) : E) * u.val
  have ht_mem : t ∈ Ô E := by
    rw [mem_Ô]
    intro w
    change v (algebraMap E (𝔸f E) ((N : 𝓞 E) : E) w * u.val w) ≤ 1
    rw [map_mul]
    by_cases hw : w ∈ hfin_bad.toFinset
    · have hN_dvd : w.asIdeal ^ (k w) ∣ Ideal.span {(N : 𝓞 E)} := by
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
        have hdvd_nat : (Ideal.absNorm w.asIdeal) ^ (k w) ∣ N :=
          Finset.dvd_prod_of_mem _ hw
        obtain ⟨m, hm⟩ := hdvd_nat
        rw [hm, Nat.cast_mul, Nat.cast_pow]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.absNorm_mem w.asIdeal) (k w))
      have hvN : v (algebraMap E (𝔸f E) ((N : 𝓞 E) : E) w) ≤ .exp (-(k w : ℤ)) := by
        rw [v_algebraMap_ringOfIntegers]
        exact (intValuation_le_pow_iff_mem w (N : 𝓞 E) (k w)).2
          ((Ideal.dvd_iff_le.1 hN_dvd) (Ideal.subset_span rfl))
      calc v (algebraMap E (𝔸f E) ((N : 𝓞 E) : E) w) * v (u.val w)
          ≤ .exp (-(k w : ℤ)) * .exp (k w : ℤ) := mul_le_mul' hvN (hk w)
        _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
    · have hu1 : v (u.val w) ≤ 1 := by
        by_contra hnot
        exact hw ((Set.Finite.mem_toFinset _).2 hnot)
      have hvN1 : v (algebraMap E (𝔸f E) ((N : 𝓞 E) : E) w) ≤ 1 := by
        rw [v_algebraMap_ringOfIntegers]
        exact w.intValuation_le_one (N : 𝓞 E)
      exact mul_le_one' hvN1 hu1
  -- Extract the exact multiplicity `e w : ℕ` at each finite place `w`
  have ht_ne (w : HeightOneSpectrum (𝓞 E)) : v (t w) ≠ 0 := by
    rw [show t w = algebraMap E (𝔸f E) ((N : 𝓞 E) : E) w * u.val w from rfl, map_mul]
    refine mul_ne_zero ?_ (v_unit_ne_zero u w)
    rw [v_algebraMap_ringOfIntegers]
    exact w.intValuation_ne_zero' ⟨(N : 𝓞 E), mem_nonZeroDivisors_of_ne_zero hγ_ne⟩
  have hex_e (w : HeightOneSpectrum (𝓞 E)) : ∃ e : ℕ, v (t w) = .exp (-(e : ℤ)) := by
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.1 (ht_ne w)
    have hle1 : m ≤ 1 := WithZero.coe_le_coe.1 (hm.le.trans (mem_Ô.1 ht_mem w))
    have hm0 : m.toAdd ≤ 0 := Multiplicative.ofAdd_le.1 (by simpa using hle1)
    refine ⟨(-m.toAdd).toNat, ?_⟩
    rw [← hm]
    congr 1
    have hneg : -((-m.toAdd).toNat : ℤ) = m.toAdd := by
      rw [Int.toNat_of_nonneg (neg_nonneg.2 hm0), neg_neg]
    rw [hneg, ofAdd_toAdd]
  choose e he using hex_e
  -- `e w = 0` for all but finitely many `w` because `t` is a finite idele unit
  have hfin_e : {w : HeightOneSpectrum (𝓞 E) | e w ≠ 0}.Finite := by
    have hfin_inv : {w : HeightOneSpectrum (𝓞 E) | ¬v (u.inv w) ≤ 1}.Finite :=
      u.inv.2.subset fun w hw ↦ hw
    have hfin_N : {w : HeightOneSpectrum (𝓞 E) | w.asIdeal ∣ Ideal.span {(N : 𝓞 E)}}.Finite :=
      Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.2 hγ_ne)
    refine (hfin_inv.union hfin_N).subset fun w hw ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    have hvN1 : v (algebraMap E (𝔸f E) ((N : 𝓞 E) : E) w) = 1 := by
      have hle1 : w.intValuation (N : 𝓞 E) ≤ 1 := w.intValuation_le_one _
      have hnot_lt : ¬w.intValuation (N : 𝓞 E) < 1 := by
        rw [intValuation_lt_one_iff_mem]
        intro hmem
        exact hnot.2 (Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hmem))
      rw [v_algebraMap_ringOfIntegers]
      exact le_antisymm hle1 (not_lt.1 hnot_lt)
    have hvu_ge : 1 ≤ v (u.val w) := by
      have h1 : v ((u.val * u.inv) w) = 1 := by rw [u.val_inv]; simp
      change v (u.val w * u.inv w) = 1 at h1
      rw [map_mul] at h1
      have hle : v (u.val w) * v (u.inv w) ≤ v (u.val w) * 1 := mul_le_mul' le_rfl hnot.1
      rw [h1, mul_one] at hle
      exact hle
    have hvt_ge : 1 ≤ v (t w) := by
      change 1 ≤ v (algebraMap E (𝔸f E) ((N : 𝓞 E) : E) w * u.val w)
      rw [map_mul, hvN1, one_mul]
      exact hvu_ge
    rw [he w] at hvt_ge
    have he_le0 : 0 ≤ -(e w : ℤ) := Multiplicative.ofAdd_le.1 (WithZero.coe_le_coe.1 hvt_ge)
    exact hw (by omega)
  let 𝔨 : Ideal (𝓞 E) := ∏ w ∈ hfin_e.toFinset, w.asIdeal ^ (e w)
  have h𝔨_ne : 𝔨 ≠ ⊥ :=
    Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ w.ne_bot
  have hmult (w : HeightOneSpectrum (𝓞 E)) : multiplicity w.asIdeal 𝔨 = e w := by
    have hprime : Prime w.asIdeal := Ideal.prime_of_isPrime w.ne_bot w.isPrime
    have hmult_prod : ∀ (S : Finset (HeightOneSpectrum (𝓞 E))),
        multiplicity w.asIdeal (∏ u ∈ S, u.asIdeal ^ (e u)) = if w ∈ S then e w else 0 := by
      intro S
      induction S using Finset.cons_induction with
      | empty =>
        simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
        rw [Ideal.one_eq_top]
        have hfin_top : FiniteMultiplicity w.asIdeal (⊤ : Ideal (𝓞 E)) :=
          FiniteMultiplicity.of_prime_left hprime top_ne_bot
        exact (multiplicity_eq_zero hfin_top).2 fun hdvd ↦
          w.isMaximal.ne_top (top_unique (Ideal.dvd_iff_le.1 hdvd))
      | cons u S' hu ih =>
        have hne1 : u.asIdeal ^ (e u) ≠ ⊥ := pow_ne_zero _ u.ne_bot
        have hne2 : ∏ x ∈ S', x.asIdeal ^ (e x) ≠ ⊥ :=
          Finset.prod_ne_zero_iff.2 fun x _ ↦ pow_ne_zero _ x.ne_bot
        have hfin12 : FiniteMultiplicity w.asIdeal (u.asIdeal ^ (e u) * ∏ x ∈ S', x.asIdeal ^ (e x)) :=
          FiniteMultiplicity.of_prime_left hprime (mul_ne_zero hne1 hne2)
        rw [Finset.prod_cons, multiplicity_mul hprime hfin12, ih]
        by_cases hwu : w = u
        · subst hwu
          have hpow : multiplicity w.asIdeal (w.asIdeal ^ (e w)) = e w := by
            rw [multiplicity_pow hprime,
              multiplicity_self (FiniteMultiplicity.of_prime_left hprime w.ne_bot), mul_one]
          simp [hu, hpow]
        · have hne_id : w.asIdeal ≠ u.asIdeal := fun h ↦ hwu (HeightOneSpectrum.ext h)
          have h0 : multiplicity w.asIdeal (u.asIdeal ^ (e u)) = 0 := by
            have hfinu : FiniteMultiplicity w.asIdeal u.asIdeal :=
              FiniteMultiplicity.of_prime_left hprime u.ne_bot
            rw [multiplicity_pow hprime]
            have : multiplicity w.asIdeal u.asIdeal = 0 :=
              (multiplicity_eq_zero hfinu).2 fun hdvd ↦
                hne_id (u.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.dvd_iff_le.1 hdvd)).symm
            rw [this, mul_zero]
          simp [hwu, h0]
    rw [hmult_prod]
    by_cases hw : w ∈ hfin_e.toFinset
    · simp [hw]
    · simp only [hw, ↓reduceIte]
      by_contra hne
      exact hw ((Set.Finite.mem_toFinset _).2 (Ne.symm hne))
  exact ⟨(N : 𝓞 E), 𝔨, hγ_ne, h𝔨_ne, ht_mem, fun w ↦ by rw [he w, hmult w]⟩

private lemma mult_star_ideal {E : Type} [Field E] [CMType E]
    (𝔨 : Ideal (𝓞 E)) (h𝔨 : 𝔨 ≠ ⊥) (w : HeightOneSpectrum (𝓞 E)) :
    multiplicity w.asIdeal (Ideal.map (ERH.MarkedCMScaleConstancy.starRingEquivO E).toRingHom 𝔨) =
      multiplicity (star w).asIdeal 𝔨 := by
  let st := ERH.MarkedCMScaleConstancy.starRingEquivO E
  have hst_inv (x : 𝓞 E) : st (st x) = x := Subtype.ext (star_star (x : E))
  have hst_asIdeal : Ideal.map st.toRingHom (star w).asIdeal = w.asIdeal := by
    apply Ideal.ext
    intro x
    rw [Ideal.mem_map_iff_of_surjective st.toRingHom st.surjective]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨st x, ?_, hst_inv x⟩
      change st (st x) ∈ w.asIdeal
      rwa [hst_inv x]
  have hdvd_iff (n : ℕ) :
      w.asIdeal ^ n ∣ Ideal.map st.toRingHom 𝔨 ↔ (star w).asIdeal ^ n ∣ 𝔨 := by
    rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le, ← hst_asIdeal, ← Ideal.map_pow]
    constructor
    · intro h x hx
      have hmem : st x ∈ Ideal.map st.toRingHom ((star w).asIdeal ^ n) :=
        h (Ideal.mem_map_of_mem _ hx)
      rw [Ideal.mem_map_iff_of_surjective st.toRingHom st.surjective] at hmem
      obtain ⟨y, hy, hyx⟩ := hmem
      have hyeq : y = x := st.injective hyx
      rwa [← hyeq]
    · intro h
      exact Ideal.map_mono h
  have hfin1 : FiniteMultiplicity w.asIdeal (Ideal.map st.toRingHom 𝔨) :=
    FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime w.ne_bot w.isPrime) (by
      intro hbot
      obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔨
      have h0 : st a = 0 := Ideal.mem_bot.1 (by
        rw [← Ideal.zero_eq_bot, ← hbot]
        exact Ideal.mem_map_of_mem _ ha)
      exact ha0 (st.injective (h0.trans (map_zero st).symm)))
  have hfin2 : FiniteMultiplicity (star w).asIdeal 𝔨 :=
    FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime (star w).ne_bot (star w).isPrime) h𝔨
  apply le_antisymm
  · exact hfin2.le_multiplicity_of_pow_dvd ((hdvd_iff _).1 (pow_multiplicity_dvd _ _))
  · exact hfin1.le_multiplicity_of_pow_dvd ((hdvd_iff _).2 (pow_multiplicity_dvd _ _))

private lemma ideal_eq_of_forall_multiplicity_eq {E : Type} [Field E] [NumberField E]
    {I J : Ideal (𝓞 E)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : ∀ w : HeightOneSpectrum (𝓞 E), multiplicity w.asIdeal I = multiplicity w.asIdeal J) :
    I = J := by
  rw [← Ideal.iInf_maxPowDividing_eq hI, ← Ideal.iInf_maxPowDividing_eq hJ]
  congr 1
  funext w
  rw [maxPowDividing_eq_pow_multiplicity hI, maxPowDividing_eq_pow_multiplicity hJ, h w]

private lemma thetaCoords_semichar_sq_eq_one_of_symmetric
    {A : Over (Spec (of ℂ))} [IsAbelianScheme A] {V : Type} [FinComplexSpace V]
    (u : Uniformisation A V) {J : Type} {N : LineBundle A.left J}
    {B : RealComplexForm V} {χ : V → ℂ} {θ : V → J → ℂ}
    (C : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) N B χ θ)
    (hsym : (N.pull (-𝟙 A).left).picClass = N.picClass) :
    ∀ l ∈ u.lattice, χ l ^ 2 = 1 := by
  let negL : V →L[ℂ] V := -ContinuousLinearMap.id ℂ V
  have hneg_exp (z : V) : (u.expMap (negL z)).left = (u.expMap z).left ≫ (-𝟙 A).left := by
    have h1 : u.expMap (negL z) = -u.expMap z := map_neg u.expMap z
    have h2 : (-u.expMap z : ComplexPoint A) = u.expMap z ≫ (-𝟙 A) := by
      simp [AddGrpObj.comp_neg]
    exact congrArg Over.Hom.left (h1.trans h2)
  have hneg_lat (l : V) (hl : l ∈ u.lattice) : negL l ∈ u.lattice := neg_mem hl
  let C_neg := C.pull negL hneg_exp hneg_lat
  have hframe := (LineBundle.picClass_eq_iff.1 hsym).choose_spec
  have hχ_eq := (C_neg.riemannForm_eq_of_isFrame C hframe u.holomorphicAt u.atGeneric_add_of_mem).2.1
  have h0 : χ 0 = 1 := by
    have hs := C.isAppellHumbert.semicharacter 0 (zero_mem _) 0 (zero_mem _)
    have hr0 : B.riemannForm 0 0 = 0 := by simp
    rw [add_zero, hr0] at hs
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hs
    exact mul_left_cancel₀ (C.isAppellHumbert.ne_zero (zero_mem _)) (by rw [mul_one]; exact hs.symm)
  -- Applying semicharacter to `(l, -l)` gives `χ(l) * χ(-l) = 1`.
  intro l hl
  have hsym_l : χ (-l) = χ l := hχ_eq l hl
  have hsemi := C.isAppellHumbert.semicharacter l hl (-l) (neg_mem hl)
  have hriem0 : B.riemannForm (-l) l = 0 := by simp
  rw [add_neg_cancel, h0, hsym_l, hriem0] at hsemi
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ← sq] at hsemi
  exact hsemi.symm

private theorem cmEndo_pull_thetaCoords'
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {η : TM.K →+* ℂ} {Z : Matrix (P.Φ s) (P.Φ s) ℂ} {t : P.Φ s → ℂ}
    (R : S.PolarizedReading (TM := TM) w η Z t)
    {J : Type} {N : LineBundle ((Over.pullback (complexBase η)).obj S.principal.group).left J}
    {d : ℕ} {χ : (P.Φ s → ℂ) → ℂ} {θ : (P.Φ s → ℂ) → J → ℂ}
    (C : HasThetaCoords R.periods.uniformisation.lattice
      (atGeneric (O := ℂ) R.periods.uniformisation.expMap) N ((d + 1) • R.weil.lieForm) χ θ)
    (b : 𝓞 (P.E s)) :
    letI := S.action
    let X := (Over.pullback (complexBase η)).obj S.principal.group
    let D_b : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) :=
      ContinuousLinearMap.pi fun j ↦
        R.lift (Φ j (b : P.E s)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s ↦ ℂ) j
    ∃ θ', Nonempty (HasThetaCoords R.periods.uniformisation.lattice
      (atGeneric (O := ℂ) R.periods.uniformisation.expMap)
      (N.pull (b • 𝟙 X).left) (((d + 1) • R.weil.lieForm).pullForm D_b) (fun z ↦ χ (D_b z)) θ') := by
  let := S.action
  let X := (Over.pullback (complexBase η)).obj S.principal.group
  let D_b : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) :=
    ContinuousLinearMap.pi fun j ↦
      R.lift (Φ j (b : P.E s)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s ↦ ℂ) j
  let baseCM := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group)
    (complexBase η)
  have hexp (z : P.Φ s → ℂ) :
      R.periods.uniformisation.expMap (D_b z) = R.periods.uniformisation.expMap z ≫ (b • 𝟙 X) := by
    have h1 : R.periods.uniformisation.expMap (D_b z) = b • R.periods.uniformisation.expMap z := by
      apply baseCM.pointEquiv.injective
      rw [map_smul]
      exact R.periods.cm b z
    rw [h1, ModuleObj.comp_smul, Category.comp_id]
  have hlat (l : P.Φ s → ℂ) (hl : l ∈ R.periods.uniformisation.lattice) :
      D_b l ∈ R.periods.uniformisation.lattice := by
    rw [R.periods.uniformisation.eq_zero_iff, hexp, (R.periods.uniformisation.eq_zero_iff _).1 hl,
      AddMonObj.zero_comp]
  exact ⟨_, ⟨C.pull D_b (fun z ↦ congrArg Over.Hom.left (hexp z)) hlat⟩⟩

private theorem cmEndo_finset_thetaCoords_sq_one
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {η : TM.K →+* ℂ} {Z : Matrix (P.Φ s) (P.Φ s) ℂ} {t : P.Φ s → ℂ}
    (R : S.PolarizedReading (TM := TM) w η Z t)
    {J : Type} [Finite J]
    {N : LineBundle ((Over.pullback (complexBase η)).obj S.principal.group).left J}
    {d : ℕ} {χ : (P.Φ s → ℂ) → ℂ} {θ : (P.Φ s → ℂ) → J → ℂ}
    (C : HasThetaCoords R.periods.uniformisation.lattice
      (atGeneric (O := ℂ) R.periods.uniformisation.expMap) N ((d + 1) • R.weil.lieForm) χ θ)
    (hχ2 : ∀ l ∈ R.periods.uniformisation.lattice, χ l ^ 2 = 1)
    {κ : Type*} (S_fin : Finset κ) (hS : S_fin.Nonempty) (b : κ → 𝓞 (P.E s)) :
    letI := S.action
    let X := (Over.pullback (complexBase η)).obj S.principal.group
    let D : κ → (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) := fun c ↦
      ContinuousLinearMap.pi fun j ↦
        R.lift (Φ j (b c : P.E s)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s ↦ ℂ) j
    ∃ (I' : Type) (_ : Finite I') (M : LineBundle X.left I') (χ' : (P.Φ s → ℂ) → ℂ)
      (θ' : (P.Φ s → ℂ) → I' → ℂ),
      M.picClass = ∑ c ∈ S_fin, Pic.pull (b c • 𝟙 X).left N.picClass ∧
      (∀ l ∈ R.periods.uniformisation.lattice, χ' l ^ 2 = 1) ∧
      Nonempty (HasThetaCoords R.periods.uniformisation.lattice
        (atGeneric (O := ℂ) R.periods.uniformisation.expMap) M
        (∑ c ∈ S_fin, ((d + 1) • R.weil.lieForm).pullForm (D c)) χ' θ') := by
  let := S.action
  let X := (Over.pullback (complexBase η)).obj S.principal.group
  induction hS using Finset.Nonempty.cons_induction with
  | singleton c =>
    obtain ⟨θ', ⟨C'⟩⟩ := cmEndo_pull_thetaCoords' R C (b c)
    let D_c : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) :=
      ContinuousLinearMap.pi fun j ↦
        R.lift (Φ j (b c : P.E s)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s ↦ ℂ) j
    have hlat (l : P.Φ s → ℂ) (hl : l ∈ R.periods.uniformisation.lattice) :
        D_c l ∈ R.periods.uniformisation.lattice := by
      let baseCM := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group)
        (complexBase η)
      have hexp : R.periods.uniformisation.expMap (D_c l) = b c • R.periods.uniformisation.expMap l := by
        apply baseCM.pointEquiv.injective; rw [map_smul]; exact R.periods.cm (b c) l
      rw [R.periods.uniformisation.eq_zero_iff, hexp, (R.periods.uniformisation.eq_zero_iff _).1 hl,
        smul_zero]
    refine ⟨J, inferInstance, N.pull (b c • 𝟙 X).left, fun z ↦ χ (D_c z), θ', ?_,
      fun l hl ↦ hχ2 _ (hlat l hl), ?_⟩
    · simp only [Finset.sum_singleton, Pic.pull_picClass]; rfl
    · simpa only [Finset.sum_singleton] using (⟨C'⟩ : Nonempty _)
  | cons c s' hc hs' ih =>
    obtain ⟨I', hFinI', M, χ₁, θ₁, hcls₁, hχ₁2, ⟨C₁⟩⟩ := ih
    obtain ⟨θ₀, ⟨C₀⟩⟩ := cmEndo_pull_thetaCoords' R C (b c)
    let D_c : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) :=
      ContinuousLinearMap.pi fun j ↦
        R.lift (Φ j (b c : P.E s)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s ↦ ℂ) j
    have hlat (l : P.Φ s → ℂ) (hl : l ∈ R.periods.uniformisation.lattice) :
        D_c l ∈ R.periods.uniformisation.lattice := by
      let baseCM := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group)
        (complexBase η)
      have hexp : R.periods.uniformisation.expMap (D_c l) = b c • R.periods.uniformisation.expMap l := by
        apply baseCM.pointEquiv.injective; rw [map_smul]; exact R.periods.cm (b c) l
      rw [R.periods.uniformisation.eq_zero_iff, hexp, (R.periods.uniformisation.eq_zero_iff _).1 hl,
        smul_zero]
    refine ⟨J × I', inferInstance, (N.pull (b c • 𝟙 X).left).mul M,
      (fun z ↦ χ (D_c z)) * χ₁, fun z p ↦ θ₀ z p.1 * θ₁ z p.2, ?_,
      fun l hl ↦ by simp only [Pi.mul_apply, mul_pow, hχ2 _ (hlat l hl), hχ₁2 l hl, one_mul], ?_⟩
    · rw [LineBundle.picClass_mul, ← Pic.pull_picClass, hcls₁, Finset.sum_cons]
    · simpa only [Finset.sum_cons] using (⟨C₀.mul C₁⟩ : Nonempty _)

private lemma mul4_rearr {M : Type*} [CommMonoid M] (x1 x2 x3 x4 : M) :
    (x1 * x2 * x3) * x4 = x2 * x3 * x4 * x1 := by ac_rfl

private lemma mul5_rearr_l {M : Type*} [CommMonoid M] (g1 g2 g3 g4 g5 : M) :
    g1 * (g2 * g3 * (g5 * g4)) = g1 * g2 * g3 * g4 * g5 := by ac_rfl

private lemma mul5_rearr_r {M : Type*} [CommMonoid M] (g1 g2 g3 g4 g5 : M) :
    (g4 * g5 * (g3 * g2)) * g1 = g1 * g2 * g3 * g4 * g5 := by ac_rfl

private lemma mul10_rearr {M : Type*} [CommMonoid M] (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : M) :
    a1 * a3 * a7 * a5 * a9 * (a2 * a4 * a8 * a6 * a10) =
      a1 * a2 * (a3 * a4) * (a5 * a6) * (a7 * a8 * (a9 * a10)) := by ac_rfl

/-- Helper 2A: Extracts the integral multiplier `γ`, kernel ideal `𝔨`, and totally positive
polarizer ratio `r : 𝓞 (P.E s)` with `Ideal.span {r} = 𝔨 * star 𝔨` between `R.reading id_R` and
`R.reading σ_R` for any `hσ : P.PreservesCMType s σ`. -/
private lemma exists_weil_kernel_and_polarizer
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    {m_act : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m_act)
    (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ) :
    let π := P.placePerm s σ hσ
    let R₁ := R.reading R.field.val
    let R₂ := R.reading (σ.toRingHom.comp R.field.val.toRingHom).toRatAlgHom
    let W₁ := R₁.weil.weil
    let W₂ := R₂.weil.weil
    let c₁ : (P.E s)ˣ := R₁.weil.correction
    let c₂ : (P.E s)ˣ := R₂.weil.correction
    let u₁ : (𝔸f (P.E s))ˣ := c₁.map (algebraMap (P.E s) (𝔸f (P.E s))).toMonoidHom * (show (𝔸f (P.E s))ˣ from W₁.α)
    let u₂ : (𝔸f (P.E s))ˣ := c₂.map (algebraMap (P.E s) (𝔸f (P.E s))).toMonoidHom * (show (𝔸f (P.E s))ˣ from W₂.α)
    ∃ (γ : 𝓞 (P.E s)) (𝔨 : Ideal (𝓞 (P.E s))) (r : 𝓞 (P.E s)),
      γ ≠ 0 ∧ 𝔨 ≠ ⊥ ∧
      algebraMap (P.E s) (𝔸f (P.E s)) (γ : P.E s) * (u₁ * u₂⁻¹).val ∈ Ô (P.E s) ∧
      (∀ w_p : HeightOneSpectrum (𝓞 (P.E s)),
        v ((algebraMap (P.E s) (𝔸f (P.E s)) (γ : P.E s) * (u₁ * u₂⁻¹).val) w_p) =
          .exp (-(multiplicity w_p.asIdeal 𝔨 : ℤ))) ∧
      (r : P.E s) = (γ : P.E s) * star (γ : P.E s) * ((c₁ : P.E s) * star (c₁ : P.E s)) /
        ((c₂ : P.E s) * star (c₂ : P.E s)) * ((show P.E s from W₂.j) / (show P.E s from W₁.j)) ∧
      star (r : P.E s) = (r : P.E s) ∧
      (∀ i : P.Φ s, 0 < (Φ i (r : P.E s)).re) ∧
      Ideal.span {r} =
        𝔨 * Ideal.map (ERH.MarkedCMScaleConstancy.starRingEquivO (P.E s)).toRingHom 𝔨 ∧
      (∀ (i : P.Φ s) (x : P.E s), R₁.lift (Φ i x) = Φ i x) ∧
      (∀ (j : P.Φ s) (x : P.E s), R₂.lift (Φ j x) = Φ (π j) x) := by
  let π := P.placePerm s σ hσ
  have hπ (j : P.Φ s) (x : P.E s) : σ (Φ j x) = Φ (π j) x :=
    P.apply_Phi_eq_Phi_placePerm (hσ := hσ) j x
  let id_R : R.field →ₐ[ℚ] ℂ := R.field.val
  let σ_R : R.field →ₐ[ℚ] ℂ := (σ.toRingHom.comp R.field.val.toRingHom).toRatAlgHom
  let R₁ := R.reading id_R
  let R₂ := R.reading σ_R
  have hlift₁ (i : P.Φ s) (x : P.E s) : R₁.lift (Φ i x) = Φ i x := by
    obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 (P.E s)) x
    rw [map_div₀, map_div₀, R.reading_lift_phi_eq hw id_R a i, R.reading_lift_phi_eq hw id_R d i]
    rfl
  have hlift₂ (j : P.Φ s) (x : P.E s) : R₂.lift (Φ j x) = Φ (π j) x := by
    obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 (P.E s)) x
    rw [map_div₀, map_div₀, map_div₀, R.reading_lift_phi_eq hw σ_R a j, R.reading_lift_phi_eq hw σ_R d j]
    change σ (Φ j (a : P.E s)) / σ (Φ j (d : P.E s)) = Φ (π j) (a : P.E s) / Φ (π j) (d : P.E s)
    rw [hπ j (a : P.E s), hπ j (d : P.E s)]
  let W₁ := R₁.weil.weil
  let W₂ := R₂.weil.weil
  let c₁ : (P.E s)ˣ := R₁.weil.correction
  let c₂ : (P.E s)ˣ := R₂.weil.correction
  let α₁ : (𝔸f (P.E s))ˣ := W₁.α
  let α₂ : (𝔸f (P.E s))ˣ := W₂.α
  let u₁ : (𝔸f (P.E s))ˣ := c₁.map (algebraMap (P.E s) (𝔸f (P.E s))).toMonoidHom * α₁
  let u₂ : (𝔸f (P.E s))ˣ := c₂.map (algebraMap (P.E s) (𝔸f (P.E s))).toMonoidHom * α₂
  obtain ⟨γ, 𝔨, hγ_ne, h𝔨_ne, ht_mem, ht_val⟩ := exists_integral_idele_and_kernel (u₁ * u₂⁻¹)
  let t_id : 𝔸f (P.E s) := algebraMap (P.E s) (𝔸f (P.E s)) (γ : P.E s) * (u₁ * u₂⁻¹).val
  have hγE_ne : (γ : P.E s) ≠ 0 := (map_ne_zero_iff _ RingOfIntegers.coe_injective).2 hγ_ne
  let j₁ : P.E s := W₁.j
  let j₂ : P.E s := W₂.j
  let rE : P.E s :=
    (γ : P.E s) * star (γ : P.E s) * ((c₁ : P.E s) * star (c₁ : P.E s)) /
      ((c₂ : P.E s) * star (c₂ : P.E s)) * (j₂ / j₁)
  have hs1 : star j₁ = -j₁ := W₁.star_j
  have hs2 : star j₂ = -j₂ := W₂.star_j
  have hrE_star : star rE = rE := by
    simp only [rE, star_mul', star_div₀, star_star, hs1, hs2, neg_div_neg_eq]
    ring
  have hrE_val (w_p : HeightOneSpectrum (𝓞 (P.E s))) :
      v (algebraMap (P.E s) (𝔸f (P.E s)) rE w_p) =
        .exp (-((multiplicity w_p.asIdeal 𝔨 + multiplicity (star w_p).asIdeal 𝔨 : ℕ) : ℤ)) := by
    have hsd1 : v ((algebraMap (P.E s) (𝔸f (P.E s)) j₁ * α₁.1 * star α₁.1) w_p) =
        .exp (multiplicity w_p.asIdeal (differentIdeal ℤ (𝓞 (P.E s)))) := W₁.self_dual w_p
    have hsd2 : v ((algebraMap (P.E s) (𝔸f (P.E s)) j₂ * α₂.1 * star α₂.1) w_p) =
        .exp (multiplicity w_p.asIdeal (differentIdeal ℤ (𝓞 (P.E s)))) := W₂.self_dual w_p
    have hj_eq : v ((algebraMap (P.E s) (𝔸f (P.E s)) j₁ * α₁.1 * star α₁.1) w_p) =
        v ((algebraMap (P.E s) (𝔸f (P.E s)) j₂ * α₂.1 * star α₂.1) w_p) := hsd1.trans hsd2.symm
    have hv_ne {x : (𝔸f (P.E s))ˣ} : v (x.val w_p) ≠ 0 := v_unit_ne_zero x w_p
    have hst_ne {x : (𝔸f (P.E s))ˣ} : v ((star x.val) w_p) ≠ 0 := by
      rw [v_star_apply]; exact v_unit_ne_zero x (star w_p)
    have hv_j1 : v (algebraMap (P.E s) (𝔸f (P.E s)) j₁ w_p) ≠ 0 := by
      intro h0
      have h1 : v (algebraMap (P.E s) (𝔸f (P.E s)) j₁ w_p * α₁.1 w_p * (star α₁.1) w_p) =
          .exp (multiplicity w_p.asIdeal (differentIdeal ℤ (𝓞 (P.E s)))) := hsd1
      rw [map_mul, map_mul, h0, zero_mul, zero_mul] at h1
      exact WithZero.zero_ne_coe h1
    have hj_ratio : v (algebraMap (P.E s) (𝔸f (P.E s)) (j₂ / j₁) w_p) =
        v (α₁.val w_p) * v ((star α₁.val) w_p) * (v (α₂.val w_p) * v ((star α₂.val) w_p))⁻¹ := by
      change v (algebraMap (P.E s) (𝔸f (P.E s)) j₁ w_p * α₁.val w_p * (star α₁.val) w_p) =
        v (algebraMap (P.E s) (𝔸f (P.E s)) j₂ w_p * α₂.val w_p * (star α₂.val) w_p) at hj_eq
      rw [map_mul, map_mul, map_mul, map_mul] at hj_eq
      have hdiv : algebraMap (P.E s) (𝔸f (P.E s)) (j₂ / j₁) w_p =
          algebraMap (P.E s) (w_p.adicCompletion (P.E s)) (j₂ / j₁) := rfl
      rw [hdiv, map_div₀, map_div₀]
      change v (algebraMap (P.E s) (𝔸f (P.E s)) j₂ w_p) / v (algebraMap (P.E s) (𝔸f (P.E s)) j₁ w_p) = _
      rw [div_eq_iff hv_j1]
      have hW2 : v (α₂.val w_p) * v ((star α₂.val) w_p) ≠ 0 := mul_ne_zero hv_ne hst_ne
      calc v (algebraMap (P.E s) (𝔸f (P.E s)) j₂ w_p)
          = v (algebraMap (P.E s) (𝔸f (P.E s)) j₂ w_p) * (v (α₂.val w_p) * v ((star α₂.val) w_p)) *
              (v (α₂.val w_p) * v ((star α₂.val) w_p))⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hW2, mul_one]
        _ = (v (algebraMap (P.E s) (𝔸f (P.E s)) j₁ w_p) * v (α₁.val w_p) * v ((star α₁.val) w_p)) *
              (v (α₂.val w_p) * v ((star α₂.val) w_p))⁻¹ := by
                rw [← mul_assoc (v (algebraMap (P.E s) (𝔸f (P.E s)) j₂ w_p)), hj_eq]
        _ = v (α₁.val w_p) * v ((star α₁.val) w_p) *
              (v (α₂.val w_p) * v ((star α₂.val) w_p))⁻¹ * v (algebraMap (P.E s) (𝔸f (P.E s)) j₁ w_p) :=
                mul4_rearr _ _ _ _
    have ht_eq_prod : v (t_id w_p) * v ((star t_id) w_p) = v (algebraMap (P.E s) (𝔸f (P.E s)) rE w_p) := by
      have hst_alg (x : P.E s) : star (algebraMap (P.E s) (𝔸f (P.E s)) x) =
          algebraMap (P.E s) (𝔸f (P.E s)) (star x) := by simp
      have hst_inv (x : (𝔸f (P.E s))ˣ) : v ((star x⁻¹.val) w_p) = (v ((star x.val) w_p))⁻¹ := by
        have h1 : star x.val * star x⁻¹.val = 1 := by rw [← star_mul, Units.inv_mul, star_one]
        have h2 : v ((star x.val * star x⁻¹.val) w_p) = 1 := by rw [h1]; simp
        change v ((star x.val) w_p * (star x⁻¹.val) w_p) = 1 at h2
        rw [map_mul] at h2
        exact eq_inv_of_mul_eq_one_right h2
      have hv_inv (x : (𝔸f (P.E s))ˣ) : v (x⁻¹.val w_p) = (v (x.val w_p))⁻¹ := by
        have h1 : v ((x.val * x⁻¹.val) w_p) = 1 := by rw [Units.mul_inv]; simp
        change v (x.val w_p * x⁻¹.val w_p) = 1 at h1
        rw [map_mul] at h1
        exact eq_inv_of_mul_eq_one_right h1
      have htl : v (t_id w_p) = v (algebraMap (P.E s) (𝔸f (P.E s)) (γ : P.E s) w_p) *
          v (algebraMap (P.E s) (𝔸f (P.E s)) (c₁ : P.E s) w_p) *
          v (α₁.val w_p) * (v (algebraMap (P.E s) (𝔸f (P.E s)) (c₂ : P.E s) w_p))⁻¹ * (v (α₂.val w_p))⁻¹ := by
        dsimp only [t_id, u₁, u₂]
        simp only [Units.val_mul, _root_.mul_inv_rev]
        change v (algebraMap (P.E s) (𝔸f (P.E s)) (γ : P.E s) w_p *
          (algebraMap (P.E s) (𝔸f (P.E s)) (c₁ : P.E s) w_p * α₁.val w_p *
          (α₂⁻¹.val w_p * (c₂⁻¹.map (algebraMap (P.E s) (𝔸f (P.E s))).toMonoidHom).val w_p))) = _
        simp only [map_mul, hv_inv]
        have hc2inv : v ((c₂⁻¹.map (algebraMap (P.E s) (𝔸f (P.E s))).toMonoidHom).val w_p) =
            (v (algebraMap (P.E s) (𝔸f (P.E s)) (c₂ : P.E s) w_p))⁻¹ :=
          hv_inv (c₂.map (algebraMap (P.E s) (𝔸f (P.E s))).toMonoidHom)
        rw [hc2inv]
        exact mul5_rearr_l _ _ _ _ _
      have htr : v ((star t_id) w_p) = v (algebraMap (P.E s) (𝔸f (P.E s)) (star (γ : P.E s)) w_p) *
          v (algebraMap (P.E s) (𝔸f (P.E s)) (star (c₁ : P.E s)) w_p) * v ((star α₁.val) w_p) *
          (v (algebraMap (P.E s) (𝔸f (P.E s)) (star (c₂ : P.E s)) w_p))⁻¹ * (v ((star α₂.val) w_p))⁻¹ := by
        have hst_tid : star t_id =
            ((star (c₂⁻¹.map (algebraMap (P.E s) (𝔸f (P.E s))).toMonoidHom).val * star α₂⁻¹.val) *
              (star α₁.val * algebraMap (P.E s) (𝔸f (P.E s)) (star (c₁ : P.E s)))) *
              algebraMap (P.E s) (𝔸f (P.E s)) (star (γ : P.E s)) := by
          dsimp only [t_id, u₁, u₂]
          simp only [star_mul, Units.val_mul, _root_.mul_inv_rev, hst_alg]
          have hc1s : star (Units.map (algebraMap (P.E s) (𝔸f (P.E s))).toMonoidHom c₁).val =
              algebraMap (P.E s) (𝔸f (P.E s)) (star (c₁ : P.E s)) := hst_alg (c₁ : P.E s)
          rw [hc1s]
          rfl
        rw [hst_tid]
        change v (((star (c₂⁻¹.map (algebraMap (P.E s) (𝔸f (P.E s))).toMonoidHom).val w_p * (star α₂⁻¹.val) w_p) *
          ((star α₁.val) w_p * algebraMap (P.E s) (𝔸f (P.E s)) (star (c₁ : P.E s)) w_p)) *
          algebraMap (P.E s) (𝔸f (P.E s)) (star (γ : P.E s)) w_p) = _
        simp only [map_mul, hst_inv]
        have hc2sinv : v ((star (c₂⁻¹.map (algebraMap (P.E s) (𝔸f (P.E s))).toMonoidHom).val) w_p) =
            (v (algebraMap (P.E s) (𝔸f (P.E s)) (star (c₂ : P.E s)) w_p))⁻¹ := by
          have h1 := hst_inv (c₂.map (algebraMap (P.E s) (𝔸f (P.E s))).toMonoidHom)
          have h2 : (c₂⁻¹.map (algebraMap (P.E s) (𝔸f (P.E s))).toMonoidHom).val =
              (c₂.map (algebraMap (P.E s) (𝔸f (P.E s))).toMonoidHom)⁻¹.val := rfl
          rw [h2, h1]
          congr 1
          change v ((star (algebraMap (P.E s) (𝔸f (P.E s)) (c₂ : P.E s))) w_p) = _
          rw [hst_alg]
        rw [hc2sinv]
        exact mul5_rearr_r _ _ _ _ _
      rw [htl, htr]
      have hrw : algebraMap (P.E s) (𝔸f (P.E s)) rE w_p =
          algebraMap (P.E s) (w_p.adicCompletion (P.E s)) rE := rfl
      rw [hrw]
      dsimp only [rE]
      simp only [map_mul, map_div₀]
      have hloc (x : P.E s) :
          v (algebraMap (P.E s) (w_p.adicCompletion (P.E s)) x) =
            v (algebraMap (P.E s) (𝔸f (P.E s)) x w_p) := rfl
      rw [hloc (γ : P.E s), hloc (star (γ : P.E s)), hloc (c₁ : P.E s), hloc (star (c₁ : P.E s)),
        hloc (c₂ : P.E s), hloc (star (c₂ : P.E s)),
        show v (algebraMap (P.E s) (w_p.adicCompletion (P.E s)) j₂) /
            v (algebraMap (P.E s) (w_p.adicCompletion (P.E s)) j₁) =
          v (algebraMap (P.E s) (𝔸f (P.E s)) (j₂ / j₁) w_p) from by
            rw [← map_div₀, ← map_div₀]; rfl,
        hj_ratio, div_eq_mul_inv, mul_inv, mul_inv]
      exact mul10_rearr _ _ _ _ _ _ _ _ _ _
    rw [← ht_eq_prod, v_star_apply, ht_val w_p, ht_val (star w_p), ← WithZero.exp_add]
    congr 1
    push_cast
    ring
  have hrE_int : IsIntegral ℤ rE := by
    apply algebraMap_mem_Ô.1
    rw [mem_Ô]
    intro w_p
    rw [hrE_val w_p]
    exact WithZero.coe_le_coe.2 (Multiplicative.ofAdd_le.2 (by omega))
  let r : 𝓞 (P.E s) := ⟨rE, hrE_int⟩
  have hr_ne : r ≠ 0 := by
    intro h0
    have hrE0 : rE = 0 := congrArg ((↑) : 𝓞 (P.E s) → P.E s) h0
    obtain ⟨w₀⟩ : Nonempty (HeightOneSpectrum (𝓞 (P.E s))) := by
      have hne_top : (Ideal.span {(2 : 𝓞 (P.E s))} : Ideal (𝓞 (P.E s))) ≠ ⊤ := by
        intro htop
        have h1 : (1 : 𝓞 (P.E s)) ∈ Ideal.span {(2 : 𝓞 (P.E s))} := htop ▸ Submodule.mem_top
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h1
        have hcE : algebraMap ℚ (P.E s) (2 : ℚ) * (c : P.E s) = 1 := by
          have h2c : (2 : P.E s) * (c : P.E s) = 1 := by
            have h := congrArg (algebraMap (𝓞 (P.E s)) (P.E s)) hc.symm
            rw [map_mul, map_ofNat, map_one] at h
            exact h
          simpa [map_ofNat] using h2c
        have hn := congrArg (Algebra.norm ℚ) hcE
        rw [map_mul, map_one, Algebra.norm_algebraMap] at hn
        obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ c.2)
        have h2m : (2 : ℤ) ^ Module.finrank ℚ (P.E s) * m = 1 := by
          exact_mod_cast (show ((2 : ℚ) ^ Module.finrank ℚ (P.E s) * (m : ℚ)) = 1 by
            rw [show (m : ℚ) = Algebra.norm ℚ (c : P.E s) from hm]; exact hn)
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℚ) (M := P.E s)).ne'
        rw [hk, pow_succ', mul_assoc] at h2m
        have hdvd1 : (2 : ℤ) ∣ 1 := ⟨_, h2m.symm⟩
        exact Nat.prime_two.not_isUnit (isUnit_of_dvd_one (Int.ofNat_dvd.1 hdvd1))
      obtain ⟨M, hM, _⟩ := Ideal.exists_le_maximal _ hne_top
      exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField _)⟩⟩
    have h := hrE_val w₀
    rw [hrE0, map_zero] at h
    have h0w : (0 : 𝔸f (P.E s)) w₀ = 0 := rfl
    rw [h0w, map_zero] at h
    exact WithZero.zero_ne_coe h
  have hr_span : Ideal.span {r} =
      𝔨 * Ideal.map (ERH.MarkedCMScaleConstancy.starRingEquivO (P.E s)).toRingHom 𝔨 := by
    have hst_ne : Ideal.map (ERH.MarkedCMScaleConstancy.starRingEquivO (P.E s)).toRingHom 𝔨 ≠ ⊥ := by
      intro hbot
      obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔨_ne
      have h0 : (ERH.MarkedCMScaleConstancy.starRingEquivO (P.E s)) a = 0 :=
        Ideal.mem_bot.1 (hbot ▸ Ideal.mem_map_of_mem _ ha)
      exact ha0 ((ERH.MarkedCMScaleConstancy.starRingEquivO (P.E s)).injective
        (h0.trans (map_zero _).symm))
    refine ideal_eq_of_forall_multiplicity_eq (Ideal.span_singleton_eq_bot.not.2 hr_ne)
      (mul_ne_zero h𝔨_ne hst_ne) fun w_p ↦ ?_
    have hprime : Prime w_p.asIdeal := Ideal.prime_of_isPrime w_p.ne_bot w_p.isPrime
    rw [multiplicity_mul hprime (FiniteMultiplicity.of_prime_left hprime (mul_ne_zero h𝔨_ne hst_ne)),
      mult_star_ideal 𝔨 h𝔨_ne w_p]
    have hv := hrE_val w_p
    change v (algebraMap (P.E s) (𝔸f (P.E s)) (r : P.E s) w_p) = _ at hv
    rw [v_algebraMap_ringOfIntegers, w_p.intValuation_eq_exp_neg_multiplicity hr_ne] at hv
    have heq := Multiplicative.ofAdd.injective (WithZero.coe_injective hv)
    omega
  have him1_all (i : P.Φ s) : 0 < (Φ i j₁).im := by
    let e₁ := placeEquivOfRingEquiv (P.E s) R₁.lift
    have hw1 : 0 < (R₁.lift (Φ i j₁)).im := by
      convert W₁.im_pos (e₁ i) using 2
      exact CMType.conjBy_Phi R₁.lift i j₁
    rwa [hlift₁ i j₁] at hw1
  have him2_all (j : P.Φ s) : 0 < (Φ (π j) j₂).im := by
    let e₂ := placeEquivOfRingEquiv (P.E s) R₂.lift
    have hw2 : 0 < (R₂.lift (Φ j j₂)).im := by
      convert W₂.im_pos (e₂ j) using 2
      exact CMType.conjBy_Phi R₂.lift j j₂
    rwa [hlift₂ j j₂] at hw2
  have hrE_pos (i : P.Φ s) : 0 < (Φ i rE).re := by
    have him1 : 0 < (Φ i j₁).im := him1_all i
    have him2 : 0 < (Φ i j₂).im := by
      simpa only [π.apply_symm_apply] using him2_all (π.symm i)
    have hre1 : (Φ i j₁).re = 0 := by
      have hc := map_star_complex (Φ i) j₁
      rw [hs1, map_neg, Complex.star_def] at hc
      have := congrArg Complex.re hc
      simp only [Complex.conj_re, Complex.neg_re] at this
      linarith
    have hre2 : (Φ i j₂).re = 0 := by
      have hc := map_star_complex (Φ i) j₂
      rw [hs2, map_neg, Complex.star_def] at hc
      have := congrArg Complex.re hc
      simp only [Complex.conj_re, Complex.neg_re] at this
      linarith
    have hj_div : Φ i (j₂ / j₁) = (((Φ i j₂).im / (Φ i j₁).im : ℝ) : ℂ) := by
      have h1 : Φ i j₁ = ((Φ i j₁).im : ℂ) * Complex.I := by
        conv_lhs => rw [← Complex.re_add_im (Φ i j₁)]
        rw [hre1, Complex.ofReal_zero, zero_add]
      have h2 : Φ i j₂ = ((Φ i j₂).im : ℂ) * Complex.I := by
        conv_lhs => rw [← Complex.re_add_im (Φ i j₂)]
        rw [hre2, Complex.ofReal_zero, zero_add]
      conv_lhs => rw [map_div₀, h1, h2, mul_div_mul_right _ _ Complex.I_ne_zero]
      rw [Complex.ofReal_div]
    have hmul_star (x : P.E s) : Φ i (x * star x) = ((‖Φ i x‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_mul, map_star_complex, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hval : Φ i rE =
        ((‖Φ i (γ : P.E s)‖ ^ 2 * ‖Φ i (c₁ : P.E s)‖ ^ 2 / ‖Φ i (c₂ : P.E s)‖ ^ 2 *
          ((Φ i j₂).im / (Φ i j₁).im) : ℝ) : ℂ) := by
      dsimp only [rE]
      rw [map_mul, map_div₀, map_mul, hmul_star, hmul_star, hmul_star, hj_div]
      push_cast; rfl
    rw [hval, Complex.ofReal_re]
    have hγpos : 0 < ‖Φ i (γ : P.E s)‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 ((map_ne_zero (Φ i)).2 hγE_ne)) 2
    have hc1pos : 0 < ‖Φ i (c₁ : P.E s)‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 ((map_ne_zero (Φ i)).2 c₁.ne_zero)) 2
    have hc2pos : 0 < ‖Φ i (c₂ : P.E s)‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 ((map_ne_zero (Φ i)).2 c₂.ne_zero)) 2
    positivity
  exact ⟨γ, 𝔨, r, hγ_ne, h𝔨_ne, ht_mem, ht_val, rfl, hrE_star, hrE_pos, hr_span, hlift₁, hlift₂⟩

/-- **Complex CM-Polarized Isogeny System between `X_ℂ` and `Y_ℂ = X_ℂ^σ` for ANY CM-type-preserving
`σ : ℂ ≃+* ℂ` (`hσ : P.PreservesCMType s σ`):**
Constructs unconditionally:
* a nonzero integral ideal `𝔨 : Ideal (𝓞 (P.E s))` and totally positive `r : 𝓞 (P.E s)` with
  `Ideal.span {r} = 𝔨 * star 𝔨`,
* `M_mult ≠ 0` and `b : Fin (n + 1) → 𝓞 (P.E s)` with
  `(M_mult : P.E s) * (r : P.E s) = ∑ c, (b c : P.E s) * star (b c : P.E s)`,
* `𝓞 (P.E s)`-linear complex isogenies `f : X ⟶ Y` and `g : Y ⟶ X` with `f ≫ g = 𝔨.absNorm • 𝟙 X`
  and exact `Pic(X)` equality
  `M_mult • Pic.pull f.left L_Y.picClass = ∑ c, Pic.pull (b c • 𝟙 X).left L_X.picClass`, AND
* for every prime `p`, prime-to-`p` complementary `(𝔮, α, ψ, ψ')` with `p.Coprime 𝔮.absNorm`,
  `𝔨 * 𝔮 = Ideal.span {α}`, `f ≫ ψ = α • 𝟙 X`, and `ψ ≫ ψ' = 𝔮.absNorm • 𝟙 Y`! -/
theorem exists_complex_cmPolarized_isogeny_system
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {m_act : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m_act)
    (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ) :
    letI := S.action
    let η₁ : TM.K →+* ℂ := TM.K.val.toRingHom
    let η₂ : TM.K →+* ℂ := σ.toRingHom.comp TM.K.val.toRingHom
    let X := (Over.pullback (complexBase η₁)).obj S.principal.group
    let Y := (Over.pullback (complexBase η₂)).obj S.principal.group
    let L_X := S.principal.line.pull ((Over.mapPullbackAdj (complexBase η₁)).counit.app S.principal.group).left
    let L_Y := S.principal.line.pull ((Over.mapPullbackAdj (complexBase η₂)).counit.app S.principal.group).left
    ∃ (𝔨 : Ideal (𝓞 (P.E s))) (r : 𝓞 (P.E s)) (M_mult n : ℕ) (b : Fin (n + 1) → 𝓞 (P.E s))
      (f : X ⟶ Y) (_ : New.IsLinear (R := 𝓞 (P.E s)) f)
      (g : Y ⟶ X) (_ : New.IsLinear (R := 𝓞 (P.E s)) g),
      𝔨 ≠ ⊥ ∧
      Ideal.span {r} = 𝔨 * Ideal.map (ERH.MarkedCMScaleConstancy.starRingEquivO (P.E s)).toRingHom 𝔨 ∧
      M_mult ≠ 0 ∧
      (M_mult : P.E s) * (r : P.E s) = ∑ c : Fin (n + 1), (b c : P.E s) * star (b c : P.E s) ∧
      f ≫ g = (𝔨.absNorm : 𝓞 (P.E s)) • 𝟙 X ∧
      g ≫ f = (𝔨.absNorm : 𝓞 (P.E s)) • 𝟙 Y ∧
      M_mult • Pic.pull f.left L_Y.picClass =
        ∑ c : Fin (n + 1), Pic.pull (b c • 𝟙 X).left L_X.picClass ∧
      ∀ (p : ℕ) [Fact p.Prime],
        ∃ (𝔮 : Ideal (𝓞 (P.E s))) (α : 𝓞 (P.E s))
          (ψ : Y ⟶ X) (_ : New.IsLinear (R := 𝓞 (P.E s)) ψ)
          (ψ' : X ⟶ Y) (_ : New.IsLinear (R := 𝓞 (P.E s)) ψ'),
          p.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} ∧
          f ≫ ψ = α • 𝟙 X ∧ ψ ≫ ψ' = (𝔮.absNorm : 𝓞 (P.E s)) • 𝟙 Y := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  let π := P.placePerm s σ hσ
  let id_R : R.field →ₐ[ℚ] ℂ := R.field.val
  let σ_R : R.field →ₐ[ℚ] ℂ := (σ.toRingHom.comp R.field.val.toRingHom).toRatAlgHom
  let R₁ := R.reading id_R
  let R₂ := R.reading σ_R
  let η₁ : TM.K →+* ℂ := TM.K.val.toRingHom
  let η₂ : TM.K →+* ℂ := σ.toRingHom.comp TM.K.val.toRingHom
  let X := (Over.pullback (complexBase η₁)).obj S.principal.group
  let Y := (Over.pullback (complexBase η₂)).obj S.principal.group
  let L_X : LineBundle X.left S.principal.chart :=
    S.principal.line.pull ((Over.mapPullbackAdj (complexBase η₁)).counit.app S.principal.group).left
  let L_Y : LineBundle Y.left S.principal.chart :=
    S.principal.line.pull ((Over.mapPullbackAdj (complexBase η₂)).counit.app S.principal.group).left
  let unif₁ := R₁.periods.uniformisation
  let unif₂ := R₂.periods.uniformisation
  let W₁ := R₁.weil.weil
  let W₂ := R₂.weil.weil
  let c₁ : (P.E s)ˣ := R₁.weil.correction
  let c₂ : (P.E s)ˣ := R₂.weil.correction
  let α₁ : (𝔸f (P.E s))ˣ := W₁.α
  let α₂ : (𝔸f (P.E s))ˣ := W₂.α
  let u₁ : (𝔸f (P.E s))ˣ := c₁.map (algebraMap (P.E s) (𝔸f (P.E s))).toMonoidHom * α₁
  let u₂ : (𝔸f (P.E s))ˣ := c₂.map (algebraMap (P.E s) (𝔸f (P.E s))).toMonoidHom * α₂
  obtain ⟨γ, 𝔨, r, hγ_ne, h𝔨_ne, ht_mem, ht_val, hr_eq, hrE_star, hrE_pos, hr_span, hlift₁_raw, hlift₂_raw⟩ :=
    exists_weil_kernel_and_polarizer R hw σ hσ
  have hlift₁ (i : P.Φ s) (x : P.E s) : R₁.lift (Φ i x) = Φ i x := hlift₁_raw i x
  have hlift₂ (j : P.Φ s) (x : P.E s) : R₂.lift (Φ j x) = Φ (π j) x := hlift₂_raw j x
  let j₁ : P.E s := W₁.j
  let j₂ : P.E s := W₂.j
  let rE : P.E s := (r : P.E s)
  let t_id : 𝔸f (P.E s) := algebraMap (P.E s) (𝔸f (P.E s)) (γ : P.E s) * (u₁ * u₂⁻¹).val
  have hγE_ne : (γ : P.E s) ≠ 0 := (map_ne_zero_iff _ RingOfIntegers.coe_injective).2 hγ_ne
  have hu₁_iff (x : P.E s) :
      R₁.periods.idele.inv * algebraMap (P.E s) (𝔸f (P.E s)) x ∈ Ô (P.E s) ↔
        u₁.inv * algebraMap (P.E s) (𝔸f (P.E s)) x ∈ Ô (P.E s) := by
    have h := R₁.weil.ideal (c₁.inv * x)
    have hmul : (c₁ : P.E s) * (c₁.inv * x) = x := c₁.mul_inv_cancel_left x
    rw [hmul] at h
    rw [← h]
    have hinv : u₁.inv * algebraMap (P.E s) (𝔸f (P.E s)) x =
        α₁.inv * algebraMap (P.E s) (𝔸f (P.E s)) (c₁.inv * x) := by
      change (α₁.inv * (c₁⁻¹.map (algebraMap (P.E s) (𝔸f (P.E s))).toMonoidHom).val) * _ = _
      rw [map_mul, mul_assoc]
      rfl
    rw [hinv]
  have hu₂_iff (x : P.E s) :
      R₂.periods.idele.inv * algebraMap (P.E s) (𝔸f (P.E s)) x ∈ Ô (P.E s) ↔
        u₂.inv * algebraMap (P.E s) (𝔸f (P.E s)) x ∈ Ô (P.E s) := by
    have h := R₂.weil.ideal (c₂.inv * x)
    have hmul : (c₂ : P.E s) * (c₂.inv * x) = x := c₂.mul_inv_cancel_left x
    rw [hmul] at h
    rw [← h]
    have hinv : u₂.inv * algebraMap (P.E s) (𝔸f (P.E s)) x =
        α₂.inv * algebraMap (P.E s) (𝔸f (P.E s)) (c₂.inv * x) := by
      change (α₂.inv * (c₂⁻¹.map (algebraMap (P.E s) (𝔸f (P.E s))).toMonoidHom).val) * _ = _
      rw [map_mul, mul_assoc]
      rfl
    rw [hinv]
  obtain ⟨m_pol, n_pol, b_pol, hm_pol_ne, hb_pol⟩ := exists_nat_mul_eq_sum_mul_star hrE_star hrE_pos
  -- Step 5: Construct complex `𝓞 (P.E s)`-linear isogenies `X ⟶ Y` and `Y ⟶ X` for any multiplier
  obtain ⟨dX, JX, _, NX, hNX_cls, hNX_emb⟩ := powers.conjugateProjectivePower S.parallelogram η₁
  obtain ⟨dY, JY, _, NY, hNY_cls, hNY_emb⟩ := powers.conjugateProjectivePower S.parallelogram η₂
  have hparX : L_X.picClass.ParallelogramLaw := by
    let : ModuleObj ℤ S.principal.group := New.instModuleObjInt
    exact parallelogramLaw_baseChange (New.Variety.isGroupBaseChange_counit (A := S.principal.group)
      (O := ℤ) (complexBase η₁)) S.parallelogram
  have hparY : L_Y.picClass.ParallelogramLaw := by
    let : ModuleObj ℤ S.principal.group := New.instModuleObjInt
    exact parallelogramLaw_baseChange (New.Variety.isGroupBaseChange_counit (A := S.principal.group)
      (O := ℤ) (complexBase η₂)) S.parallelogram
  have hparNX : NX.picClass.ParallelogramLaw := by
    intro T x y; rw [hNX_cls]
    simpa only [Pic.atPoint, map_nsmul, nsmul_add, smul_comm (2 : ℕ) dX] using congrArg (dX • ·) (hparX x y)
  have hparNY : NY.picClass.ParallelogramLaw := by
    intro T x y; rw [hNY_cls]
    simpa only [Pic.atPoint, map_nsmul, nsmul_add, smul_comm (2 : ℕ) dY] using congrArg (dY • ·) (hparY x y)
  have hactX_all (a : 𝓞 (P.E s)) (z : P.Φ s → ℂ) :
      unif₁.expMap (fun i ↦ Φ i (a : P.E s) * z i) = a • unif₁.expMap z := by
    have hfun : (fun i ↦ Φ i (a : P.E s) * z i) = (fun i ↦ R₁.lift (Φ i (a : P.E s)) * z i) :=
      funext fun i ↦ by rw [hlift₁]
    rw [hfun]
    exact @cm_on_fibre TM.K (𝓞 (P.E s)) (P.Φ s → ℂ) _ _ _
      (id_R.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
      (S.principal.model S.parallelogram) S.action unif₁ a
      (fun w i ↦ R₁.lift (Φ i (a : P.E s)) * w i) (R₁.periods.cm a) z
  have hactY_all (a : 𝓞 (P.E s)) (z : P.Φ s → ℂ) :
      unif₂.expMap (fun j ↦ Φ (π j) (a : P.E s) * z j) = a • unif₂.expMap z := by
    have hfun : (fun j ↦ Φ (π j) (a : P.E s) * z j) = (fun j ↦ R₂.lift (Φ j (a : P.E s)) * z j) :=
      funext fun j ↦ by rw [hlift₂]
    rw [hfun]
    exact @cm_on_fibre TM.K (𝓞 (P.E s)) (P.Φ s → ℂ) _ _ _
      (σ_R.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
      (S.principal.model S.parallelogram) S.action unif₂ a
      (fun w j ↦ R₂.lift (Φ j (a : P.E s)) * w j) (R₂.periods.cm a) z
  -- Helper: build an `𝓞 (P.E s)`-linear `X ⟶ Y` from `δ : P.E s` with `δ * u₁ * u₂⁻¹ ∈ Ô`
  have mk_XY (δ : P.E s) (hδ : algebraMap (P.E s) (𝔸f (P.E s)) δ * (u₁ * u₂⁻¹).val ∈ Ô (P.E s)) :
      let T : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) :=
        ContinuousLinearMap.pi fun j ↦
          (Φ (π j) δ * R₂.periods.vector j / R₁.periods.vector (π j)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s ↦ ℂ) (π j)
      ∃ (f : X ⟶ Y), New.IsLinear (R := 𝓞 (P.E s)) f ∧ ∀ z, unif₁.expMap z ≫ f = unif₂.expMap (T z) := by
    intro T
    have hlat : ∀ l ∈ unif₁.lattice, T l ∈ unif₂.lattice := by
      intro l hl
      rw [R₁.periods.periods] at hl
      obtain ⟨a, ha, rfl⟩ := hl
      rw [R₂.periods.periods]
      refine ⟨δ * a, ?_, ?_⟩
      · rw [hu₁_iff] at ha
        rw [hu₂_iff, map_mul]
        have heq : u₂.inv * (algebraMap (P.E s) (𝔸f (P.E s)) δ * algebraMap (P.E s) (𝔸f (P.E s)) a) =
            (algebraMap (P.E s) (𝔸f (P.E s)) δ * (u₁ * u₂⁻¹).val) *
              (u₁.inv * algebraMap (P.E s) (𝔸f (P.E s)) a) := by
          change u₂.inv * _ = (algebraMap _ _ δ * (u₁.val * u₂.inv)) * (u₁.inv * _)
          have h1 : u₁.val * u₁.inv = 1 := u₁.val_inv
          calc u₂.inv * (algebraMap _ _ δ * algebraMap _ _ a)
              = (algebraMap _ _ δ * ((u₁.val * u₁.inv) * u₂.inv)) * algebraMap _ _ a := by
                  rw [h1, one_mul]; ring
            _ = _ := by ring
        rw [heq]
        exact (Ô (P.E s)).mul_mem hδ ha
      · funext j
        change (Φ (π j) δ * R₂.periods.vector j / R₁.periods.vector (π j)) *
            (R₁.lift (Φ (π j) a) * R₁.periods.vector (π j)) =
          R₂.lift (Φ j (δ * a)) * R₂.periods.vector j
        rw [hlift₁, hlift₂, map_mul]
        have hvn : R₁.periods.vector (π j) ≠ 0 := R₁.periods.vector_ne (π j)
        field_simp [hvn]
    obtain ⟨f, ⟨hf_add, hf_exp⟩, _⟩ := existsUnique_hom_of_periodMap unif₁ unif₂ T hlat hNX_emb hparNX hNY_emb hparNY
    have hf_lin : New.IsLinear (R := 𝓞 (P.E s)) f := by
      have sep := isSeparatingFamily_atGeneric_of_surjective unif₁.surjective
      rw [atGeneric_eq] at sep
      refine ⟨fun a ↦ sep.hom_ext fun z ↦ ?_⟩
      rw [← Category.assoc, ModuleObj.comp_smul, Category.comp_id, ← hactX_all a z, hf_exp,
        ModuleObj.comp_smul, hf_exp, ← hactY_all a]
      congr 1
      funext j
      change (Φ (π j) δ * R₂.periods.vector j / R₁.periods.vector (π j)) * (Φ (π j) (a : P.E s) * z (π j)) =
        Φ (π j) (a : P.E s) * ((Φ (π j) δ * R₂.periods.vector j / R₁.periods.vector (π j)) * z (π j))
      ring
    exact ⟨f, hf_lin, hf_exp⟩
  -- Helper: build an `𝓞 (P.E s)`-linear `Y ⟶ X` from `δ : P.E s` with `δ * u₂ * u₁⁻¹ ∈ Ô`
  have mk_YX (δ : P.E s) (hδ : algebraMap (P.E s) (𝔸f (P.E s)) δ * (u₂ * u₁⁻¹).val ∈ Ô (P.E s)) :
      let T : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) :=
        ContinuousLinearMap.pi fun i ↦
          (Φ i δ * R₁.periods.vector i / R₂.periods.vector (π.symm i)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s ↦ ℂ) (π.symm i)
      ∃ (g : Y ⟶ X), New.IsLinear (R := 𝓞 (P.E s)) g ∧ ∀ z, unif₂.expMap z ≫ g = unif₁.expMap (T z) := by
    intro T
    have hlat : ∀ l ∈ unif₂.lattice, T l ∈ unif₁.lattice := by
      intro l hl
      rw [R₂.periods.periods] at hl
      obtain ⟨a, ha, rfl⟩ := hl
      rw [R₁.periods.periods]
      refine ⟨δ * a, ?_, ?_⟩
      · rw [hu₂_iff] at ha
        rw [hu₁_iff, map_mul]
        have heq : u₁.inv * (algebraMap (P.E s) (𝔸f (P.E s)) δ * algebraMap (P.E s) (𝔸f (P.E s)) a) =
            (algebraMap (P.E s) (𝔸f (P.E s)) δ * (u₂ * u₁⁻¹).val) *
              (u₂.inv * algebraMap (P.E s) (𝔸f (P.E s)) a) := by
          change u₁.inv * _ = (algebraMap _ _ δ * (u₂.val * u₁.inv)) * (u₂.inv * _)
          have h2 : u₂.val * u₂.inv = 1 := u₂.val_inv
          calc u₁.inv * (algebraMap _ _ δ * algebraMap _ _ a)
              = (algebraMap _ _ δ * ((u₂.val * u₂.inv) * u₁.inv)) * algebraMap _ _ a := by
                  rw [h2, one_mul]; ring
            _ = _ := by ring
        rw [heq]
        exact (Ô (P.E s)).mul_mem hδ ha
      · funext i
        change (Φ i δ * R₁.periods.vector i / R₂.periods.vector (π.symm i)) *
            (R₂.lift (Φ (π.symm i) a) * R₂.periods.vector (π.symm i)) =
          R₁.lift (Φ i (δ * a)) * R₁.periods.vector i
        rw [hlift₁, hlift₂, π.apply_symm_apply, map_mul]
        have hvn : R₂.periods.vector (π.symm i) ≠ 0 := R₂.periods.vector_ne (π.symm i)
        field_simp [hvn]
    obtain ⟨g, ⟨hg_add, hg_exp⟩, _⟩ := existsUnique_hom_of_periodMap unif₂ unif₁ T hlat hNY_emb hparNY hNX_emb hparNX
    have hg_lin : New.IsLinear (R := 𝓞 (P.E s)) g := by
      have sep := isSeparatingFamily_atGeneric_of_surjective unif₂.surjective
      rw [atGeneric_eq] at sep
      refine ⟨fun a ↦ sep.hom_ext fun z ↦ ?_⟩
      rw [← Category.assoc, ModuleObj.comp_smul, Category.comp_id, ← hactY_all a z, hg_exp,
        ModuleObj.comp_smul, hg_exp, ← hactX_all a]
      congr 1
      funext i
      change (Φ i δ * R₁.periods.vector i / R₂.periods.vector (π.symm i)) *
          (Φ (π (π.symm i)) (a : P.E s) * z (π.symm i)) =
        Φ i (a : P.E s) * ((Φ i δ * R₁.periods.vector i / R₂.periods.vector (π.symm i)) * z (π.symm i))
      rw [π.apply_symm_apply]
      ring
    exact ⟨g, hg_lin, hg_exp⟩
  -- Helper for compositions of `mk_XY` and `mk_YX`
  have comp_XY_YX {δ₁ δ₂ : P.E s} {a : 𝓞 (P.E s)} (hprod : δ₂ * δ₁ = (a : P.E s))
      {f : X ⟶ Y} {g : Y ⟶ X}
      (hf : ∀ z, unif₁.expMap z ≫ f = unif₂.expMap (fun j ↦ (Φ (π j) δ₁ * R₂.periods.vector j / R₁.periods.vector (π j)) * z (π j)))
      (hg : ∀ z, unif₂.expMap z ≫ g = unif₁.expMap (fun i ↦ (Φ i δ₂ * R₁.periods.vector i / R₂.periods.vector (π.symm i)) * z (π.symm i))) :
      f ≫ g = a • 𝟙 X := by
    have sep := isSeparatingFamily_atGeneric_of_surjective unif₁.surjective
    rw [atGeneric_eq] at sep
    apply sep.hom_ext
    intro z
    erw [← Category.assoc, hf, hg, ModuleObj.comp_smul, Category.comp_id]
    erw [← hactX_all a z]
    congr 1
    funext i
    rw [π.apply_symm_apply]
    have h1 := R₁.periods.vector_ne i
    have h2 := R₂.periods.vector_ne (π.symm i)
    rw [← hprod, map_mul]
    field_simp [h1, h2]
  have comp_YX_XY {δ₁ δ₂ : P.E s} {a : 𝓞 (P.E s)} (hprod : δ₂ * δ₁ = (a : P.E s))
      {g : Y ⟶ X} {f : X ⟶ Y}
      (hg : ∀ z, unif₂.expMap z ≫ g = unif₁.expMap (fun i ↦ (Φ i δ₁ * R₁.periods.vector i / R₂.periods.vector (π.symm i)) * z (π.symm i)))
      (hf : ∀ z, unif₁.expMap z ≫ f = unif₂.expMap (fun j ↦ (Φ (π j) δ₂ * R₂.periods.vector j / R₁.periods.vector (π j)) * z (π j))) :
      g ≫ f = a • 𝟙 Y := by
    have sep := isSeparatingFamily_atGeneric_of_surjective unif₂.surjective
    rw [atGeneric_eq] at sep
    apply sep.hom_ext
    intro z
    erw [← Category.assoc, hg, hf, ModuleObj.comp_smul, Category.comp_id]
    erw [← hactY_all a z]
    congr 1
    funext j
    rw [π.symm_apply_apply]
    have h1 := R₁.periods.vector_ne (π j)
    have h2 := R₂.periods.vector_ne j
    rw [← hprod, map_mul]
    field_simp [h1, h2]
  -- Build `f : X ⟶ Y` (multiplier `γ`) and `g : Y ⟶ X` (multiplier `𝔨.absNorm / γ`)
  obtain ⟨f, hf_lin, hf_exp⟩ := mk_XY (γ : P.E s) ht_mem
  have hg_mem : algebraMap (P.E s) (𝔸f (P.E s)) ((𝔨.absNorm : P.E s) / (γ : P.E s)) * (u₂ * u₁⁻¹).val ∈ Ô (P.E s) := by
    rw [mem_Ô]
    intro w
    have hrel : (algebraMap (P.E s) (𝔸f (P.E s)) ((𝔨.absNorm : P.E s) / (γ : P.E s)) * (u₂ * u₁⁻¹).val) * t_id =
        algebraMap (P.E s) (𝔸f (P.E s)) ((𝔨.absNorm : 𝓞 (P.E s)) : P.E s) := by
      dsimp only [t_id]
      have hu : (u₂ * u₁⁻¹).val * (u₁ * u₂⁻¹).val = 1 := by
        change (u₂ * u₁⁻¹ * (u₁ * u₂⁻¹)).val = 1
        simp
      calc (algebraMap _ _ ((𝔨.absNorm : P.E s) / (γ : P.E s)) * (u₂ * u₁⁻¹).val) *
              (algebraMap _ _ (γ : P.E s) * (u₁ * u₂⁻¹).val)
          = algebraMap _ _ ((𝔨.absNorm : P.E s) / (γ : P.E s) * (γ : P.E s)) *
              ((u₂ * u₁⁻¹).val * (u₁ * u₂⁻¹).val) := by rw [map_mul]; ring
        _ = _ := by rw [div_mul_cancel₀ _ hγE_ne, hu, mul_one]; simp
    have hvw := congrArg (fun x : 𝔸f (P.E s) ↦ v (x w)) hrel
    change v ((algebraMap (P.E s) (𝔸f (P.E s)) ((𝔨.absNorm : P.E s) / (γ : P.E s)) * (u₂ * u₁⁻¹).val) w * t_id w) = _ at hvw
    rw [map_mul] at hvw
    have hv_norm : v (algebraMap (P.E s) (𝔸f (P.E s)) ((𝔨.absNorm : 𝓞 (P.E s)) : P.E s) w) ≤
        .exp (-(multiplicity w.asIdeal 𝔨 : ℤ)) := by
      have h1 : w.intValuation (𝔨.absNorm : 𝓞 (P.E s)) ≤ .exp (-(multiplicity w.asIdeal 𝔨 : ℤ)) :=
        (intValuation_le_pow_iff_mem w _ _).2
          ((Ideal.dvd_iff_le.1 (pow_multiplicity_dvd w.asIdeal 𝔨)) (Ideal.absNorm_mem 𝔨))
      rw [v_algebraMap_ringOfIntegers]
      exact h1
    rw [ht_val w] at hvw
    have hpos_exp : (0 : WithZero (Multiplicative ℤ)) < .exp (-(multiplicity w.asIdeal 𝔨 : ℤ)) :=
      WithZero.zero_lt_coe _
    have hmul_le : v ((algebraMap (P.E s) (𝔸f (P.E s)) ((𝔨.absNorm : P.E s) / (γ : P.E s)) * (u₂ * u₁⁻¹).val) w) *
        .exp (-(multiplicity w.asIdeal 𝔨 : ℤ)) ≤ 1 * .exp (-(multiplicity w.asIdeal 𝔨 : ℤ)) := by
      rw [one_mul, hvw]; exact hv_norm
    exact le_of_mul_le_mul_right hmul_le hpos_exp
  obtain ⟨g, hg_lin, hg_exp⟩ := mk_YX ((𝔨.absNorm : P.E s) / (γ : P.E s)) hg_mem
  have hfg : f ≫ g = (𝔨.absNorm : 𝓞 (P.E s)) • 𝟙 X :=
    comp_XY_YX (by rw [div_mul_cancel₀ _ hγE_ne]; simp) hf_exp hg_exp
  have hgf : g ≫ f = (𝔨.absNorm : 𝓞 (P.E s)) • 𝟙 Y :=
    comp_YX_XY (by rw [mul_div_cancel₀ _ hγE_ne]; simp) hg_exp hf_exp
  -- Step 6: Exact `Pic(X)` equality via symmetric Appell-Humbert squaring + `picClass_eq_of_matching_factors`
  have hdX_ne : dX ≠ 0 := by
    intro h0
    obtain ⟨B_NX, χ_NX, θ_NX, C_NX, pos_NX⟩ := unif₁.appell_humbert hNX_emb hparNX
    obtain ⟨χ', θ', ⟨C'⟩⟩ := R₁.weil.thetaCoords_lieForm R₁.calibrated hNX_emb.isLinearSystem hNX_cls
    have hform := (C_NX.riemannForm_eq_of_isFrame C' (LineBundle.IsIsomorphic.refl NX).choose_spec
      unif₁.holomorphicAt unif₁.atGeneric_add_of_mem).1
    obtain ⟨i₀⟩ : Nonempty (P.Φ s) := inferInstance
    have hpos := pos_NX.riemannForm_pos (Pi.single i₀ 1) (by
      intro h; simpa using congrFun h i₀)
    rw [hform, h0, zero_smul] at hpos
    simp at hpos
  have hdY_ne : dY ≠ 0 := by
    intro h0
    obtain ⟨B_NY, χ_NY, θ_NY, C_NY, pos_NY⟩ := unif₂.appell_humbert hNY_emb hparNY
    obtain ⟨χ', θ', ⟨C'⟩⟩ := R₂.weil.thetaCoords_lieForm R₂.calibrated hNY_emb.isLinearSystem hNY_cls
    have hform := (C_NY.riemannForm_eq_of_isFrame C' (LineBundle.IsIsomorphic.refl NY).choose_spec
      unif₂.holomorphicAt unif₂.atGeneric_add_of_mem).1
    obtain ⟨i₀⟩ : Nonempty (P.Φ s) := inferInstance
    have hpos := pos_NY.riemannForm_pos (Pi.single i₀ 1) (by
      intro h; simpa using congrFun h i₀)
    rw [hform, h0, zero_smul] at hpos
    simp at hpos
  obtain ⟨d₁, hd₁⟩ := Nat.exists_eq_succ_of_ne_zero hdX_ne
  obtain ⟨d₂, hd₂⟩ := Nat.exists_eq_succ_of_ne_zero hdY_ne
  rw [hd₁] at hNX_cls
  rw [hd₂] at hNY_cls
  obtain ⟨χ₁, θ₁, ⟨C₁⟩⟩ := R₁.weil.thetaCoords_lieForm R₁.calibrated hNX_emb.isLinearSystem hNX_cls
  obtain ⟨χ₂, θ₂, ⟨C₂⟩⟩ := R₂.weil.thetaCoords_lieForm R₂.calibrated hNY_emb.isLinearSystem hNY_cls
  -- Symmetry of `L_X` and `L_Y` implies `χ₁^2 = 1` and `χ₂^2 = 1`
  have hsym_X : (NX.pull (-𝟙 X).left).picClass = NX.picClass := by
    have hLX_sym : Pic.pull (-𝟙 X).left L_X.picClass = L_X.picClass := by
      let πX : (Over.map (complexBase η₁)).obj X ⟶ S.principal.group :=
        (Over.mapPullbackAdj (complexBase η₁)).counit.app S.principal.group
      have hcomm : (-𝟙 X).left ≫ πX.left = πX.left ≫ (-𝟙 S.principal.group).left := by
        let : ModuleObj ℤ S.principal.group := New.instModuleObjInt
        let hbc := New.Variety.isGroupBaseChange_counit (O := ℤ) (A := S.principal.group) (complexBase η₁)
        have h1 := hbc.pointEquiv.map_neg (𝟙 X)
        change (Over.map (complexBase η₁)).map (-𝟙 X) ≫ πX =
          -((Over.map (complexBase η₁)).map (𝟙 X) ≫ πX) at h1
        rw [CategoryTheory.Functor.map_id, Category.id_comp] at h1
        have hpe' : -πX = πX ≫ (-𝟙 S.principal.group) := by
          simp [AddGrpObj.comp_neg]
        exact congrArg Over.Hom.left (h1.trans hpe')
      change Pic.pull (-𝟙 X).left (Pic.pull πX.left S.principal.line.picClass) =
        Pic.pull πX.left S.principal.line.picClass
      rw [← Pic.pull_comp, hcomm, Pic.pull_comp, Pic.pull_picClass,
        LineBundle.picClass_eq_iff.2 S.principal.symmetric]
    rw [← Pic.pull_picClass, hNX_cls, map_nsmul, hLX_sym]
  have hsym_Y : (NY.pull (-𝟙 Y).left).picClass = NY.picClass := by
    have hLY_sym : Pic.pull (-𝟙 Y).left L_Y.picClass = L_Y.picClass := by
      let πY : (Over.map (complexBase η₂)).obj Y ⟶ S.principal.group :=
        (Over.mapPullbackAdj (complexBase η₂)).counit.app S.principal.group
      have hcomm : (-𝟙 Y).left ≫ πY.left = πY.left ≫ (-𝟙 S.principal.group).left := by
        let : ModuleObj ℤ S.principal.group := New.instModuleObjInt
        let hbc := New.Variety.isGroupBaseChange_counit (O := ℤ) (A := S.principal.group) (complexBase η₂)
        have h1 := hbc.pointEquiv.map_neg (𝟙 Y)
        change (Over.map (complexBase η₂)).map (-𝟙 Y) ≫ πY =
          -((Over.map (complexBase η₂)).map (𝟙 Y) ≫ πY) at h1
        rw [CategoryTheory.Functor.map_id, Category.id_comp] at h1
        have hpe' : -πY = πY ≫ (-𝟙 S.principal.group) := by
          simp [AddGrpObj.comp_neg]
        exact congrArg Over.Hom.left (h1.trans hpe')
      change Pic.pull (-𝟙 Y).left (Pic.pull πY.left S.principal.line.picClass) =
        Pic.pull πY.left S.principal.line.picClass
      rw [← Pic.pull_comp, hcomm, Pic.pull_comp, Pic.pull_picClass,
        LineBundle.picClass_eq_iff.2 S.principal.symmetric]
    rw [← Pic.pull_picClass, hNY_cls, map_nsmul, hLY_sym]
  have hχ₁2 : ∀ l ∈ unif₁.lattice, χ₁ l ^ 2 = 1 :=
    thetaCoords_semichar_sq_eq_one_of_symmetric unif₁ C₁ hsym_X
  have hχ₂2 : ∀ l ∈ unif₂.lattice, χ₂ l ^ 2 = 1 :=
    thetaCoords_semichar_sq_eq_one_of_symmetric unif₂ C₂ hsym_Y
  -- Form the two `HasThetaCoords` on `X` with matching forms and trivial (`= 1`) semicharacters
  let T_γ : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) :=
    ContinuousLinearMap.pi fun j ↦
      (Φ (π j) (γ : P.E s) * R₂.periods.vector j / R₁.periods.vector (π j)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s ↦ ℂ) (π j)
  have hTγ_lat (l : P.Φ s → ℂ) (hl : l ∈ unif₁.lattice) : T_γ l ∈ unif₂.lattice := by
    rw [unif₂.eq_zero_iff, ← hf_exp, (unif₁.eq_zero_iff _).1 hl]
    have : IsAddMonHom f := hf_lin.toIsAddMonHom
    change (0 : ComplexPoint X) ≫ f = 0
    exact AddMonObj.zero_comp f
  let C_lhs := (C₂.pull T_γ (fun z ↦ (congrArg Over.Hom.left (hf_exp z)).symm) hTγ_lat).pow
    (2 * (d₁ + 1) * m_pol)
  obtain ⟨I_rhs, hFin_rhs, M_rhs, χ_rhs, θ_rhs, hcls_rhs, hχrhs2, ⟨C_rhs_base⟩⟩ :=
    cmEndo_finset_thetaCoords_sq_one R₁ C₁ hχ₁2 Finset.univ Finset.univ_nonempty b_pol
  let C_rhs := C_rhs_base.pow (2 * (d₂ + 1))
  -- Check the two `RealComplexForm`s are EQUAL
  have hform_eq :
      (2 * (d₁ + 1) * m_pol) • ((d₂ + 1) • R₂.weil.lieForm).pullForm T_γ =
        (2 * (d₂ + 1)) • ∑ c : Fin (n_pol + 1),
          ((d₁ + 1) • R₁.weil.lieForm).pullForm
            (ContinuousLinearMap.pi fun j ↦
              R₁.lift (Φ j (b_pol c : P.E s)) •
                ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s ↦ ℂ) j) := by
    have hlie₁ (x y : P.Φ s → ℂ) :
        R₁.weil.lieForm x y =
          ∑ i : P.Φ s, (star (x i) * y i) / ((‖R₁.periods.multiplier c₁ i‖ ^ 2 : ℝ) : ℂ) := by
      let := W₁
      change fockForm _ ((R₁.periods.fockCoordinates c₁).symm x)
        ((R₁.periods.fockCoordinates c₁).symm y) = _
      rw [fockForm_apply]
      let e₁ : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy R₁.lift).toPlaceEmbedding) × Unit :=
        (placeEquivOfRingEquiv (P.E s) R₁.lift).trans (Equiv.prodUnique _ Unit).symm
      rw [dotProduct, ← Equiv.sum_comp e₁]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsymm (z : P.Φ s → ℂ) :
          (R₁.periods.fockCoordinates c₁).symm z (e₁ i) = z i / R₁.periods.multiplier c₁ i := by
        have h := congrFun ((R₁.periods.fockCoordinates c₁).apply_symm_apply z) i
        rw [R₁.periods.fockCoordinates_apply] at h
        have hne : R₁.periods.multiplier c₁ i ≠ 0 :=
          mul_ne_zero (mul_ne_zero (R₁.periods.vector_ne i) ((map_ne_zero _).2 ((map_ne_zero _).2 c₁.ne_zero)))
            (scaleIdele_fst_ne_zero _)
        exact (eq_div_iff hne).2 ((mul_comm _ _).trans h)
      rw [Pi.star_apply, hsymm x, hsymm y, star_div₀]
      have hsq : R₁.periods.multiplier c₁ i * star (R₁.periods.multiplier c₁ i) =
          ((‖R₁.periods.multiplier c₁ i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← hsq]; ring
    have hlie₂ (x y : P.Φ s → ℂ) :
        R₂.weil.lieForm x y =
          ∑ j : P.Φ s, (star (x j) * y j) / ((‖R₂.periods.multiplier c₂ j‖ ^ 2 : ℝ) : ℂ) := by
      let := W₂
      change fockForm _ ((R₂.periods.fockCoordinates c₂).symm x)
        ((R₂.periods.fockCoordinates c₂).symm y) = _
      rw [fockForm_apply]
      let e₂ : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy R₂.lift).toPlaceEmbedding) × Unit :=
        (placeEquivOfRingEquiv (P.E s) R₂.lift).trans (Equiv.prodUnique _ Unit).symm
      rw [dotProduct, ← Equiv.sum_comp e₂]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsymm (z : P.Φ s → ℂ) :
          (R₂.periods.fockCoordinates c₂).symm z (e₂ j) = z j / R₂.periods.multiplier c₂ j := by
        have h := congrFun ((R₂.periods.fockCoordinates c₂).apply_symm_apply z) j
        rw [R₂.periods.fockCoordinates_apply] at h
        have hne : R₂.periods.multiplier c₂ j ≠ 0 :=
          mul_ne_zero (mul_ne_zero (R₂.periods.vector_ne j) ((map_ne_zero _).2 ((map_ne_zero _).2 c₂.ne_zero)))
            (scaleIdele_fst_ne_zero _)
        exact (eq_div_iff hne).2 ((mul_comm _ _).trans h)
      rw [Pi.star_apply, hsymm x, hsymm y, star_div₀]
      have hsq : R₂.periods.multiplier c₂ j * star (R₂.periods.multiplier c₂ j) =
          ((‖R₂.periods.multiplier c₂ j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← hsq]; ring
    have hratio (j : P.Φ s) :
        let lam := Φ (π j) (γ : P.E s) * R₂.periods.vector j / R₁.periods.vector (π j)
        ((‖lam‖ ^ 2 : ℝ) : ℂ) / ((‖R₂.periods.multiplier c₂ j‖ ^ 2 : ℝ) : ℂ) =
          Φ (π j) rE / ((‖R₁.periods.multiplier c₁ (π j)‖ ^ 2 : ℝ) : ℂ) := by
      let e₁ := placeEquivOfRingEquiv (P.E s) R₁.lift
      let e₂ := placeEquivOfRingEquiv (P.E s) R₂.lift
      have hs1_sq : ‖((@WeilData.scaleIdele _ _ _ W₁).val.1 (e₁ (π j)))‖ ^ 2 =
          (2 * Real.pi * (Φ (π j) j₁).im)⁻¹ := by
        have heq : (@CMType.toPlaceEmbedding (P.E s) _ (CMType.conjBy R₁.lift)).Φ (e₁ (π j)) j₁ =
            Φ (π j) j₁ := (CMType.conjBy_Phi R₁.lift (π j) j₁).symm.trans (hlift₁ (π j) j₁)
        have him : 0 < (Φ (π j) j₁).im := by
          convert W₁.im_pos (e₁ (π j)) using 2; exact heq.symm
        have hsc := @WeilData.val_scaleIdele_fst _ _ _ W₁ (e₁ (π j))
        rw [hsc]
        change ‖(((√(2 * Real.pi * ((@CMType.toPlaceEmbedding (P.E s) _ (CMType.conjBy R₁.lift)).Φ
          (e₁ (π j)) j₁).im)) : ℂ)⁻¹)‖ ^ 2 = _
        rw [heq, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (Φ (π j) j₁).im)]
      have hs2_sq : ‖((@WeilData.scaleIdele _ _ _ W₂).val.1 (e₂ j))‖ ^ 2 =
          (2 * Real.pi * (Φ (π j) j₂).im)⁻¹ := by
        have heq : (@CMType.toPlaceEmbedding (P.E s) _ (CMType.conjBy R₂.lift)).Φ (e₂ j) j₂ =
            Φ (π j) j₂ := (CMType.conjBy_Phi R₂.lift j j₂).symm.trans (hlift₂ j j₂)
        have him : 0 < (Φ (π j) j₂).im := by
          convert W₂.im_pos (e₂ j) using 2; exact heq.symm
        have hsc := @WeilData.val_scaleIdele_fst _ _ _ W₂ (e₂ j)
        rw [hsc]
        change ‖(((√(2 * Real.pi * ((@CMType.toPlaceEmbedding (P.E s) _ (CMType.conjBy R₂.lift)).Φ
          (e₂ j) j₂).im)) : ℂ)⁻¹)‖ ^ 2 = _
        rw [heq, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (Φ (π j) j₂).im)]
      have hm1 : ‖R₁.periods.multiplier c₁ (π j)‖ ^ 2 =
          ‖R₁.periods.vector (π j)‖ ^ 2 * ‖Φ (π j) (c₁ : P.E s)‖ ^ 2 * (2 * Real.pi * (Φ (π j) j₁).im)⁻¹ := by
        let := W₁
        dsimp only [MarkedPrincipalCMStage.Periods.multiplier]
        rw [hlift₁, norm_mul, norm_mul, mul_pow, mul_pow, hs1_sq]
      have hm2 : ‖R₂.periods.multiplier c₂ j‖ ^ 2 =
          ‖R₂.periods.vector j‖ ^ 2 * ‖Φ (π j) (c₂ : P.E s)‖ ^ 2 * (2 * Real.pi * (Φ (π j) j₂).im)⁻¹ := by
        let := W₂
        dsimp only [MarkedPrincipalCMStage.Periods.multiplier]
        rw [hlift₂, norm_mul, norm_mul, mul_pow, mul_pow, hs2_sq]
      have hrE_real : Φ (π j) rE =
          ((‖Φ (π j) (γ : P.E s)‖ ^ 2 * ‖Φ (π j) (c₁ : P.E s)‖ ^ 2 / ‖Φ (π j) (c₂ : P.E s)‖ ^ 2 *
            ((Φ (π j) j₂).im / (Φ (π j) j₁).im) : ℝ) : ℂ) := by
        have hre1 : (Φ (π j) j₁).re = 0 := by
          have hc := map_star_complex (Φ (π j)) j₁
          have hs1 : star j₁ = -j₁ := W₁.star_j
          rw [hs1, map_neg, Complex.star_def] at hc
          have := congrArg Complex.re hc; simp only [Complex.conj_re, Complex.neg_re] at this; linarith
        have hre2 : (Φ (π j) j₂).re = 0 := by
          have hc := map_star_complex (Φ (π j)) j₂
          have hs2 : star j₂ = -j₂ := W₂.star_j
          rw [hs2, map_neg, Complex.star_def] at hc
          have := congrArg Complex.re hc; simp only [Complex.conj_re, Complex.neg_re] at this; linarith
        have hj_div : Φ (π j) (j₂ / j₁) = (((Φ (π j) j₂).im / (Φ (π j) j₁).im : ℝ) : ℂ) := by
          have h1 : Φ (π j) j₁ = ((Φ (π j) j₁).im : ℂ) * Complex.I := by
            conv_lhs => rw [← Complex.re_add_im (Φ (π j) j₁)]
            rw [hre1, Complex.ofReal_zero, zero_add]
          have h2 : Φ (π j) j₂ = ((Φ (π j) j₂).im : ℂ) * Complex.I := by
            conv_lhs => rw [← Complex.re_add_im (Φ (π j) j₂)]
            rw [hre2, Complex.ofReal_zero, zero_add]
          conv_lhs => rw [map_div₀, h1, h2, mul_div_mul_right _ _ Complex.I_ne_zero]
          rw [Complex.ofReal_div]
        have hmul_star (x : P.E s) : Φ (π j) (x * star x) = ((‖Φ (π j) x‖ ^ 2 : ℝ) : ℂ) := by
          rw [map_mul, map_star_complex, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        change Φ (π j) (r : P.E s) = _
        rw [hr_eq, map_mul, map_div₀, map_mul, hmul_star, hmul_star, hmul_star, hj_div]
        push_cast; rfl
      dsimp only
      rw [hrE_real]
      norm_cast
      rw [hm1, hm2, norm_div, norm_mul, div_pow, mul_pow]
      have hv1 : ‖R₁.periods.vector (π j)‖ ≠ 0 := norm_ne_zero_iff.2 (R₁.periods.vector_ne _)
      have hv2 : ‖R₂.periods.vector j‖ ≠ 0 := norm_ne_zero_iff.2 (R₂.periods.vector_ne _)
      have hc1n : ‖Φ (π j) (c₁ : P.E s)‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero _).2 c₁.ne_zero)
      have hc2n : ‖Φ (π j) (c₂ : P.E s)‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero _).2 c₂.ne_zero)
      have him1 : (Φ (π j) j₁).im ≠ 0 := by
        have h : 0 < (Φ (π j) j₁).im := by
          convert W₁.im_pos (e₁ (π j)) using 2
          exact ((CMType.conjBy_Phi R₁.lift (π j) j₁).symm.trans (hlift₁ (π j) j₁)).symm
        exact h.ne'
      have him2 : (Φ (π j) j₂).im ≠ 0 := by
        have h : 0 < (Φ (π j) j₂).im := by
          convert W₂.im_pos (e₂ j) using 2
          exact ((CMType.conjBy_Phi R₂.lift j j₂).symm.trans (hlift₂ j j₂)).symm
        exact h.ne'
      field_simp [hv1, hv2, hc1n, hc2n, him1, him2, Real.pi_ne_zero]
    ext x y
    simp only [_root_.smul_apply, FunLike.coe_sum, Finset.sum_apply,
      pullForm_apply_apply, nsmul_eq_mul]
    rw [hlie₂]
    simp_rw [hlie₁, ContinuousLinearMap.pi_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, hlift₁]
    -- Reindex RHS sum by `i = π j`
    have hL_sum :
        ∑ j : P.Φ s, (star (T_γ x j) * T_γ y j) / ((‖R₂.periods.multiplier c₂ j‖ ^ 2 : ℝ) : ℂ) =
          ∑ i : P.Φ s, Φ i rE * (star (x i) * y i) / ((‖R₁.periods.multiplier c₁ i‖ ^ 2 : ℝ) : ℂ) := by
      conv_rhs => rw [← Equiv.sum_comp π]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hT (z : P.Φ s → ℂ) : T_γ z j =
          (Φ (π j) (γ : P.E s) * R₂.periods.vector j / R₁.periods.vector (π j)) * z (π j) := rfl
      rw [hT x, hT y, star_mul]
      have hsq : (Φ (π j) (γ : P.E s) * R₂.periods.vector j / R₁.periods.vector (π j)) *
          star (Φ (π j) (γ : P.E s) * R₂.periods.vector j / R₁.periods.vector (π j)) =
          ((‖Φ (π j) (γ : P.E s) * R₂.periods.vector j / R₁.periods.vector (π j)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc star (x (π j)) * star (Φ (π j) (γ : P.E s) * R₂.periods.vector j / R₁.periods.vector (π j)) *
            ((Φ (π j) (γ : P.E s) * R₂.periods.vector j / R₁.periods.vector (π j)) * y (π j)) /
            ((‖R₂.periods.multiplier c₂ j‖ ^ 2 : ℝ) : ℂ)
          = (((‖Φ (π j) (γ : P.E s) * R₂.periods.vector j / R₁.periods.vector (π j)‖ ^ 2 : ℝ) : ℂ) /
              ((‖R₂.periods.multiplier c₂ j‖ ^ 2 : ℝ) : ℂ)) * (star (x (π j)) * y (π j)) := by
              rw [← hsq]; ring
        _ = (Φ (π j) rE / ((‖R₁.periods.multiplier c₁ (π j)‖ ^ 2 : ℝ) : ℂ)) * (star (x (π j)) * y (π j)) := by
              rw [hratio j]
        _ = _ := by ring
    rw [hL_sum]
    have hR_sum : ∀ i : P.Φ s,
        ∑ c : Fin (n_pol + 1),
          (star (Φ i (b_pol c : P.E s) * x i) * (Φ i (b_pol c : P.E s) * y i)) /
            ((‖R₁.periods.multiplier c₁ i‖ ^ 2 : ℝ) : ℂ) =
          (m_pol : ℂ) * (Φ i rE * (star (x i) * y i) / ((‖R₁.periods.multiplier c₁ i‖ ^ 2 : ℝ) : ℂ)) := by
      intro i
      have hpol_i := congrArg (Φ i) hb_pol
      rw [map_mul, map_natCast, map_sum] at hpol_i
      simp_rw [map_mul, map_star_complex] at hpol_i
      have h1 : ∑ c : Fin (n_pol + 1),
          (star (Φ i (b_pol c : P.E s) * x i) * (Φ i (b_pol c : P.E s) * y i)) /
            ((‖R₁.periods.multiplier c₁ i‖ ^ 2 : ℝ) : ℂ) =
          (∑ c : Fin (n_pol + 1), Φ i (b_pol c : P.E s) * star (Φ i (b_pol c : P.E s))) *
            (star (x i) * y i / ((‖R₁.periods.multiplier c₁ i‖ ^ 2 : ℝ) : ℂ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [star_mul']; ring
      rw [h1, ← hpol_i]; ring
    have hR_all :
        ∑ c : Fin (n_pol + 1),
            ((d₁ + 1 : ℂ) * ∑ i : P.Φ s,
              (star (Φ i (b_pol c : P.E s) * x i) * (Φ i (b_pol c : P.E s) * y i)) /
                ((‖R₁.periods.multiplier c₁ i‖ ^ 2 : ℝ) : ℂ)) =
          (d₁ + 1 : ℂ) * ((m_pol : ℂ) * ∑ i : P.Φ s,
            Φ i rE * (star (x i) * y i) / ((‖R₁.periods.multiplier c₁ i‖ ^ 2 : ℝ) : ℂ)) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [hR_sum, ← Finset.mul_sum]
    push_cast at hR_all ⊢
    rw [hR_all]
    ring
  -- Both `C_lhs` and `C_rhs` have semicharacter `1` on `unif₁.lattice`!
  have hχ_same : ∀ l ∈ unif₁.lattice,
      (χ_rhs ^ (2 * (d₂ + 1))) l = ((fun z ↦ χ₂ (T_γ z)) ^ (2 * (d₁ + 1) * m_pol)) l := by
    intro l hl
    simp only [Pi.pow_apply]
    have h1 : χ_rhs l ^ (2 * (d₂ + 1)) = 1 := by rw [pow_mul, hχrhs2 l hl, one_pow]
    have h2 : χ₂ (T_γ l) ^ (2 * (d₁ + 1) * m_pol) = 1 := by
      rw [mul_assoc, pow_mul, hχ₂2 _ (hTγ_lat l hl), one_pow]
    rw [h1, h2]
  have hpic_eq : ((NY.pull f.left).pow (2 * (d₁ + 1) * m_pol)).picClass =
      (M_rhs.pow (2 * (d₂ + 1))).picClass := by
    have C_lhs' := hform_eq ▸ C_lhs
    exact picClass_eq_of_matching_factors unif₁ hNX_emb hparNX C_lhs' C_rhs hχ_same
  -- Rewrite `hpic_eq` into `M_mult • Pic.pull f.left L_Y.picClass = ∑ c, Pic.pull (b c • 𝟙 X).left L_X.picClass`
  let K_rep : ℕ := 2 * (d₁ + 1) * (d₂ + 1)
  let M_mult : ℕ := K_rep * m_pol
  have hK_pos : 0 < K_rep := by positivity
  have hM_ne : M_mult ≠ 0 := mul_ne_zero hK_pos.ne' hm_pol_ne
  let e_idx : Fin K_rep × Fin (n_pol + 1) ≃ Fin (K_rep * (n_pol + 1)) := finProdFinEquiv
  have hcard_pos : 0 < K_rep * (n_pol + 1) := Nat.mul_pos hK_pos (Nat.succ_pos _)
  obtain ⟨N_tot, hN_tot⟩ := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
  let e_fin : Fin K_rep × Fin (n_pol + 1) ≃ Fin (N_tot + 1) :=
    e_idx.trans (finCongr hN_tot)
  let b_tot : Fin (N_tot + 1) → 𝓞 (P.E s) := fun k ↦ b_pol (e_fin.symm k).2
  have hb_tot_eq : (M_mult : P.E s) * (r : P.E s) =
      ∑ c : Fin (N_tot + 1), (b_tot c : P.E s) * star (b_tot c : P.E s) := by
    rw [← Equiv.sum_comp e_fin, Fintype.sum_prod_type]
    simp only [b_tot, Equiv.symm_apply_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← hb_pol]
    change ((K_rep * m_pol : ℕ) : P.E s) * rE = (K_rep : P.E s) * ((m_pol : P.E s) * rE)
    push_cast; ring
  have hpic_final : M_mult • Pic.pull f.left L_Y.picClass =
      ∑ c : Fin (N_tot + 1), Pic.pull (b_tot c • 𝟙 X).left L_X.picClass := by
    have hcls_rhs' : M_rhs.picClass =
        ∑ c : Fin (n_pol + 1), (d₁ + 1) • Pic.pull (b_pol c • 𝟙 X).left L_X.picClass := by
      rw [hcls_rhs]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← map_nsmul]
      congr 1
    rw [LineBundle.picClass_pow, LineBundle.picClass_pow, ← Pic.pull_picClass, hNY_cls, map_nsmul] at hpic_eq
    rw [hcls_rhs'] at hpic_eq
    have hsum_smul : (2 * (d₂ + 1)) • ∑ c : Fin (n_pol + 1), (d₁ + 1) • Pic.pull (b_pol c • 𝟙 X).left L_X.picClass =
        ∑ c : Fin (n_pol + 1), (2 * (d₂ + 1)) • (d₁ + 1) • Pic.pull (b_pol c • 𝟙 X).left L_X.picClass := by
      exact map_sum (nsmulAddMonoidHom (2 * (d₂ + 1))) _ _
    erw [hsum_smul] at hpic_eq
    simp only [smul_smul] at hpic_eq
    have hL : 2 * (d₁ + 1) * m_pol * (d₂ + 1) = M_mult := by dsimp only [M_mult, K_rep]; ring
    have hR : 2 * (d₂ + 1) * (d₁ + 1) = K_rep := by dsimp only [K_rep]; ring
    rw [hL] at hpic_eq
    simp_rw [hR] at hpic_eq
    rw [hpic_eq, ← Equiv.sum_comp e_fin, Fintype.sum_prod_type]
    dsimp only [b_tot]
    simp_rw [Equiv.symm_apply_apply]
    rw [Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  -- Step 7: Prime-to-`p` complementary isogenies for every prime `p`
  refine ⟨𝔨, r, M_mult, N_tot, b_tot, f, hf_lin, g, hg_lin, h𝔨_ne, hr_span, hM_ne, hb_tot_eq,
    hfg, hgf, hpic_final, fun p hp ↦ ?_⟩
  obtain ⟨𝔮, α, hcop, hα_ne, h𝔨𝔮⟩ := exists_coprime_mul_eq_span_singleton h𝔨_ne p
  have hαE_ne : (α : P.E s) ≠ 0 := (map_ne_zero_iff _ RingOfIntegers.coe_injective).2 hα_ne
  let δ : P.E s := (α : P.E s) / (γ : P.E s)
  have hδ_ne : δ ≠ 0 := div_ne_zero hαE_ne hγE_ne
  have hδ_val (w : HeightOneSpectrum (𝓞 (P.E s))) :
      v ((algebraMap (P.E s) (𝔸f (P.E s)) δ * (u₂ * u₁⁻¹).val) w) =
        .exp (-(multiplicity w.asIdeal 𝔮 : ℤ)) := by
    have hrel : (algebraMap (P.E s) (𝔸f (P.E s)) δ * (u₂ * u₁⁻¹).val) * t_id =
        algebraMap (P.E s) (𝔸f (P.E s)) (α : P.E s) := by
      dsimp only [t_id, δ]
      have hu : (u₂ * u₁⁻¹).val * (u₁ * u₂⁻¹).val = 1 := by
        change (u₂ * u₁⁻¹ * (u₁ * u₂⁻¹)).val = 1; simp
      calc (algebraMap _ _ ((α : P.E s) / (γ : P.E s)) * (u₂ * u₁⁻¹).val) *
              (algebraMap _ _ (γ : P.E s) * (u₁ * u₂⁻¹).val)
          = algebraMap _ _ ((α : P.E s) / (γ : P.E s) * (γ : P.E s)) *
              ((u₂ * u₁⁻¹).val * (u₁ * u₂⁻¹).val) := by rw [map_mul]; ring
        _ = _ := by rw [div_mul_cancel₀ _ hγE_ne, hu, mul_one]
    have hvw := congrArg (fun x : 𝔸f (P.E s) ↦ v (x w)) hrel
    change v ((algebraMap (P.E s) (𝔸f (P.E s)) δ * (u₂ * u₁⁻¹).val) w * t_id w) = _ at hvw
    rw [map_mul, ht_val w, v_algebraMap_ringOfIntegers, w.intValuation_eq_exp_neg_multiplicity hα_ne] at hvw
    have h𝔮_ne : 𝔮 ≠ ⊥ := by
      rintro rfl; rw [Ideal.mul_bot] at h𝔨𝔮
      exact hα_ne (Ideal.span_singleton_eq_bot.1 h𝔨𝔮.symm)
    have hprime : Prime w.asIdeal := Ideal.prime_of_isPrime w.ne_bot w.isPrime
    have hcount : multiplicity w.asIdeal (Ideal.span {α}) =
        multiplicity w.asIdeal 𝔨 + multiplicity w.asIdeal 𝔮 := by
      rw [← h𝔨𝔮, multiplicity_mul hprime (FiniteMultiplicity.of_prime_left hprime (mul_ne_zero h𝔨_ne h𝔮_ne))]
    rw [hcount] at hvw
    have hexp_ne : (.exp (-(multiplicity w.asIdeal 𝔨 : ℤ)) : WithZero (Multiplicative ℤ)) ≠ 0 :=
      WithZero.coe_ne_zero
    apply mul_right_cancel₀ hexp_ne
    rw [hvw, ← WithZero.exp_add]
    congr 1; push_cast; ring
  have hδ_mem : algebraMap (P.E s) (𝔸f (P.E s)) δ * (u₂ * u₁⁻¹).val ∈ Ô (P.E s) := by
    rw [mem_Ô]
    intro w
    rw [hδ_val w]
    exact WithZero.coe_le_coe.2 (Multiplicative.ofAdd_le.2 (by omega))
  let δ' : P.E s := (𝔮.absNorm : P.E s) / δ
  have hδ'_mem : algebraMap (P.E s) (𝔸f (P.E s)) δ' * (u₁ * u₂⁻¹).val ∈ Ô (P.E s) := by
    rw [mem_Ô]
    intro w
    have hrel : (algebraMap (P.E s) (𝔸f (P.E s)) δ' * (u₁ * u₂⁻¹).val) *
        (algebraMap (P.E s) (𝔸f (P.E s)) δ * (u₂ * u₁⁻¹).val) =
        algebraMap (P.E s) (𝔸f (P.E s)) ((𝔮.absNorm : 𝓞 (P.E s)) : P.E s) := by
      dsimp only [δ']
      have hu : (u₁ * u₂⁻¹).val * (u₂ * u₁⁻¹).val = 1 := by
        change (u₁ * u₂⁻¹ * (u₂ * u₁⁻¹)).val = 1; simp
      calc (algebraMap _ _ ((𝔮.absNorm : P.E s) / δ) * (u₁ * u₂⁻¹).val) *
              (algebraMap _ _ δ * (u₂ * u₁⁻¹).val)
          = algebraMap _ _ ((𝔮.absNorm : P.E s) / δ * δ) *
              ((u₁ * u₂⁻¹).val * (u₂ * u₁⁻¹).val) := by rw [map_mul]; ring
        _ = _ := by rw [div_mul_cancel₀ _ hδ_ne, hu, mul_one]; simp
    have hvw := congrArg (fun x : 𝔸f (P.E s) ↦ v (x w)) hrel
    change v ((algebraMap (P.E s) (𝔸f (P.E s)) δ' * (u₁ * u₂⁻¹).val) w *
      (algebraMap (P.E s) (𝔸f (P.E s)) δ * (u₂ * u₁⁻¹).val) w) = _ at hvw
    rw [map_mul, hδ_val w] at hvw
    have hv_norm : v (algebraMap (P.E s) (𝔸f (P.E s)) ((𝔮.absNorm : 𝓞 (P.E s)) : P.E s) w) ≤
        .exp (-(multiplicity w.asIdeal 𝔮 : ℤ)) := by
      have h1 : w.intValuation (𝔮.absNorm : 𝓞 (P.E s)) ≤ .exp (-(multiplicity w.asIdeal 𝔮 : ℤ)) :=
        (intValuation_le_pow_iff_mem w _ _).2
          ((Ideal.dvd_iff_le.1 (pow_multiplicity_dvd w.asIdeal 𝔮)) (Ideal.absNorm_mem 𝔮))
      rw [v_algebraMap_ringOfIntegers]
      exact h1
    have hpos_exp : (0 : WithZero (Multiplicative ℤ)) < .exp (-(multiplicity w.asIdeal 𝔮 : ℤ)) :=
      WithZero.zero_lt_coe _
    have hmul_le : v ((algebraMap (P.E s) (𝔸f (P.E s)) δ' * (u₁ * u₂⁻¹).val) w) *
        .exp (-(multiplicity w.asIdeal 𝔮 : ℤ)) ≤ 1 * .exp (-(multiplicity w.asIdeal 𝔮 : ℤ)) := by
      rw [one_mul, hvw]; exact hv_norm
    exact le_of_mul_le_mul_right hmul_le hpos_exp
  obtain ⟨ψ, hψ_lin, hψ_exp⟩ := mk_YX δ hδ_mem
  obtain ⟨ψ', hψ'_lin, hψ'_exp⟩ := mk_XY δ' hδ'_mem
  refine ⟨𝔮, α, ψ, hψ_lin, ψ', hψ'_lin, hcop, hα_ne, h𝔨𝔮,
    comp_XY_YX (by dsimp only [δ]; exact div_mul_cancel₀ _ hγE_ne) hf_exp hψ_exp,
    comp_YX_XY (by dsimp only [δ']; rw [div_mul_cancel₀ _ hδ_ne]; simp) hψ_exp hψ'_exp⟩

end ComplexCMIsogeny

/-! ## §3. Spreading Out & Specialization of the CM-Polarized Isogeny System to a Normal Number Field -/

section NumberFieldDescent

open Limits

/-- On a compact scheme, every line bundle admits a `Fintype`-indexed restriction with the
identical class in `Pic X`. -/
private lemma exists_fintype_lineBundle_picClass_eq {X : Scheme.{0}} [CompactSpace X] {ι : Type}
    (L : LineBundle X ι) :
    ∃ (κ : Type) (_ : Fintype κ) (L' : LineBundle X κ), L'.picClass = L.picClass := by
  have hcov_set : (Set.univ : Set X) ⊆ ⋃ i : ι, (L.opens i : Set X) := by
    intro x _
    have hmem : x ∈ (⨆ i : ι, L.opens i : X.Opens) := by rw [L.cover]; trivial
    exact TopologicalSpace.Opens.mem_iSup.1 hmem |> fun ⟨i, hi⟩ ↦ Set.mem_iUnion.2 ⟨i, hi⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ (L.opens i : Set X))
    (fun i ↦ (L.opens i).isOpen) hcov_set
  let L' : LineBundle X s :=
    { opens := fun i ↦ L.opens i.1
      transition := fun i j ↦ L.transition i.1 j.1
      cover := by
        rw [eq_top_iff]
        intro x _
        obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨i, hi⟩, hx⟩
      regular := fun i j ↦ L.regular i.1 j.1
      transition_self := fun i ↦ L.transition_self i.1
      transition_trans := fun i j k ↦ L.transition_trans i.1 j.1 k.1 }
  refine ⟨s, inferInstance, L', LineBundle.picClass_eq_iff.2 ⟨fun p ↦ L.transition p.1.1 p.2, ?_⟩⟩
  refine ⟨⟨fun p ↦ L.regular p.1.1 p.2, fun p q A t hp hq ↦ ?_⟩, fun p A t hp ↦ ?_⟩
  · obtain ⟨hp1, hp2⟩ := landsIn_inf.1 hp
    obtain ⟨hq1, hq2⟩ := landsIn_inf.1 hq
    change L.transition p.1.1 p.2 A t =
      (L.transition p.1.1 q.1.1 A t * L.transition q.2 p.2 A t) * L.transition q.1.1 q.2 A t
    rw [mul_assoc, mul_comm (L.transition q.2 p.2 A t), L.transition_trans q.1.1 q.2 p.2 A t hq1 hq2 hp2,
      L.transition_trans p.1.1 q.1.1 p.2 A t hp1 hq1 hp2]
  · obtain ⟨hp1, hp2⟩ := landsIn_inf.1 hp
    exact ⟨⟨L.transition p.1.1 p.2 A t, L.transition p.2 p.1.1 A t,
      (L.transition_trans p.1.1 p.2 p.1.1 A t hp1 hp2 hp1).trans (L.transition_self p.1.1 A t hp1),
      (L.transition_trans p.2 p.1.1 p.2 A t hp2 hp1 hp2).trans (L.transition_self p.2 A t hp2)⟩, rfl⟩

/-- Finite tensor product of a `Fin (n + 1)`-indexed family of `Fintype`-indexed line bundles. -/
private lemma exists_finProd_lineBundle {X : Scheme.{0}} {κ : Type} [Fintype κ]
    {n : ℕ} (M : Fin (n + 1) → LineBundle X κ) :
    ∃ (I : Type) (_ : Fintype I) (N : LineBundle X I),
      N.picClass = ∑ c : Fin (n + 1), (M c).picClass ∧
      ∀ {Y : Scheme.{0}} (p : Y ⟶ X),
        (N.pull p).picClass = ∑ c : Fin (n + 1), ((M c).pull p).picClass := by
  induction n with
  | zero =>
    refine ⟨κ, inferInstance, M 0, ?_, fun p ↦ ?_⟩
    · simp
    · simp [← Pic.pull_picClass]
  | succ n ih =>
    obtain ⟨I', hFin', N', hcls', hpull'⟩ := ih (fun c : Fin (n + 1) ↦ M c.castSucc)
    refine ⟨I' × κ, inferInstance, N'.mul (M (Fin.last (n + 1))), ?_, fun p ↦ ?_⟩
    · rw [LineBundle.picClass_mul, hcls']
      exact (Fin.sum_univ_castSucc (fun c ↦ (M c).picClass)).symm
    · rw [← Pic.pull_picClass, LineBundle.picClass_mul, map_add, Pic.pull_picClass,
        Pic.pull_picClass, hpull' p]
      exact (Fin.sum_univ_castSucc (fun c ↦ ((M c).pull p).picClass)).symm

/-- Scheme-theoretic dominance transports an order-scalar composition `f ≫ g = c • 𝟙` from a
complex fibre to an integral-domain spread. -/
private lemma composite_smul_of_dominant {S T : Scheme.{0}} {b : T ⟶ S}
    [IsSchemeTheoreticallyDominant b] [QuasiCompact b]
    {O : Type} [Ring O] {A B : Over S} [IsAbelianScheme A] [ModuleObj O A]
    [IsAbelianScheme B] [ModuleObj O B]
    {X Y : Over T} [AddObj X] [ModuleObj O X] [AddObj Y] [ModuleObj O Y]
    {u : (Over.map b).obj X ⟶ A} {v : (Over.map b).obj Y ⟶ B}
    (hu : IsGroupBaseChange (R := O) b u) {f : X ⟶ Y} {g : Y ⟶ X} {a : A ⟶ B} {d : B ⟶ A}
    (ef : u ≫ a = (Over.map b).map f ≫ v) (eg : v ≫ d = (Over.map b).map g ≫ u)
    {c : O} (eqn : f ≫ g = c • 𝟙 X) : a ≫ d = c • 𝟙 A := by
  have : IsSchemeTheoreticallyDominant u.left := .of_isPullback hu.isPullback.flip
  have hsm : u ≫ (c • 𝟙 A) = (Over.map b).map (c • 𝟙 X) ≫ u := by
    have h1 := hu.pointEquiv.map_smul c (𝟙 X)
    change (Over.map b).map (c • 𝟙 X) ≫ u = c • ((Over.map b).map (𝟙 X) ≫ u) at h1
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at h1
    rw [h1, ModuleObj.comp_smul, Category.comp_id]
  have eq : u ≫ a ≫ d = u ≫ (c • 𝟙 A) := by
    rw [← Category.assoc, ef, Category.assoc, eg, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      eqn, ← hsm]
  exact Over.OverMorphism.ext (ModelDescent.hom_ext_of_dominant A.hom
    ((a ≫ d).w.trans (c • 𝟙 A).w.symm) u.left (congrArg CommaMorphism.left eq))

/-- Helper: spread a single `𝓞 E`-linear morphism between two base-changed abelian schemes over
`Spec D` and `Spec T` to a finite set of complex coefficients. -/
private lemma spread_linear_hom {D T C O : Type} [CommRing D] [CommRing T] [CommRing C] [Ring O]
    {a : D →+* C} {b : T →+* C}
    {A : Over (Spec (.of D))} [IsAbelianScheme A] [ModuleObj O A]
    {B : Over (Spec (.of T))} [IsAbelianScheme B] [ModuleObj O B]
    {X Y : Over (Spec (.of C))} [AddObj X] [ModuleObj O X] [AddObj Y] [ModuleObj O Y]
    {p : (Over.map (specMap a)).obj X ⟶ A} {q : (Over.map (specMap b)).obj Y ⟶ B}
    (hp : IsGroupBaseChange (R := O) _ p) (f : X ⟶ Y) [IsLinear (R := O) f] :
    ∃ s : Finset C, ∀ (R : Type) [CommRing R] (i : R →+* C) (α : D →+* R) (β : T →+* R),
      Function.Injective i → i.comp α = a → i.comp β = b → (∀ x ∈ s, x ∈ i.range) →
      let H := (Over.pullback (specMap α)).obj A
      let J := (Over.pullback (specMap β)).obj B
      ∀ (u : (Over.map (specMap i)).obj X ⟶ H) (v : (Over.map (specMap i)).obj Y ⟶ J),
        IsGroupBaseChange (R := O) _ u → IsGroupBaseChange (R := O) _ v →
        u.left ≫ pullback.fst A.hom (specMap α) = p.left →
        v.left ≫ pullback.fst B.hom (specMap β) = q.left →
        ∃ g : H ⟶ J, IsLinear (R := O) g ∧ u ≫ g = (Over.map (specMap i)).map f ≫ v := by
  obtain ⟨s, hs⟩ := ModelDescent.comparison_map A B X p.left (f.left ≫ q.left) hp.isPullback
    (by rw [Category.assoc, q.w]; exact Over.w_assoc f _)
  refine ⟨s, fun R _ i α β inj ha hb hmem u v hu hv up vp ↦ ?_⟩
  obtain ⟨g, eqn⟩ := hs R i α β inj ha hb hmem _ _ _ _ u.left (f.left ≫ v.left)
    (.of_hasPullback _ _) (.of_hasPullback _ _) up (by rw [Category.assoc, vp]) u.w
    (by rw [Category.assoc, v.w]; exact Over.w_assoc f _)
  have : IsSchemeTheoreticallyDominant (specMap i) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ inj
  have eqw : u ≫ g = (Over.map (specMap i)).map f ≫ v := Over.OverMorphism.ext eqn
  exact ⟨g, ModelDescent.isLinear_of_fibre_map hu hv f g eqw, eqw⟩

private lemma pull_smul_lineBundle_picClass_eq {S₀ T₀ U₀ : Scheme.{0}}
    {A : Over S₀} [AddObj A] {O : Type} [Ring O] [ModuleObj O A]
    {X : Over T₀} [AddObj X] [ModuleObj O X]
    {Y : Over U₀} [AddObj Y] [ModuleObj O Y]
    {b : T₀ ⟶ U₀}
    {u : (Over.map b).obj X ⟶ Y} (hu : IsGroupBaseChange (R := O) b u)
    {p : Y.left ⟶ A.left} {q : X.left ⟶ A.left} (hup : u.left ≫ p = q)
    {ι κ : Type} {L : LineBundle A.left ι} {L' : LineBundle A.left κ} (hL : L'.picClass = L.picClass)
    (a : O) :
    (((L'.pull p).pull (a • 𝟙 Y).left).pull u.left).picClass =
      Pic.pull (a • 𝟙 X).left (L.pull q).picClass := by
  have hcomm : (a • 𝟙 X).left ≫ u.left = u.left ≫ (a • 𝟙 Y).left := by
    have h1 := hu.pointEquiv.map_smul a (𝟙 X)
    change (Over.map b).map (a • 𝟙 X) ≫ u = a • ((Over.map b).map (𝟙 X) ≫ u) at h1
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at h1
    have h2 : a • u = u ≫ (a • 𝟙 Y) := by rw [ModuleObj.comp_smul, Category.comp_id]
    exact congrArg Over.Hom.left (h1.trans h2)
  simp only [← Pic.pull_picClass, ← Pic.pull_comp, hL]
  rw [← Category.assoc, ← hcomm, Category.assoc, hup]

private lemma pull_hom_pow_lineBundle_picClass_eq {S₀ T₀ U₀ : Scheme.{0}}
    {A : Over S₀} {X Y : Over T₀} {X₁ Y₁ : Over U₀}
    {f : X ⟶ Y} {f₁ : X₁ ⟶ Y₁}
    {u : X.left ⟶ X₁.left} {v : Y.left ⟶ Y₁.left} (huf : u ≫ f₁.left = f.left ≫ v)
    {p : Y₁.left ⟶ A.left} {q : Y.left ⟶ A.left} (hvp : v ≫ p = q)
    {ι κ : Type} {L : LineBundle A.left ι} {L' : LineBundle A.left κ} (hL : L'.picClass = L.picClass)
    (M : ℕ) :
    ((((L'.pull p).pull f₁.left).pow M).pull u).picClass =
      M • Pic.pull f.left (L.pull q).picClass := by
  simp only [← Pic.pull_picClass, LineBundle.picClass_pow, map_nsmul, ← Pic.pull_comp, hL]
  rw [← Category.assoc, huf, Category.assoc, hvp]

private lemma pull_linear_hom_of_baseChange {S T : Scheme.{0}} {b : S ⟶ T} {O : Type} [Ring O]
    {H A : Over T} [AddObj H] [ModuleObj O H] [AddObj A] [ModuleObj O A]
    {G Y : Over S} [AddObj G] [ModuleObj O G] [AddObj Y] [ModuleObj O Y]
    {u : (Over.map b).obj G ⟶ H} {v : (Over.map b).obj Y ⟶ A}
    (hu : IsGroupBaseChange (R := O) b u) (hv : IsGroupBaseChange (R := O) b v)
    (h : H ⟶ A) [IsLinear (R := O) h] :
    ∃ (hL : G ⟶ Y), IsLinear (R := O) hL ∧ u ≫ h = (Over.map b).map hL ≫ v := by
  obtain ⟨hL, hhL, hlin, _⟩ := hu.exists_hom_baseChange hv (𝟙 _) h
  refine ⟨hL, hlin, ?_⟩
  have h0 := hhL (𝟙 G)
  change (Over.map b).map hL ≫ v = ((Over.map b).map (𝟙 G) ≫ u) ≫ h at h0
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h0
  exact h0.symm

private lemma pull_comp_smul_of_baseChange {S T : Scheme.{0}} {b : S ⟶ T} {O : Type} [Ring O]
    {H A : Over T} [AddObj H] [ModuleObj O H] [AddObj A] [ModuleObj O A]
    {G Y : Over S} [AddObj G] [ModuleObj O G] [AddObj Y] [ModuleObj O Y]
    {u : (Over.map b).obj G ⟶ H} {v : (Over.map b).obj Y ⟶ A}
    (hu : IsGroupBaseChange (R := O) b u)
    {h : H ⟶ A} {hL : G ⟶ Y} (hh : u ≫ h = (Over.map b).map hL ≫ v)
    {k : A ⟶ H} {kL : Y ⟶ G} (hk : v ≫ k = (Over.map b).map kL ≫ u)
    {c : O} (heq : h ≫ k = c • 𝟙 H) :
    hL ≫ kL = c • 𝟙 G := by
  apply hu.pointEquiv.injective
  rw [hu.pointEquiv.map_smul]
  change (Over.map b).map (hL ≫ kL) ≫ u = c • ((Over.map b).map (𝟙 G) ≫ u)
  rw [CategoryTheory.Functor.map_comp, Category.assoc, ← hk, ← Category.assoc,
    ← hh, Category.assoc, heq, CategoryTheory.Functor.map_id, Category.id_comp,
    ModuleObj.comp_smul, Category.comp_id]

/-- Helper 3B: Pulls back an already-spread `𝓞 (P.E s)`-linear isogeny system and its `Pic` frame
along a ring hom `spL : R₂ →+* L` into an OPAQUE normal number field `L ≥ L₀` fixing `L₀`. -/
private lemma pull_isogeny_system_to_normal_field
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (D : PrincipalThetaModel K) (action : ModuleObj (𝓞 (P.E s)) D.group)
    (σ : ℂ ≃+* ℂ)
    {L₀ : IntermediateField ℚ ℂ} [NumberField L₀] [Normal ℚ L₀] (hK_L₀ : K ≤ L₀)
    {R₁ : Subalgebra L₀ ℂ} {R₂ : Subalgebra R₁ ℂ}
    {L : IntermediateField ℚ ℂ} [NumberField L] [Normal ℚ L] (hL₀_L : L₀ ≤ L)
    (spL : R₂ →+* L)
    (hspL_L₀ : ∀ x : L₀, spL (algebraMap L₀ R₂ x) = IntermediateField.inclusion hL₀_L x)
    (𝔨 : Ideal (𝓞 (P.E s))) (M_mult n : ℕ) (b : Fin (n + 1) → 𝓞 (P.E s))
    (S_bad : Finset ℕ) (𝔮_b : S_bad → Ideal (𝓞 (P.E s))) (α_b : S_bad → 𝓞 (P.E s))
    (hcop_b : ∀ p : S_bad, p.1.Coprime (𝔮_b p).absNorm)
    (hα_b : ∀ p : S_bad, α_b p ≠ 0)
    (h𝔨𝔮_b : ∀ p : S_bad, 𝔨 * 𝔮_b p = Ideal.span {α_b p})
    {κ_fin : Type} [Fintype κ_fin] (L_fin : LineBundle D.group.left κ_fin)
    (hL_fin_cls : L_fin.picClass = D.line.picClass) :
    letI : ModuleObj (𝓞 (P.E s)) D.group := action
    let σ₀ := ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal L₀ σ
    let k₀₁ : 𝓞 K →+* L₀ := (IntermediateField.inclusion hK_L₀).toRingHom.comp (algebraMap (𝓞 K) K)
    let k₀₂ : 𝓞 K →+* L₀ := σ₀.toRingHom.comp k₀₁
    let α₁_R : 𝓞 K →+* R₁ := (algebraMap L₀ R₁).comp k₀₁
    let α₂_R : 𝓞 K →+* R₁ := (algebraMap L₀ R₁).comp k₀₂
    let X₁ := (Over.pullback (specMap α₁_R)).obj D.group
    let Y₁ := (Over.pullback (specMap α₂_R)).obj D.group
    let L_X₁ := L_fin.pull (pullback.fst D.group.hom (specMap α₁_R))
    let L_Y₁ := L_fin.pull (pullback.fst D.group.hom (specMap α₂_R))
    ∀ (f₁ : X₁ ⟶ Y₁) [IsLinear (R := 𝓞 (P.E s)) f₁]
      (g₁ : Y₁ ⟶ X₁) [IsLinear (R := 𝓞 (P.E s)) g₁]
      (ψ₁ : S_bad → (Y₁ ⟶ X₁)) [∀ p, IsLinear (R := 𝓞 (P.E s)) (ψ₁ p)]
      (ψ'₁ : S_bad → (X₁ ⟶ Y₁)) [∀ p, IsLinear (R := 𝓞 (P.E s)) (ψ'₁ p)],
      f₁ ≫ g₁ = (𝔨.absNorm : 𝓞 (P.E s)) • 𝟙 X₁ →
      g₁ ≫ f₁ = (𝔨.absNorm : 𝓞 (P.E s)) • 𝟙 Y₁ →
      (∀ p : S_bad, f₁ ≫ ψ₁ p = α_b p • 𝟙 X₁) →
      (∀ p : S_bad, ψ₁ p ≫ ψ'₁ p = ((𝔮_b p).absNorm : 𝓞 (P.E s)) • 𝟙 Y₁) →
      ∀ {I_rhs : Type} [Fintype I_rhs] (N_rhs₁ : LineBundle X₁.left I_rhs),
        (∀ {Y : Scheme.{0}} (p : Y ⟶ X₁.left),
          (N_rhs₁.pull p).picClass = ∑ c : Fin (n + 1), ((L_X₁.pull (b c • 𝟙 X₁).left).pull p).picClass) →
        ((((L_Y₁.pull f₁.left).pow M_mult).pull (pullback.fst X₁.hom (specMap (algebraMap R₁ R₂)))).picClass =
          (N_rhs₁.pull (pullback.fst X₁.hom (specMap (algebraMap R₁ R₂)))).picClass) →
      let hKL : K ≤ L := hK_L₀.trans hL₀_L
      let σ_L := ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal L σ
      let k₁ : 𝓞 K →+* L := (IntermediateField.inclusion hKL).toRingHom.comp (algebraMap (𝓞 K) K)
      let k₂ : 𝓞 K →+* L := σ_L.toRingHom.comp k₁
      let X_L := (Over.pullback (specMap k₁)).obj D.group
      let Y_L := (Over.pullback (specMap k₂)).obj D.group
      let L_X := D.line.pull ((Over.mapPullbackAdj (specMap k₁)).counit.app D.group).left
      let L_Y := D.line.pull ((Over.mapPullbackAdj (specMap k₂)).counit.app D.group).left
      ∃ (f_L : X_L ⟶ Y_L) (_ : IsLinear (R := 𝓞 (P.E s)) f_L)
        (g_L : Y_L ⟶ X_L) (_ : IsLinear (R := 𝓞 (P.E s)) g_L),
        f_L ≫ g_L = (𝔨.absNorm : 𝓞 (P.E s)) • 𝟙 X_L ∧
        g_L ≫ f_L = (𝔨.absNorm : 𝓞 (P.E s)) • 𝟙 Y_L ∧
        M_mult • Pic.pull f_L.left L_Y.picClass =
          ∑ c : Fin (n + 1), Pic.pull (b c • 𝟙 X_L).left L_X.picClass ∧
        ∀ p ∈ S_bad,
          ∃ (𝔮 : Ideal (𝓞 (P.E s))) (α : 𝓞 (P.E s))
            (ψ_L : Y_L ⟶ X_L) (_ : IsLinear (R := 𝓞 (P.E s)) ψ_L)
            (ψ'_L : X_L ⟶ Y_L) (_ : IsLinear (R := 𝓞 (P.E s)) ψ'_L),
            p.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} ∧
            f_L ≫ ψ_L = α • 𝟙 X_L ∧ ψ_L ≫ ψ'_L = (𝔮.absNorm : 𝓞 (P.E s)) • 𝟙 Y_L := by
  intro σ₀ k₀₁ k₀₂ α₁_R α₂_R X₁ Y₁ L_X₁ L_Y₁ f₁ hf₁_lin g₁ hg₁_lin ψ₁ hψ₁_lin ψ'₁ hψ'₁_lin
    hfg₁ hgf₁ hfψ₁ hψψ'₁ I_rhs hFin_rhs N_rhs₁ hN_rhs₁_pull hpic₂
  let : ModuleObj (𝓞 (P.E s)) D.group := action
  have hKL : K ≤ L := hK_L₀.trans hL₀_L
  let σ_L := ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal L σ
  let j₁₂ : R₁ →+* L := spL.comp (algebraMap R₁ R₂)
  let k₁ : 𝓞 K →+* L := (IntermediateField.inclusion hKL).toRingHom.comp (algebraMap (𝓞 K) K)
  let k₂ : 𝓞 K →+* L := σ_L.toRingHom.comp k₁
  have hjk₁ : j₁₂.comp α₁_R = k₁ := RingHom.ext fun x ↦ by
    change spL (algebraMap L₀ R₂ (k₀₁ x)) = _
    rw [hspL_L₀]; rfl
  have hjk₂ : j₁₂.comp α₂_R = k₂ := RingHom.ext fun x ↦ by
    change spL (algebraMap L₀ R₂ (k₀₂ x)) = _
    rw [hspL_L₀]
    apply Subtype.ext
    change σ (K.val (algebraMap (𝓞 K) K x)) = σ (K.val (algebraMap (𝓞 K) K x))
    rfl
  let X_L := (Over.pullback (specMap k₁)).obj D.group
  let Y_L := (Over.pullback (specMap k₂)).obj D.group
  have hbcX_L := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := D.group) (specMap k₁)
  have hbcY_L := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := D.group) (specMap k₂)
  obtain ⟨wX, hwX, hwX_fst⟩ := ModelDescent.factor_linear_base_change (specMap j₁₂) (specMap α₁_R)
    (ModelDescent.spMap_comp_eq hjk₁) hbcX_L
  obtain ⟨wY, hwY, hwY_fst⟩ := ModelDescent.factor_linear_base_change (specMap j₁₂) (specMap α₂_R)
    (ModelDescent.spMap_comp_eq hjk₂) hbcY_L
  obtain ⟨f_L, hf_L_lin, hf_L_eq⟩ := pull_linear_hom_of_baseChange hwX hwY f₁
  obtain ⟨g_L, hg_L_lin, hg_L_eq⟩ := pull_linear_hom_of_baseChange hwY hwX g₁
  have hpic_L : M_mult • Pic.pull f_L.left
      (D.line.pull ((Over.mapPullbackAdj (specMap k₂)).counit.app D.group).left).picClass =
      ∑ c : Fin (n + 1), Pic.pull (b c • 𝟙 X_L).left
        (D.line.pull ((Over.mapPullbackAdj (specMap k₁)).counit.app D.group).left).picClass := by
    let b₁₂ := specMap (algebraMap R₁ R₂)
    have hsp_eq : specMap spL ≫ b₁₂ = specMap j₁₂ := ModelDescent.spMap_comp_eq rfl
    let qL : X_L.left ⟶ pullback X₁.hom b₁₂ :=
      pullback.lift wX.left (X_L.hom ≫ specMap spL) (by
        have hw : wX.left ≫ X₁.hom = X_L.hom ≫ specMap j₁₂ := wX.w
        rw [hw, Category.assoc, hsp_eq])
    have hqL_fst : qL ≫ pullback.fst X₁.hom b₁₂ = wX.left := pullback.lift_fst _ _ _
    have hQ_eq : (((L_Y₁.pull f₁.left).pow M_mult).pull wX.left).picClass = (N_rhs₁.pull wX.left).picClass := by
      have h3 := congrArg (Pic.pull qL) hpic₂
      rw [← Pic.pull_picClass, ← Pic.pull_picClass, ← Pic.pull_comp, ← Pic.pull_comp, hqL_fst,
        Pic.pull_picClass, Pic.pull_picClass] at h3
      exact h3
    dsimp only [L_Y₁] at hQ_eq
    rw [hN_rhs₁_pull wX.left,
      pull_hom_pow_lineBundle_picClass_eq (X := X_L) (Y := Y_L) (u := wX.left) (v := wY.left)
        (congrArg Over.Hom.left hf_L_eq) hwY_fst hL_fin_cls M_mult] at hQ_eq
    exact hQ_eq.trans (Finset.sum_congr rfl fun c _ ↦
      pull_smul_lineBundle_picClass_eq hwX hwX_fst hL_fin_cls (b c))
  refine ⟨f_L, hf_L_lin, g_L, hg_L_lin,
    pull_comp_smul_of_baseChange hwX hf_L_eq hg_L_eq hfg₁,
    pull_comp_smul_of_baseChange hwY hg_L_eq hf_L_eq hgf₁, hpic_L, fun p hp ↦ ?_⟩
  let pb : S_bad := ⟨p, hp⟩
  obtain ⟨ψ_L, hψ_L_lin, hψ_L_eq⟩ := pull_linear_hom_of_baseChange hwY hwX (ψ₁ pb)
  obtain ⟨ψ'_L, hψ'_L_lin, hψ'_L_eq⟩ := pull_linear_hom_of_baseChange hwX hwY (ψ'₁ pb)
  exact ⟨𝔮_b pb, α_b pb, ψ_L, hψ_L_lin, ψ'_L, hψ'_L_lin,
    hcop_b pb, hα_b pb, h𝔨𝔮_b pb,
    pull_comp_smul_of_baseChange hwX hf_L_eq hψ_L_eq (hfψ₁ pb),
    pull_comp_smul_of_baseChange hwY hψ_L_eq hψ'_L_eq (hψψ'₁ pb)⟩

/-- Helper 3A: Given an already-spread `𝓞 (P.E s)`-linear isogeny system over a finitely generated
`L₀`-subalgebra `R₁ ⊆ ℂ` (taken as opaque parameters so the kernel never unfolds `Algebra.adjoin`),
spreads the `Pic` frame to `R₂ ≥ R₁`, specializes to a number field fixing `L₀`, and pulls back
everything to its Galois closure `L = galoisClosureC L₁`! -/
private lemma specialize_isogeny_system_over_subalgebra
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (D : PrincipalThetaModel K) (action : ModuleObj (𝓞 (P.E s)) D.group)
    (σ : ℂ ≃+* ℂ)
    {L₀ : IntermediateField ℚ ℂ} [NumberField L₀] [Normal ℚ L₀] (hK_L₀ : K ≤ L₀)
    (R₁ : Subalgebra L₀ ℂ) (hR₁_fg : R₁.FG)
    (𝔨 : Ideal (𝓞 (P.E s))) (M_mult n : ℕ) (b : Fin (n + 1) → 𝓞 (P.E s))
    (S_bad : Finset ℕ) (𝔮_b : S_bad → Ideal (𝓞 (P.E s))) (α_b : S_bad → 𝓞 (P.E s))
    (hcop_b : ∀ p : S_bad, p.1.Coprime (𝔮_b p).absNorm)
    (hα_b : ∀ p : S_bad, α_b p ≠ 0)
    (h𝔨𝔮_b : ∀ p : S_bad, 𝔨 * 𝔮_b p = Ideal.span {α_b p}) :
    letI : ModuleObj (𝓞 (P.E s)) D.group := action
    let σ₀ := ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal L₀ σ
    let k₀₁ : 𝓞 K →+* L₀ := (IntermediateField.inclusion hK_L₀).toRingHom.comp (algebraMap (𝓞 K) K)
    let k₀₂ : 𝓞 K →+* L₀ := σ₀.toRingHom.comp k₀₁
    let α₁_R : 𝓞 K →+* R₁ := (algebraMap L₀ R₁).comp k₀₁
    let α₂_R : 𝓞 K →+* R₁ := (algebraMap L₀ R₁).comp k₀₂
    let X₁ := (Over.pullback (specMap α₁_R)).obj D.group
    let Y₁ := (Over.pullback (specMap α₂_R)).obj D.group
    let X_C := (Over.pullback (complexBase K.val.toRingHom)).obj D.group
    let Y_C := (Over.pullback (complexBase (σ.toRingHom.comp K.val.toRingHom))).obj D.group
    ∀ (f₁ : X₁ ⟶ Y₁) [IsLinear (R := 𝓞 (P.E s)) f₁]
      (g₁ : Y₁ ⟶ X₁) [IsLinear (R := 𝓞 (P.E s)) g₁]
      (ψ₁ : S_bad → (Y₁ ⟶ X₁)) [∀ p, IsLinear (R := 𝓞 (P.E s)) (ψ₁ p)]
      (ψ'₁ : S_bad → (X₁ ⟶ Y₁)) [∀ p, IsLinear (R := 𝓞 (P.E s)) (ψ'₁ p)],
      f₁ ≫ g₁ = (𝔨.absNorm : 𝓞 (P.E s)) • 𝟙 X₁ →
      g₁ ≫ f₁ = (𝔨.absNorm : 𝓞 (P.E s)) • 𝟙 Y₁ →
      (∀ p : S_bad, f₁ ≫ ψ₁ p = α_b p • 𝟙 X₁) →
      (∀ p : S_bad, ψ₁ p ≫ ψ'₁ p = ((𝔮_b p).absNorm : 𝓞 (P.E s)) • 𝟙 Y₁) →
      ∀ (u₁ : (Over.map (specMap R₁.val.toRingHom)).obj X_C ⟶ X₁)
        (v₁ : (Over.map (specMap R₁.val.toRingHom)).obj Y_C ⟶ Y₁),
        IsGroupBaseChange (R := 𝓞 (P.E s)) _ u₁ →
        u₁.left ≫ pullback.fst D.group.hom (specMap α₁_R) =
          ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app D.group).left →
        v₁.left ≫ pullback.fst D.group.hom (specMap α₂_R) =
          ((Over.mapPullbackAdj (complexBase (σ.toRingHom.comp K.val.toRingHom))).counit.app D.group).left →
        ∀ (f_C : X_C ⟶ Y_C),
          u₁.left ≫ f₁.left = f_C.left ≫ v₁.left →
          M_mult • Pic.pull f_C.left (D.line.pull
            ((Over.mapPullbackAdj (complexBase (σ.toRingHom.comp K.val.toRingHom))).counit.app D.group).left).picClass =
            ∑ c : Fin (n + 1), Pic.pull (b c • 𝟙 X_C).left (D.line.pull
              ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app D.group).left).picClass →
      ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (_ : Normal ℚ L) (hL₀_L : L₀ ≤ L),
        let hKL : K ≤ L := hK_L₀.trans hL₀_L
        let σ_L := ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal L σ
        let k₁ : 𝓞 K →+* L := (IntermediateField.inclusion hKL).toRingHom.comp (algebraMap (𝓞 K) K)
        let k₂ : 𝓞 K →+* L := σ_L.toRingHom.comp k₁
        let X_L := (Over.pullback (specMap k₁)).obj D.group
        let Y_L := (Over.pullback (specMap k₂)).obj D.group
        let L_X := D.line.pull ((Over.mapPullbackAdj (specMap k₁)).counit.app D.group).left
        let L_Y := D.line.pull ((Over.mapPullbackAdj (specMap k₂)).counit.app D.group).left
        ∃ (f_L : X_L ⟶ Y_L) (_ : IsLinear (R := 𝓞 (P.E s)) f_L)
          (g_L : Y_L ⟶ X_L) (_ : IsLinear (R := 𝓞 (P.E s)) g_L),
          f_L ≫ g_L = (𝔨.absNorm : 𝓞 (P.E s)) • 𝟙 X_L ∧
          g_L ≫ f_L = (𝔨.absNorm : 𝓞 (P.E s)) • 𝟙 Y_L ∧
          M_mult • Pic.pull f_L.left L_Y.picClass =
            ∑ c : Fin (n + 1), Pic.pull (b c • 𝟙 X_L).left L_X.picClass ∧
          ∀ p ∈ S_bad,
            ∃ (𝔮 : Ideal (𝓞 (P.E s))) (α : 𝓞 (P.E s))
              (ψ_L : Y_L ⟶ X_L) (_ : IsLinear (R := 𝓞 (P.E s)) ψ_L)
              (ψ'_L : X_L ⟶ Y_L) (_ : IsLinear (R := 𝓞 (P.E s)) ψ'_L),
              p.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} ∧
              f_L ≫ ψ_L = α • 𝟙 X_L ∧ ψ_L ≫ ψ'_L = (𝔮.absNorm : 𝓞 (P.E s)) • 𝟙 Y_L := by
  intro σ₀ k₀₁ k₀₂ α₁_R α₂_R X₁ Y₁ X_C Y_C f₁ hf₁_lin g₁ hg₁_lin ψ₁ hψ₁_lin ψ'₁ hψ'₁_lin
    hfg₁ hgf₁ hfψ₁ hψψ'₁ u₁ v₁ hu₁ hu₁_fst hv₁_fst f_C huf_C hpic_C
  let : ModuleObj (𝓞 (P.E s)) D.group := action
  -- Spread the `Pic` equality as a frame of a `Fintype`-indexed bundle on `X₁` to `R₂ ≥ R₁`
  have : CompactSpace D.group.left :=
    QuasiCompact.compactSpace_of_compactSpace D.group.hom
  obtain ⟨κ_fin, hFin_κ, L_fin, hL_fin_cls⟩ := exists_fintype_lineBundle_picClass_eq D.line
  let L_X₁ := L_fin.pull (pullback.fst D.group.hom (specMap α₁_R))
  let L_Y₁ := L_fin.pull (pullback.fst D.group.hom (specMap α₂_R))
  obtain ⟨I_rhs, hFin_rhs, N_rhs₁, hN_rhs₁_cls, hN_rhs₁_pull⟩ :=
    exists_finProd_lineBundle (fun c : Fin (n + 1) ↦ L_X₁.pull (b c • 𝟙 X₁).left)
  let N_lhs₁ := (L_Y₁.pull f₁.left).pow M_mult
  let Q₁ := N_lhs₁.mul N_rhs₁.inv
  have hQ₁_C_eq : (N_lhs₁.pull u₁.left).picClass = (N_rhs₁.pull u₁.left).picClass := by
    dsimp only [N_lhs₁, L_Y₁]
    rw [hN_rhs₁_pull u₁.left,
      pull_hom_pow_lineBundle_picClass_eq (X := X_C) (Y := Y_C) (u := u₁.left) (v := v₁.left)
        huf_C hv₁_fst hL_fin_cls M_mult, hpic_C]
    exact Finset.sum_congr rfl fun c _ ↦ (pull_smul_lineBundle_picClass_eq hu₁ hu₁_fst hL_fin_cls (b c)).symm
  obtain ⟨frm_C, hfrm_C⟩ := LineBundle.picClass_eq_iff.1 hQ₁_C_eq
  have : Algebra.FiniteType ℚ L₀ := Module.Finite.finiteType (R := ℚ) L₀
  have : Algebra.FiniteType ℚ R₁ :=
    (inferInstance : Algebra.FiniteType ℚ L₀).trans ((Subalgebra.fg_iff_finiteType R₁).1 hR₁_fg)
  have : IsNoetherianRing R₁ := Algebra.FiniteType.isNoetherianRing ℚ R₁
  have : IsLocallyNoetherian X₁.left := LocallyOfFiniteType.isLocallyNoetherian X₁.hom
  have : CompactSpace X₁.left := QuasiCompact.compactSpace_of_compactSpace X₁.hom
  have : IsNoetherian X₁.left := {}
  obtain ⟨R₂, hR₂_fg, frm₂, hfrm₂, _⟩ := ModelDescent.exists_frame_coefficients X₁.hom Q₁
    X_C.hom u₁.left hu₁.isPullback frm_C hfrm_C
  -- Specialize `R₂` to a number field `L₁ ≥ L₀` fixing `L₀`, then pass to normal `L = galoisClosureC L₁`
  have : Algebra.FiniteType ℚ R₂ :=
    (inferInstance : Algebra.FiniteType ℚ R₁).trans ((Subalgebra.fg_iff_finiteType R₂).1 hR₂_fg)
  obtain ⟨L₁, hFin_L₁, sp, hsp_alg⟩ :=
    ERH.CMReduction.exists_specialization_fixing_algebraic_values R₂.val.toRingHom.toRatAlgHom
  have : NumberField L₁ := ⟨⟩
  let L : IntermediateField ℚ ℂ := New.galoisClosureC L₁
  have hL₁_L : L₁ ≤ L := fun z hz ↦ New.mem_galoisClosureC L₁ L₁.val.toRingHom ⟨z, hz⟩
  let spL : R₂ →+* L := (IntermediateField.inclusion hL₁_L).toRingHom.comp sp
  have hL₀_L₁ : L₀ ≤ L₁ := by
    intro x hx
    have halg : IsAlgebraic ℚ (x : ℂ) := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨x, hx⟩ : L₀)).algHom L₀.val
    have hfix : (sp (algebraMap L₀ R₂ ⟨x, hx⟩) : ℂ) = x :=
      hsp_alg (algebraMap L₀ R₂ ⟨x, hx⟩) (by simpa using halg)
    rw [← hfix]
    exact (sp (algebraMap L₀ R₂ ⟨x, hx⟩)).2
  have hL₀_L : L₀ ≤ L := hL₀_L₁.trans hL₁_L
  have hspL_L₀ (x : L₀) : spL (algebraMap L₀ R₂ x) = IntermediateField.inclusion hL₀_L x := by
    apply Subtype.ext
    have halg : IsAlgebraic ℚ (x : ℂ) := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom L₀.val
    exact hsp_alg (algebraMap L₀ R₂ x) (by simpa using halg)
  have hpic₂ : (((L_Y₁.pull f₁.left).pow M_mult).pull (pullback.fst X₁.hom (specMap (algebraMap R₁ R₂)))).picClass =
      (N_rhs₁.pull (pullback.fst X₁.hom (specMap (algebraMap R₁ R₂)))).picClass :=
    LineBundle.picClass_eq_iff.2 ⟨frm₂, hfrm₂⟩
  exact ⟨L, inferInstance, inferInstance, hL₀_L,
    pull_isogeny_system_to_normal_field D action σ hK_L₀ hL₀_L spL hspL_L₀
      𝔨 M_mult n b S_bad 𝔮_b α_b hcop_b hα_b h𝔨𝔮_b L_fin hL_fin_cls
      f₁ g₁ ψ₁ ψ'₁ hfg₁ hgf₁ hfψ₁ hψψ'₁ N_rhs₁ hN_rhs₁_pull hpic₂⟩

/-- **Number-field descent of the full CM-polarized isogeny system onto a normal number field
`L ≥ L_base ≥ R.field`:**
Spreads out `f, g`, the finitely many prime-to-`p` complementary pairs `(ψ_p, ψ'_p)` for
`p ∈ 𝔨.absNorm.primeFactors`, and the `Pic` equality simultaneously to a finitely generated
`L₀`-subalgebra of `ℂ`, specializes to a number field fixing `L₀`, and passes to its Galois
closure `L` in `ℂ`! -/
theorem exists_numberField_cmPolarized_isogeny_system
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {m_act : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m_act)
    (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ)
    (L_base : IntermediateField ℚ ℂ) [NumberField L_base] (hRL_base : R.field ≤ L_base) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (_ : Normal ℚ L) (h_le : L_base ≤ L)
      (𝔨 : Ideal (𝓞 (P.E s))) (r : 𝓞 (P.E s)) (M_mult n : ℕ) (b : Fin (n + 1) → 𝓞 (P.E s)),
      letI := S.action
      let hKL : TM.K ≤ L := R.extendsModel.trans (hRL_base.trans h_le)
      let σ_L := ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal L σ
      let k₁ : 𝓞 TM.K →+* L :=
        (IntermediateField.inclusion hKL).toRingHom.comp (algebraMap (𝓞 TM.K) TM.K)
      let k₂ : 𝓞 TM.K →+* L := σ_L.toRingHom.comp k₁
      let X_L := (Over.pullback (specMap k₁)).obj S.principal.group
      let Y_L := (Over.pullback (specMap k₂)).obj S.principal.group
      let L_X := S.principal.line.pull ((Over.mapPullbackAdj (specMap k₁)).counit.app S.principal.group).left
      let L_Y := S.principal.line.pull ((Over.mapPullbackAdj (specMap k₂)).counit.app S.principal.group).left
      ∃ (f_L : X_L ⟶ Y_L) (_ : IsLinear (R := 𝓞 (P.E s)) f_L)
        (g_L : Y_L ⟶ X_L) (_ : IsLinear (R := 𝓞 (P.E s)) g_L),
        𝔨 ≠ ⊥ ∧
        Ideal.span {r} = 𝔨 * Ideal.map (ERH.MarkedCMScaleConstancy.starRingEquivO (P.E s)).toRingHom 𝔨 ∧
        M_mult ≠ 0 ∧
        (M_mult : P.E s) * (r : P.E s) = ∑ c : Fin (n + 1), (b c : P.E s) * star (b c : P.E s) ∧
        f_L ≫ g_L = (𝔨.absNorm : 𝓞 (P.E s)) • 𝟙 X_L ∧
        g_L ≫ f_L = (𝔨.absNorm : 𝓞 (P.E s)) • 𝟙 Y_L ∧
        M_mult • Pic.pull f_L.left L_Y.picClass =
          ∑ c : Fin (n + 1), Pic.pull (b c • 𝟙 X_L).left L_X.picClass ∧
        ∀ p ∈ 𝔨.absNorm.primeFactors,
          ∃ (𝔮 : Ideal (𝓞 (P.E s))) (α : 𝓞 (P.E s))
            (ψ_L : Y_L ⟶ X_L) (_ : IsLinear (R := 𝓞 (P.E s)) ψ_L)
            (ψ'_L : X_L ⟶ Y_L) (_ : IsLinear (R := 𝓞 (P.E s)) ψ'_L),
            p.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} ∧
            f_L ≫ ψ_L = α • 𝟙 X_L ∧ ψ_L ≫ ψ'_L = (𝔮.absNorm : 𝓞 (P.E s)) • 𝟙 Y_L := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  obtain ⟨𝔨, r, M_mult, n, b, f_C, hf_C, g_C, hg_C, h𝔨_ne, hr_span, hM_ne, hb_eq, hfg_C, hgf_C,
    hpic_C, hcomp_C⟩ := exists_complex_cmPolarized_isogeny_system R powers hw σ hσ
  let S_bad : Finset ℕ := 𝔨.absNorm.primeFactors
  have hcomp_bad (p : S_bad) :
      ∃ (𝔮 : Ideal (𝓞 (P.E s))) (α : 𝓞 (P.E s))
        (ψ : (Over.pullback (complexBase (σ.toRingHom.comp TM.K.val.toRingHom))).obj S.principal.group ⟶
          (Over.pullback (complexBase TM.K.val.toRingHom)).obj S.principal.group)
        (_ : IsLinear (R := 𝓞 (P.E s)) ψ)
        (ψ' : (Over.pullback (complexBase TM.K.val.toRingHom)).obj S.principal.group ⟶
          (Over.pullback (complexBase (σ.toRingHom.comp TM.K.val.toRingHom))).obj S.principal.group)
        (_ : IsLinear (R := 𝓞 (P.E s)) ψ'),
        p.1.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} ∧
        f_C ≫ ψ = α • 𝟙 _ ∧ ψ ≫ ψ' = (𝔮.absNorm : 𝓞 (P.E s)) • 𝟙 _ := by
    have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact hcomp_C p.1
  choose 𝔮_b α_b ψ_C hψ_C ψ'_C hψ'_C hcop_b hα_b h𝔨𝔮_b hfψ_C hψψ'_C using hcomp_bad
  let L₀ : IntermediateField ℚ ℂ := New.galoisClosureC L_base
  have hLb_L₀ : L_base ≤ L₀ := fun z hz ↦ New.mem_galoisClosureC L_base L_base.val.toRingHom ⟨z, hz⟩
  have hK_L₀ : TM.K ≤ L₀ := R.extendsModel.trans (hRL_base.trans hLb_L₀)
  let σ₀ := ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal L₀ σ
  let a₁ : 𝓞 TM.K →+* ℂ := TM.K.val.toRingHom.comp (algebraMap (𝓞 TM.K) TM.K)
  let a₂ : 𝓞 TM.K →+* ℂ := (σ.toRingHom.comp TM.K.val.toRingHom).comp (algebraMap (𝓞 TM.K) TM.K)
  let k₀₁ : 𝓞 TM.K →+* L₀ := (IntermediateField.inclusion hK_L₀).toRingHom.comp (algebraMap (𝓞 TM.K) TM.K)
  let k₀₂ : 𝓞 TM.K →+* L₀ := σ₀.toRingHom.comp k₀₁
  have hk₀₁ : L₀.val.toRingHom.comp k₀₁ = a₁ := rfl
  have hk₀₂ : L₀.val.toRingHom.comp k₀₂ = a₂ := RingHom.ext fun x ↦ by
    change σ (TM.K.val (algebraMap (𝓞 TM.K) TM.K x)) = _; rfl
  have hpX := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group) (specMap a₁)
  have hpY := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group) (specMap a₂)
  obtain ⟨sf, hsf⟩ := spread_linear_hom (A := S.principal.group) (B := S.principal.group)
    (q := (Over.mapPullbackAdj (specMap a₂)).counit.app S.principal.group) hpX f_C
  obtain ⟨sg, hsg⟩ := spread_linear_hom (A := S.principal.group) (B := S.principal.group)
    (q := (Over.mapPullbackAdj (specMap a₁)).counit.app S.principal.group) hpY g_C
  choose sψ hsψ using fun p : S_bad ↦ spread_linear_hom (A := S.principal.group) (B := S.principal.group)
    (q := (Over.mapPullbackAdj (specMap a₁)).counit.app S.principal.group) hpY (ψ_C p)
  choose sψ' hsψ' using fun p : S_bad ↦ spread_linear_hom (A := S.principal.group) (B := S.principal.group)
    (q := (Over.mapPullbackAdj (specMap a₂)).counit.app S.principal.group) hpX (ψ'_C p)
  let gens : Finset ℂ := sf ∪ sg ∪ Finset.univ.biUnion fun p : S_bad ↦ sψ p ∪ sψ' p
  let R₁ : Subalgebra L₀ ℂ := Algebra.adjoin L₀ (gens : Set ℂ)
  have hR₁_fg : R₁.FG := Subalgebra.fg_adjoin_finset gens
  let i₁ : R₁ →+* ℂ := R₁.val.toRingHom
  have hi₁_inj : Function.Injective i₁ := Subtype.val_injective
  let α₁_R : 𝓞 TM.K →+* R₁ := (algebraMap L₀ R₁).comp k₀₁
  let α₂_R : 𝓞 TM.K →+* R₁ := (algebraMap L₀ R₁).comp k₀₂
  have hα₁ : i₁.comp α₁_R = a₁ := hk₀₁
  have hα₂ : i₁.comp α₂_R = a₂ := hk₀₂
  obtain ⟨u₁, hu₁, hu₁_fst⟩ := ModelDescent.factor_linear_base_change (specMap i₁) (specMap α₁_R)
    (ModelDescent.spMap_comp_eq hα₁) hpX
  obtain ⟨v₁, hv₁, hv₁_fst⟩ := ModelDescent.factor_linear_base_change (specMap i₁) (specMap α₂_R)
    (ModelDescent.spMap_comp_eq hα₂) hpY
  have hmem_R₁ {x : ℂ} (hx : x ∈ gens) : x ∈ i₁.range := ⟨⟨x, Algebra.subset_adjoin hx⟩, rfl⟩
  obtain ⟨f₁, hf₁_lin, hf₁_eq⟩ := hsf R₁ i₁ α₁_R α₂_R hi₁_inj hα₁ hα₂
    (fun x hx ↦ hmem_R₁ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))) u₁ v₁ hu₁ hv₁ hu₁_fst hv₁_fst
  obtain ⟨g₁, hg₁_lin, hg₁_eq⟩ := hsg R₁ i₁ α₂_R α₁_R hi₁_inj hα₂ hα₁
    (fun x hx ↦ hmem_R₁ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))) v₁ u₁ hv₁ hu₁ hv₁_fst hu₁_fst
  choose ψ₁ hψ₁_lin hψ₁_eq using fun p : S_bad ↦ hsψ p R₁ i₁ α₂_R α₁_R hi₁_inj hα₂ hα₁
    (fun x hx ↦ hmem_R₁ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _,
      Finset.mem_union_left _ hx⟩))) v₁ u₁ hv₁ hu₁ hv₁_fst hu₁_fst
  choose ψ'₁ hψ'₁_lin hψ'₁_eq using fun p : S_bad ↦ hsψ' p R₁ i₁ α₁_R α₂_R hi₁_inj hα₁ hα₂
    (fun x hx ↦ hmem_R₁ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _,
      Finset.mem_union_right _ hx⟩))) u₁ v₁ hu₁ hv₁ hu₁_fst hv₁_fst
  have : IsSchemeTheoreticallyDominant (specMap i₁) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ hi₁_inj
  have hfg₁ := composite_smul_of_dominant hu₁ hf₁_eq hg₁_eq hfg_C
  have hgf₁ := composite_smul_of_dominant hv₁ hg₁_eq hf₁_eq hgf_C
  have hfψ₁ (p : S_bad) := composite_smul_of_dominant hu₁ hf₁_eq (hψ₁_eq p) (hfψ_C p)
  have hψψ'₁ (p : S_bad) := composite_smul_of_dominant hv₁ (hψ₁_eq p) (hψ'₁_eq p) (hψψ'_C p)
  obtain ⟨L, hNFL, hNormL, hL₀_L, f_L, hf_L, g_L, hg_L, hfg_L, hgf_L, hpic_L, hcomp_L⟩ :=
    specialize_isogeny_system_over_subalgebra S.principal S.action σ hK_L₀ R₁ hR₁_fg
      𝔨 M_mult n b S_bad 𝔮_b α_b hcop_b hα_b h𝔨𝔮_b
      f₁ g₁ ψ₁ ψ'₁ hfg₁ hgf₁ hfψ₁ hψψ'₁ u₁ v₁ hu₁ hu₁_fst hv₁_fst f_C
      (congrArg Over.Hom.left hf₁_eq) hpic_C
  exact ⟨L, hNFL, hNormL, hLb_L₀.trans hL₀_L, 𝔨, r, M_mult, n, b,
    f_L, hf_L, g_L, hg_L, h𝔨_ne, hr_span, hM_ne, hb_eq, hfg_L, hgf_L, hpic_L, hcomp_L⟩

end NumberFieldDescent


/-! ## §4. Generic-Fibre Tangent Map (via `Lib.CM.Colmez.GenericHomLieLattice`) & Complex Chain Rule -/

section GenericTangentMap

open TrivSqZeroExt New.Arakelov

variable {L : Type} [Field L] [NumberField L]
  {A B : Over (Spec (of (𝓞 L)))} [AddObj A] [AddObj B]
  {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B]
  {X Y : Over (Spec (of L))} [AddObj X] [AddObj Y] [ModuleObj O X] [ModuleObj O Y]
  {ι ι' : Type} [Fintype ι] [Fintype ι']
  {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of L)}
  {V' : B.left.Opens} {z' : ι' → Γ(B.left, V')} {m' : O → Matrix ι' ι' (of L)}

private lemma pushPoint_comp_hom {S S' T : Scheme.{0}} {b : S' ⟶ S}
    {G : Over S} {G₁ G₂ : Over S'}
    (q : (Over.map b).obj G₂ ⟶ G) (f : G₁ ⟶ G₂)
    {u : T ⟶ S'} {w : T ⟶ S} (hw : u ≫ b = w) (y : Over.mk u ⟶ G₁) :
    pushPoint ((Over.map b).map f ≫ q) hw y = pushPoint q hw (y ≫ f) := by
  apply Over.OverMorphism.ext
  exact (Category.assoc _ _ _).symm

omit [ModuleObj O X] in
private lemma isAdditivePush_comp_hom
    {qB : (Over.map (genericBase L)).obj Y ⟶ B}
    (hqB : IsGroupBaseChange (R := O) (genericBase L) qB)
    (f : X ⟶ Y) [IsAdditive f] :
    IsAdditivePush ((Over.map (genericBase L)).map f ≫ qB) := by
  intro T u w hw y₁ y₂
  rw [pushPoint_comp_hom, pushPoint_comp_hom, pushPoint_comp_hom, AddMonObj.add_comp,
    ← hqB.pushAddEquiv_apply, map_add, hqB.pushAddEquiv_apply, hqB.pushAddEquiv_apply]

private lemma pushPoint_smul {S S' T : Scheme.{0}} {b : S' ⟶ S}
    {G : Over S} [AddObj G] [ModuleObj O G]
    {G' : Over S'} [AddObj G'] [ModuleObj O G']
    {q : (Over.map b).obj G' ⟶ G} (hq : IsGroupBaseChange (R := O) b q)
    {u : T ⟶ S'} {w : T ⟶ S} (hw : u ≫ b = w) (a : O) (x : Over.mk u ⟶ G') :
    pushPoint q hw (a • x) = a • pushPoint q hw x := by
  subst hw
  exact (hq.linear (U := Over.mk u)).map_smul a x

/-- Tangent map of an additive morphism `f : X ⟶ Y` between the generic fibres of `A, B / Spec (𝓞 L)`,
delegating directly to `New.Arakelov.GenHom.genTangentMap`. -/
def genTangentMap
    {qA : (Over.map (genericBase L)).obj X ⟶ A} {qB : (Over.map (genericBase L)).obj Y ⟶ B}
    (hqA : IsGroupBaseChange (R := O) (genericBase L) qA)
    (hqB : IsGroupBaseChange (R := O) (genericBase L) qB)
    (f : X ⟶ Y) [IsAdditive f]
    (z' : ι' → Γ(B.left, V'))
    (hz : IsLieChart A (genericBase L) V z m)
    {C : Type} [CommRing C] {φ : of L ⟶ of C}
    {t : Spec (of (TrivSqZeroExt C C)) ⟶ Spec (of (𝓞 L))}
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase L = t) (c : ι → C) : ι' → C :=
  GenHom.genTangentMap hqA (isAdditivePush_comp_hom hqB f) z' hz ht c

/-- `C`-linear tangent map of `f : X ⟶ Y`, delegating directly to `New.Arakelov.GenHom.genTangentMapₗ`. -/
def genTangentMapₗ
    {qA : (Over.map (genericBase L)).obj X ⟶ A} {qB : (Over.map (genericBase L)).obj Y ⟶ B}
    (hqA : IsGroupBaseChange (R := O) (genericBase L) qA)
    (hqB : IsGroupBaseChange (R := O) (genericBase L) qB)
    (f : X ⟶ Y) [IsAdditive f]
    (z' : ι' → Γ(B.left, V'))
    (hz : IsLieChart A (genericBase L) V z m)
    (hz' : IsLieChart B (genericBase L) V' z' m')
    {C : Type} [CommRing C] {φ : of L ⟶ of C}
    {t : Spec (of (TrivSqZeroExt C C)) ⟶ Spec (of (𝓞 L))}
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase L = t) :
    (ι → C) →ₗ[C] (ι' → C) :=
  GenHom.genTangentMapₗ hqA (isAdditivePush_comp_hom hqB f) z' hz hz' ht

lemma genTangentMap_comp
    {C_sch : Over (Spec (of (𝓞 L)))} [AddObj C_sch] [ModuleObj O C_sch]
    {Z : Over (Spec (of L))} [AddObj Z] [ModuleObj O Z]
    {ι'' : Type} [Fintype ι'']
    {V'' : C_sch.left.Opens} {z'' : ι'' → Γ(C_sch.left, V'')}
    {qA : (Over.map (genericBase L)).obj X ⟶ A}
    {qB : (Over.map (genericBase L)).obj Y ⟶ B}
    {qC : (Over.map (genericBase L)).obj Z ⟶ C_sch}
    (hqA : IsGroupBaseChange (R := O) (genericBase L) qA)
    (hqB : IsGroupBaseChange (R := O) (genericBase L) qB)
    (hqC : IsGroupBaseChange (R := O) (genericBase L) qC)
    (f : X ⟶ Y) [IsAdditive f] (g : Y ⟶ Z) [IsAdditive g]
    (hz : IsLieChart A (genericBase L) V z m)
    (hz' : IsLieChart B (genericBase L) V' z' m')
    (c : ι → L) :
    genTangentMap hqA hqC (f ≫ g) z'' hz (genDualBase_eq L) c =
      genTangentMap hqB hqC g z'' hz' (genDualBase_eq L)
        (genTangentMap hqA hqB f z' hz (genDualBase_eq L) c) := by
  funext k
  simp only [genTangentMap, GenHom.genTangentMap]
  rw [GenHom.tangentOf_genTangentMap hqA (isAdditivePush_comp_hom hqB f) hz hz' (genDualBase_eq L) c]
  change (tangentCoords z'' (pushPoint ((Over.map (genericBase L)).map (f ≫ g) ≫ qC) (genDualBase_eq L)
      ((hqA.pushAddEquiv (genDualBase_eq L)).symm (tangentOf hz (genDualBase_eq L) c))) k).snd =
    (tangentCoords z'' (pushPoint ((Over.map (genericBase L)).map g ≫ qC) (genDualBase_eq L)
      ((hqB.pushAddEquiv (genDualBase_eq L)).symm
        (pushPoint ((Over.map (genericBase L)).map f ≫ qB) (genDualBase_eq L)
          ((hqA.pushAddEquiv (genDualBase_eq L)).symm (tangentOf hz (genDualBase_eq L) c))))) k).snd
  rw [pushPoint_comp_hom, pushPoint_comp_hom, pushPoint_comp_hom,
    ← hqB.pushAddEquiv_apply, AddEquiv.symm_apply_apply, Category.assoc]

lemma genTangentMap_smul_id
    {qA : (Over.map (genericBase L)).obj X ⟶ A}
    (hqA : IsGroupBaseChange (R := O) (genericBase L) qA)
    (hz : IsLieChart A (genericBase L) V z m)
    (a : O) (c : ι → L) :
    genTangentMap hqA hqA (a • 𝟙 X) z hz (genDualBase_eq L) c = (m a) *ᵥ c := by
  have hsm : GenHom.genPush hqA (isAdditivePush_comp_hom hqA (a • 𝟙 X)) (genDualBase_eq L)
      (tangentOf hz (genDualBase_eq L) c) = a • tangentOf hz (genDualBase_eq L) c := by
    change pushPoint ((Over.map (genericBase L)).map (a • 𝟙 X) ≫ qA) (genDualBase_eq L)
        ((hqA.pushAddEquiv (genDualBase_eq L)).symm (tangentOf hz (genDualBase_eq L) c)) = _
    rw [pushPoint_comp_hom, ModuleObj.comp_smul, Category.comp_id, pushPoint_smul hqA,
      hqA.pushPoint_pushAddEquiv_symm]
  funext j
  unfold genTangentMap GenHom.genTangentMap
  rw [hsm, hz.tangentCoords_smul (genDualBase_eq L)
    (isInfinitesimal_tangentOf hz (genDualBase_eq L) c) a]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, snd_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsnd : (tangentCoords z (tangentOf hz (genDualBase_eq L) c) i).snd = c i :=
    snd_tangentCoords_tangentOf hz (genDualBase_eq L) c i
  change (TrivSqZeroExt.inl (m a j i) * tangentCoords z (tangentOf hz (genDualBase_eq L) c) i).snd =
    m a j i * c i
  rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, hsnd, smul_zero,
    add_zero, smul_eq_mul]

lemma genTangentMap_mulVec_of_isLinear
    {qA : (Over.map (genericBase L)).obj X ⟶ A} {qB : (Over.map (genericBase L)).obj Y ⟶ B}
    (hqA : IsGroupBaseChange (R := O) (genericBase L) qA)
    (hqB : IsGroupBaseChange (R := O) (genericBase L) qB)
    (f : X ⟶ Y) [hf : IsLinear (R := O) f]
    (hz : IsLieChart A (genericBase L) V z m)
    (hz' : IsLieChart B (genericBase L) V' z' m')
    (a : O) (c : ι → L) :
    genTangentMap hqA hqB f z' hz (genDualBase_eq L) ((m a) *ᵥ c) =
      (m' a) *ᵥ genTangentMap hqA hqB f z' hz (genDualBase_eq L) c := by
  have : IsAdditive f := hf.toIsAddMonHom
  have hlin : (a • 𝟙 X) ≫ f = f ≫ (a • 𝟙 Y) := by
    rw [hf.smul_id_comp a, ModuleObj.comp_smul, Category.comp_id]
  have hEq : genTangentMap hqA hqB ((a • 𝟙 X) ≫ f) z' hz (genDualBase_eq L) c =
      genTangentMap hqA hqB (f ≫ (a • 𝟙 Y)) z' hz (genDualBase_eq L) c := by
    funext j
    simp only [genTangentMap, GenHom.genTangentMap, GenHom.genPush, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, AddMonoidHom.mk'_apply, pushPoint_comp_hom, hlin]
  rw [← genTangentMap_smul_id hqA hz a c, ← genTangentMap_comp hqA hqA hqB (a • 𝟙 X) f hz hz c,
    hEq, genTangentMap_comp hqA hqB hqB f (a • 𝟙 Y) hz hz' c,
    genTangentMap_smul_id hqB hz' a]

/-- **Complex chain rule along a generic-fibre morphism `f : X ⟶ Y`** via `GenHom.genTangentMap_eq_mulVec`. -/
theorem fderiv_chart_comp_genericHom_eq_mulVec [DecidableEq ι]
    {qA : (Over.map (genericBase L)).obj X ⟶ A} {qB : (Over.map (genericBase L)).obj Y ⟶ B}
    (hqA : IsGroupBaseChange (R := O) (genericBase L) qA)
    (hqB : IsGroupBaseChange (R := O) (genericBase L) qB)
    (f : X ⟶ Y) [IsAdditive f]
    (hz : IsLieChart A (genericBase L) V z m)
    (hz' : IsLieChart B (genericBase L) V' z' m')
    (σ : L →+* ℂ)
    {X_C Y_C : Over (Spec (of ℂ))} [AddObj X_C] [AddObj Y_C]
    (u : (Over.map (specMap σ)).obj X_C ⟶ X)
    (v : (Over.map (specMap σ)).obj Y_C ⟶ Y)
    (f_C : X_C ⟶ Y_C) [IsAdditive f_C]
    (hf_comm : f_C.left ≫ v.left = u.left ≫ f.left)
    {P_sp : Type} [FinComplexSpace P_sp]
    (e_X : P_sp →+ (Over.mk (𝟙 (Spec (of ℂ))) ⟶ X_C))
    (he_X : HolomorphicAt (fun w ↦ (e_X w).left) 0)
    (e_A : P_sp →+ (Over.mk (Arakelov.complexBase σ) ⟶ A))
    (e_B : P_sp →+ (Over.mk (Arakelov.complexBase σ) ⟶ B))
    (he_A : ∀ w, (e_A w).left = (e_X w).left ≫ u.left ≫ qA.left)
    (he_B : ∀ w, (e_B w).left = (e_X w).left ≫ f_C.left ≫ v.left ≫ qB.left)
    (dir : P_sp) :
    (fun j ↦ fderiv ℂ (fun w ↦ PointFn.ofSection (z' j) (of ℂ) (e_B w).left) 0 dir) =
      ((LinearMap.toMatrix' (genTangentMapₗ hqA hqB f z' hz hz' (genDualBase_eq L))).map σ) *ᵥ
        (fun i ↦ fderiv ℂ (fun w ↦ PointFn.ofSection (z i) (of ℂ) (e_A w).left) 0 dir) := by
  have heA_hol : HolomorphicAt (fun w ↦ (e_A w).left) 0 := by
    have hfun : (fun w ↦ (e_A w).left) = fun w ↦ (e_X w).left ≫ (u.left ≫ qA.left) := funext he_A
    rw [hfun]; exact he_X.comp_hom (u.left ≫ qA.left)
  have heB_hol : HolomorphicAt (fun w ↦ (e_B w).left) 0 := by
    have hfun : (fun w ↦ (e_B w).left) = fun w ↦ (e_X w).left ≫ (f_C.left ≫ v.left ≫ qB.left) :=
      funext he_B
    rw [hfun]; exact he_X.comp_hom (f_C.left ≫ v.left ≫ qB.left)
  obtain ⟨t, ht, yA, hjetA, hyA, hcoordsA⟩ := exists_tangent_of_jet (O := O) σ e_A heA_hol dir
  obtain ⟨t', ht', yB, hjetB, -, hcoordsB⟩ := exists_tangent_of_jet (O := O) σ e_B heB_hol dir
  obtain rfl : t = t' := ht.symm.trans ht'
  obtain ⟨τX, hτX⟩ := he_X.exists_isJet (M := ℂ) (LinearMap.applyₗ dir)
  have hτX_base : τX ≫ X_C.hom = specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) :=
    hτX.comp_base_eq (s := X_C.hom) (b := 𝟙 (Spec (of ℂ))) fun w ↦ Over.w (e_X w)
  have h_u_base : (τX ≫ u.left) ≫ X.hom = Spec.map (ofHom σ ≫ ofHom (inlHom ℂ ℂ)) := by
    rw [Category.assoc, Over.w u]
    change τX ≫ (X_C.hom ≫ specMap σ) = _
    rw [← Category.assoc, hτX_base]
    change Spec.map (ofHom (inlHom ℂ ℂ)) ≫ Spec.map (ofHom σ) = _
    rw [← Spec.map_comp]
  let yX : Over.mk (Spec.map (ofHom σ ≫ ofHom (inlHom ℂ ℂ))) ⟶ X :=
    Over.homMk (τX ≫ u.left) h_u_base
  have hyA_eq : pushPoint qA ht yX = yA := by
    apply Over.OverMorphism.ext
    have hjet1 : IsJet (fun w ↦ (e_A w).left) 0 (LinearMap.applyₗ dir)
        (τX ≫ (u.left ≫ qA.left)) := by
      have hfun : (fun w ↦ (e_A w).left) = fun w ↦ (e_X w).left ≫ (u.left ≫ qA.left) := funext he_A
      rw [hfun]; exact hτX.comp_hom (u.left ≫ qA.left)
    exact (hjet1.unique hjetA).trans rfl
  have hyB_eq : pushPoint ((Over.map (genericBase L)).map f ≫ qB) ht yX = yB := by
    rw [pushPoint_comp_hom]
    apply Over.OverMorphism.ext
    have hjet2 : IsJet (fun w ↦ (e_B w).left) 0 (LinearMap.applyₗ dir)
        (τX ≫ (f_C.left ≫ v.left ≫ qB.left)) := by
      have hfun : (fun w ↦ (e_B w).left) = fun w ↦ (e_X w).left ≫ (f_C.left ≫ v.left ≫ qB.left) :=
        funext he_B
      rw [hfun]; exact hτX.comp_hom (f_C.left ≫ v.left ≫ qB.left)
    have hleft : (pushPoint qB ht (yX ≫ f)).left = τX ≫ (f_C.left ≫ v.left ≫ qB.left) := by
      change (τX ≫ u.left) ≫ f.left ≫ qB.left = _
      rw [Category.assoc, ← Category.assoc u.left f.left qB.left, ← hf_comm, Category.assoc]
    exact hleft.trans (hjet2.unique hjetB)
  have hyX_symm : (hqA.pushAddEquiv ht).symm yA = yX := by
    apply (hqA.pushAddEquiv ht).injective
    rw [AddEquiv.apply_symm_apply]
    exact hyA_eq.symm
  have htanA : tangentOf hz ht (fun i ↦ (tangentCoords z yA i).snd) = yA :=
    (eq_tangentOf hz ht hyA).symm
  have h_eval := GenHom.genTangentMap_eq_mulVec hqA (isAdditivePush_comp_hom hqB f) hz hz' ht
    (fun i ↦ (tangentCoords z yA i).snd)
  funext j
  have h1 := hcoordsB z' hz' j
  have h2 (i : ι) := hcoordsA z hz i
  have hvec : (fun i ↦ (tangentCoords z yA i).snd) =
      (fun i ↦ fderiv ℂ (fun w ↦ PointFn.ofSection (z i) (of ℂ) (e_A w).left) 0 dir) :=
    funext h2
  rw [← h1, ← hyB_eq, ← hyX_symm, ← htanA]
  exact (congrFun h_eval j).trans (by rw [hvec]; rfl)

end GenericTangentMap

section GenericTangentMapAbelian

open New.Arakelov

/-- **Integral Lie-lattice preservation via `Lib.CM.Colmez.GenericHomLieLattice.map_genTangentMap_lieLattice_le`.** -/
theorem genTangentMap_mem_lieLattice
    {L : Type} [Field L] [NumberField L]
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B]
    {X Y : Over (Spec (of L))} [AddObj X] [AddObj Y] [ModuleObj O X] [ModuleObj O Y]
    {ι ι' : Type} [Fintype ι] [Fintype ι']
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of L)}
    {V' : B.left.Opens} {z' : ι' → Γ(B.left, V')} {m' : O → Matrix ι' ι' (of L)}
    {d d' : ℕ}
    (_ : SmoothOfRelativeDimension d A.hom) (dimB : SmoothOfRelativeDimension d' B.hom)
    {qA : (Over.map (genericBase L)).obj X ⟶ A} {qB : (Over.map (genericBase L)).obj Y ⟶ B}
    (hqA : IsGroupBaseChange (R := O) (genericBase L) qA)
    (hqB : IsGroupBaseChange (R := O) (genericBase L) qB)
    (f : X ⟶ Y) [IsAdditive f]
    (hz : IsLieChart A (genericBase L) V z m)
    (hz' : IsLieChart B (genericBase L) V' z' m')
    {c : ι → L} (hc : c ∈ lieLattice A z) :
    genTangentMap hqA hqB f z' hz (genDualBase_eq L) c ∈ lieLattice B z' :=
  GenHom.map_genTangentMap_lieLattice_le hqA (isAdditivePush_comp_hom hqB f)
    (hasDivisorialPoints_of_smooth (A := A)) dimB hz hz' ⟨c, hc, rfl⟩

end GenericTangentMapAbelian

/-! ## §5. Prime-by-Prime Eigenline Tangent-Ideal Identification -/

section EigenIdeal

open New.Arakelov

/-- **Dedekind-domain prime-by-prime ideal identification using only primes dividing `𝔨.absNorm`:**
if `c_f, c_g : 𝓞 L` satisfy `c_f * c_g = 𝔨.absNorm` and for every prime `p ∈ 𝔨.absNorm.primeFactors`
there exist a prime-to-`p` ideal `𝔮 ⊆ 𝓞 E`, nonzero `α : 𝓞 E` with `𝔨 * 𝔮 = Ideal.span {α}`, and
`c_ψ, c_ψ' : 𝓞 L` with `c_f * c_ψ = embO α` and `c_ψ * c_ψ' = 𝔮.absNorm`, then
`Ideal.span {c_f} = Ideal.map embO 𝔨`. -/
theorem eigenScalar_span_eq_map_kernelIdeal
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    (emb : E →+* L) {𝔨 : Ideal (𝓞 E)} (h𝔨 : 𝔨 ≠ ⊥)
    (c_f c_g : 𝓞 L) (hfg : c_f * c_g = (𝔨.absNorm : 𝓞 L))
    (hcomp : ∀ p ∈ 𝔨.absNorm.primeFactors,
      ∃ (𝔮 : Ideal (𝓞 E)) (α : 𝓞 E) (c_ψ c_ψ' : 𝓞 L),
        p.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} ∧
        c_f * c_ψ = ringOfIntegersMap emb α ∧
        c_ψ * c_ψ' = (𝔮.absNorm : 𝓞 L)) :
    Ideal.span {c_f} = Ideal.map (ringOfIntegersMap emb) 𝔨 := by
  let embO : 𝓞 E →+* 𝓞 L := ringOfIntegersMap emb
  let I_map : Ideal (𝓞 L) := Ideal.map embO 𝔨
  have hN_ne : 𝔨.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 h𝔨
  have hN_O_ne : (𝔨.absNorm : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 hN_ne
  have hcf_ne : c_f ≠ 0 := fun h0 ↦ hN_O_ne (by rw [← hfg, h0, zero_mul])
  have hcf_span_ne : (Ideal.span {c_f} : Ideal (𝓞 L)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hcf_ne
  have hImap_ne : I_map ≠ ⊥ := by
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔨
    intro hbot
    have hmem : embO a ∈ (⊥ : Ideal (𝓞 L)) := hbot ▸ Ideal.mem_map_of_mem embO ha_mem
    rw [Ideal.mem_bot] at hmem
    exact ha_ne (RingOfIntegers.ext ((map_eq_zero_iff emb emb.injective).1
      (congrArg ((↑) : 𝓞 L → L) hmem)))
  have hmult_eq (𝔓 : Ideal (𝓞 L)) (h𝔓_prime : 𝔓.IsPrime) (h𝔓_ne : 𝔓 ≠ ⊥) :
      multiplicity 𝔓 (Ideal.span {c_f} : Ideal (𝓞 L)) = multiplicity 𝔓 I_map := by
    have h𝔓_max : 𝔓.IsMaximal := h𝔓_prime.isMaximal h𝔓_ne
    have h𝔓_pr : Prime 𝔓 := Ideal.prime_of_isPrime h𝔓_ne h𝔓_prime
    obtain ⟨p, hp_prime, hp_mem⟩ := ERH.MarkedCotangent.exists_prime_natCast_mem h𝔓_prime
      (Ideal.absNorm 𝔓) (mt Ideal.absNorm_eq_zero_iff.1 h𝔓_ne) (Ideal.absNorm_mem 𝔓)
    have hcop_notMem {m : ℕ} (hcop : p.Coprime m) : (m : 𝓞 L) ∉ 𝔓 := by
      intro hm_mem
      have hbez := Nat.gcd_eq_gcd_ab p m
      rw [hcop.gcd_eq_one] at hbez
      have h1 : (1 : 𝓞 L) = (p : 𝓞 L) * (Nat.gcdA p m : 𝓞 L) + (m : 𝓞 L) * (Nat.gcdB p m : 𝓞 L) := by
        have hc := congrArg (Int.cast : ℤ → 𝓞 L) hbez
        simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using hc
      have h1_mem : (1 : 𝓞 L) ∈ 𝔓 := by
        rw [h1]
        exact 𝔓.add_mem (𝔓.mul_mem_right _ hp_mem) (𝔓.mul_mem_right _ hm_mem)
      exact h𝔓_max.ne_top (Ideal.eq_top_of_isUnit_mem 𝔓 h1_mem isUnit_one)
    by_cases hp_dvd : p ∣ 𝔨.absNorm
    · have hp_pf : p ∈ 𝔨.absNorm.primeFactors := Nat.mem_primeFactors.2 ⟨hp_prime, hp_dvd, hN_ne⟩
      obtain ⟨𝔮, α, c_ψ, c_ψ', hcop, hα_ne, h𝔨𝔮, hcfψ, hcψψ'⟩ := hcomp p hp_pf
      have h𝔮_ne : 𝔮 ≠ ⊥ := by
        intro hbot
        rw [hbot, Ideal.mul_bot] at h𝔨𝔮
        exact hα_ne (Ideal.span_singleton_eq_bot.1 h𝔨𝔮.symm)
      have hNq_ne : 𝔮.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 h𝔮_ne
      have hcψ_ne : c_ψ ≠ 0 := fun h0 ↦ (Nat.cast_ne_zero (R := 𝓞 L).2 hNq_ne)
        (by rw [← hcψψ', h0, zero_mul])
      have hcψ_span_ne : (Ideal.span {c_ψ} : Ideal (𝓞 L)) ≠ ⊥ :=
        mt Ideal.span_singleton_eq_bot.1 hcψ_ne
      let J_map : Ideal (𝓞 L) := Ideal.map embO 𝔮
      have hJmap_ne : J_map ≠ ⊥ := by
        obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔮_ne
        intro hbot
        have hmem : embO a ∈ (⊥ : Ideal (𝓞 L)) := hbot ▸ Ideal.mem_map_of_mem embO ha_mem
        rw [Ideal.mem_bot] at hmem
        exact ha_ne (RingOfIntegers.ext ((map_eq_zero_iff emb emb.injective).1
          (congrArg ((↑) : 𝓞 L → L) hmem)))
      have hprod_eq : (Ideal.span {c_f} : Ideal (𝓞 L)) * Ideal.span {c_ψ} = I_map * J_map := by
        rw [Ideal.span_singleton_mul_span_singleton, hcfψ, ← Ideal.map_mul, h𝔨𝔮, Ideal.map_span,
          Set.image_singleton]
      have hNq_not : (𝔮.absNorm : 𝓞 L) ∉ 𝔓 := hcop_notMem hcop
      have hndvd_cψ : ¬𝔓 ∣ (Ideal.span {c_ψ} : Ideal (𝓞 L)) := by
        rw [Ideal.dvd_iff_le]
        intro hle
        exact hNq_not (hle (hcψψ' ▸ Ideal.mul_mem_right c_ψ' _ (Ideal.subset_span rfl)))
      have hndvd_J : ¬𝔓 ∣ J_map := by
        rw [Ideal.dvd_iff_le]
        intro hle
        have hcast : (𝔮.absNorm : 𝓞 L) = embO (𝔮.absNorm : 𝓞 E) := (map_natCast embO _).symm
        exact hNq_not (hle (hcast ▸ Ideal.mem_map_of_mem embO (Ideal.absNorm_mem 𝔮)))
      have hfin1 := FiniteMultiplicity.of_prime_left h𝔓_pr (mul_ne_zero hcf_span_ne hcψ_span_ne)
      have hfin2 := FiniteMultiplicity.of_prime_left h𝔓_pr (mul_ne_zero hImap_ne hJmap_ne)
      have hm := congrArg (multiplicity 𝔓) hprod_eq
      rw [multiplicity_mul h𝔓_pr hfin1, multiplicity_mul h𝔓_pr hfin2,
        multiplicity_eq_zero_of_not_dvd hndvd_cψ, multiplicity_eq_zero_of_not_dvd hndvd_J,
        add_zero, add_zero] at hm
      exact hm
    · have hcop : p.Coprime 𝔨.absNorm := hp_prime.coprime_iff_not_dvd.2 hp_dvd
      have hN_not : (𝔨.absNorm : 𝓞 L) ∉ 𝔓 := hcop_notMem hcop
      have hndvd_cf : ¬𝔓 ∣ (Ideal.span {c_f} : Ideal (𝓞 L)) := by
        rw [Ideal.dvd_iff_le]
        intro hle
        exact hN_not (hle (hfg ▸ Ideal.mul_mem_right c_g _ (Ideal.subset_span rfl)))
      have hndvd_I : ¬𝔓 ∣ I_map := by
        rw [Ideal.dvd_iff_le]
        intro hle
        have hcast : (𝔨.absNorm : 𝓞 L) = embO (𝔨.absNorm : 𝓞 E) := (map_natCast embO _).symm
        exact hN_not (hle (hcast ▸ Ideal.mem_map_of_mem embO (Ideal.absNorm_mem 𝔨)))
      rw [multiplicity_eq_zero_of_not_dvd hndvd_cf, multiplicity_eq_zero_of_not_dvd hndvd_I]
  have hfac_eq :
      UniqueFactorizationMonoid.normalizedFactors (Ideal.span {c_f} : Ideal (𝓞 L)) =
        UniqueFactorizationMonoid.normalizedFactors I_map := by
    ext 𝔓
    by_cases h𝔓 : 𝔓.IsPrime ∧ 𝔓 ≠ ⊥
    · have h𝔓_pr : Prime 𝔓 := Ideal.prime_of_isPrime h𝔓.2 h𝔓.1
      have hcnt (J : Ideal (𝓞 L)) (hJ : J ≠ ⊥) :
          Multiset.count 𝔓 (UniqueFactorizationMonoid.normalizedFactors J) = multiplicity 𝔓 J := by
        have hfin := FiniteMultiplicity.of_prime_left h𝔓_pr hJ
        have hem := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
          h𝔓_pr.irreducible hJ
        rw [hfin.emultiplicity_eq_multiplicity, normalize_eq] at hem
        exact (Nat.cast_injective hem).symm
      rw [hcnt _ hcf_span_ne, hcnt _ hImap_ne, hmult_eq 𝔓 h𝔓.1 h𝔓.2]
    · have hzero (J : Ideal (𝓞 L)) (hJ : J ≠ ⊥) :
          Multiset.count 𝔓 (UniqueFactorizationMonoid.normalizedFactors J) = 0 := by
        refine Multiset.count_eq_zero.2 fun hmem ↦ h𝔓 ?_
        have h1 := (Ideal.mem_normalizedFactors_iff hJ).1 hmem
        exact ⟨h1.1, fun h0 ↦ hJ (le_bot_iff.1 (h0 ▸ h1.2))⟩
      rw [hzero _ hcf_span_ne, hzero _ hImap_ne]
  change Ideal.span {c_f} = I_map
  rw [← Ideal.prod_normalizedFactors_eq_self hcf_span_ne,
    ← Ideal.prod_normalizedFactors_eq_self hImap_ne, hfac_eq]

end EigenIdeal

/-! ## §6. Polarized Comparison Maps with Eigenline Tangent Formula Tangent Scalar & Complex Base Change -/

section EigenlineSystem

open New.Arakelov

private def ringOfIntegersEquivOfAlgEquiv {L : Type} [Field L] [NumberField L]
    (σ : L ≃ₐ[ℚ] L) : 𝓞 L ≃+* 𝓞 L where
  toFun := ringOfIntegersMap σ.toRingHom
  invFun := ringOfIntegersMap σ.symm.toRingHom
  left_inv a := RingOfIntegers.ext (σ.symm_apply_apply (a : L))
  right_inv a := RingOfIntegers.ext (σ.apply_symm_apply (a : L))
  map_mul' := map_mul (ringOfIntegersMap σ.toRingHom)
  map_add' := map_add (ringOfIntegersMap σ.toRingHom)

private lemma exists_ringOfIntegers_ne_of_phi_ne
    {E : Type} [Field E] [CMType E]
    {i j : InfinitePlace E} (hij : i ≠ j) :
    ∃ a : 𝓞 E, Φ i (a : E) ≠ Φ j (a : E) := by
  by_contra h
  push Not at h
  have hE : Φ i = Φ j := RingHom.ext fun x ↦ by
    obtain ⟨a, d, hd, hdiv⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
    rw [← hdiv, map_div₀, map_div₀, h a, h d]
  have hmk : InfinitePlace.mk (Φ i) = InfinitePlace.mk (Φ j) := congrArg InfinitePlace.mk hE
  rw [mk_Φ i, mk_Φ j] at hmk
  exact hij hmk

private lemma exists_eigenScalar_of_diagonal_action
    {E L : Type} [Field E] [CMType E] [Field L] [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : GL ι L) (m : 𝓞 E → Matrix ι ι L) (emb : ι → E →+* L)
    (hemb_distinct : ∀ j₁ j₂ : ι, j₁ ≠ j₂ → ∃ a : 𝓞 E, emb j₁ (a : E) ≠ emb j₂ (a : E))
    (hdiag : ∀ (a : 𝓞 E) (j : ι),
      m a *ᵥ (M.val *ᵥ Pi.single j 1) = emb j (a : E) • (M.val *ᵥ Pi.single j 1))
    (j₀ : ι) (v : ι → L)
    (hv : ∀ a : 𝓞 E, m a *ᵥ v = emb j₀ (a : E) • v) :
    ∃ d : L, v = d • (M.val *ᵥ Pi.single j₀ 1) := by
  let u : ι → L := M⁻¹.val *ᵥ v
  have hv_eq : v = M.val *ᵥ u := by
    change v = M.val *ᵥ (M⁻¹.val *ᵥ v)
    rw [Matrix.mulVec_mulVec]
    have h1 : M.val * M⁻¹.val = 1 := Units.mul_inv M
    rw [h1, Matrix.one_mulVec]
  have hv_sum : v = ∑ j : ι, u j • (M.val *ᵥ Pi.single j 1) := by
    have hu_sum : u = ∑ j : ι, u j • (Pi.single j 1 : ι → L) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv_eq, hu_sum]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Matrix.mulVec_smul M.val (u j) (Pi.single j 1)
  have hu_zero (j : ι) (hj : j ≠ j₀) : u j = 0 := by
    obtain ⟨a, ha⟩ := hemb_distinct j j₀ hj
    have h1 : m a *ᵥ v = ∑ k : ι, (emb k (a : E) * u k) • (M.val *ᵥ Pi.single k 1) := by
      conv_lhs => rw [hv_sum]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_smul, hdiag a k, smul_smul, mul_comm]
    have h2 : emb j₀ (a : E) • v = ∑ k : ι, (emb j₀ (a : E) * u k) • (M.val *ᵥ Pi.single k 1) := by
      conv_lhs => rw [hv_sum]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ smul_smul _ _ _
    have h3 : M.val *ᵥ (fun k ↦ emb k (a : E) * u k) = M.val *ᵥ (fun k ↦ emb j₀ (a : E) * u k) := by
      have hexp (c : ι → L) : M.val *ᵥ c = ∑ k : ι, c k • (M.val *ᵥ Pi.single k 1) := by
        have hc : c = ∑ k : ι, c k • (Pi.single k 1 : ι → L) := by
          funext l; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hc]
        rw [Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun k _ ↦ Matrix.mulVec_smul M.val (c k) (Pi.single k 1)
      rw [hexp, hexp, ← h1, ← h2, hv a]
    have h4 := congrFun (Matrix.mulVec_injective_iff_isUnit.2 M.isUnit h3) j
    have hsub : (emb j (a : E) - emb j₀ (a : E)) * u j = 0 := by
      rw [sub_mul, sub_eq_zero]
      exact h4
    exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 ha)
  refine ⟨u j₀, ?_⟩
  rw [hv_sum, Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [hu_zero j hj, zero_smul])
    (fun h ↦ absurd (Finset.mem_univ j₀) h)]

private lemma span_image_incl_eq_singleton
    {F L_base L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L_base] [NumberField L]
    (hFLb : F ≤ L_base) (hLbL : L_base ≤ L) (S_set : Set F) (b : L_base)
    (hspan : Submodule.span (𝓞 L_base) (IntermediateField.inclusion hFLb '' S_set) =
      Submodule.span (𝓞 L_base) {b}) :
    Submodule.span (𝓞 L) (IntermediateField.inclusion (hFLb.trans hLbL) '' S_set) =
      Submodule.span (𝓞 L) {IntermediateField.inclusion hLbL b} := by
  let incLbL := IntermediateField.inclusion hLbL
  let incLbL_O : 𝓞 L_base →+* 𝓞 L := ringOfIntegersMap incLbL.toRingHom
  have hsmul (r : 𝓞 L_base) (x : L_base) : incLbL (r • x) = incLbL_O r • incLbL x := by
    change incLbL ((r : L_base) * x) = (incLbL_O r : L) * incLbL x
    rw [map_mul]; rfl
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have hmem : IntermediateField.inclusion hFLb x ∈ Submodule.span (𝓞 L_base) {b} :=
      hspan ▸ Submodule.subset_span ⟨x, hx, rfl⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
    refine Submodule.mem_span_singleton.2 ⟨incLbL_O r, ?_⟩
    have h1 := congrArg incLbL hr
    rw [hsmul] at h1
    exact h1
  · refine Submodule.span_le.2 ?_
    rintro _ rfl
    have hmem : b ∈ Submodule.span (𝓞 L_base) (IntermediateField.inclusion hFLb '' S_set) :=
      hspan.symm ▸ Submodule.subset_span rfl
    refine Submodule.span_induction (p := fun y _ ↦
        incLbL y ∈ Submodule.span (𝓞 L) (IntermediateField.inclusion (hFLb.trans hLbL) '' S_set))
      ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨x, hx, rfl⟩
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx; rw [hsmul]; exact Submodule.smul_mem _ (incLbL_O r) hx

private lemma mem_span_comp_algEquiv_iff
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {ι : Type} (j : K →+* L) (σ : L ≃ₐ[ℚ] L) (S_set : Set (ι → K)) (v : ι → L) :
    v ∈ Submodule.span (𝓞 L) ((fun c : ι → K ↦ (σ.toRingHom.comp j) ∘ c) '' S_set) ↔
      (σ.symm ∘ v) ∈ Submodule.span (𝓞 L) ((fun c : ι → K ↦ j ∘ c) '' S_set) := by
  let σO := ringOfIntegersEquivOfAlgEquiv σ
  have hsmul_fwd (r : 𝓞 L) (w : ι → L) : (fun i ↦ σ ((r • w) i)) = σO r • (σ ∘ w) := by
    funext i
    change σ ((r : L) * w i) = (σO r : L) * σ (w i)
    rw [map_mul]; rfl
  have hsmul_bwd (r : 𝓞 L) (w : ι → L) : (fun i ↦ σ.symm ((r • w) i)) = σO.symm r • (σ.symm ∘ w) := by
    funext i
    change σ.symm ((r : L) * w i) = (σO.symm r : L) * σ.symm (w i)
    rw [map_mul]; rfl
  constructor
  · intro hv
    refine Submodule.span_induction (p := fun w _ ↦
        (σ.symm ∘ w) ∈ Submodule.span (𝓞 L) ((fun c : ι → K ↦ j ∘ c) '' S_set))
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨c, hc, rfl⟩
      have hcomp : σ.symm ∘ ((σ.toRingHom.comp j) ∘ c) = j ∘ c := funext fun i ↦ σ.symm_apply_apply (j (c i))
      rw [hcomp]
      exact Submodule.subset_span ⟨c, hc, rfl⟩
    · have h0 : σ.symm ∘ (0 : ι → L) = 0 := funext fun _ ↦ map_zero σ.symm
      rw [h0]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      have hadd : σ.symm ∘ (x + y) = (σ.symm ∘ x) + (σ.symm ∘ y) := funext fun i ↦ map_add σ.symm (x i) (y i)
      rw [hadd]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      change (fun i ↦ σ.symm ((r • x) i)) ∈ _
      rw [hsmul_bwd]; exact Submodule.smul_mem _ (σO.symm r) hx
  · intro hv
    have hcomp_v : v = σ ∘ (σ.symm ∘ v) := funext fun i ↦ (σ.apply_symm_apply (v i)).symm
    rw [hcomp_v]
    refine Submodule.span_induction (p := fun w _ ↦
        (σ ∘ w) ∈ Submodule.span (𝓞 L) ((fun c : ι → K ↦ (σ.toRingHom.comp j) ∘ c) '' S_set))
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨c, hc, rfl⟩
      exact Submodule.subset_span ⟨c, hc, rfl⟩
    · have h0 : σ ∘ (0 : ι → L) = 0 := funext fun _ ↦ map_zero σ
      rw [h0]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      have hadd : σ ∘ (x + y) = (σ ∘ x) + (σ ∘ y) := funext fun i ↦ map_add σ (x i) (y i)
      rw [hadd]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      change (fun i ↦ σ ((r • x) i)) ∈ _
      rw [hsmul_fwd]; exact Submodule.smul_mem _ (σO r) hx

/-- The return of the given field isogeny pair on the prescribed complex
fibres. Its two composites are multiplication by the same positive integer.
The square with the specified projections determines the return uniquely. -/
theorem _root_.ERH.JointStageRealization.exists_complexNormComplement_of_fieldSquare
    {L O : Type} [Field L] [Ring O] {emb : L →+* ℂ}
    {A B : Over (Spec (.of L))} [AddObj A] [AddObj B] [ModuleObj O A] [ModuleObj O B]
    {X Y : Over (Spec (.of ℂ))} [IsAbelianScheme X] [IsAbelianScheme Y] [ModuleObj O X] [ModuleObj O Y]
    {p : (Over.map (specMap emb)).obj X ⟶ A} {q : (Over.map (specMap emb)).obj Y ⟶ B}
    (hp : IsGroupBaseChange (R := O) (specMap emb) p) (hq : IsGroupBaseChange (R := O) (specMap emb) q)
    {f : X ⟶ Y} {g : A ⟶ B} (h : B ⟶ A) [IsLinear (R := O) h] {N : ℕ} (positive : 0 < N)
    (square : p ≫ g = (Over.map (specMap emb)).map f ≫ q)
    (gh : g ≫ h = N • 𝟙 A) (hg : h ≫ g = N • 𝟙 B) :
    ∃! v : Y ⟶ X, IsLinear (R := O) v ∧ IsIsogeny v ∧ Etale v.left ∧
      q ≫ h = (Over.map (specMap emb)).map v ≫ p ∧ f ≫ v = N • 𝟙 X ∧ v ≫ f = N • 𝟙 Y := by
  obtain ⟨v, lin, back⟩ := pull_linear_hom_of_baseChange hq hp h
  have forward : g ≫ h = (N : O) • 𝟙 A := by simpa only [Nat.cast_smul_eq_nsmul] using gh
  have reverse : h ≫ g = (N : O) • 𝟙 B := by simpa only [Nat.cast_smul_eq_nsmul] using hg
  have fv : f ≫ v = N • 𝟙 X := by
    simpa only [Nat.cast_smul_eq_nsmul] using pull_comp_smul_of_baseChange hp square back forward
  have vf : v ≫ f = N • 𝟙 Y := by
    simpa only [Nat.cast_smul_eq_nsmul] using pull_comp_smul_of_baseChange hq back square reverse
  obtain ⟨isog, et⟩ := New.Variety.finiteEtale_of_isogeny_pair v f positive vf fv
  refine ⟨v, ⟨lin, isog, et, back, fv, vf⟩, ?_⟩
  rintro v' ⟨_, _, _, sq, _⟩
  exact hp.pointEquiv.injective (sq.symm.trans back)

private lemma lift_complex_hom_from_generic
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    {A : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A]
    {O : Type} [Ring O] [ModuleObj O A]
    {k₁ k₂ : 𝓞 K →+* L}
    (emb : L →+* ℂ)
    {η₁ η₂ : K →+* ℂ}
    (hη₁ : emb.comp k₁ = η₁.comp (algebraMap (𝓞 K) K))
    (hη₂ : emb.comp k₂ = η₂.comp (algebraMap (𝓞 K) K))
    (f_L : (Over.pullback (specMap k₁)).obj A ⟶ (Over.pullback (specMap k₂)).obj A)
    [hf_lin : IsLinear (R := O) f_L]
    (g_L : (Over.pullback (specMap k₂)).obj A ⟶ (Over.pullback (specMap k₁)).obj A)
    [IsLinear (R := O) g_L] {m : ℕ} (hm : 0 < m)
    (hfg : f_L ≫ g_L = (m : O) • 𝟙 _) (hgf : g_L ≫ f_L = (m : O) • 𝟙 _) :
    let X_L := (Over.pullback (specMap k₁)).obj A
    let Y_L := (Over.pullback (specMap k₂)).obj A
    let X_C := (Over.pullback (Arakelov.complexBase η₁)).obj A
    let Y_C := (Over.pullback (Arakelov.complexBase η₂)).obj A
    ∃ (u : (Over.map (specMap emb)).obj X_C ⟶ X_L)
      (v : (Over.map (specMap emb)).obj Y_C ⟶ Y_L)
      (f_C : X_C ⟶ Y_C) (_ : IsAdditive f_C) (g_C : Y_C ⟶ X_C) (_ : IsAdditive g_C),
      IsLinear (R := O) f_C ∧ IsIsogeny f_C ∧ Etale f_C.left ∧
      IsGroupBaseChange (R := O) (specMap emb) u ∧ IsGroupBaseChange (R := O) (specMap emb) v ∧
      u ≫ f_L = (Over.map (specMap emb)).map f_C ≫ v ∧
      u.left ≫ ((Over.mapPullbackAdj (specMap k₁)).counit.app A).left =
        ((Over.mapPullbackAdj (Arakelov.complexBase η₁)).counit.app A).left ∧
      v.left ≫ ((Over.mapPullbackAdj (specMap k₂)).counit.app A).left =
        ((Over.mapPullbackAdj (Arakelov.complexBase η₂)).counit.app A).left ∧
      IsLinear (R := O) g_C ∧ IsIsogeny g_C ∧ Etale g_C.left ∧
      v ≫ g_L = (Over.map (specMap emb)).map g_C ≫ u ∧ f_C ≫ g_C = m • 𝟙 X_C ∧ g_C ≫ f_C = m • 𝟙 Y_C ∧
      f_C.left ≫ v.left = u.left ≫ f_L.left ∧
      ∀ a : O, (a • 𝟙 X_C).left ≫ u.left = u.left ≫ (a • 𝟙 X_L).left := by
  let X_L := (Over.pullback (specMap k₁)).obj A
  let Y_L := (Over.pullback (specMap k₂)).obj A
  let X_C := (Over.pullback (Arakelov.complexBase η₁)).obj A
  let Y_C := (Over.pullback (Arakelov.complexBase η₂)).obj A
  have hpX := isGroupBaseChange_counit (O := O) (A := A) (Arakelov.complexBase η₁)
  have hpY := isGroupBaseChange_counit (O := O) (A := A) (Arakelov.complexBase η₂)
  have h1 : Arakelov.complexBase η₁ = specMap emb ≫ specMap k₁ :=
    (ModelDescent.spMap_comp_eq hη₁).symm
  have h2 : Arakelov.complexBase η₂ = specMap emb ≫ specMap k₂ :=
    (ModelDescent.spMap_comp_eq hη₂).symm
  obtain ⟨u, hu, hu_fst⟩ := ModelDescent.factor_linear_base_change (specMap emb) (specMap k₁)
    h1.symm hpX
  obtain ⟨v, hv, hv_fst⟩ := ModelDescent.factor_linear_base_change (specMap emb) (specMap k₂)
    h2.symm hpY
  obtain ⟨f_C, hlin, hf⟩ := pull_linear_hom_of_baseChange hu hv f_L
  obtain ⟨g_C, ⟨linear, reverse, etale, hg, fg, gf⟩, _⟩ :=
    ERH.JointStageRealization.exists_complexNormComplement_of_fieldSquare hu hv g_L hm hf
      (by simpa only [Nat.cast_smul_eq_nsmul] using hfg) (by simpa only [Nat.cast_smul_eq_nsmul] using hgf)
  obtain ⟨isog, et⟩ := New.Variety.finiteEtale_of_isogeny_pair f_C g_C hm fg gf
  refine ⟨u, v, f_C, hlin.toIsAddMonHom, g_C, linear.toIsAddMonHom, hlin, isog, et,
    hu, hv, hf, hu_fst, hv_fst, linear, reverse, etale, hg, fg, gf,
    congrArg Over.Hom.left hf.symm, fun a ↦ ?_⟩
  have hsm := (hu.linear (U := X_C)).map_smul a (𝟙 X_C)
  have hid : (Over.map (specMap emb)).map (𝟙 X_C) ≫ u = u := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hid] at hsm
  have hcomp : u ≫ (a • 𝟙 X_L) = a • u := by
    rw [ModuleObj.comp_smul, Category.comp_id]
  exact (congrArg Over.Hom.left (hsm.trans hcomp.symm))

/-- **Packaged CM-polarized comparison maps with eigenline tangent formula and kernel-ideal
identification** for a `ScaledReciprocity` `R` on a `MarkedPrincipalCMStage`, a CM-type-preserving
`σ : ℂ ≃+* ℂ`, and eigenline generators `β : P.Φ s → L_base`. -/
def HasCMPolarizedComparisonMaps
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    {m_act : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m_act)
    (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ)
    (L_base : IntermediateField ℚ ℂ) [NumberField L_base] (hRL_base : R.field ≤ L_base)
    (β : P.Φ s → L_base) : Prop :=
  let π := P.placePerm s σ hσ
  ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (_ : Normal ℚ L)
    (hLbL : L_base ≤ L)
    (𝔨 : Ideal (𝓞 (P.E s))) (r : 𝓞 (P.E s)) (M_mult n : ℕ) (b : Fin (n + 1) → 𝓞 (P.E s))
    (d_f : P.Φ s → L),
    let σ_L := ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal L σ
    let hRL : R.field ≤ L := hRL_base.trans hLbL
    let embE : P.Φ s → (P.E s →+* L) := fun τ ↦
      (IntermediateField.inclusion hRL).toRingHom.comp (R.cmEmbedding hw τ)
    let perm : Equiv.Perm (L →ₐ[ℚ] ℂ) :=
      { toFun := fun e ↦ e.comp σ_L.toAlgHom
        invFun := fun e ↦ e.comp σ_L.symm.toAlgHom
        left_inv := fun e ↦ AlgHom.ext fun x ↦ by simp
        right_inv := fun e ↦ AlgHom.ext fun x ↦ by simp }
    𝔨 ≠ ⊥ ∧
    Ideal.span {r} =
      𝔨 * Ideal.map (ERH.MarkedCMScaleConstancy.starRingEquivO (P.E s)).toRingHom 𝔨 ∧
    M_mult ≠ 0 ∧
    (M_mult : P.E s) * (r : P.E s) = ∑ c : Fin (n + 1), (b c : P.E s) * star (b c : P.E s) ∧
    (∀ i : P.Φ s, d_f i ≠ 0) ∧
    (∀ i : P.Φ s,
      ∃ hc_int : (IntermediateField.inclusion hLbL (β i) /
          σ_L (IntermediateField.inclusion hLbL (β (π.symm i)))) * d_f i ∈
          integralClosure ℤ L,
        Ideal.span {(⟨(IntermediateField.inclusion hLbL (β i) /
          σ_L (IntermediateField.inclusion hLbL (β (π.symm i)))) * d_f i, hc_int⟩ : 𝓞 L)} =
          Ideal.map (ringOfIntegersMap (embE i)) 𝔨) ∧
    (∀ (i : P.Φ s) (emb : L →ₐ[ℚ] ℂ),
      let ρ := emb.comp (IntermediateField.inclusion hRL)
      let ρ' := (perm emb).comp (IntermediateField.inclusion hRL)
      let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
      let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
      ∃ f : (Over.pullback (Arakelov.complexBase η)).obj S.principal.group ⟶
          (Over.pullback (Arakelov.complexBase η')).obj S.principal.group,
        ∃ _ : IsAdditive f,
          (letI := S.action
           let X := (Over.pullback (Arakelov.complexBase η)).obj S.principal.group
           let Lη := S.principal.line.pull ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left
           let Lη' := S.principal.line.pull ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left
           M_mult • Pic.pull f.left Lη'.picClass =
             ∑ c : Fin (n + 1), Pic.pull (b c • 𝟙 X).left Lη.picClass) ∧
          (R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i 1) =
            Pi.single (π.symm i) (emb (d_f i)))

/-- Integral lifts of the two specified generic arrows through their given
Cartesian projections. Both norm identities hold over the ring of integers. -/
def HasIntegralIsogenyModels {L D : Type} [Field L] [NumberField L] [Ring D]
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj D A] [ModuleObj D B]
    {X Y : Over (Spec (of L))}
    (p : (Over.map (genericBase L)).obj X ⟶ A)
    (q : (Over.map (genericBase L)).obj Y ⟶ B) (f : X ⟶ Y) (g : Y ⟶ X) (N : ℕ) : Prop :=
  ∃ (F : A ⟶ B) (G : B ⟶ A),
    IsLinear (R := D) F ∧ IsLinear (R := D) G ∧ IsIsogeny F ∧ IsIsogeny G ∧
    p ≫ F = (Over.map (genericBase L)).map f ≫ q ∧
    q ≫ G = (Over.map (genericBase L)).map g ≫ p ∧
    F ≫ G = N • 𝟙 A ∧ G ≫ F = N • 𝟙 B ∧
    (∀ F' : A ⟶ B, IsLinear (R := D) F' → p ≫ F' = (Over.map (genericBase L)).map f ≫ q → F' = F) ∧
    (∀ G' : B ⟶ A, IsLinear (R := D) G' → q ≫ G' = (Over.map (genericBase L)).map g ≫ p → G' = G)

private theorem integral_norm_composite {L D : Type} [Field L] [NumberField L] [Ring D]
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B] [ModuleObj D A]
    {X Y : Over (Spec (of L))} [AddObj X] [ModuleObj D X]
    {p : (Over.map (genericBase L)).obj X ⟶ A} {q : (Over.map (genericBase L)).obj Y ⟶ B}
    (hp : IsGroupBaseChange (R := D) (genericBase L) p)
    {f : X ⟶ Y} {g : Y ⟶ X} {F : A ⟶ B} {G : B ⟶ A}
    (sf : p ≫ F = (Over.map (genericBase L)).map f ≫ q)
    (sg : q ≫ G = (Over.map (genericBase L)).map g ≫ p)
    {N : ℕ} (fg : f ≫ g = N • 𝟙 X) : F ≫ G = N • 𝟙 A := by
  have : IsSchemeTheoreticallyDominant (genericBase L) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ (IsFractionRing.injective (𝓞 L) L)
  have : IsSchemeTheoreticallyDominant p.left := IsSchemeTheoreticallyDominant.of_isPullback hp.isPullback.flip
  have sf' : p.left ≫ F.left = f.left ≫ q.left := congrArg CommaMorphism.left sf
  have sg' : q.left ≫ G.left = g.left ≫ p.left := congrArg CommaMorphism.left sg
  apply Over.OverMorphism.ext
  apply ModelDescent.hom_ext_of_dominant A.hom ((F ≫ G).w.trans (N • 𝟙 A).w.symm) p.left
  calc
    p.left ≫ (F ≫ G).left = (f ≫ g).left ≫ p.left := by
      change p.left ≫ F.left ≫ G.left = (f.left ≫ g.left) ≫ p.left
      rw [← Category.assoc, sf', Category.assoc, sg', Category.assoc]
    _ = p.left ≫ (N • 𝟙 A).left := by rw [fg]; exact hp.nsmul_id_comp N

private theorem integral_isogeny_of_norm {S : Scheme.{0}} {A B : Over S}
    [IsAbelianScheme A] [IsAbelianScheme B] {F : A ⟶ B} [IsAdditive F] {G : B ⟶ A} {N : ℕ}
    (nonzero : N ≠ 0) (fg : F ≫ G = N • 𝟙 A) (gf : G ≫ F = N • 𝟙 B) : IsIsogeny F := by
  have := isFinite_nsmul_id A nonzero
  have : LocallyQuasiFinite (F.left ≫ G.left) := by rw [← Over.comp_left, fg]; infer_instance
  have : Surjective (G.left ≫ F.left) := by rw [← Over.comp_left, gf]; exact IsAbelianScheme.nsmul_surjective N nonzero
  exact isIsogeny_of_globalQuasiFinite F (.of_comp F.left G.left) (.of_comp G.left F.left)

/-- Extend both CM-linear arrows over the integers of their common field.
The norm composites descend by schematic density, so the extensions are
finite, flat and surjective even above prime divisors of the norm. -/
theorem integralIsogenies_of_norm_composites {L D : Type} [Field L] [NumberField L] [Ring D]
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj D A] [ModuleObj D B]
    {X Y : Over (Spec (of L))} [AddObj X] [AddObj Y] [ModuleObj D X] [ModuleObj D Y]
    {p : (Over.map (genericBase L)).obj X ⟶ A} {q : (Over.map (genericBase L)).obj Y ⟶ B}
    (hp : IsGroupBaseChange (R := D) (genericBase L) p) (hq : IsGroupBaseChange (R := D) (genericBase L) q)
    (f : X ⟶ Y) (g : Y ⟶ X) [IsLinear (R := D) f] [IsLinear (R := D) g] {N : ℕ}
    (nonzero : N ≠ 0) (fg : f ≫ g = N • 𝟙 X) (gf : g ≫ f = N • 𝟙 Y) :
    HasIntegralIsogenyModels (D := D) p q f g N := by
  obtain ⟨F, ⟨linF, sf⟩, uniqF⟩ := existsUnique_abelian_linearHom_numberField hp hq f
  obtain ⟨G, ⟨linG, sg⟩, uniqG⟩ := existsUnique_abelian_linearHom_numberField hq hp g
  have FG := integral_norm_composite hp sf sg fg
  have GF := integral_norm_composite hq sg sf gf
  exact ⟨F, G, linF, linG, integral_isogeny_of_norm nonzero FG GF, integral_isogeny_of_norm nonzero GF FG,
    sf, sg, FG, GF, fun F' h s ↦ uniqF F' ⟨h, s⟩, fun G' h s ↦ uniqG G' ⟨h, s⟩⟩

/-- The differentials of the comparison and its norm complement on the marked
eigenvectors over their field of definition, with the unique isogenies on the
integral models through the same chart projections. -/
def HasFieldAxisDifferentials
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K))
    {L : IntermediateField ℚ ℂ} [NumberField L] (inc : R.field ≤ L)
    (τ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (P.Φ s)) (N : ℕ) (d : P.Φ s → L) :
    let j := (IntermediateField.inclusion (R.extendsModel.trans inc)).toRingHom
    let e := j.comp (algebraMap (𝓞 TM.K) TM.K)
    let X := (Over.pullback (specMap e)).obj S.principal.group
    let Y := (Over.pullback (specMap (τ.toRingHom.comp e))).obj S.principal.group
    (X ⟶ Y) → (Y ⟶ X) → Prop := fun f g ↦
  letI := S.action
  let j := (IntermediateField.inclusion (R.extendsModel.trans inc)).toRingHom
  let j' := τ.toRingHom.comp j
  let A := (Over.pullback (specMap (ringOfIntegersMap j))).obj S.principal.group
  let B := (Over.pullback (specMap (ringOfIntegersMap j'))).obj S.principal.group
  let p := (Over.mapPullbackAdj (specMap (ringOfIntegersMap j))).counit.app S.principal.group
  let p' := (Over.mapPullbackAdj (specMap (ringOfIntegersMap j'))).counit.app S.principal.group
  let M := R.matrix.val.map (IntermediateField.inclusion inc).toRingHom
  let M' := M.map τ.toRingHom
  ∃ (q : (Over.map (genericBase L)).obj _ ⟶ A) (q' : (Over.map (genericBase L)).obj _ ⟶ B)
    (hq : IsGroupBaseChange (R := 𝓞 (P.E s)) _ q) (hq' : IsGroupBaseChange (R := 𝓞 (P.E s)) _ q')
    (hw : IsLieChart A (genericBase L) _ (pullChart p w) (fun a ↦ (m a).map j))
    (hw' : IsLieChart B (genericBase L) _ (pullChart p' w) (fun a ↦ (m a).map j'))
    (_ : IsAdditive f) (_ : IsAdditive g),
    q.left ≫ p.left = ((Over.mapPullbackAdj _).counit.app S.principal.group).left ∧
    q'.left ≫ p'.left = ((Over.mapPullbackAdj _).counit.app S.principal.group).left ∧
    HasIntegralIsogenyModels (D := 𝓞 (P.E s)) q q' f g N ∧
    ∀ z : P.Φ s → L,
      genTangentMap hq hq' f (pullChart p' w) hw (genDualBase_eq L) (M *ᵥ z) =
        M' *ᵥ (fun j ↦ z (π j) * d (π j)) ∧
      genTangentMap hq' hq g (pullChart p w) hw' (genDualBase_eq L) (M' *ᵥ z) =
        M *ᵥ (fun i ↦ z (π.symm i) * ((N : L) / d i))

open CategoryTheory.Limits in
/-- If a CM-linear isogeny has kernel the full $I$-torsion and its
composition with the return map is multiplication by $a$, the kernel of
the return map is the full $C$-torsion for $IC=(a)$, on every test scheme. -/
theorem _root_.ERH.JointStageRealization.normComplement_kernel_iff {O : Type} [CommRing O] {S : Scheme.{0}}
    {X Y : Over S} [AddObj X] [AddObj Y] [ModuleObj O X] [ModuleObj O Y]
    (g : X ⟶ Y) [IsLinear (R := O) g] [IsIsogeny g] (h : Y ⟶ X)
    {I C : Ideal O} {a : O} (composite : g ≫ h = a • 𝟙 X)
    (kernel : ∀ (U : Over S) (x : U ⟶ X), x ≫ g = 0 ↔ x ∈ Submodule.torsionBySet O _ I)
    (factor : I * C = Ideal.span {a}) (V : Over S) (y : V ⟶ Y) :
    y ≫ h = 0 ↔ y ∈ Submodule.torsionBySet O _ C := by
  let U := Over.mk (pullback.snd g.left y.left ≫ V.hom)
  let p : U ⟶ V := Over.homMk (pullback.snd g.left y.left) rfl
  let x : U ⟶ X := Over.homMk (pullback.fst g.left y.left) (by
    change pullback.fst g.left y.left ≫ X.hom = pullback.snd g.left y.left ≫ V.hom
    rw [← g.w, ← Category.assoc, pullback.condition, Category.assoc, y.w])
  have square : x ≫ g = p ≫ y := Over.OverMorphism.ext pullback.condition
  have : Epi p.left := Flat.epi_of_flat_of_surjective (pullback.snd g.left y.left)
  have : Epi p := Over.epi_of_epi_left p
  have detect {Z : Over S} [AddObj Z] (z : V ⟶ Z) : z = 0 ↔ p ≫ z = 0 := by
    rw [← cancel_epi p, AddMonObj.comp_zero]
  have read (c : O) : c • y = 0 ↔ (c • x) ≫ g = 0 := by
    rw [detect, ModuleObj.comp_smul, ← square, IsLinear.smul_comp]
  let ann := (Submodule.span O {x}).annihilator
  have killed (b : O) : b ∈ ann ↔ b • x = 0 := Submodule.mem_annihilator_span_singleton x b
  calc
    y ≫ h = 0 ↔ a • x = 0 := by
      rw [detect, ← Category.assoc, ← square, Category.assoc, composite, ModuleObj.comp_smul, Category.comp_id]
    _ ↔ I * C ≤ ann := by rw [factor, Ideal.span_singleton_le_iff_mem, killed]
    _ ↔ y ∈ Submodule.torsionBySet O _ C := by
      rw [Ideal.mul_le, Submodule.mem_torsionBySet_iff]
      constructor
      · intro hc c
        apply (read c).mpr
        apply (kernel U _).mpr
        exact (Submodule.mem_torsionBySet_iff _ _).mpr fun i ↦
          (mul_smul (i : O) (c : O) x) ▸ (killed _).mp (hc i i.property c c.property)
      · intro hy i hi c hc
        apply (killed _).mpr
        rw [mul_smul]
        exact (Submodule.mem_torsionBySet_iff _ _).mp
          ((kernel U _).mp ((read c).mp (hy ⟨c, hc⟩))) ⟨i, hi⟩

/-- An integral factor giving the principal norm ideal after multiplication by `I`.
For nonzero `I` this is the quotient of the principal norm ideal by `I`. -/
def normComplementIdeal {E : Type} [Field E] [NumberField E] (I : Ideal (𝓞 E)) : Ideal (𝓞 E) :=
  (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr I.absNorm_mem)).choose

/-- The absolute norm belongs to the kernel ideal, so its complementary ideal is integral. -/
theorem mul_normComplementIdeal {E : Type} [Field E] [NumberField E] (I : Ideal (𝓞 E)) :
    I * normComplementIdeal I = Ideal.span {(I.absNorm : 𝓞 E)} :=
  (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr I.absNorm_mem)).choose_spec.symm

/-- The test-scheme kernel and the integral finite idèle acting on the division
points of the return determine the same ideal on the original CM field. -/
def HasNormComplementReading
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {TM : ERH.ThetaModel P s} {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {η ξ : TM.K →+* ℂ} {l₁ l₂ : ℂ ≃+* ℂ} {m₁ m₂ : Matrix (P.Φ s) (P.Φ s) ℂ}
    (T : S.Periods (TM := TM) w η l₁ m₁) (V : S.Periods (TM := TM) w ξ l₂ m₂)
    (I : Ideal (𝓞 (P.E s))) (K : (𝔸f (P.E s))ˣ)
    (back : (Over.pullback (Arakelov.complexBase ξ)).obj S.principal.group ⟶
      (Over.pullback (Arakelov.complexBase η)).obj S.principal.group) : Prop :=
  letI := S.action
  (∀ (W : Over (Spec (.of ℂ))) (y : W ⟶ _), y ≫ back = 0 ↔
    y ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ (normComplementIdeal I)) ∧
  ∃ B : (𝔸f (P.E s))ˣ, B.val = I.absNorm • K.inv ∧ B.val ∈ Ô (P.E s) ∧
    (CMType.ideleDivisor (P.E s) B).val = (normComplementIdeal I : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)) ∧
    ∀ x : Unit → 𝔸f (P.E s), V.comparisonDivisionPoint (torsionClass x) ≫ back =
      T.comparisonDivisionPoint (torsionClass (B.val • x))

/-- At every embedding the two field maps induce a pair on the complex fibres
with the same norm composites. The forward map gives the signed Picard pullback.
The two maps act on the marked axes by `emb (d_f i)` and `emb (N / d_f i)`,
and on finite-adelic division classes by `K` and `N K⁻¹`, where `N = 𝔨.absNorm`.
The divisor and test-scheme kernel of the return use the same integral ideal at every embedding. -/
def HasSimultaneousCMPolarizedComparisonMaps
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    {m_act : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m_act)
    (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ)
    (L_base : IntermediateField ℚ ℂ) [NumberField L_base] (hRL_base : R.field ≤ L_base)
    (β : P.Φ s → L_base) : Prop :=
  let π := P.placePerm s σ hσ
  ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (_ : Normal ℚ L)
    (hLbL : L_base ≤ L)
    (𝔨 : Ideal (𝓞 (P.E s))) (r : 𝓞 (P.E s)) (M_mult n : ℕ) (b : Fin (n + 1) → 𝓞 (P.E s))
    (d_f : P.Φ s → L),
    let σ_L := ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal L σ
    let hRL : R.field ≤ L := hRL_base.trans hLbL
    let embE : P.Φ s → (P.E s →+* L) := fun τ ↦
      (IntermediateField.inclusion hRL).toRingHom.comp (R.cmEmbedding hw τ)
    let perm : Equiv.Perm (L →ₐ[ℚ] ℂ) :=
      { toFun := fun e ↦ e.comp σ_L.toAlgHom
        invFun := fun e ↦ e.comp σ_L.symm.toAlgHom
        left_inv := fun e ↦ AlgHom.ext fun x ↦ by simp
        right_inv := fun e ↦ AlgHom.ext fun x ↦ by simp }
    𝔨 ≠ ⊥ ∧
    Ideal.span {r} =
      𝔨 * Ideal.map (ERH.MarkedCMScaleConstancy.starRingEquivO (P.E s)).toRingHom 𝔨 ∧
    M_mult ≠ 0 ∧
    (M_mult : P.E s) * (r : P.E s) = ∑ c : Fin (n + 1), (b c : P.E s) * star (b c : P.E s) ∧
    (∀ i : P.Φ s, d_f i ≠ 0) ∧
    (∀ i : P.Φ s,
      ∃ hc_int : (IntermediateField.inclusion hLbL (β i) /
          σ_L (IntermediateField.inclusion hLbL (β (π.symm i)))) * d_f i ∈
          integralClosure ℤ L,
        Ideal.span {(⟨(IntermediateField.inclusion hLbL (β i) /
          σ_L (IntermediateField.inclusion hLbL (β (π.symm i)))) * d_f i, hc_int⟩ : 𝓞 L)} =
          Ideal.map (ringOfIntegersMap (embE i)) 𝔨) ∧
    (letI := S.action
     let k₁ := (IntermediateField.inclusion (R.extendsModel.trans hRL)).toRingHom.comp (algebraMap (𝓞 TM.K) TM.K)
     let k₂ := σ_L.toRingHom.comp k₁
     let X₀ := (Over.pullback (specMap k₁)).obj S.principal.group
     let Y₀ := (Over.pullback (specMap k₂)).obj S.principal.group
     ∃ (f₀ : X₀ ⟶ Y₀) (g₀ : Y₀ ⟶ X₀), IsLinear (R := 𝓞 (P.E s)) f₀ ∧ IsLinear (R := 𝓞 (P.E s)) g₀ ∧
       f₀ ≫ g₀ = (𝔨.absNorm : 𝓞 (P.E s)) • 𝟙 X₀ ∧ g₀ ≫ f₀ = (𝔨.absNorm : 𝓞 (P.E s)) • 𝟙 Y₀ ∧
       (∀ (U : Over (Spec (.of L))) (x : U ⟶ X₀), x ≫ f₀ = 0 ↔ x ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ 𝔨) ∧
       HasFieldAxisDifferentials R m_act hRL σ_L π 𝔨.absNorm d_f f₀ g₀ ∧
       ∀ emb : L →ₐ[ℚ] ℂ,
         let ρ := emb.comp (IntermediateField.inclusion hRL)
         let ρ' := (perm emb).comp (IntermediateField.inclusion hRL)
         let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
         let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
         let X := (Over.pullback (Arakelov.complexBase η)).obj S.principal.group
         let Y := (Over.pullback (Arakelov.complexBase η')).obj S.principal.group
         ∃ f : X ⟶ Y,
           ∃ (_ : IsAdditive f) (back : Y ⟶ X) (_ : IsAdditive back),
             (letI := S.action; IsLinear (R := 𝓞 (P.E s)) f) ∧ IsIsogeny f ∧ Etale f.left ∧
             (∃ (u : (Over.map (specMap emb.toRingHom)).obj X ⟶ X₀)
               (v : (Over.map (specMap emb.toRingHom)).obj Y ⟶ Y₀),
               IsGroupBaseChange (R := 𝓞 (P.E s)) (specMap emb.toRingHom) u ∧
               IsGroupBaseChange (R := 𝓞 (P.E s)) (specMap emb.toRingHom) v ∧
               u ≫ f₀ = (Over.map (specMap emb.toRingHom)).map f ≫ v ∧
               u.left ≫ ((Over.mapPullbackAdj (specMap k₁)).counit.app S.principal.group).left =
                 ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left ∧
               v.left ≫ ((Over.mapPullbackAdj (specMap k₂)).counit.app S.principal.group).left =
                 ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left ∧
               IsLinear (R := 𝓞 (P.E s)) back ∧ IsIsogeny back ∧ Etale back.left ∧
               v ≫ g₀ = (Over.map (specMap emb.toRingHom)).map back ≫ u ∧
               f ≫ back = 𝔨.absNorm • 𝟙 X ∧ back ≫ f = 𝔨.absNorm • 𝟙 Y) ∧
             (letI := S.action
              ∀ (U : Over (Spec (.of ℂ))) (x : U ⟶ X),
                x ≫ f = 0 ↔ x ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ 𝔨) ∧
             (letI := S.action
              ∃ z : ComplexPoint X, z ≫ f = 0 ∧ (∀ c : 𝓞 (P.E s), c • z = 0 ↔ c ∈ 𝔨) ∧
                ∀ y : ComplexPoint X, y ≫ f = 0 ↔ ∃ c : 𝓞 (P.E s), c • z = y) ∧
             (letI := S.action
              let Lη := S.principal.line.pull ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left
              let Lη' := S.principal.line.pull ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left
              M_mult • Pic.pull f.left Lη'.picClass =
                ∑ c : Fin (n + 1), Pic.pull (b c • 𝟙 X).left Lη.picClass) ∧
             (∀ i : P.Φ s, (R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i 1) =
               Pi.single (π.symm i) (emb (d_f i))) ∧
             (∀ i : P.Φ s, (R.reading ρ').tangentMap (R.reading ρ) back (Pi.single (π.symm i) 1) =
               Pi.single i (emb ((𝔨.absNorm : L) / d_f i))) ∧
             (∀ z : P.Φ s → ℂ,
               (R.reading ρ').periods.uniformisation.expMap (fun j ↦ z (π j) * emb (d_f (π j))) =
                 (R.reading ρ).periods.uniformisation.expMap z ≫ f) ∧
             ∃! r : (P.E s)ˣ,
               let T := (R.reading ρ).periods
               let V := (R.reading ρ').periods
               let K := principalIdele r * T.idele / V.idele
               (∀ j, T.vector (π j) * emb (d_f (π j)) = (R.reading ρ').lift (Φ j r.val) * V.vector j) ∧
                 K.val ∈ Ô (P.E s) ∧ (CMType.ideleDivisor (P.E s) K).val =
                   (𝔨 : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)) ∧
                 (∀ x : Unit → 𝔸f (P.E s), T.comparisonDivisionPoint (torsionClass x) ≫ f =
                   V.comparisonDivisionPoint (torsionClass (K.val • x))) ∧
                 (∀ x : Unit → 𝔸f (P.E s), V.comparisonDivisionPoint (torsionClass x) ≫ back =
                   T.comparisonDivisionPoint (torsionClass (𝔨.absNorm • (K.inv • x)))) ∧
                 HasNormComplementReading T V 𝔨 K back ∧
                 (let τ := (R.reading ρ).lift.symm.trans (R.reading ρ').lift
                  τ.toRingHom.comp η = η' ∧ ∀ x : Unit → 𝔸f (P.E s),
                    (T.comparisonDivisionPoint (torsionClass x) ≫ f).left ≫
                      ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left =
                      specMap τ.toRingHom ≫ (T.idealTorsion (torsionClass (K.val • x))).left) ∧
                 ∀ τ : ℂ ≃+* ℂ, τ.toRingHom.comp η = η' →
                   ∃! u, (R.reading ρ).ReadsDivisionAction (R.reading ρ') f K τ u)

private theorem normComplement_single {ι : Type} [DecidableEq ι] (G : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    {i j : ι} {a n : ℂ} (ha : a ≠ 0) (read : G (Pi.single j a) = n • Pi.single i 1) :
    G (Pi.single j 1) = Pi.single i (n / a) := by
  calc
    G (Pi.single j 1) = G (a⁻¹ • Pi.single j a) := by
      rw [← Pi.single_smul', smul_eq_mul, inv_mul_cancel₀ ha]
    _ = a⁻¹ • (n • Pi.single i 1) := by rw [map_smul, read]
    _ = Pi.single i (n / a) := by
      rw [smul_smul, ← Pi.single_smul', smul_eq_mul, mul_one, div_eq_inv_mul]

/-- The two complex tangent maps compose to the norm scalar. On every nonzero
forward eigenline coefficient, the return acts by the complementary coefficient. -/
theorem tangentMap_normComposite_axes
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s} {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {η ξ : TM.K →+* ℂ} {Z Z' : Matrix (P.Φ s) (P.Φ s) ℂ} {t t' : P.Φ s → ℂ}
    (A : S.PolarizedReading (TM := TM) w η Z t) (B : S.PolarizedReading (TM := TM) w ξ Z' t')
    {f : (Over.pullback (Arakelov.complexBase η)).obj S.principal.group ⟶
      (Over.pullback (Arakelov.complexBase ξ)).obj S.principal.group}
    {v : (Over.pullback (Arakelov.complexBase ξ)).obj S.principal.group ⟶
      (Over.pullback (Arakelov.complexBase η)).obj S.principal.group}
    [IsAdditive f] [IsAdditive v] {N : ℕ}
    (norm : f ≫ v = N • 𝟙 ((Over.pullback (Arakelov.complexBase η)).obj S.principal.group)) :
    (B.tangentMap A v).comp (A.tangentMap B f) = (N : ℂ) • ContinuousLinearMap.id ℂ (P.Φ s → ℂ) ∧
    ∀ (i j : P.Φ s) (a : ℂ), a ≠ 0 →
      A.tangentMap B f (Pi.single i 1) = Pi.single j a →
      B.tangentMap A v (Pi.single j 1) = Pi.single i ((N : ℂ) / a) := by
  let F := A.tangentMap B f
  let G := B.tangentMap A v
  have comp : G.comp F = (N : ℂ) • ContinuousLinearMap.id ℂ (P.Φ s → ℂ) := by
    apply A.periods.uniformisation.linear_ext
    intro z
    change A.periods.uniformisation.expMap (G (F z)) = A.periods.uniformisation.expMap ((N : ℂ) • z)
    rw [B.exp_tangentMap A v, A.exp_tangentMap B f, Category.assoc, norm, comp_nsmul,
      Category.comp_id, Nat.cast_smul_eq_nsmul, map_nsmul]
  refine ⟨comp, fun i j a nz axis ↦ ?_⟩
  apply normComplement_single G.toLinearMap nz
  exact (congrArg G axis.symm).trans (DFunLike.congr_fun comp _)

private theorem permuted_tangent_of_axes {I K V : Type*} [Fintype I] [DecidableEq I]
    [Field K] [AddCommGroup V] [Module K V] (Q B : (I → K) →ₗ[K] V)
    (π : Equiv.Perm I) (d : I → K)
    (axes : ∀ i, Q (Pi.single i 1) = B (Pi.single (π.symm i) (d i))) (z : I → K) :
    Q z = B (fun j ↦ z (π j) * d (π j)) := by
  have onSingle (i : I) : Q (Pi.single i (z i)) = B (Pi.single (π.symm i) (z i * d i)) := by
    have eqn := congrArg (fun v : V ↦ z i • v) (axes i)
    simpa only [← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one] using eqn
  calc
    Q z = ∑ i, Q (Pi.single i (z i)) := by rw [← map_sum, Finset.univ_sum_single]
    _ = ∑ i, B (Pi.single (π.symm i) (z i * d i)) := Finset.sum_congr rfl (fun i _ ↦ onSingle i)
    _ = B (fun j ↦ z (π j) * d (π j)) := by
      rw [← map_sum]
      apply congrArg B
      simpa only [Equiv.apply_symm_apply, Finset.univ_sum_single] using
        (π.symm.sum_comp (fun j ↦ Pi.single j (z (π j) * d (π j))))

/-- The same number-field isogeny supplies the calibrated coefficients for all columns. -/
theorem exists_simultaneous_cmPolarized_comparison_maps
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {m_act : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m_act)
    (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ)
    (L_base : IntermediateField ℚ ℂ) [NumberField L_base] (hRL_base : R.field ≤ L_base)
    (β : P.Φ s → L_base) (hβ0 : ∀ τ, β τ ≠ 0)
    (hβ_span :
      let Λ := ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
        (Arakelov.lieLattice S.principal.group w)
      ∀ τ : P.Φ s,
        Submodule.span (𝓞 L_base) (IntermediateField.inclusion hRL_base ''
            {c : R.field | (Pi.single τ c : P.Φ s → R.field) ∈ Λ}) =
          Submodule.span (𝓞 L_base) {β τ}) :
    HasSimultaneousCMPolarizedComparisonMaps R hw σ hσ L_base hRL_base β := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  let π := P.placePerm s σ hσ
  obtain ⟨L, hNFL, hNormL, hLbL, 𝔨, r, M_mult, n, b, f_L, hf_L, g_L, hg_L, h𝔨_ne, hr_span, hM_ne,
    hb_eq, hfg_L, hgf_L, hpic_L, hcomp_L⟩ :=
    exists_numberField_cmPolarized_isogeny_system R powers hw σ hσ L_base hRL_base
  let hRL : R.field ≤ L := hRL_base.trans hLbL
  let hKL : TM.K ≤ L := R.extendsModel.trans hRL
  let σ_L := ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal L σ
  let σ_O : 𝓞 L ≃+* 𝓞 L := ringOfIntegersEquivOfAlgEquiv σ_L
  let inc_KL : TM.K →+* L := (IntermediateField.inclusion hKL).toRingHom
  let inc_RL : R.field →+* L := (IntermediateField.inclusion hRL).toRingHom
  let inc_LbL : L_base →+* L := (IntermediateField.inclusion hLbL).toRingHom
  let inc_KL_O : 𝓞 TM.K →+* 𝓞 L := ringOfIntegersMap inc_KL
  let inc_KL_O' : 𝓞 TM.K →+* 𝓞 L := ringOfIntegersMap (σ_L.toRingHom.comp inc_KL)
  let k₁ : 𝓞 TM.K →+* L := inc_KL.comp (algebraMap (𝓞 TM.K) TM.K)
  let k₂ : 𝓞 TM.K →+* L := σ_L.toRingHom.comp k₁
  let X_L := (Over.pullback (specMap k₁)).obj S.principal.group
  let Y_L := (Over.pullback (specMap k₂)).obj S.principal.group
  let A_L := (Over.pullback (specMap inc_KL_O)).obj S.principal.group
  let B_L := (Over.pullback (specMap inc_KL_O')).obj S.principal.group
  let pA : (Over.map (specMap inc_KL_O)).obj A_L ⟶ S.principal.group :=
    (Over.mapPullbackAdj (specMap inc_KL_O)).counit.app S.principal.group
  let pB : (Over.map (specMap inc_KL_O')).obj B_L ⟶ S.principal.group :=
    (Over.mapPullbackAdj (specMap inc_KL_O')).counit.app S.principal.group
  have hpA : IsGroupBaseChange (R := 𝓞 (P.E s)) (specMap inc_KL_O) pA :=
    isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group) (specMap inc_KL_O)
  have hpB : IsGroupBaseChange (R := 𝓞 (P.E s)) (specMap inc_KL_O') pB :=
    isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group) (specMap inc_KL_O')
  have hpX_L := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group) (specMap k₁)
  have hpY_L := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group) (specMap k₂)
  have hk₁_fac : (algebraMap (𝓞 L) L).comp inc_KL_O = k₁ := RingHom.ext fun _ ↦ rfl
  have hk₂_fac : (algebraMap (𝓞 L) L).comp inc_KL_O' = k₂ := RingHom.ext fun _ ↦ rfl
  obtain ⟨qA, hqA, hqA_fst⟩ := ModelDescent.factor_linear_base_change (genericBase L)
    (specMap inc_KL_O) (ModelDescent.spMap_comp_eq hk₁_fac) hpX_L
  obtain ⟨qB, hqB, hqB_fst⟩ := ModelDescent.factor_linear_base_change (genericBase L)
    (specMap inc_KL_O') (ModelDescent.spMap_comp_eq hk₂_fac) hpY_L
  -- Relative dimensions and Lie charts on `A_L` and `B_L`
  have hsmA : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) A_L.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback hpA.isPullback
      powers.relativeDimension
  have hsmB : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) B_L.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback hpB.isPullback
      powers.relativeDimension
  let wA : P.Φ s → Γ(A_L.left, pA.left ⁻¹ᵁ U) := pullChart pA w
  let wB : P.Φ s → Γ(B_L.left, pB.left ⁻¹ᵁ U) := pullChart pB w
  let mA : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of L) := fun a ↦ (m_act a).map inc_KL
  let mB : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of L) := fun a ↦ (m_act a).map (σ_L.toRingHom.comp inc_KL)
  have hwA : IsLieChart A_L (genericBase L) (pA.left ⁻¹ᵁ U) wA mA := by
    let : Algebra TM.K L := inc_KL.toAlgebra
    exact isLieChart_pullChart (K := TM.K) (K' := L) hpA hw
  have hwB : IsLieChart B_L (genericBase L) (pB.left ⁻¹ᵁ U) wB mB := by
    let : Algebra TM.K L := (σ_L.toRingHom.comp inc_KL).toAlgebra
    exact isLieChart_pullChart (K := TM.K) (K' := L) hpB hw
  -- Lie lattices of `A_L` and `B_L` via `lieLattice_baseChange`
  have hlatA : lieLattice A_L wA = Submodule.span (𝓞 L)
      ((fun c : P.Φ s → TM.K ↦ inc_KL ∘ c) '' (lieLattice S.principal.group w : Set _)) := by
    let : Algebra TM.K L := inc_KL.toAlgebra
    exact lieLattice_baseChange (K := TM.K) (K' := L) hpA powers.relativeDimension hw
  have hlatB : lieLattice B_L wB = Submodule.span (𝓞 L)
      ((fun c : P.Φ s → TM.K ↦ (σ_L.toRingHom.comp inc_KL) ∘ c) ''
        (lieLattice S.principal.group w : Set _)) := by
    let : Algebra TM.K L := (σ_L.toRingHom.comp inc_KL).toAlgebra
    exact lieLattice_baseChange (K := TM.K) (K' := L) hpB powers.relativeDimension hw
  -- Eigenline bases `M_A, M_B : GL (P.Φ s) L` and `embE : P.Φ s → (P.E s →+* L)`
  let embE : P.Φ s → (P.E s →+* L) := fun τ ↦ inc_RL.comp (R.cmEmbedding hw τ)
  have hembE_coe (τ : P.Φ s) (x : P.E s) : (embE τ x : ℂ) = Φ τ x := rfl
  have hσ_embE (j : P.Φ s) (x : P.E s) : σ_L (embE j x) = embE (π j) x := by
    apply Subtype.ext
    change σ (Φ j x) = Φ (π j) x
    exact P.apply_Phi_eq_Phi_placePerm j x
  let M_A : GL (P.Φ s) L := Units.map inc_RL.mapMatrix.toMonoidHom R.matrix
  let M_B : GL (P.Φ s) L := Units.map σ_L.toRingHom.mapMatrix.toMonoidHom M_A
  let e_A : P.Φ s → (P.Φ s → L) := fun i ↦ M_A.val *ᵥ Pi.single i 1
  let e_B : P.Φ s → (P.Φ s → L) := fun j ↦ M_B.val *ᵥ Pi.single j 1
  have he_B_eq (j : P.Φ s) : e_B j = σ_L ∘ e_A j := by
    funext l
    simp only [e_B, e_A, M_B, Matrix.mulVec, dotProduct, Function.comp_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change σ_L (M_A.val l t) * Pi.single (M := fun _ ↦ L) j 1 t =
      σ_L (M_A.val l t) * σ_L (Pi.single (M := fun _ ↦ L) j 1 t)
    by_cases ht : t = j <;> simp [ht]
  have hmA_diag (a : 𝓞 (P.E s)) (i : P.Φ s) : mA a *ᵥ e_A i = embE i (a : P.E s) • e_A i := by
    have hF := ERH.TateReciprocity.intertwine_over_field_of_complex P s R.extendsModel
      (R.cmEmbedding hw) (R.cmEmbedding_coe hw) R.matrix (R.intertwine_cm hw) a (Pi.single i 1)
    funext l
    have hlhs : (mA a *ᵥ e_A i) l = inc_RL (((m_act a).map (IntermediateField.inclusion R.extendsModel).toRingHom *ᵥ
        (R.matrix.val *ᵥ Pi.single i 1)) l) := by
      simp only [mA, e_A, M_A, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u = i <;> simp [hu]
    have hrhs : (embE i (a : P.E s) • e_A i) l =
        inc_RL ((R.matrix.val *ᵥ fun j ↦
          R.cmEmbedding hw j (a : P.E s) * Pi.single (M := fun _ ↦ R.field) i 1 j) l) := by
      simp only [e_A, M_A, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, map_sum, map_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u = i
      · subst hu; simp [embE, mul_comm]
      · simp [hu]
    rw [hlhs, hrhs]
    exact (congrArg inc_RL (congrFun hF l)).symm
  have hmB_diag (a : 𝓞 (P.E s)) (j : P.Φ s) : mB a *ᵥ e_B j = embE (π j) (a : P.E s) • e_B j := by
    have h1 := congrArg (fun v : P.Φ s → L ↦ σ_L ∘ v) (hmA_diag a j)
    funext l
    have hl := congrFun h1 l
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, hσ_embE] at hl
    simp only [Pi.smul_apply, smul_eq_mul, he_B_eq, Function.comp_apply]
    rw [← hl]
    simp only [mB, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
    rfl
  -- Exact integral eigenlines on `A_L` and `B_L`
  let β_L : P.Φ s → L := fun τ ↦ inc_LbL (β τ)
  have hβL0 (τ : P.Φ s) : β_L τ ≠ 0 := (map_ne_zero inc_LbL).2 (hβ0 τ)
  let Λ := ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
    (Arakelov.lieLattice S.principal.group w)
  have hΛ_fg : Λ.FG :=
    ERH.TateReciprocity.markedAxisLattice_fg R.extendsModel R.matrix
      (Arakelov.lieLattice_fg powers.relativeDimension hw)
  obtain ⟨dΛ, hdΛ0, hdΛ⟩ := New.exists_denominator_of_fg Λ hΛ_fg
  have heigA (i : P.Φ s) (x : L) :
      x • (β_L i • e_A i) ∈ lieLattice A_L wA ↔ x ∈ integralClosure ℤ L := by
    let : Algebra TM.K L := inc_KL.toAlgebra
    let : Algebra R.field L := inc_RL.toAlgebra
    have hvec : x • (β_L i • e_A i) = M_A.val *ᵥ Pi.single i (β_L i * x) := by
      rw [smul_smul, mul_comm x (β_L i)]
      change (β_L i * x) • (M_A.val *ᵥ Pi.single i 1) = _
      rw [← Matrix.mulVec_smul]
      congr 1
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [hvec, hlatA]
    change M_A.val *ᵥ Pi.single i (β_L i * x) ∈
      New.Arakelov.extLattice (K' := L) (New.Arakelov.coordMap TM.K L (P.Φ s))
        (Arakelov.lieLattice S.principal.group w) ↔ _
    rw [← ERH.TateReciprocity.mem_markedAxisLattice_iff hKL M_A]
    have hmar : ERH.TateReciprocity.markedAxisLattice hKL M_A
        (Arakelov.lieLattice S.principal.group w) =
        New.Arakelov.extLattice (K' := L) (New.Arakelov.coordMap R.field L (P.Φ s)) Λ := by
      -- Same proof as `markedAxisLattice_ext_eq_extLattice`
      let : Algebra TM.K R.field := (IntermediateField.inclusion R.extendsModel).toAlgebra
      have hcomm (u : P.Φ s → R.field) : M_A⁻¹.val *ᵥ New.Arakelov.coordMap R.field L (P.Φ s) u =
          New.Arakelov.coordMap R.field L (P.Φ s) (R.matrix⁻¹.val *ᵥ u) := by
        funext l
        simp only [M_A, New.Arakelov.coordMap_apply, Function.comp_apply, Matrix.mulVec, dotProduct,
          map_sum, map_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hinv : M_A⁻¹.val l j = inc_RL (R.matrix⁻¹.val l j) := by
          have : M_A⁻¹ = Units.map inc_RL.mapMatrix.toMonoidHom R.matrix⁻¹ := rfl
          rw [this]; rfl
        rw [hinv]; rfl
      have hext_comp : New.Arakelov.extLattice (K' := L) (New.Arakelov.coordMap TM.K L (P.Φ s))
            (Arakelov.lieLattice S.principal.group w) =
          New.Arakelov.extLattice (K' := L) (New.Arakelov.coordMap R.field L (P.Φ s))
            (New.Arakelov.extLattice (K' := R.field) (New.Arakelov.coordMap TM.K R.field (P.Φ s))
              (Arakelov.lieLattice S.principal.group w)) := by
        apply le_antisymm
        · refine Submodule.span_le.2 ?_
          rintro _ ⟨v, hv, rfl⟩
          exact Submodule.subset_span ⟨New.Arakelov.coordMap TM.K R.field _ v,
            Submodule.subset_span ⟨v, hv, rfl⟩, rfl⟩
        · refine Submodule.span_le.2 ?_
          rintro _ ⟨u, hu, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
          · rintro _ ⟨v, hv, rfl⟩; exact Submodule.subset_span ⟨v, hv, rfl⟩
          · simp
          · intro a₁ a₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
          · intro c a₁ _ h₁
            have hsm : New.Arakelov.coordMap R.field L _ (c • a₁) =
                ringOfIntegersMap inc_RL c • New.Arakelov.coordMap R.field L _ a₁ := by
              funext l
              change inc_RL ((c : R.field) * a₁ l) = (ringOfIntegersMap inc_RL c : L) * inc_RL (a₁ l)
              rw [map_mul]; rfl
            rw [hsm]; exact Submodule.smul_mem _ _ h₁
      apply le_antisymm
      · rintro _ ⟨y, hy, rfl⟩
        rw [hext_comp] at hy
        refine Submodule.span_induction (p := fun y _ ↦
            (Matrix.toLin' M_A⁻¹.val) y ∈
              New.Arakelov.extLattice (K' := L) (New.Arakelov.coordMap R.field L (P.Φ s)) Λ)
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨u, hu, rfl⟩
          change M_A⁻¹.val *ᵥ New.Arakelov.coordMap R.field L _ u ∈ _
          rw [hcomm u]
          exact Submodule.subset_span ⟨R.matrix⁻¹.val *ᵥ u, ⟨u, hu, rfl⟩, rfl⟩
        · simp
        · intro x₁ x₂ _ _ hx₁ hx₂; rw [map_add]; exact Submodule.add_mem _ hx₁ hx₂
        · intro c x₁ _ hx₁
          have hsm : (Matrix.toLin' M_A⁻¹.val) (c • x₁) = c • (Matrix.toLin' M_A⁻¹.val) x₁ :=
            ((Matrix.toLin' M_A⁻¹.val).restrictScalars (𝓞 L)).map_smul c x₁
          rw [hsm]; exact Submodule.smul_mem _ c hx₁
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        change New.Arakelov.coordMap R.field L _ (R.matrix⁻¹.val *ᵥ u) ∈ _
        rw [← hcomm u]
        refine ⟨New.Arakelov.coordMap R.field L _ u, ?_, rfl⟩
        rw [hext_comp]
        exact Submodule.subset_span ⟨u, hu, rfl⟩
    rw [hmar]
    have hspan_L : Submodule.span (𝓞 L) (IntermediateField.inclusion hRL ''
        {c : R.field | (Pi.single i c : P.Φ s → R.field) ∈ Λ}) =
        Submodule.span (𝓞 L) {β_L i} :=
      span_image_incl_eq_singleton hRL_base hLbL _ (β i) (hβ_span i)
    have hiff : Pi.single i (β_L i * x) ∈
        New.Arakelov.extLattice (K' := L) (New.Arakelov.coordMap R.field L (P.Φ s)) Λ ↔
        β_L i * x ∈ Submodule.span (𝓞 L) {β_L i} := by
      rw [← hspan_L]
      constructor
      · intro hy
        have := Arakelov.projective_ringOfIntegers R.field L
        exact New.mem_span_of_single_mem_span RingOfIntegers.coe_injective Λ hdΛ0 hdΛ hy
      · intro hy
        refine Submodule.span_induction (p := fun z _ ↦ (Pi.single i z : P.Φ s → L) ∈
            New.Arakelov.extLattice (K' := L) (New.Arakelov.coordMap R.field L (P.Φ s)) Λ)
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨c, hc, rfl⟩
          refine Submodule.subset_span ⟨Pi.single i c, hc, funext fun j ↦ ?_⟩
          by_cases hj : j = i <;> simp [hj, New.Arakelov.coordMap_apply]; rfl
        · rw [Pi.single_zero]; exact Submodule.zero_mem _
        · intro z₁ z₂ _ _ hz₁ hz₂; rw [Pi.single_add]; exact Submodule.add_mem _ hz₁ hz₂
        · intro c z _ hz; rw [Pi.single_smul]; exact Submodule.smul_mem _ c hz
    rw [hiff, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨r_O, hr_O⟩
      have hmul : β_L i * (r_O : L) = β_L i * x := by
        simpa [Algebra.smul_def, mul_comm] using hr_O
      rw [← mul_left_cancel₀ (hβL0 i) hmul]
      exact r_O.2
    · intro hx_int
      refine ⟨⟨x, hx_int⟩, ?_⟩
      change x * β_L i = β_L i * x
      ring
  have heigB (j : P.Φ s) (y : L) :
      y • (σ_L (β_L j) • e_B j) ∈ lieLattice B_L wB ↔ y ∈ integralClosure ℤ L := by
    rw [hlatB, mem_span_comp_algEquiv_iff inc_KL σ_L, ← hlatA]
    have hcomp : σ_L.symm ∘ (y • (σ_L (β_L j) • e_B j)) = (σ_L.symm y) • (β_L j • e_A j) := by
      funext l
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, he_B_eq, map_mul,
        AlgEquiv.symm_apply_apply]
    rw [hcomp, heigA j (σ_L.symm y)]
    constructor
    · intro h
      have h1 : IsIntegral ℤ y := by
        simpa using h.map σ_L.toRingHom.toIntAlgHom
      exact h1
    · intro h
      exact h.map σ_L.symm.toRingHom.toIntAlgHom
  -- Eigenline scalars for any `𝓞 (P.E s)`-linear `X_L ⟶ Y_L` or `Y_L ⟶ X_L`
  have hemb_distinct_A : ∀ j₁ j₂ : P.Φ s, j₁ ≠ j₂ → ∃ a : 𝓞 (P.E s), embE j₁ (a : P.E s) ≠ embE j₂ (a : P.E s) := by
    intro j₁ j₂ hj
    obtain ⟨a, ha⟩ := exists_ringOfIntegers_ne_of_phi_ne hj
    exact ⟨a, fun h ↦ ha (congrArg L.val h)⟩
  have hemb_distinct_B : ∀ j₁ j₂ : P.Φ s, j₁ ≠ j₂ →
      ∃ a : 𝓞 (P.E s), embE (π j₁) (a : P.E s) ≠ embE (π j₂) (a : P.E s) := fun j₁ j₂ hj ↦
    hemb_distinct_A (π j₁) (π j₂) (fun h ↦ hj (π.injective h))
  have scalar_XY (h : X_L ⟶ Y_L) [hh : IsLinear (R := 𝓞 (P.E s)) h] (i : P.Φ s) :
      ∃ d : L,
        genTangentMap hqA hqB h wB hwA (genDualBase_eq L) (e_A i) = d • e_B (π.symm i) ∧
        (β_L i / σ_L (β_L (π.symm i))) * d ∈ integralClosure ℤ L := by
    have : IsAdditive h := hh.toIsAddMonHom
    have hv (a : 𝓞 (P.E s)) :
        mB a *ᵥ genTangentMap hqA hqB h wB hwA (genDualBase_eq L) (e_A i) =
          embE (π (π.symm i)) (a : P.E s) •
            genTangentMap hqA hqB h wB hwA (genDualBase_eq L) (e_A i) := by
      rw [π.apply_symm_apply, ← genTangentMap_mulVec_of_isLinear hqA hqB h hwA hwB a (e_A i),
        hmA_diag a i]
      exact (genTangentMapₗ hqA hqB h wB hwA hwB (genDualBase_eq L)).map_smul _ _
    obtain ⟨d, hd⟩ := exists_eigenScalar_of_diagonal_action M_B mB (fun j ↦ embE (π j))
      hemb_distinct_B hmB_diag (π.symm i) _ hv
    refine ⟨d, hd, ?_⟩
    have hmemA : (1 : L) • (β_L i • e_A i) ∈ lieLattice A_L wA := (heigA i 1).2 (one_mem _)
    have hmemB := genTangentMap_mem_lieLattice hsmA hsmB hqA hqB h hwA hwB hmemA
    have hlin : genTangentMap hqA hqB h wB hwA (genDualBase_eq L) ((1 : L) • (β_L i • e_A i)) =
        ((β_L i / σ_L (β_L (π.symm i))) * d) • (σ_L (β_L (π.symm i)) • e_B (π.symm i)) := by
      rw [one_smul]
      change genTangentMapₗ hqA hqB h wB hwA hwB (genDualBase_eq L) (β_L i • e_A i) = _
      rw [map_smul]
      change β_L i • genTangentMap hqA hqB h wB hwA (genDualBase_eq L) (e_A i) = _
      rw [hd, smul_smul, smul_smul]
      have hσβ : σ_L (β_L (π.symm i)) ≠ 0 := (map_ne_zero σ_L).2 (hβL0 (π.symm i))
      congr 1
      field_simp [hσβ]
    rw [hlin] at hmemB
    exact (heigB (π.symm i) _).1 hmemB
  have scalar_YX (h : Y_L ⟶ X_L) [hh : IsLinear (R := 𝓞 (P.E s)) h] (i : P.Φ s) :
      ∃ d : L,
        genTangentMap hqB hqA h wA hwB (genDualBase_eq L) (e_B (π.symm i)) = d • e_A i ∧
        (σ_L (β_L (π.symm i)) / β_L i) * d ∈ integralClosure ℤ L := by
    have : IsAdditive h := hh.toIsAddMonHom
    have hv (a : 𝓞 (P.E s)) :
        mA a *ᵥ genTangentMap hqB hqA h wA hwB (genDualBase_eq L) (e_B (π.symm i)) =
          embE i (a : P.E s) •
            genTangentMap hqB hqA h wA hwB (genDualBase_eq L) (e_B (π.symm i)) := by
      rw [← genTangentMap_mulVec_of_isLinear hqB hqA h hwB hwA a (e_B (π.symm i)),
        hmB_diag a (π.symm i), π.apply_symm_apply]
      exact (genTangentMapₗ hqB hqA h wA hwB hwA (genDualBase_eq L)).map_smul _ _
    obtain ⟨d, hd⟩ := exists_eigenScalar_of_diagonal_action M_A mA embE
      hemb_distinct_A hmA_diag i _ hv
    refine ⟨d, hd, ?_⟩
    have hmemB : (1 : L) • (σ_L (β_L (π.symm i)) • e_B (π.symm i)) ∈ lieLattice B_L wB :=
      (heigB (π.symm i) 1).2 (one_mem _)
    have hmemA := genTangentMap_mem_lieLattice hsmB hsmA hqB hqA h hwB hwA hmemB
    have hlin : genTangentMap hqB hqA h wA hwB (genDualBase_eq L)
          ((1 : L) • (σ_L (β_L (π.symm i)) • e_B (π.symm i))) =
        ((σ_L (β_L (π.symm i)) / β_L i) * d) • (β_L i • e_A i) := by
      rw [one_smul]
      change genTangentMapₗ hqB hqA h wA hwB hwA (genDualBase_eq L)
        (σ_L (β_L (π.symm i)) • e_B (π.symm i)) = _
      rw [map_smul]
      change σ_L (β_L (π.symm i)) •
        genTangentMap hqB hqA h wA hwB (genDualBase_eq L) (e_B (π.symm i)) = _
      rw [hd, smul_smul, smul_smul]
      congr 1
      field_simp [hβL0 i]
    rw [hlin] at hmemA
    exact (heigA i _).1 hmemA
  -- Composition scalar identities on eigenlines
  have comp_scalar_XY_YX (h₁ : X_L ⟶ Y_L) [hh₁ : IsLinear (R := 𝓞 (P.E s)) h₁]
      (h₂ : Y_L ⟶ X_L) [hh₂ : IsLinear (R := 𝓞 (P.E s)) h₂]
      (a : 𝓞 (P.E s)) (hcomp : h₁ ≫ h₂ = a • 𝟙 X_L) (i : P.Φ s) (d₁ d₂ : L)
      (hd₁ : genTangentMap hqA hqB h₁ wB hwA (genDualBase_eq L) (e_A i) = d₁ • e_B (π.symm i))
      (hd₂ : genTangentMap hqB hqA h₂ wA hwB (genDualBase_eq L) (e_B (π.symm i)) = d₂ • e_A i) :
      d₁ * d₂ = embE i (a : P.E s) := by
    have : IsAdditive h₁ := hh₁.toIsAddMonHom
    have : IsAdditive h₂ := hh₂.toIsAddMonHom
    have h1 : genTangentMap hqA hqA (h₁ ≫ h₂) wA hwA (genDualBase_eq L) (e_A i) =
        (d₁ * d₂) • e_A i := by
      rw [genTangentMap_comp hqA hqB hqA h₁ h₂ hwA hwB (e_A i), hd₁]
      change genTangentMapₗ hqB hqA h₂ wA hwB hwA (genDualBase_eq L) (d₁ • e_B (π.symm i)) = _
      rw [map_smul]
      change d₁ • genTangentMap hqB hqA h₂ wA hwB (genDualBase_eq L) (e_B (π.symm i)) = _
      rw [hd₂, smul_smul]
    have h2 : genTangentMap hqA hqA (h₁ ≫ h₂) wA hwA (genDualBase_eq L) (e_A i) =
        embE i (a : P.E s) • e_A i := by
      have hEq : genTangentMap hqA hqA (h₁ ≫ h₂) wA hwA (genDualBase_eq L) (e_A i) =
          genTangentMap hqA hqA (a • 𝟙 X_L) wA hwA (genDualBase_eq L) (e_A i) := by
        funext j; simp only [genTangentMap, hcomp]
      rw [hEq, genTangentMap_smul_id hqA hwA a (e_A i), hmA_diag a i]
    have heA_ne : e_A i ≠ 0 := by
      intro h0
      have h1 := Matrix.mulVec_injective_iff_isUnit.2 M_A.isUnit
        (h0.trans (Matrix.mulVec_zero M_A.val).symm)
      simpa using congrFun h1 i
    exact smul_left_injective L heA_ne (h1.symm.trans h2)
  have comp_scalar_YX_XY (h₁ : Y_L ⟶ X_L) [hh₁ : IsLinear (R := 𝓞 (P.E s)) h₁]
      (h₂ : X_L ⟶ Y_L) [hh₂ : IsLinear (R := 𝓞 (P.E s)) h₂]
      (a : 𝓞 (P.E s)) (hcomp : h₁ ≫ h₂ = a • 𝟙 Y_L) (i : P.Φ s) (d₁ d₂ : L)
      (hd₁ : genTangentMap hqB hqA h₁ wA hwB (genDualBase_eq L) (e_B (π.symm i)) = d₁ • e_A i)
      (hd₂ : genTangentMap hqA hqB h₂ wB hwA (genDualBase_eq L) (e_A i) = d₂ • e_B (π.symm i)) :
      d₁ * d₂ = embE i (a : P.E s) := by
    have : IsAdditive h₁ := hh₁.toIsAddMonHom
    have : IsAdditive h₂ := hh₂.toIsAddMonHom
    have h1 : genTangentMap hqB hqB (h₁ ≫ h₂) wB hwB (genDualBase_eq L) (e_B (π.symm i)) =
        (d₁ * d₂) • e_B (π.symm i) := by
      rw [genTangentMap_comp hqB hqA hqB h₁ h₂ hwB hwA (e_B (π.symm i)), hd₁]
      change genTangentMapₗ hqA hqB h₂ wB hwA hwB (genDualBase_eq L) (d₁ • e_A i) = _
      rw [map_smul]
      change d₁ • genTangentMap hqA hqB h₂ wB hwA (genDualBase_eq L) (e_A i) = _
      rw [hd₂, smul_smul]
    have h2 : genTangentMap hqB hqB (h₁ ≫ h₂) wB hwB (genDualBase_eq L) (e_B (π.symm i)) =
        embE i (a : P.E s) • e_B (π.symm i) := by
      have hEq : genTangentMap hqB hqB (h₁ ≫ h₂) wB hwB (genDualBase_eq L) (e_B (π.symm i)) =
          genTangentMap hqB hqB (a • 𝟙 Y_L) wB hwB (genDualBase_eq L) (e_B (π.symm i)) := by
        funext j; simp only [genTangentMap, hcomp]
      rw [hEq, genTangentMap_smul_id hqB hwB a (e_B (π.symm i)), hmB_diag a (π.symm i),
        π.apply_symm_apply]
    have heB_ne : e_B (π.symm i) ≠ 0 := by
      intro h0
      have h1 := Matrix.mulVec_injective_iff_isUnit.2 M_B.isUnit
        (h0.trans (Matrix.mulVec_zero M_B.val).symm)
      simpa using congrFun h1 (π.symm i)
    exact smul_left_injective L heB_ne (h1.symm.trans h2)
  -- Extract `d_f, d_g` and prove `Ideal.span {c_f i} = Ideal.map (embO i) 𝔨`
  choose d_f hd_f hc_f_int using fun i ↦ scalar_XY f_L i
  choose d_g hd_g hc_g_int using fun i ↦ scalar_YX g_L i
  have hd_f_ne (i : P.Φ s) : d_f i ≠ 0 := by
    have hprod := comp_scalar_XY_YX f_L g_L (𝔨.absNorm : 𝓞 (P.E s)) hfg_L i (d_f i) (d_g i)
      (hd_f i) (hd_g i)
    have hN_ne : (embE i ((𝔨.absNorm : 𝓞 (P.E s)) : P.E s) : L) ≠ 0 := by
      have h1 : 𝔨.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 h𝔨_ne
      simpa [map_natCast] using Nat.cast_ne_zero (R := L).2 h1
    intro h0
    rw [h0, zero_mul] at hprod
    exact hN_ne hprod.symm
  have hspan_cf (i : P.Φ s) :
      Ideal.span {(⟨(β_L i / σ_L (β_L (π.symm i))) * d_f i, hc_f_int i⟩ : 𝓞 L)} =
        Ideal.map (ringOfIntegersMap (embE i)) 𝔨 := by
    have hσβ : σ_L (β_L (π.symm i)) ≠ 0 := (map_ne_zero σ_L).2 (hβL0 (π.symm i))
    let c_fO : 𝓞 L := ⟨(β_L i / σ_L (β_L (π.symm i))) * d_f i, hc_f_int i⟩
    let c_gO : 𝓞 L := ⟨(σ_L (β_L (π.symm i)) / β_L i) * d_g i, hc_g_int i⟩
    have hfgO : c_fO * c_gO = (𝔨.absNorm : 𝓞 L) := by
      apply RingOfIntegers.ext
      change ((β_L i / σ_L (β_L (π.symm i))) * d_f i) *
          ((σ_L (β_L (π.symm i)) / β_L i) * d_g i) = (𝔨.absNorm : L)
      have hprod := comp_scalar_XY_YX f_L g_L (𝔨.absNorm : 𝓞 (P.E s)) hfg_L i (d_f i) (d_g i)
        (hd_f i) (hd_g i)
      have hcancel : ((β_L i / σ_L (β_L (π.symm i))) * d_f i) *
          ((σ_L (β_L (π.symm i)) / β_L i) * d_g i) = d_f i * d_g i := by
        field_simp [hβL0 i, hσβ]
      rw [hcancel, hprod]
      simp
    refine eigenScalar_span_eq_map_kernelIdeal (embE i) h𝔨_ne c_fO c_gO hfgO fun p hp ↦ ?_
    obtain ⟨𝔮, α, ψ_L, hψ_L, ψ'_L, hψ'_L, hcop, hα_ne, h𝔨𝔮, hfψ, hψψ'⟩ := hcomp_L p hp
    obtain ⟨d_ψ, hd_ψ, hc_ψ_int⟩ := scalar_YX ψ_L i
    obtain ⟨d_ψ', hd_ψ', hc_ψ'_int⟩ := scalar_XY ψ'_L i
    let c_ψO : 𝓞 L := ⟨(σ_L (β_L (π.symm i)) / β_L i) * d_ψ, hc_ψ_int⟩
    let c_ψ'O : 𝓞 L := ⟨(β_L i / σ_L (β_L (π.symm i))) * d_ψ', hc_ψ'_int⟩
    refine ⟨𝔮, α, c_ψO, c_ψ'O, hcop, hα_ne, h𝔨𝔮, ?_, ?_⟩
    · apply RingOfIntegers.ext
      change ((β_L i / σ_L (β_L (π.symm i))) * d_f i) *
          ((σ_L (β_L (π.symm i)) / β_L i) * d_ψ) = embE i (α : P.E s)
      have hprod := comp_scalar_XY_YX f_L ψ_L α hfψ i (d_f i) d_ψ (hd_f i) hd_ψ
      have hcancel : ((β_L i / σ_L (β_L (π.symm i))) * d_f i) *
          ((σ_L (β_L (π.symm i)) / β_L i) * d_ψ) = d_f i * d_ψ := by
        field_simp [hβL0 i, hσβ]
      rw [hcancel, hprod]
    · apply RingOfIntegers.ext
      change ((σ_L (β_L (π.symm i)) / β_L i) * d_ψ) *
          ((β_L i / σ_L (β_L (π.symm i))) * d_ψ') = (𝔮.absNorm : L)
      have hprod := comp_scalar_YX_XY ψ_L ψ'_L (𝔮.absNorm : 𝓞 (P.E s)) hψψ' i d_ψ d_ψ' hd_ψ hd_ψ'
      have hcancel : ((σ_L (β_L (π.symm i)) / β_L i) * d_ψ) *
          ((β_L i / σ_L (β_L (π.symm i))) * d_ψ') = d_ψ * d_ψ' := by
        field_simp [hβL0 i, hσβ]
      rw [hcancel, hprod]
      simp
  -- Complex base change along every `emb : L →ₐ[ℚ] ℂ`
  let perm : Equiv.Perm (L →ₐ[ℚ] ℂ) :=
    { toFun := fun e ↦ e.comp σ_L.toAlgHom
      invFun := fun e ↦ e.comp σ_L.symm.toAlgHom
      left_inv := fun e ↦ AlgHom.ext fun x ↦ by simp
      right_inv := fun e ↦ AlgHom.ext fun x ↦ by simp }
  have kerL {U : Over (Spec (.of L))} (x : U ⟶ X_L) :
      x ≫ f_L = 0 ↔ x ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ 𝔨 :=
    kernel_eq_idealTorsion_of_complementaryMaps f_L g_L 𝔨 h𝔨_ne hfg_L hcomp_L x
  refine ⟨L, hNFL, hNormL, hLbL, 𝔨, r, M_mult, n, b, d_f,
    h𝔨_ne, hr_span, hM_ne, hb_eq, hd_f_ne, fun i ↦ ⟨hc_f_int i, hspan_cf i⟩,
    f_L, g_L, hf_L, hg_L, hfg_L, hgf_L, fun _ x ↦ kerL x, ?_, ?_⟩
  · refine ⟨qA, qB, hqA, hqB, hwA, hwB, hf_L.toIsAddMonHom, hg_L.toIsAddMonHom,
      hqA_fst, hqB_fst, integralIsogenies_of_norm_composites hqA hqB f_L g_L
        (mt Ideal.absNorm_eq_zero_iff.mp h𝔨_ne) (by simpa only [Nat.cast_smul_eq_nsmul] using hfg_L)
        (by simpa only [Nat.cast_smul_eq_nsmul] using hgf_L), fun z ↦ ?_⟩
    let forward := genTangentMapₗ hqA hqB f_L wB hwA hwB (genDualBase_eq L)
    let reverse := genTangentMapₗ hqB hqA g_L wA hwB hwA (genDualBase_eq L)
    have column (M : Matrix (P.Φ s) (P.Φ s) L) (j : P.Φ s) (a : L) :
        a • (M *ᵥ Pi.single j 1) = M *ᵥ Pi.single j a := by
      rw [← Matrix.mulVec_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
    refine ⟨permuted_tangent_of_axes (forward.comp M_A.val.mulVecLin) M_B.val.mulVecLin π d_f
      (fun i ↦ (hd_f i).trans (column _ _ _)) z, ?_⟩
    have back (j : P.Φ s) : reverse (e_B j) =
        M_A.val *ᵥ Pi.single (π j) ((𝔨.absNorm : L) / d_f (π j)) := by
      let i := π j
      have prod : d_f i * d_g i = (𝔨.absNorm : L) := by
        simpa using comp_scalar_XY_YX f_L g_L (𝔨.absNorm : 𝓞 (P.E s)) hfg_L i
          (d_f i) (d_g i) (hd_f i) (hd_g i)
      have ratio : d_g i = (𝔨.absNorm : L) / d_f i :=
        (eq_div_iff (hd_f_ne i)).mpr ((mul_comm _ _).trans prod)
      have eqn := (hd_g i).trans (column M_A.val i (d_g i))
      rw [ratio] at eqn
      simp only [i, Equiv.symm_apply_apply] at eqn
      exact eqn
    have eqn := permuted_tangent_of_axes (reverse.comp M_B.val.mulVecLin) M_A.val.mulVecLin
      π.symm (fun j ↦ (𝔨.absNorm : L) / d_f (π j)) back z
    simp only [Equiv.apply_symm_apply] at eqn
    exact eqn
  intro emb
  let ρ := emb.comp (IntermediateField.inclusion hRL)
  let ρ' := (perm emb).comp (IntermediateField.inclusion hRL)
  let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
  let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
  have hη₁ : emb.toRingHom.comp k₁ = η.comp (algebraMap (𝓞 TM.K) TM.K) := RingHom.ext fun _ ↦ rfl
  have hη₂ : emb.toRingHom.comp k₂ = η'.comp (algebraMap (𝓞 TM.K) TM.K) := RingHom.ext fun _ ↦ rfl
  obtain ⟨u_emb, v_emb, f_emb, hf_emb_add, back, addBack, hf_emb_lin, isog, et, hu_bc, hv_bc, square, hu_fst, hv_fst,
      linearBack, isogBack, etBack, backSquare, forwardNorm, reverseNorm, hf_comm, hu_smul⟩ :=
    lift_complex_hom_from_generic (O := 𝓞 (P.E s)) emb.toRingHom hη₁ hη₂ f_L g_L
      (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔨_ne)) hfg_L hgf_L
  have kerC {U : Over (Spec (.of ℂ))} (x : U ⟶ (Over.pullback (Arakelov.complexBase η)).obj S.principal.group) :
      x ≫ f_emb = 0 ↔ x ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ 𝔨 :=
    idealTorsion_of_baseChange hu_bc hv_bc square 𝔨 (fun y ↦ kerL y) x
  let per := (R.reading ρ).periods.uniformisation
  have rank : Module.finrank ℤ per.lattice = Module.finrank ℚ (P.E s) := by
    rw [ZLattice.rank ℝ, finrank_real_of_complex, Module.finrank_fintype_fun_eq_card,
      finrank_eq_two_mul_card_infinitePlace]
  obtain ⟨residue⟩ := per.nonempty_idealTorsionEquiv rank 𝔨 h𝔨_ne
  refine ⟨f_emb, hf_emb_add, back, addBack, hf_emb_lin, isog, et,
    ⟨u_emb, v_emb, hu_bc, hv_bc, square, hu_fst, hv_fst, linearBack, isogBack, etBack, backSquare, forwardNorm, reverseNorm⟩, fun _ x ↦ kerC x,
    exists_generator_of_idealKernel 𝔨 residue (fun x ↦ x ≫ f_emb = 0) (fun x ↦ kerC x), ?_, ?_⟩
  · -- Pull back the exact `Pic` equation from `X_L` to `X_η` along `u_emb.left`
    let X_C := (Over.pullback (Arakelov.complexBase η)).obj S.principal.group
    let Lη := S.principal.line.pull ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left
    let Lη' := S.principal.line.pull ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left
    let L_X := S.principal.line.pull ((Over.mapPullbackAdj (specMap k₁)).counit.app S.principal.group).left
    let L_Y := S.principal.line.pull ((Over.mapPullbackAdj (specMap k₂)).counit.app S.principal.group).left
    have hLX : Pic.pull u_emb.left L_X.picClass = Lη.picClass := by
      rw [← Pic.pull_picClass, ← Pic.pull_comp, hu_fst, Pic.pull_picClass]
    have hLY : Pic.pull v_emb.left L_Y.picClass = Lη'.picClass := by
      rw [← Pic.pull_picClass, ← Pic.pull_comp, hv_fst, Pic.pull_picClass]
    have hpull := congrArg (Pic.pull u_emb.left) hpic_L
    rw [map_nsmul, map_sum, ← Pic.pull_comp, ← hf_comm, Pic.pull_comp, hLY] at hpull
    refine hpull.trans (Finset.sum_congr rfl fun c _ ↦ ?_)
    rw [← Pic.pull_comp, ← hu_smul (b c), Pic.pull_comp, hLX]
  · suffices axes : ∀ i : P.Φ s,
        (R.reading ρ).tangentMap (R.reading ρ') f_emb (Pi.single i 1) =
          Pi.single (π.symm i) (emb (d_f i)) by
      let T := (R.reading ρ).periods
      let V := (R.reading ρ').periods
      have exp (z : P.Φ s → ℂ) :
          V.uniformisation.expMap (fun j ↦ z (π j) * emb (d_f (π j))) = T.uniformisation.expMap z ≫ f_emb := by
        rw [← (R.reading ρ).exp_tangentMap (R.reading ρ') f_emb z]
        exact congrArg V.uniformisation.expMap (permuted_tangent_of_axes
          ((R.reading ρ).tangentMap (R.reading ρ') f_emb).toLinearMap LinearMap.id π _ axes z).symm
      have aligned (j : P.Φ s) (b : P.E s) :
          (R.reading ρ).lift (Φ (π j) b) = (R.reading ρ').lift (Φ j b) := by
        have integers (a : 𝓞 (P.E s)) :
            (R.reading ρ).lift (Φ (π j) (a : P.E s)) = (R.reading ρ').lift (Φ j (a : P.E s)) := by
          rw [R.reading_lift_phi_eq hw, R.reading_lift_phi_eq hw]
          exact congrArg emb (hσ_embE j (a : P.E s)).symm
        obtain ⟨a, c, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 (P.E s)) b
        simp only [map_div₀, integers]
      obtain ⟨r, ⟨coeff, integral, labels⟩, unique⟩ := T.existsUnique_comparisonPeriodUnit V π
        (fun i ↦ emb (d_f i)) (fun i ↦ (map_ne_zero emb).mpr (hd_f_ne i)) aligned f_emb exp
      let K := principalIdele r * T.idele / V.idele
      have reverseLabels (x : Unit → 𝔸f (P.E s)) :
          V.comparisonDivisionPoint (torsionClass x) ≫ back =
            T.comparisonDivisionPoint (torsionClass (𝔨.absNorm • (K.inv • x))) := by
        have turn := labels (K.inv • x)
        change T.comparisonDivisionPoint (torsionClass (K.inv • x)) ≫ f_emb =
          V.comparisonDivisionPoint (torsionClass (K.val • (K.inv • x))) at turn
        rw [smul_smul, K.val_inv, one_smul] at turn
        rw [← turn, Category.assoc, forwardNorm, comp_nsmul, Category.comp_id, map_nsmul, map_nsmul]
      have reading : HasNormComplementReading T V 𝔨 K back := by
        let E := P.E s
        have hn := (Ideal.absNorm_eq_zero_iff.not.mpr h𝔨_ne)
        have hnE : (𝔨.absNorm : E) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hc : normComplementIdeal 𝔨 ≠ ⊥ := by
          intro hz
          have e := (mul_normComplementIdeal 𝔨).symm
          rw [hz, Ideal.mul_bot] at e
          exact (Nat.cast_ne_zero.mpr hn) (Ideal.span_singleton_eq_bot.mp e)
        have kernel := JointStageRealization.normComplement_kernel_iff f_emb back
          (show f_emb ≫ back = (𝔨.absNorm : 𝓞 E) • 𝟙 _ by simpa only [Nat.cast_smul_eq_nsmul] using forwardNorm)
          (fun _ x ↦ kerC x) (mul_normComplementIdeal 𝔨)
        let B := principalIdele (Units.mk0 (𝔨.absNorm : E) hnE) * K⁻¹
        have value : B.val = 𝔨.absNorm • K.inv := by
          change algebraMap E (𝔸f E) (𝔨.absNorm : E) * K.inv = _
          rw [map_natCast, nsmul_eq_mul]
        have labelsB (x : Unit → 𝔸f E) : V.comparisonDivisionPoint (torsionClass x) ≫ back =
            T.comparisonDivisionPoint (torsionClass (B.val • x)) := by
          rw [value, nsmul_eq_mul, mul_smul, Nat.cast_smul_eq_nsmul]
          exact reverseLabels x
        refine ⟨kernel, B, value, ?_, V.divisor_eq_kernelIdeal T _ hc B back (fun y ↦ kernel _ y) labelsB, labelsB⟩
        let one : Unit → 𝔸f E := fun _ ↦ 1
        have zero : torsionClass one = 0 := torsionClass_eq_zero.mpr fun _ ↦ (Ô E).one_mem
        have e := labelsB one
        rw [zero, map_zero, AddMonObj.zero_comp] at e
        have mem := (T.comparisonDivisionPoint_eq_zero_iff _).mp e.symm ()
        change B.val * 1 ∈ Ô E at mem
        simpa only [mul_one] using mem
      have backAxes := (tangentMap_normComposite_axes (R.reading ρ) (R.reading ρ') forwardNorm).2
      refine ⟨axes, fun i ↦ ?_, exp, r, ⟨coeff, integral, T.divisor_eq_kernelIdeal V 𝔨 h𝔨_ne _ f_emb
        (fun x ↦ kerC x) labels, labels, reverseLabels, reading, (R.reading ρ).comparisonDivisionAction (R.reading ρ') f_emb _ labels,
        (R.reading ρ).comparisonDivisionAction_of_lift (R.reading ρ') f_emb _ labels⟩,
        fun t ht ↦ unique t ⟨ht.1, ht.2.1, ht.2.2.2.1⟩⟩
      simpa only [map_div₀, map_natCast] using backAxes i (π.symm i) (emb (d_f i))
        ((map_ne_zero emb).mpr (hd_f_ne i)) (axes i)
    intro i
    have : IsAdditive f_L := hf_L.toIsAddMonHom
    let unif₁ := (R.reading ρ).periods.uniformisation
    let unif₂ := (R.reading ρ').periods.uniformisation
    let Q := (R.reading ρ).tangentMap (R.reading ρ') f_emb
    have hbaseA : Arakelov.complexBase emb.toRingHom ≫ specMap inc_KL_O = Arakelov.complexBase η := by
      rw [← specMap_comp_genericBase emb.toRingHom, Category.assoc]
      change specMap emb.toRingHom ≫ (specMap (algebraMap (𝓞 L) L) ≫ specMap inc_KL_O) = _
      rw [ModelDescent.spMap_comp_eq hk₁_fac, ModelDescent.spMap_comp_eq hη₁]
    have hbaseB : Arakelov.complexBase emb.toRingHom ≫ specMap inc_KL_O' = Arakelov.complexBase η' := by
      rw [← specMap_comp_genericBase emb.toRingHom, Category.assoc]
      change specMap emb.toRingHom ≫ (specMap (algebraMap (𝓞 L) L) ≫ specMap inc_KL_O') = _
      rw [ModelDescent.spMap_comp_eq hk₂_fac, ModelDescent.spMap_comp_eq hη₂]
    let e_A_C : (P.Φ s → ℂ) →+ (Over.mk (Arakelov.complexBase emb.toRingHom) ⟶ A_L) :=
      (hpA.pushAddEquiv hbaseA).symm.toAddMonoidHom.comp
        (markedExpMap (M := S.principal.model S.parallelogram) unif₁)
    let e_B_C : (P.Φ s → ℂ) →+ (Over.mk (Arakelov.complexBase emb.toRingHom) ⟶ B_L) :=
      (hpB.pushAddEquiv hbaseB).symm.toAddMonoidHom.comp
        ((markedExpMap (M := S.principal.model S.parallelogram) unif₂).comp Q.toAddMonoidHom)
    have he_A_left (z : P.Φ s → ℂ) : (e_A_C z).left = (unif₁.expMap z).left ≫ u_emb.left ≫ qA.left := by
      have h1 : (e_A_C z).left ≫ pA.left =
          ((unif₁.expMap z).left ≫ u_emb.left ≫ qA.left) ≫ pA.left := by
        have hp1 := congrArg Over.Hom.left (hpA.pushPoint_pushAddEquiv_symm hbaseA
          (markedExpMap (M := S.principal.model S.parallelogram) unif₁ z))
        change (e_A_C z).left ≫ pA.left = (markedExpMap (M := S.principal.model S.parallelogram) unif₁ z).left at hp1
        rw [hp1, Category.assoc, Category.assoc]
        change _ = (unif₁.expMap z).left ≫ u_emb.left ≫ (qA.left ≫ Limits.pullback.fst S.principal.group.hom (specMap inc_KL_O))
        rw [hqA_fst, hu_fst]
        rfl
      have h2 : (e_A_C z).left ≫ A_L.hom =
          ((unif₁.expMap z).left ≫ u_emb.left ≫ qA.left) ≫ A_L.hom := by
        rw [Over.w (e_A_C z), Category.assoc, Category.assoc, Over.w qA]
        have hu_w : u_emb.left ≫ X_L.hom =
            ((Over.pullback (Arakelov.complexBase η)).obj S.principal.group).hom ≫ specMap emb.toRingHom :=
          Over.w u_emb
        change Arakelov.complexBase emb.toRingHom =
          (unif₁.expMap z).left ≫ u_emb.left ≫ X_L.hom ≫ genericBase L
        rw [← Category.assoc u_emb.left, hu_w, ← Category.assoc (unif₁.expMap z).left,
          ← Category.assoc (unif₁.expMap z).left, Over.w (unif₁.expMap z)]
        change _ = (𝟙 (Spec (of ℂ)) ≫ specMap emb.toRingHom) ≫ genericBase L
        rw [Category.id_comp, specMap_comp_genericBase]
      exact hpA.isPullback.hom_ext h1 h2
    have he_B_left (z : P.Φ s → ℂ) :
        (e_B_C z).left = (unif₁.expMap z).left ≫ f_emb.left ≫ v_emb.left ≫ qB.left := by
      have h1 : (e_B_C z).left ≫ pB.left =
          ((unif₁.expMap z).left ≫ f_emb.left ≫ v_emb.left ≫ qB.left) ≫ pB.left := by
        have hp1 := congrArg Over.Hom.left (hpB.pushPoint_pushAddEquiv_symm hbaseB
          (markedExpMap (M := S.principal.model S.parallelogram) unif₂ (Q z)))
        change (e_B_C z).left ≫ pB.left =
          (markedExpMap (M := S.principal.model S.parallelogram) unif₂ (Q z)).left at hp1
        rw [hp1, Category.assoc, Category.assoc, Category.assoc]
        change _ = (unif₁.expMap z).left ≫ f_emb.left ≫ v_emb.left ≫
          (qB.left ≫ Limits.pullback.fst S.principal.group.hom (specMap inc_KL_O'))
        rw [hqB_fst, hv_fst, ← Category.assoc (unif₁.expMap z).left]
        change _ = (unif₁.expMap z ≫ f_emb).left ≫ _
        rw [← (R.reading ρ).exp_tangentMap (R.reading ρ') f_emb z]
        rfl
      have h2 : (e_B_C z).left ≫ B_L.hom =
          ((unif₁.expMap z).left ≫ f_emb.left ≫ v_emb.left ≫ qB.left) ≫ B_L.hom := by
        rw [Over.w (e_B_C z), Category.assoc, Category.assoc, Category.assoc, Over.w qB]
        have hv_w : v_emb.left ≫ Y_L.hom =
            ((Over.pullback (Arakelov.complexBase η')).obj S.principal.group).hom ≫ specMap emb.toRingHom :=
          Over.w v_emb
        change Arakelov.complexBase emb.toRingHom =
          (unif₁.expMap z).left ≫ f_emb.left ≫ v_emb.left ≫ Y_L.hom ≫ genericBase L
        rw [← Category.assoc v_emb.left, hv_w, ← Category.assoc f_emb.left,
          ← Category.assoc f_emb.left, Over.w f_emb, ← Category.assoc (unif₁.expMap z).left,
          ← Category.assoc (unif₁.expMap z).left, Over.w (unif₁.expMap z)]
        change _ = (𝟙 (Spec (of ℂ)) ≫ specMap emb.toRingHom) ≫ genericBase L
        rw [Category.id_comp, specMap_comp_genericBase]
      exact hpB.isPullback.hom_ext h1 h2
    have hchain := fderiv_chart_comp_genericHom_eq_mulVec hqA hqB f_L hwA hwB emb.toRingHom
      u_emb v_emb f_emb hf_comm unif₁.expMap (unif₁.holomorphicAt 0) e_A_C e_B_C
      he_A_left he_B_left (Pi.single i 1)
    -- Identify LHS and RHS of `hchain` with `R.matrix.map ρ'` and `R.matrix.map ρ`
    have hA_fn (l : P.Φ s) (v : P.Φ s → ℂ) :
        PointFn.ofSection (wA l) (of ℂ) (e_A_C v).left =
          PointFn.ofSection (w l) (of ℂ)
            (markedExpMap (M := S.principal.model S.parallelogram) unif₁ v).left := by
      rw [ofSection_pull (p := pA) (w l)]
      refine congrArg (PointFn.ofSection (w l) (of ℂ)) ?_
      exact congrArg Over.Hom.left (hpA.pushPoint_pushAddEquiv_symm hbaseA
        (markedExpMap (M := S.principal.model S.parallelogram) unif₁ v))
    have hB_fn (l : P.Φ s) (v : P.Φ s → ℂ) :
        PointFn.ofSection (wB l) (of ℂ) (e_B_C v).left =
          PointFn.ofSection (w l) (of ℂ)
            (markedExpMap (M := S.principal.model S.parallelogram) unif₂ (Q v)).left := by
      rw [ofSection_pull (p := pB) (w l)]
      refine congrArg (PointFn.ofSection (w l) (of ℂ)) ?_
      exact congrArg Over.Hom.left (hpB.pushPoint_pushAddEquiv_symm hbaseB
        (markedExpMap (M := S.principal.model S.parallelogram) unif₂ (Q v)))
    have hRHS_vec :
        (fun l ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (wA l) (of ℂ) (e_A_C v).left) 0 (Pi.single i 1)) =
        emb.toRingHom ∘ (e_A i) := by
      funext l
      simp_rw [hA_fn l]
      change Arakelov.chartDeriv w η (markedExpMap (M := S.principal.model S.parallelogram) unif₁)
          (Pi.single i 1) l = _
      rw [(R.reading ρ).periods.deriv]
      simp only [e_A, M_A, Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
        map_sum, map_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : t = i
      · subst ht; simp [ρ, inc_RL]
      · simp [ht]
    have hLHS_vec :
        (fun l ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (wB l) (of ℂ) (e_B_C v).left) 0 (Pi.single i 1)) =
        (R.matrix.val.map ρ') *ᵥ (Q (Pi.single i 1)) := by
      have hhol₂ : HolomorphicAt (fun v ↦
          (markedExpMap (M := S.principal.model S.parallelogram) unif₂ v).left) 0 := by
        let : ModuleObj ℤ S.principal.group := New.instModuleObjInt
        exact (markedExpMapOfBaseChange_spec (M := S.principal.model S.parallelogram)
          (isGroupBaseChange_counit (A := S.principal.group) (O := ℤ) (Arakelov.complexBase η'))
          unif₂).1 0
      have h0_in : LandsIn (markedExpMap (M := S.principal.model S.parallelogram) unif₂ 0).left U := by
        rw [map_zero]
        exact hw.zero_landsIn (specMap_comp_genericBase η')
      funext l
      simp_rw [hB_fn l]
      have hdiff : DifferentiableAt ℂ (fun v ↦ PointFn.ofSection (w l) (of ℂ)
          (markedExpMap (M := S.principal.model S.parallelogram) unif₂ v).left) (Q 0) := by
        rw [map_zero]
        exact (hhol₂ (PointFn.isRegularOn_ofSection (s := w l)) h0_in).2.differentiableAt
      have hcomp_f : (fun v ↦ PointFn.ofSection (w l) (of ℂ)
          (markedExpMap (M := S.principal.model S.parallelogram) unif₂ (Q v)).left) =
          (fun v ↦ PointFn.ofSection (w l) (of ℂ)
            (markedExpMap (M := S.principal.model S.parallelogram) unif₂ v).left) ∘ Q := rfl
      rw [hcomp_f, fderiv_comp (0 : P.Φ s → ℂ) hdiff Q.differentiableAt, Q.fderiv, map_zero]
      change Arakelov.chartDeriv w η' (markedExpMap (M := S.principal.model S.parallelogram) unif₂)
          (Q (Pi.single i 1)) l = _
      rw [(R.reading ρ').periods.deriv]
    rw [hLHS_vec, hRHS_vec] at hchain
    have hmat_eval :
        ((LinearMap.toMatrix' (genTangentMapₗ hqA hqB f_L wB hwA hwB (genDualBase_eq L))).map
          emb.toRingHom) *ᵥ (emb.toRingHom ∘ e_A i) =
        emb.toRingHom ∘ genTangentMap hqA hqB f_L wB hwA (genDualBase_eq L) (e_A i) := by
      funext l
      have hlin_L : genTangentMapₗ hqA hqB f_L wB hwA hwB (genDualBase_eq L) (e_A i) =
          (LinearMap.toMatrix' (genTangentMapₗ hqA hqB f_L wB hwA hwB (genDualBase_eq L))) *ᵥ
            e_A i := (LinearMap.toMatrix'_mulVec _ _).symm
      change _ = emb.toRingHom (genTangentMapₗ hqA hqB f_L wB hwA hwB (genDualBase_eq L) (e_A i) l)
      rw [hlin_L]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, Function.comp_apply]
    rw [hmat_eval, hd_f i] at hchain
    have htarget : emb.toRingHom ∘ (d_f i • e_B (π.symm i)) =
        (R.matrix.val.map ρ') *ᵥ Pi.single (π.symm i) (emb (d_f i)) := by
      funext l
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, e_B, M_B, M_A,
        Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      change emb (d_f i) * (emb (σ_L (inc_RL (R.matrix.val l t))) *
          emb (Pi.single (M := fun _ ↦ L) (π.symm i) 1 t)) =
        ρ' (R.matrix.val l t) * Pi.single (M := fun _ ↦ ℂ) (π.symm i) (emb (d_f i)) t
      by_cases ht : t = π.symm i
      · subst ht
        simp only [Pi.single_eq_same, map_one, mul_one]
        change emb (d_f i) * ρ' (R.matrix.val l (π.symm i)) =
          ρ' (R.matrix.val l (π.symm i)) * emb (d_f i)
        ring
      · simp [ht]
    rw [htarget] at hchain
    have hunit : IsUnit (R.matrix.val.map ρ'.toRingHom) := R.matrix.isUnit.map ρ'.toRingHom.mapMatrix
    exact Matrix.mulVec_injective_iff_isUnit.2 hunit hchain

/-- **§6 Main Theorem (Eigenline Tangent Scalar & Complex Base Change):**
Given `S : MarkedPrincipalCMStage P s TM.K`, `powers`, `hw`, `R : S.ScaledReciprocity w`,
any CM-type-preserving `σ : ℂ ≃+* ℂ` (`hσ : P.PreservesCMType s σ`), and ANY finite extension
`L_base ≥ R.field` with nonzero eigenline generators `β : P.Φ s → L_base` (`hβ_span`), constructs
`HasCMPolarizedComparisonMaps R hw σ hσ L_base hRL_base β`. -/
theorem exists_cmPolarized_comparison_maps
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {m_act : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m_act)
    (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ)
    (L_base : IntermediateField ℚ ℂ) [NumberField L_base] (hRL_base : R.field ≤ L_base)
    (β : P.Φ s → L_base) (hβ0 : ∀ τ, β τ ≠ 0)
    (hβ_span :
      let Λ := ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
        (Arakelov.lieLattice S.principal.group w)
      ∀ τ : P.Φ s,
        Submodule.span (𝓞 L_base) (IntermediateField.inclusion hRL_base ''
            {c : R.field | (Pi.single τ c : P.Φ s → R.field) ∈ Λ}) =
          Submodule.span (𝓞 L_base) {β τ}) :
    HasCMPolarizedComparisonMaps R hw σ hσ L_base hRL_base β := by
  obtain ⟨L, hL, hn, inc, I, r, M, n, b, d, hI, hr, hM, hb, hd, hspan, maps⟩ :=
    exists_simultaneous_cmPolarized_comparison_maps R powers hw σ hσ L_base hRL_base β hβ0 hβ_span
  refine ⟨L, hL, hn, inc, I, r, M, n, b, d, hI, hr, hM, hb, hd, hspan, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, fibres⟩ := maps
  intro i emb
  obtain ⟨f, hf, _, _, _, _, _, _, _, _, pic, axes, _⟩ := fibres emb
  exact ⟨f, hf, pic, axes i⟩

/-- Project `HasSimultaneousCMPolarizedComparisonMaps` to `HasCMPolarizedComparisonMaps`. -/
theorem HasSimultaneousCMPolarizedComparisonMaps.toHasCMPolarizedComparisonMaps
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {R : S.ScaledReciprocity (TM := TM) w}
    {m_act : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    {hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m_act}
    {σ : ℂ ≃+* ℂ} {hσ : P.PreservesCMType s σ}
    {L_base : IntermediateField ℚ ℂ} [NumberField L_base] {hRL_base : R.field ≤ L_base}
    {β : P.Φ s → L_base}
    (h : HasSimultaneousCMPolarizedComparisonMaps R hw σ hσ L_base hRL_base β) :
    HasCMPolarizedComparisonMaps R hw σ hσ L_base hRL_base β := by
  obtain ⟨L, hL, hn, inc, I, r, M, n, b, d, hI, hr, hM, hb, hd, hspan, maps⟩ := h
  refine ⟨L, hL, hn, inc, I, r, M, n, b, d, hI, hr, hM, hb, hd, hspan, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, fibres⟩ := maps
  intro i emb
  obtain ⟨f, hf, _, _, _, _, _, _, _, _, pic, axes, _⟩ := fibres emb
  exact ⟨f, hf, pic, axes i⟩

/-- **Direct bridge from `HasCMPolarizedComparisonMaps` to `ScaledReciprocity.HasCMPolarizedAxisComparisons`:**
for any axis `i : P.Φ s` where the eigenline generators satisfy
`|Nm_{L_base/ℚ}(β i)| = |Nm_{L_base/ℚ}(β (π.symm i))|` (in particular whenever `β = 1`, i.e.,
`HasPrimitiveAxes`), the CM-polarized comparison maps and their ideal-norm identity directly supply
`R.HasCMPolarizedAxisComparisons i (π.symm i)` with ZERO additional norm or constancy hypotheses! -/
theorem HasCMPolarizedComparisonMaps.toHasCMPolarizedAxisComparisons
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {R : S.ScaledReciprocity (TM := TM) w}
    {m_act : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    {hw : letI := S.action; IsLieChart S.principal.group (Arakelov.genericBase TM.K) U w m_act}
    {σ : ℂ ≃+* ℂ} {hσ : P.PreservesCMType s σ}
    {L_base : IntermediateField ℚ ℂ} [NumberField L_base] {hRL_base : R.field ≤ L_base}
    {β : P.Φ s → L_base}
    (h : HasCMPolarizedComparisonMaps R hw σ hσ L_base hRL_base β)
    (i : P.Φ s)
    (hβj : β ((P.placePerm s σ hσ).symm i) ≠ 0)
    (hβ_norm : |(Algebra.norm ℚ (β i) : ℝ)| =
      |(Algebra.norm ℚ (β ((P.placePerm s σ hσ).symm i)) : ℝ)|) :
    R.HasCMPolarizedAxisComparisons i ((P.placePerm s σ hσ).symm i) := by
  let π := P.placePerm s σ hσ
  obtain ⟨L, _, _, hLbL, 𝔨, r, M_mult, n, b, d_f, h𝔨_ne, hr_span, hM_ne, hb_eq, hd_ne, hspan, hmaps⟩ := h
  let σ_L := ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal L σ
  let hRL : R.field ≤ L := hRL_base.trans hLbL
  let embE : P.Φ s → (P.E s →+* L) := fun τ ↦
    (IntermediateField.inclusion hRL).toRingHom.comp (R.cmEmbedding hw τ)
  let perm : Equiv.Perm (L →ₐ[ℚ] ℂ) :=
    { toFun := fun e ↦ e.comp σ_L.toAlgHom
      invFun := fun e ↦ e.comp σ_L.symm.toAlgHom
      left_inv := fun e ↦ AlgHom.ext fun x ↦ by simp
      right_inv := fun e ↦ AlgHom.ext fun x ↦ by simp }
  obtain ⟨hrE_ne, hr_norm⟩ :=
    ERH.MarkedCMScaleConstancy.abs_norm_eq_absNorm_sq_of_span_eq_mul_star h𝔨_ne hr_span
  have hsum_ne : ∑ c : Fin (n + 1), (b c : P.E s) * star (b c : P.E s) ≠ 0 := by
    rw [← hb_eq]
    exact mul_ne_zero (Nat.cast_ne_zero.2 hM_ne) hrE_ne
  obtain ⟨hc_int, hc_span⟩ := hspan i
  let cO : 𝓞 L := ⟨(IntermediateField.inclusion hLbL (β i) /
    σ_L (IntermediateField.inclusion hLbL (β (π.symm i)))) * d_f i, hc_int⟩
  let : Algebra L_base L := (IntermediateField.inclusion hLbL).toAlgebra
  have : IsScalarTower ℚ L_base L := IsScalarTower.of_algebraMap_eq' rfl
  have hnorm_inc (x : L_base) :
      Algebra.norm ℚ (IntermediateField.inclusion hLbL x) =
        (Algebra.norm ℚ x) ^ Module.finrank L_base L := by
    change Algebra.norm ℚ (algebraMap L_base L x) = _
    rw [← Algebra.norm_norm (R := ℚ) (S := L_base), Algebra.norm_algebraMap, map_pow]
  have hnorm_σ (y : L) : Algebra.norm ℚ (σ_L y) = Algebra.norm ℚ y := by
    have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ (σ_L y)
    have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ y
    have hprod : ∏ e : L →ₐ[ℚ] ℂ, e (σ_L y) = ∏ e : L →ₐ[ℚ] ℂ, e y :=
      Equiv.prod_comp perm (fun e : L →ₐ[ℚ] ℂ ↦ e y)
    exact Rat.cast_injective (α := ℂ) (h1.trans (hprod.trans h2.symm))
  have hden_ne : σ_L (IntermediateField.inclusion hLbL (β (π.symm i))) ≠ 0 :=
    (map_ne_zero σ_L).2 ((map_ne_zero (IntermediateField.inclusion hLbL)).2 hβj)
  have hnorm_div :
      Algebra.norm ℚ (IntermediateField.inclusion hLbL (β i) /
          σ_L (IntermediateField.inclusion hLbL (β (π.symm i)))) =
        Algebra.norm ℚ (IntermediateField.inclusion hLbL (β i)) /
          Algebra.norm ℚ (σ_L (IntermediateField.inclusion hLbL (β (π.symm i)))) := by
    rw [eq_div_iff ((Algebra.norm_ne_zero_iff (R := ℚ)).2 hden_ne), ← map_mul,
      div_mul_cancel₀ _ hden_ne]
  have hratio_abs :
      |(Algebra.norm ℚ (IntermediateField.inclusion hLbL (β i) /
          σ_L (IntermediateField.inclusion hLbL (β (π.symm i)))) : ℝ)| = 1 := by
    rw [hnorm_div, Rat.cast_div, abs_div, hnorm_σ, hnorm_inc, hnorm_inc,
      Rat.cast_pow, Rat.cast_pow, abs_pow, abs_pow, hβ_norm]
    exact div_self (pow_ne_zero _ (abs_pos.2 (Rat.cast_ne_zero.2
      ((Algebra.norm_ne_zero_iff (R := ℚ)).2 hβj))).ne')
  have habs_d : |(Algebra.norm ℚ (d_f i) : ℝ)| = ((Ideal.span {cO} : Ideal (𝓞 L)).absNorm : ℝ) := by
    have habs_c : |(Algebra.norm ℚ (cO : L) : ℝ)| = ((Ideal.span {cO} : Ideal (𝓞 L)).absNorm : ℝ) := by
      rw [Ideal.absNorm_span_singleton]
      have h1 : (Algebra.norm ℚ (cO : L) : ℚ) = ((Algebra.norm ℤ cO : ℤ) : ℚ) :=
        (Algebra.coe_norm_int cO).symm
      rw [h1, Rat.cast_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hcmul : |(Algebra.norm ℚ (cO : L) : ℝ)| = |(Algebra.norm ℚ (d_f i) : ℝ)| := by
      change |(Algebra.norm ℚ ((IntermediateField.inclusion hLbL (β i) /
        σ_L (IntermediateField.inclusion hLbL (β (π.symm i)))) * d_f i) : ℝ)| = _
      rw [map_mul, Rat.cast_mul, abs_mul, hratio_abs, one_mul]
    exact hcmul.symm.trans habs_c
  have hpow_nat := ERH.MarkedCMScaleConstancy.absNorm_map_ringOfIntegersMap_pow_eq (embE i) h𝔨_ne
  have hpowR : |(Algebra.norm ℚ (d_f i) : ℝ)| ^ Module.finrank ℚ (P.E s) =
      (𝔨.absNorm : ℝ) ^ Module.finrank ℚ L := by
    rw [habs_d]
    have hspan_cO : (Ideal.span {cO} : Ideal (𝓞 L)) = Ideal.map (ringOfIntegersMap (embE i)) 𝔨 :=
      hc_span
    rw [hspan_cO]
    exact_mod_cast hpow_nat
  have hnorm_sum :
      |(Algebra.norm ℚ (∑ c : Fin (n + 1), (b c : P.E s) * star (b c : P.E s)) : ℝ)| =
        (M_mult : ℝ) ^ Module.finrank ℚ (P.E s) * (𝔨.absNorm : ℝ) ^ 2 := by
    rw [← hb_eq, map_mul, Rat.cast_mul, abs_mul, hr_norm]
    have hM_norm : Algebra.norm ℚ ((M_mult : P.E s)) =
        (M_mult : ℚ) ^ Module.finrank ℚ (P.E s) := by
      rw [← map_natCast (algebraMap ℚ (P.E s)), Algebra.norm_algebraMap]
    rw [hM_norm, Rat.cast_pow, Rat.cast_natCast, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M_mult)]
  have hbal :
      (|(Algebra.norm ℚ (d_f i) : ℝ)| ^ 2 * (M_mult : ℝ) ^ Module.finrank ℚ L) ^
          Module.finrank ℚ (P.E s) =
        |(Algebra.norm ℚ (∑ c : Fin (n + 1), (b c : P.E s) * star (b c : P.E s)) : ℝ)| ^
          Module.finrank ℚ L := by
    rw [mul_pow, ← pow_mul, mul_comm 2, pow_mul, hpowR, hnorm_sum, mul_pow,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    ring
  exact ⟨L, inferInstance, hRL, perm, M_mult, n, b, d_f i, hM_ne, hd_ne i, hsum_ne, hbal,
    hmaps i⟩

end EigenlineSystem


/-! ## §7. Frozen M1 `ERH.JointStageRealization` & M0 `ERH.canonicalCMStageOver` Deliverables -/

section JointStageRealizationMaps

open New.Arakelov ERH.IntrinsicWeil

/-- **`EF-PLAN-002` `C-CONJ-MAPS` simultaneous polarized comparison maps on the frozen M1
`ERH.JointStageRealization P s`:**
upgrades `JointStageRealization.exists_cmPolarized_comparison_maps` to the single number-field pair
`(f₀, g₀)`, marked Cartesian squares, exact test-scheme kernel-ideal torsion, and cyclic generator
on complex points (`HasSimultaneousCMPolarizedComparisonMaps`). -/
theorem JointStageRealization.exists_simultaneous_cmPolarized_comparison_maps
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    {U : J.modelStage.principal.group.left.Opens}
    {w : P.Φ s → Γ(J.modelStage.principal.group.left, U)}
    {m_act : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of J.model.K)}
    (hw : letI := J.modelStage.action
      IsLieChart J.modelStage.principal.group (Arakelov.genericBase J.model.K) U w m_act)
    (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ)
    (L_base : IntermediateField ℚ ℂ) [NumberField L_base]
    (hRL_base :
      (J.modelStage.scaledReciprocity J.modelStage_powers J.hvac_modelStage hw).field ≤ L_base)
    (β : P.Φ s → L_base) (hβ0 : ∀ τ, β τ ≠ 0)
    (hβ_span :
      let R := J.modelStage.scaledReciprocity J.modelStage_powers J.hvac_modelStage hw
      let Λ := ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
        (Arakelov.lieLattice J.modelStage.principal.group w)
      ∀ τ : P.Φ s,
        Submodule.span (𝓞 L_base) (IntermediateField.inclusion hRL_base ''
            {c : R.field | (Pi.single τ c : P.Φ s → R.field) ∈ Λ}) =
          Submodule.span (𝓞 L_base) {β τ}) :
    HasSimultaneousCMPolarizedComparisonMaps
      (J.modelStage.scaledReciprocity J.modelStage_powers J.hvac_modelStage hw)
      hw σ hσ L_base hRL_base β :=
  _root_.ERH.MarkedConjugateComparisonMaps.exists_simultaneous_cmPolarized_comparison_maps
    (J.modelStage.scaledReciprocity J.modelStage_powers J.hvac_modelStage hw)
    J.modelStage_powers hw σ hσ L_base hRL_base β hβ0 hβ_span

/-- **`EF-PLAN-002` `C-CONJ-MAPS` simultaneous polarized comparison maps on ANY overfield
`E_field ≥ J.model.K` of `ERH.JointStageRealization P s`:** -/
theorem JointStageRealization.exists_simultaneous_cmPolarized_comparison_maps_over
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (E_field : IntermediateField ℚ ℂ) [NumberField E_field] (hKE : J.model.K ≤ E_field)
    {U : (ERH.canonicalCMStageOver P s E_field (J.le_modelK.trans hKE)).principal.group.left.Opens}
    {w : P.Φ s → Γ((ERH.canonicalCMStageOver P s E_field (J.le_modelK.trans hKE)).principal.group.left, U)}
    {m_act : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of E_field)}
    (hw : letI := (ERH.canonicalCMStageOver P s E_field (J.le_modelK.trans hKE)).action
      IsLieChart (ERH.canonicalCMStageOver P s E_field (J.le_modelK.trans hKE)).principal.group
        (Arakelov.genericBase E_field) U w m_act)
    (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ)
    (L_base : IntermediateField ℚ ℂ) [NumberField L_base]
    (hRL_base :
      let T_ext := J.model.extendField_of_v_eq_one J.v_eq_one E_field hKE
      let G := ERH.canonicalCMStageOver P s E_field (J.le_modelK.trans hKE)
      let powers := ERH.canonicalCMStageOver_powers P s E_field (J.le_modelK.trans hKE)
      (G.scaledReciprocity (TM := T_ext) powers (J.hvac_over E_field (J.le_modelK.trans hKE)) hw).field ≤
        L_base)
    (β : P.Φ s → L_base) (hβ0 : ∀ τ, β τ ≠ 0)
    (hβ_span :
      let T_ext := J.model.extendField_of_v_eq_one J.v_eq_one E_field hKE
      let G := ERH.canonicalCMStageOver P s E_field (J.le_modelK.trans hKE)
      let powers := ERH.canonicalCMStageOver_powers P s E_field (J.le_modelK.trans hKE)
      let R := G.scaledReciprocity (TM := T_ext) powers (J.hvac_over E_field (J.le_modelK.trans hKE)) hw
      letI : NumberField R.field := R.numberField
      let Λ := ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
        (Arakelov.lieLattice G.principal.group w)
      ∀ τ : P.Φ s,
        Submodule.span (𝓞 L_base) (IntermediateField.inclusion hRL_base ''
            {c : R.field | (Pi.single τ c : P.Φ s → R.field) ∈ Λ}) =
          Submodule.span (𝓞 L_base) {β τ}) :
    HasSimultaneousCMPolarizedComparisonMaps
      ((ERH.canonicalCMStageOver P s E_field (J.le_modelK.trans hKE)).scaledReciprocity
        (TM := J.model.extendField_of_v_eq_one J.v_eq_one E_field hKE)
        (ERH.canonicalCMStageOver_powers P s E_field (J.le_modelK.trans hKE))
        (J.hvac_over E_field (J.le_modelK.trans hKE)) hw)
      hw σ hσ L_base hRL_base β :=
  _root_.ERH.MarkedConjugateComparisonMaps.exists_simultaneous_cmPolarized_comparison_maps
    ((ERH.canonicalCMStageOver P s E_field (J.le_modelK.trans hKE)).scaledReciprocity
      (TM := J.model.extendField_of_v_eq_one J.v_eq_one E_field hKE)
      (ERH.canonicalCMStageOver_powers P s E_field (J.le_modelK.trans hKE))
      (J.hvac_over E_field (J.le_modelK.trans hKE)) hw)
    (ERH.canonicalCMStageOver_powers P s E_field (J.le_modelK.trans hKE))
    hw σ hσ L_base hRL_base β hβ0 hβ_span

/-- **Direct M1 `ERH.JointStageRealization` constructor of `ScaledReciprocity.HasCMPolarizedAxisComparisons`
from primitive marked axes `h_eig`:**
eliminates `L_base`, `β`, and all balanced-norm hypotheses completely, supplying actual
CM-polarized axis comparisons between `i` and `(P.placePerm s σ hσ).symm i` directly on
`J.modelStage`! -/
theorem JointStageRealization.exists_cmPolarizedAxisComparisons_of_primitiveAxes
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    {U : J.modelStage.principal.group.left.Opens}
    {w : P.Φ s → Γ(J.modelStage.principal.group.left, U)}
    {m_act : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of J.model.K)}
    (hw : letI := J.modelStage.action
      IsLieChart J.modelStage.principal.group (Arakelov.genericBase J.model.K) U w m_act)
    (h_eig :
      let R := J.modelStage.scaledReciprocity J.modelStage_powers J.hvac_modelStage hw
      letI : NumberField R.field := R.numberField
      let Λ := ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
        (Arakelov.lieLattice J.modelStage.principal.group w)
      ∀ (τ : P.Φ s) (y : R.field),
        (Pi.single τ y : P.Φ s → R.field) ∈ Λ ↔
          y ∈ (algebraMap (𝓞 R.field) R.field).range)
    (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ) (i : P.Φ s) :
    (J.modelStage.scaledReciprocity J.modelStage_powers J.hvac_modelStage hw).HasCMPolarizedAxisComparisons
      i ((P.placePerm s σ hσ).symm i) := by
  let R := J.modelStage.scaledReciprocity J.modelStage_powers J.hvac_modelStage hw
  let : NumberField R.field := R.numberField
  have hβ_span :
      let Λ := ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
        (Arakelov.lieLattice J.modelStage.principal.group w)
      ∀ τ : P.Φ s,
        Submodule.span (𝓞 R.field) (IntermediateField.inclusion (le_refl R.field) ''
            {c : R.field | (Pi.single τ c : P.Φ s → R.field) ∈ Λ}) =
          Submodule.span (𝓞 R.field) {(1 : R.field)} := by
    intro Λ τ
    have himg : IntermediateField.inclusion (le_refl R.field) ''
        {c : R.field | (Pi.single τ c : P.Φ s → R.field) ∈ Λ} =
        ((algebraMap (𝓞 R.field) R.field).range : Set R.field) := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, IntermediateField.inclusion_self,
        AlgHom.id_apply, exists_eq_right]
      exact h_eig τ y
    rw [himg]
    apply le_antisymm
    · refine Submodule.span_le.2 fun y hy ↦ ?_
      obtain ⟨a, rfl⟩ := hy
      exact Submodule.mem_span_singleton.2 ⟨a, by simp [Algebra.smul_def]⟩
    · refine Submodule.span_le.2 fun y hy ↦ ?_
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact Submodule.subset_span ⟨1, map_one _⟩
  have hmaps := _root_.ERH.MarkedConjugateComparisonMaps.exists_cmPolarized_comparison_maps
    R J.modelStage_powers hw σ hσ R.field le_rfl (fun _ ↦ 1) (fun _ ↦ one_ne_zero) hβ_span
  exact hmaps.toHasCMPolarizedAxisComparisons i one_ne_zero rfl

/-- **`EF-PLAN-002` `C-CONJ-MAPS` polarized comparison maps on the frozen M1 `ERH.JointStageRealization P s`:**
for ANY `J : ERH.JointStageRealization P s`, ANY algebraic Lie chart `(U, w, m_act, hw)` on
`J.modelStage` (`ERH.canonicalCMStageOver P s J.model.K J.le_modelK`), its calibrated
`R := J.modelStage.scaledReciprocity J.modelStage_powers J.hvac_modelStage hw`, ANY CM-type-preserving
`σ : ℂ ≃+* ℂ`, and ANY eigenline generators `β : P.Φ s → L_base`, constructs the actual polarized
comparison maps `f_emb : X_η ⟶ X_{η'}` over every `emb : L →ₐ[ℚ] ℂ` with exact `Pic` pullback
identity, exact eigenline tangent formula, and exact kernel-ideal identification (ZERO extra
map-existence premises, ZERO constancy duplicates). -/
theorem JointStageRealization.exists_cmPolarized_comparison_maps
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    {U : J.modelStage.principal.group.left.Opens}
    {w : P.Φ s → Γ(J.modelStage.principal.group.left, U)}
    {m_act : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of J.model.K)}
    (hw : letI := J.modelStage.action
      IsLieChart J.modelStage.principal.group (Arakelov.genericBase J.model.K) U w m_act)
    (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ)
    (L_base : IntermediateField ℚ ℂ) [NumberField L_base]
    (hRL_base :
      (J.modelStage.scaledReciprocity J.modelStage_powers J.hvac_modelStage hw).field ≤ L_base)
    (β : P.Φ s → L_base) (hβ0 : ∀ τ, β τ ≠ 0)
    (hβ_span :
      let R := J.modelStage.scaledReciprocity J.modelStage_powers J.hvac_modelStage hw
      let Λ := ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
        (Arakelov.lieLattice J.modelStage.principal.group w)
      ∀ τ : P.Φ s,
        Submodule.span (𝓞 L_base) (IntermediateField.inclusion hRL_base ''
            {c : R.field | (Pi.single τ c : P.Φ s → R.field) ∈ Λ}) =
          Submodule.span (𝓞 L_base) {β τ}) :
    HasCMPolarizedComparisonMaps
      (J.modelStage.scaledReciprocity J.modelStage_powers J.hvac_modelStage hw)
      hw σ hσ L_base hRL_base β :=
  _root_.ERH.MarkedConjugateComparisonMaps.exists_cmPolarized_comparison_maps
    (J.modelStage.scaledReciprocity J.modelStage_powers J.hvac_modelStage hw)
    J.modelStage_powers hw σ hσ L_base hRL_base β hβ0 hβ_span

/-- **`EF-PLAN-002` `C-CONJ-MAPS` polarized comparison maps on ANY overfield `E_field ≥ J.model.K`
of `ERH.JointStageRealization P s` (including the endpoint compositum
`ERH.canonicalCMStageField P s ⊔ J.model.K`):**
transports `J.model` via `extendField_of_v_eq_one` onto `ERH.canonicalCMStageOver P s E_field`
without changing the canonical stage, divisor, vacuum section, or scales `J.model.s_upper`. -/
theorem JointStageRealization.exists_cmPolarized_comparison_maps_over
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (E_field : IntermediateField ℚ ℂ) [NumberField E_field] (hKE : J.model.K ≤ E_field)
    {U : (ERH.canonicalCMStageOver P s E_field (J.le_modelK.trans hKE)).principal.group.left.Opens}
    {w : P.Φ s → Γ((ERH.canonicalCMStageOver P s E_field (J.le_modelK.trans hKE)).principal.group.left, U)}
    {m_act : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of E_field)}
    (hw : letI := (ERH.canonicalCMStageOver P s E_field (J.le_modelK.trans hKE)).action
      IsLieChart (ERH.canonicalCMStageOver P s E_field (J.le_modelK.trans hKE)).principal.group
        (Arakelov.genericBase E_field) U w m_act)
    (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ)
    (L_base : IntermediateField ℚ ℂ) [NumberField L_base]
    (hRL_base :
      let T_ext := J.model.extendField_of_v_eq_one J.v_eq_one E_field hKE
      let G := ERH.canonicalCMStageOver P s E_field (J.le_modelK.trans hKE)
      let powers := ERH.canonicalCMStageOver_powers P s E_field (J.le_modelK.trans hKE)
      (G.scaledReciprocity (TM := T_ext) powers (J.hvac_over E_field (J.le_modelK.trans hKE)) hw).field ≤
        L_base)
    (β : P.Φ s → L_base) (hβ0 : ∀ τ, β τ ≠ 0)
    (hβ_span :
      let T_ext := J.model.extendField_of_v_eq_one J.v_eq_one E_field hKE
      let G := ERH.canonicalCMStageOver P s E_field (J.le_modelK.trans hKE)
      let powers := ERH.canonicalCMStageOver_powers P s E_field (J.le_modelK.trans hKE)
      let R := G.scaledReciprocity (TM := T_ext) powers (J.hvac_over E_field (J.le_modelK.trans hKE)) hw
      letI : NumberField R.field := R.numberField
      let Λ := ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
        (Arakelov.lieLattice G.principal.group w)
      ∀ τ : P.Φ s,
        Submodule.span (𝓞 L_base) (IntermediateField.inclusion hRL_base ''
            {c : R.field | (Pi.single τ c : P.Φ s → R.field) ∈ Λ}) =
          Submodule.span (𝓞 L_base) {β τ}) :
    HasCMPolarizedComparisonMaps
      ((ERH.canonicalCMStageOver P s E_field (J.le_modelK.trans hKE)).scaledReciprocity
        (TM := J.model.extendField_of_v_eq_one J.v_eq_one E_field hKE)
        (ERH.canonicalCMStageOver_powers P s E_field (J.le_modelK.trans hKE))
        (J.hvac_over E_field (J.le_modelK.trans hKE)) hw)
      hw σ hσ L_base hRL_base β :=
  _root_.ERH.MarkedConjugateComparisonMaps.exists_cmPolarized_comparison_maps
    ((ERH.canonicalCMStageOver P s E_field (J.le_modelK.trans hKE)).scaledReciprocity
      (TM := J.model.extendField_of_v_eq_one J.v_eq_one E_field hKE)
      (ERH.canonicalCMStageOver_powers P s E_field (J.le_modelK.trans hKE))
      (J.hvac_over E_field (J.le_modelK.trans hKE)) hw)
    (ERH.canonicalCMStageOver_powers P s E_field (J.le_modelK.trans hKE))
    hw σ hσ L_base hRL_base β hβ0 hβ_span

/-- **`EF-PLAN-002` `C-CONJ-MAPS` chosen-frame labelled-jet conjugation on `ERH.JointStageRealization`:**
discharges `HasMarkedConjugateSectionAt` (including `hq` via the skew-CM `2 * P.rEInt s` frame)
directly on `J.modelStage`. -/
theorem JointStageRealization.hasMarkedConjugateSectionAt_of_cmMarked_charts
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (hcharts : HasMarkedConjugateCharts J.model J.modelStage.geometricChart F μ
      J.modelStage_powers.relativeDimension)
    (σ : ℂ ≃+* ℂ) :
    ∃ W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding),
      HasMarkedConjugateSectionAt J.model J.modelStage.geometricChart.chart F μ σ W :=
  _root_.ERH.IntrinsicWeil.hasMarkedConjugateSectionAt_of_cmMarked_charts J.model
    J.modelStage.parallelogram J.modelStage.geometricChart F μ J.modelStage_powers hcharts σ

/-- **`EF-PLAN-002` `C-CONJ-MAPS` existential-`W` `RawOneSidedCMThetaConjugation` on `ERH.JointStageRealization`:**
constructs `RawOneSidedCMThetaConjugation P s J.model.s_upper F μ` directly on `J.modelStage`
from `HasMarkedConjugateCharts` on the SAME canonical realization `J`. -/
theorem JointStageRealization.rawOneSidedCMThetaConjugation_of_cmMarked_charts
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (hcharts : HasMarkedConjugateCharts J.model J.modelStage.geometricChart F μ
      J.modelStage_powers.relativeDimension) :
    RawOneSidedCMThetaConjugation P s J.model.s_upper F μ :=
  _root_.ERH.IntrinsicWeil.rawOneSidedCMThetaConjugation_of_cmMarked_charts J.model
    J.modelStage.parallelogram J.modelStage.geometricChart F μ J.modelStage.principal.isSection
    J.hvac_modelStage J.modelStage_powers hcharts

/-- **`EF-PLAN-002` `C-CONJ-MAPS` existential-`W` `RawOneSidedCMThetaConjugation` on ANY overfield
`E_field ≥ J.model.K` of `ERH.JointStageRealization` (including `ERH.canonicalCMStageField P s ⊔ J.model.K`):**
transports `J.model` via `extendField_of_v_eq_one` without changing `s_upper`, `F_vac`, or the
underlying canonical stage `ERH.canonicalCMStageOver P s E_field`. -/
theorem JointStageRealization.rawOneSidedCMThetaConjugation_of_over_cmMarked_charts
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (E_field : IntermediateField ℚ ℂ) [NumberField E_field] (hKE : J.model.K ≤ E_field)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (hcharts : HasMarkedConjugateCharts (J.extendField E_field hKE).model
      (J.extendField E_field hKE).modelStage.geometricChart F μ
      (J.extendField E_field hKE).modelStage_powers.relativeDimension) :
    RawOneSidedCMThetaConjugation P s J.model.s_upper F μ :=
  JointStageRealization.rawOneSidedCMThetaConjugation_of_cmMarked_charts
    (J.extendField E_field hKE) F μ hcharts

/-- On the division reframe of the specified conjugate chart, the joint-stage
transition gives both finite character laws and the translated vacuum jets at
the scale of its marked tangent axes. -/
theorem JointStageRealization.exists_calibrated_labelledJetTransport
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (σ : ℂ ≃+* ℂ)
    (T : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)) :
    let S := J.modelStage
    let G := ERH.MarkedTangentPeriodDatum.stageGeometricChart S
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    letI : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
    ∀ (B : @GeometricFibreChart J.model.K _ (σ.toRingHom.comp J.model.K.val.toRingHom)
        (S.principal.model S.parallelogram) E' _ _ T)
      (hB : letI := T; B.IsCMMarked),
      let a := (letI := T; existsUnique_conjugateTorsionUnit σ G B S.cm_marked hB).choose
      let D := @GeometricFibreChart.reframe E' J.model.K _ _ T _
        (σ.toRingHom.comp J.model.K.val.toRingHom) (S.principal.model S.parallelogram) B a
      letI := T.reframe a
      ∃ (A : G.chart.CMTangentMarking σ D.chart) (t : InfinitePlace E' → ℂ),
        (∀ w, t w = A.scale J.model.s_upper w) ∧
        ERH.CMReciprocityTransport.IsExistentialCosetTransition P s J.model.s_upper σ (T.reframe a) t := by
  intro S G E' B hB
  let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  let a := (letI := T; existsUnique_conjugateTorsionUnit σ G B S.cm_marked hB).choose
  let A := (letI := T; G.tangentMarking_reframe σ B S.cm_marked hB a J.modelStage_powers.relativeDimension)
  let : WeilData E' := T.reframe a
  exact ⟨A, A.scale J.model.s_upper, fun _ ↦ rfl,
    ERH.CMReciprocityTransport.isExistentialCosetTransition_of_jointStageRealization J σ T B hB⟩

end JointStageRealizationMaps

end ERH.MarkedConjugateComparisonMaps
