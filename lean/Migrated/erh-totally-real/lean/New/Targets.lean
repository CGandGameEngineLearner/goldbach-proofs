import Lib.Analytic.QuadRayChar
import Lib.GaloisRep.Main.AttachedRepresentations
import Lib.GaloisRep.Main.SelmerModules
import Lib.General.NumberTheory.CoefficientRings
import Lib.General.NumberTheory.TotallyRealBase
import New.Derivatives.Field.PrimeDecomposition
import New.Reduction.Data.FieldsAndPlaces

/-!
# Team E Open Targets for the ERH Generalisation (Roadmap §10)

This file holds the named `Prop` statements in `namespace ERH` corresponding to the targets of
`master-strategy-erh/tex/erh-roadmap.tex` (§10, `lead-c` `#1073` 2026-11-26):

* `ERH.Target1_choice_of_d` (`prob:d`, §10.1; proved unconditionally for every totally real number
  field `k`, abelian or non-abelian, by `ERH.target1_choice_of_d` in
  `New/Reduction/Zeros/HeckeThetaFold.lean`)
* `ERH.Target2_oddClasses` (`prob:odd`, §10.2; proved unconditionally for `k = ℚ` by
  `ERH.target2_oddClasses_rat` in `New/Congruences/FirstOrder/TrianglePrimes.lean`, and reduced for
  every totally real `k` to ONE cited integral Brumer–Stark input (`ERH.IntegralBrumerStarkInput k`,
  Dasgupta–Kakde–Silliman–Wang `arXiv:2310.16399` Thm. 1.1 & Dasgupta–Kakde *Ann. of Math.* 197
  (2023) Thm. 1.3) plus Deligne–Ribet (`ERH.DeligneRibetInput k`, Deligne–Ribet 1980 Thm. (0.4))
  by `ERH.target2_oddClasses_of_brumerStark_deligneRibet` in
  `New/Congruences/FirstOrder/OddClasses.lean` [PR `#1412`, Roadmap §10.11]; on the intrinsic CM
  host `P.F = k(√−δ)`, `P.F` is not Galois over `ℚ` and `P.E s` does not embed in any cyclotomic
  field whenever `[k : ℚ] ≥ 2`, while unconditional ERH for every abelian number field `k` is proved
  directly by `ERH.main_abelian` in `New/Main.lean`), together with the separate secondary Codex PR
  `#1401` (Roadmap §10.10) fixed-field torsion input `ERH.FixedFieldTorsionInput`
  (`v₂(exp K_n(𝓞 F){2}) ≤ exp(C_F n⁵)`) and block odd-class input `ERH.Target2_oddClasses_block`
  (consumed directly without depending on the all-scale `ERH.Target2_oddClasses`)
* `ERH.Target3_detectingSet` (`prob:detect`, §10.3; proved unconditionally for all totally real `k`
  by `ERH.target3_detectingSet`)
* `ERH.Target5_ramifiedPrimes` (`prob:ram`, §10.5), with parts `_sign`, `_unit` (corrected per
  `erh-5` `0997b2fcebc` / R8), `_crystalline` (all three proved unconditionally for all totally
  real `k` by `ERH.target5_ramifiedPrimes`)

Target 4 (`prob:stick`, §10.4, Stickelberger systems) is discharged unconditionally for every
totally real `k` on the present host by `New.Data.CriticalPair.exists_isTwistMeasure`
(`New/Congruences/Selmer/ClassSums.lean`) and has no remaining consumers, so its dead `Prop`
definition has been removed.

Target 6 (`prob:unfold`, §10.6, unfolding of Poincaré series over `E_k` and Theorem 6.5 moment
bounds) is discharged unconditionally for every totally real `k` via the Route A `h_β` defect-idele
`New.Filling` (`New/Spanning/Unfolding/Setup.lean`, `New/Spanning/Bessel/FillingData.lean`,
`New/Spanning/Unfolding/FillingAdmissible.lean`, `New/Spanning/Unfolding/SeriesPeriod.lean`, and
`New/Spanning/SecondMoment/SpanningTheorem.lean`: `New.Data.filling.IsAdmissible`,
`New.Data.poincare_eq_poincareMap_comp`, `New.Data.isNearIsometry_e₀_comp_scaledPoincare`,
`New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le`, `New.Data.isSpread_goodPoincare`) and has
no remaining consumers, so its dead `Prop` definition has been removed.

Target 7 (`prob:weil`, §10.7, Weil data, balanced per-place scales, integral vacuum, and coprime
tight frames) on the intrinsic CM host `F = k(√-δ)`:
* Clause (1): proved unconditionally for every totally real `k` by `New.Parameters.instWeilDataE`,
  `inv_alpha_mem`, `alphaDenom_mul_alpha_mem` (`New/Derivatives/Field/WeilData.lean`) and
  `New.WeilData.norm_map_vacuumRoot_sq` (`Lib/ClassField/HeckeCharacter/AlgebraicValues.lean`);
* Clause (2): proved unconditionally for every totally real `k` by
  `New.WeilData.exists_balanced_perPlace_scale` (`New/UpperBound/Kernels/ThetaLiftGauge.lean`);
* Clause (3): named as `New.Parameters.HasIntegralVacuum` (`New/Derivatives/Vacuum/IntegralVacuum.lean`),
  proved unconditionally at `k = ℚ` by `hasIntegralVacuum_rat` (open for `[k : ℚ] > 1`, where
  `F = k(√-δ)` requires a `[k : ℚ]`-dimensional CM abelian variety model);
* Clause (4): proved unconditionally for every totally real `k` by
  `New.Parameters.exists_coprime_tightFrame_pair` and `New.Parameters.exists_coprime_isTightFrame_sq`
  (`New/Derivatives/Field/WeilData.lean`).

General theorems over a totally real field `k` take only the remaining open targets as explicit
hypotheses (never `sorry`, never `axiom`). Every target used on `Main`'s path is discharged for
`k = ℚ` so that the five GRH theorems in `Main.lean` remain hypothesis-free.
-/

noncomputable section

namespace ERH

/-! ## Target 1: The choice of `d` (`prob:d`, Roadmap §10.1) -/

/-- Target 1 (`prob:d`, Roadmap §10.1, intrinsic CM host `F = k(√-δ)` of `ERH-DESIGN.md` §2.1 /
`#1073` 05:50 UTC Section A–B / thread #1200): for a totally real number field `k`, every `q ≥ 1`
divisible by `8 * rad(d_k) * f(k^ab)`, every totally positive `δ₀ : 𝓞 k` with `(8 : 𝓞 k) ∣ δ₀ + 1`
and `IsCoprime δ₀ (q : 𝓞 k)` (e.g. `δ₀ = (q / 2 - 1 : 𝓞 k)` when `16 ∣ q`, matching
`New.Parameters k`), and every `ρ₀ ∈ ℂ` with `1 / 2 < Re ρ₀ < 1`, there exists a totally positive
`δ : 𝓞 k` such that:
1. `(δ)` is a degree-one prime ideal of `𝓞 k` unramified over `ℚ`:
   `(Ideal.span {δ}).absNorm.Prime ∧ ¬((Ideal.span {δ}).absNorm : ℤ) ∣ NumberField.discr k`
   (matching `New.Parameters.norm_δ_prime` and supplying the full wreath-product sign group
   `C₂^n ⋊ Gal(k̃/ℚ)` on the intrinsic CM host `F = k(√-δ)`);
2. `(q : 𝓞 k) ∣ δ - δ₀` (preserving `New.Parameters.q₀_dvd_and_not_dvd` and forcing `F / k` to
   split at every prime dividing `q`, including all dyadic primes and all primes ramified in `k`);
3. (A) for every real `x ∈ [Re ρ₀, 1)`, the total vanishing order of the intrinsic quadratic Hecke
   twists `New.entireRayHeckeL k (RayOperations.mul (New.normRayClassChar k ξ) η_δ)`
   (`η_δ = New.quadRayClassChar k hδ_pos …`) does not exceed the untwisted total order
   `∑_ξ ord_x (New.entireRayHeckeL k (New.normRayClassChar k ξ))`;
4. (B) for every `ξ : DirichletCharacter ℂ q`,
   `New.entireRayHeckeL k (RayOperations.mul (New.normRayClassChar k ξ) η_δ) ρ₀ ≠ 0`.

**`k = ℚ` proof in the tree:** proved directly by `New.exists_LFunction_mul_quadraticChar_ne_zero`
(`Lib/Analytic/QuadraticTwist.lean`, applied with `H = |ρ₀.im|` and `β = ρ₀.re`), taking
`δ = (d : 𝓞 ℚ)` where `New.quadRayClassChar ℚ … I = New.chiK d I.absNorm` and
`New.entireRayHeckeL ℚ (RayOperations.mul (New.normRayClassChar ℚ ξ) (New.quadRayClassChar ℚ …)) =
(ξ.mul ((quadraticChar (ZMod d)).ringHomComp (algebraMap ℤ ℂ))).LFunction`. -/
def Target1_choice_of_d (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k] :
    Prop :=
  ∀ (q : ℕ) [NeZero q] (hq : 8 * New.discrRad k * New.abelianConductor k ∣ q),
  ∀ {δ₀ : NumberField.RingOfIntegers k},
    (∀ ψ : k →+* ℂ, 0 < (ψ (δ₀ : k)).re) →
    ∀ (hδ₀_8 : (8 : NumberField.RingOfIntegers k) ∣ δ₀ + 1),
    IsCoprime δ₀ (q : NumberField.RingOfIntegers k) →
  ∀ {ρ₀ : ℂ}, 1 / 2 < ρ₀.re → ρ₀.re < 1 →
    ∃ (δ : NumberField.RingOfIntegers k)
      (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re)
      (hδ_cong : (q : NumberField.RingOfIntegers k) ∣ δ - δ₀),
      (Ideal.span {δ}).absNorm.Prime ∧
      ¬((Ideal.span {δ}).absNorm : ℤ) ∣ NumberField.discr k ∧
      let h8q : 8 ∣ q :=
        ((dvd_mul_right 8 (New.discrRad k)).trans (dvd_mul_right _ (New.abelianConductor k))).trans
          hq
      let η := New.quadRayClassChar k hδ_pos (New.four_dvd_one_add_of_cong h8q hδ₀_8 hδ_cong)
      (∀ x : ℝ, ρ₀.re ≤ x → x < 1 →
        ∑ ξ : DirichletCharacter ℂ q,
            analyticOrderNatAt
              (New.entireRayHeckeL k (DedekindZetaZeroFree.LargeSieve.RayOperations.mul
                (New.normRayClassChar k ξ) η)) (x : ℂ) ≤
          ∑ ξ : DirichletCharacter ℂ q,
            analyticOrderNatAt (New.entireRayHeckeL k (New.normRayClassChar k ξ)) (x : ℂ)) ∧
      ∀ ξ : DirichletCharacter ℂ q,
        New.entireRayHeckeL k (DedekindZetaZeroFree.LargeSieve.RayOperations.mul
          (New.normRayClassChar k ξ) η) ρ₀ ≠ 0

/-! ## Target 2: The odd classes (`prob:odd`, Roadmap §10.2) -/

/-- Target 2 (`prob:odd`, Roadmap §10.2): for a totally real number field `k`, there is an exponent
`C : ℕ` depending only on `k` such that for every `P : New.Parameters k`, level `s`, and weight
cutoff `t'`, there exists a nonzero integer `X : ℕ` with
`Real.log X ≤ ((P.q₁ s * P.d + t' + 3 : ℕ) : ℝ) ^ C` such that for every prime `ℓ` and all
sufficiently large `ℓ`-adic coefficient rings `O : New.CoeffRing ℓ`,
`Module.length O (New.Selmer.shaOdd ℓ (P.E s) O e ν) ≤ IsDiscreteValuationRing.addVal O X` for all
`e < t'` and all `ν : ℕ`.

Deliberate deviations from the prose of `prob:odd`:
1. The size bound is stated polynomially in `P.q₁ s * P.d + t' + 3` rather than `D.x` so that
   `New.Targets` stays strictly below `New.Reduction.Data.AdmissibleData` (no import cycle); for
   admissible data `D : New.Data P`, `P.q₁ D.towerExp * P.d + D.t + 3 ≤ D.x ^ 13` gives
   `Real.log X ≤ D.x ^ (13 * C)`, and `New.classNumber_le` already bounds `log h(P.E s)`
   polynomially in `P.q₁ s * P.d` (no extra `+ log h(E_k)` term is needed).
2. The coefficient ring `O` is quantified as `∀ᶠ O : New.CoeffRing ℓ in Filter.atTop` rather than
   all `PadicIntegerRing O ℓ`: this is the exact interface consumed by `New/Congruences/`
   (`New.exists_isRegularFamily_of_oddClassBound`), is implied in one line by an "all `O`" proof
   via `Filter.Eventually.of_forall`, and holds directly for `k = ℚ` (with `C = 28`) from
   `New.exists_length_shaOdd_le` (`Lib/Cyclotomic/OddSha.lean`),
   `New.CoeffRing.eventually_exists_isPrimitiveRoot` (as in `New.Selmer.eventually_length_shaOdd_le`),
   and `New.classNumber_le` (`Lib/General/NumberTheory/SUnitsAndClassNumber.lean`). -/
def Target2_oddClasses (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k] : Prop :=
  ∃ C : ℕ, ∀ (P : New.Parameters k) (s t' : ℕ),
    ∃ X : ℕ, X ≠ 0 ∧
      Real.log X ≤ ((P.q₁ s * P.d + t' + 3 : ℕ) : ℝ) ^ C ∧
      ∀ (ℓ : ℕ) [New.ThePrime ℓ], ∀ᶠ O : New.CoeffRing ℓ in Filter.atTop,
        ∀ e < t', ∀ ν : ℕ,
          Module.length O (New.Selmer.shaOdd ℓ (P.E s) O e ν) ≤
            IsDiscreteValuationRing.addVal O X

/-- Explicit fixed-field `2`-primary `K`-theory torsion bound (`GoldbachResearch` PR `#1401`,
`fixed-field-torsion-block-input.md` §2 eqs. (2)–(5), Roadmap §10.10): for a number field `F` of
degree `d = [F : ℚ]`, discriminant magnitude `discAbs = |disc F|`, and degree `n ≥ 2`, with
`N = 2 n + 1`, `D = d N (N + 1) / 2`,
`P = N ^ (3 N² d²) * d ^ (5 N³ d⁴) * discAbs ^ (9 N³ d³)` (Bayer-Fluckiger–Emery–Houriet Cor. 5.2),
and `B = 3 ^ (d N²) * (P + 1) ^ (2 D + 2)` (torsion-free level-`3` subgroup `Γ(3) ≤ GL_N(𝓞 F)`),
this is `B log₂ B + d N² log₂ 3 + ⌈(n - 1) / 2⌉ + 3` (`n / 2 = ⌈(n - 1) / 2⌉` for `n ≥ 1`). -/
def fixedFieldTorsionExplicitBound (d discAbs n : ℕ) : ℝ :=
  let N : ℕ := 2 * n + 1
  let D : ℕ := d * N * (N + 1) / 2
  let P : ℕ :=
    N ^ (3 * N ^ 2 * d ^ 2) * d ^ (5 * N ^ 3 * d ^ 4) * discAbs ^ (9 * N ^ 3 * d ^ 3)
  let B : ℕ := 3 ^ (d * N ^ 2) * (P + 1) ^ (2 * D + 2)
  (B : ℝ) * (Real.log (B : ℝ) / Real.log 2) +
    ((d * N ^ 2 : ℕ) : ℝ) * (Real.log 3 / Real.log 2) +
    ((n / 2 : ℕ) : ℝ) + 3

/-- **Written fixed-field `K`-theory `2`-primary torsion input (`GoldbachResearch` PR `#1401`,
`fixed-field-torsion-block-input.md` §1 eq. (1) & §2 eq. (5), Roadmap §10.10):**
for a fixed number field `F ≠ ℚ` (`1 < [F : ℚ]`), given the binary exponent valuation
`v₂ExpKTors n = v₂(exp K_n(𝓞 F){2})` of the finite `2`-primary torsion subgroup of `K_n(𝓞 F)`,
there exists a constant `C_F > 0` (depending only on `F`) such that
`v₂(exp K_n(𝓞 F){2}) ≤ exp(C_F * n ^ 5)` for every `n ≥ 2`.

Proved on paper from Bayer-Fluckiger–Emery–Houriet (Cor. 5.2, Thm. 2.2), van der Kallen's integral
homological stability (Thm. 4.11 at `N = 2 n + 1`), and Mathew's quantitative Hurewicz kernel bound
(Thm. 6.3) via `ERH.fixedFieldTorsionExplicitBound` (`ERH.fixedFieldTorsionInput_of_explicitBound`
in `New/Reduction/BlockOddClasses.lean`). -/
def FixedFieldTorsionInput (F : Type) [Field F] [NumberField F] (v₂ExpKTors : ℕ → ℕ) : Prop :=
  1 < Module.finrank ℚ F →
    ∃ C_F : ℝ, 0 < C_F ∧ ∀ n : ℕ, 2 ≤ n →
      (v₂ExpKTors n : ℝ) ≤ Real.exp (C_F * (n : ℝ) ^ 5)

/-- **Block form of the odd-class input (`GoldbachResearch` PR `#1401`,
`fixed-field-torsion-block-input.md` §§3–4 & `global-dyadic-consumer-investigation.md` §§4–5a,
Roadmap §10.10):** for a totally real number field `k` and every `P : New.Parameters k`, there is
`c > 0` such that for arbitrarily large `M` there exists a whole logarithmic block `[U, V]` with
`M ≤ U` and `M * U ≤ V` (so `U → ∞` and `V / U → ∞`) on which every scale `x : ℕ` with
`log x ∈ [U, V]` and every `(s, t')` in the datum window `P.q₁ s * P.d + t' + 3 ≤ x ^ 13` admits a
nonzero integer `X : ℕ` with `log X ≤ exp (exp (c * √(log x * log (log x))))` bounding
`Module.length O (New.Selmer.shaOdd ℓ (P.E s) O e ν) ≤ addVal O X` for every prime `ℓ`, all
sufficiently large `O : New.CoeffRing ℓ`, all `e < t'`, and all `ν : ℕ`.

This statement is strictly weaker than the all-scale `ERH.Target2_oddClasses k`: it is implied by
`ERH.FixedFieldTorsionInput` on horizontally stabilized fixed-host families via the ultrametric
block pigeonhole lemma (`ERH.target2_oddClasses_block_of_fixedFieldTorsion`) and is consumed
directly by the block prime-remainder consumer (`New.blocks_primeRemainder_le_rpow`) and Gaussian
block-Landau endpoint (`New.LFunction_ne_zero_of_primeRemainder_blocks`) in
`New/Reduction/BlockOddClasses.lean` without ever passing through `ERH.Target2_oddClasses`. -/
def Target2_oddClasses_block (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  ∀ (P : New.Parameters k),
    ∃ c : ℝ, 0 < c ∧
      ∀ M : ℝ, ∃ U V : ℝ, M ≤ U ∧ M * U ≤ V ∧
        ∀ (x s t' : ℕ), U ≤ Real.log x → Real.log x ≤ V →
          ((P.q₁ s * P.d + t' + 3 : ℕ) : ℝ) ≤ (x : ℝ) ^ 13 →
          ∃ X : ℕ, X ≠ 0 ∧
            Real.log X ≤
              Real.exp (Real.exp (c * Real.sqrt (Real.log x * Real.log (Real.log x)))) ∧
            ∀ (ℓ : ℕ) [New.ThePrime ℓ], ∀ᶠ O : New.CoeffRing ℓ in Filter.atTop,
              ∀ e < t', ∀ ν : ℕ,
                Module.length O (New.Selmer.shaOdd ℓ (P.E s) O e ν) ≤
                  IsDiscreteValuationRing.addVal O X

/-! ## Target 3: The detecting set (`prob:detect`, Roadmap §10.3) -/

/-- Target 3 (`prob:detect`, Roadmap §10.3): for a totally real number field `k`, there is an
exponent `C : ℕ` depending only on `k` such that for every `P : New.Parameters k`, level `s`,
prime `ℓ`, and topological generator `g₀ : Gal(New.Ω / P.E s)` modulo
`ker (New.cyclotomicChar New.Ω ℓ)`, there exists a finite detecting set
`D : Finset Gal(New.Ω / P.E s)` such that:
1. every element of `D` has trivial `ℓ`-adic cyclotomic character;
2. whenever `[P.E s : ℚ] ≤ y`, `rootDiscr (P.E s) ≤ y`, and `ℓ ≤ y ^ 2`, we have `D.card ≤ y ^ C`;
3. for every `ℓ`-adic coefficient ring `O`, modulus `ℓ ^ ν`, and twist `e : ℕ`, every locally
   constant cocycle `z` in
   `New.selmerModule (New.Selmer.tateTwist ℓ (P.E s) O e) (New.placesDividing (P.E s) ℓ) ∅ (New.QuotSpan (ℓ ^ ν : O))`
   that vanishes at `g₀` and on `D` is zero.

Deliberate deviations from the prose of `prob:detect`:
1. The statement quantifies over a topological generator `g₀` modulo `ker (cyclotomicChar Ω ℓ)`
   and includes the vanishing hypothesis `z g₀ = 0` (matching Team E's reported theorem in Roadmap
   §10.3). This is the exact statement consumed by `New.Selmer.exists_isPrimeTriangle`
   (`New/Congruences/FirstOrder/TrianglePrimes.lean`, with `g₀ = γ⁻¹`), and mathematically no
   subset of `ker (cyclotomicChar Ω ℓ)` alone can detect cocycles factoring through
   `cyclotomicChar Ω ℓ`. Note that this universal quantifier over `(g₀, hg₀)` is vacuously
   satisfied wherever no such topological generator `g₀` exists (for `P.E s`, `4 ∣ P.q₁ s` implies
   `i ∈ P.E s`, so `im (cyclotomicChar Ω ℓ)` is pro-cyclic for every prime `ℓ` including `ℓ = 2`,
   and `DenominatorBound.lean` supplies `γ` via `MonoidHom.exists_isGeneratorModKer`).
2. The size bound is stated in terms of `Module.finrank ℚ (P.E s) ≤ y`,
   `NumberField.rootDiscr (P.E s) ≤ y`, and `ℓ ≤ y ^ 2` rather than `D.x` so that `New.Targets`
   stays strictly below `New.Reduction.Data.AdmissibleData` (zero import cycles); for admissible
   data `D`, taking `y = D.x ^ 13` yields `D.card ≤ D.x ^ (13 * C)`.

**Existing proof in the tree (`k = ℚ` and in fact unconditionally for every totally real `k`, with
`C = 20`):** `New.OddPart.exists_detecting_points_mem_ker` (`Lib/Cyclotomic/OddSha.lean`). -/
def Target3_detectingSet (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  ∃ C : ℕ, ∀ (P : New.Parameters k) (s : ℕ) (ℓ : ℕ) [New.ThePrime ℓ]
    (g₀ : Gal(New.Ω / P.E s)),
    (New.cyclotomicChar New.Ω ℓ).IsGeneratorModKer g₀ →
    ∃ D : Finset Gal(New.Ω / P.E s),
      (∀ g ∈ D, New.cyclotomicChar New.Ω ℓ g = 1) ∧
      (∀ y : ℕ, Module.finrank ℚ (P.E s) ≤ y → NumberField.rootDiscr (P.E s) ≤ y →
        ℓ ≤ y ^ 2 → D.card ≤ y ^ C) ∧
      ∀ {O : Type} [CommRing O] [New.PadicIntegerRing O ℓ] {ν e : ℕ},
        ∀ z ∈ New.selmerModule (New.Selmer.tateTwist ℓ (P.E s) O e)
          (New.placesDividing (P.E s) ℓ) ∅ (New.QuotSpan (ℓ ^ ν : O)),
          z g₀ = 0 → (∀ g ∈ D, z g = 0) → z = 0

/-! ## Target 5: The primes ramified in `k` (`prob:ram`, Roadmap §10.5) -/

/-- Target 5(a) (`prob:ram`(a), Roadmap §10.5): let `ℓ` be a prime dividing `d_k`.
1. (Constant CM sign on `b`-letters.) For every `P : New.Parameters k`, level `s`, set `bPlaces` of
   `b`-places in the row of `P.basePlace` of class `-1 mod P.q₀`, and `ℓ`-adic embedding
   `e : P.E s →+* PadicAlgCl ℓ`, the CM sign of `σ(g) = ιℓ⁻¹ ∘ g⁻¹ ∘ e` is constant on all
   `g : Gp ℓ` whose complex embedding lies over `bPlaces`.
2. (Sparseness along `c ↦ ℓ c` within the row of `P.basePlace`.) For every `P : New.Parameters k`
   and Behrend scale parameters `(s, n, L, W)` as in `New.Parameters.exists_isSparse`, there exists
   a set `bPlaces : Finset (P.Φ s)` in `row(P.basePlace)` of class `-1 mod P.q₀` and cardinality at
   least `New.towerDeg s / W ^ 6` that is sparse along `c ↦ ℓ c` for every prime `ℓ ∣ d_k` with
   `ℓ ≤ L` (so that the sparse thick-letter bound of [grh, §9.4] applies).

For `k = ℚ`, clause 1 holds vacuously (`(NumberField.discr ℚ).natAbs = 1`) and also follows for
every `k` from `New.Selmer.cmSign_eq_of_dvd_mul_one_sub` (`LocalLoss/Basic.lean`); clause 2
holds at `k = ℚ` by `New.Parameters.exists_isSparse` (`New/Reduction/Data/Existence.lean:353`) and
over general `k` from `New.exists_sparse_units` (`Existence.lean:314`). -/
def Target5_ramifiedPrimes_sign (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  (∀ (P : New.Parameters k) (s : ℕ) (bPlaces : Finset (P.Φ s)),
    (∀ τ ∈ bPlaces, P.placeRow s τ = P.basePlace) →
    (∀ τ ∈ bPlaces, P.placeClass (P.q₀.dvd_mul_right (New.towerDeg s)) τ = -1) →
    ∀ (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ],
      (ℓ : ℤ) ∣ NumberField.discr k →
      ∀ (e : P.E s →+* PadicAlgCl ℓ) (g g' : New.Gp ℓ),
        let emb (γ : New.Gp ℓ) : P.E s →+* ℂ :=
          New.ιℓ.symm.toRingHom.comp (γ⁻¹.toRingHom.comp (α := P.E s) e)
        NumberField.InfinitePlace.mk (emb g) ∈ bPlaces →
        NumberField.InfinitePlace.mk (emb g') ∈ bPlaces →
        (emb g = New.PlaceEmbedding.Φ (NumberField.InfinitePlace.mk (emb g)) ↔
          emb g' = New.PlaceEmbedding.Φ (NumberField.InfinitePlace.mk (emb g')))) ∧
  (∀ (P : New.Parameters k) (s n L : ℕ) (W : ℝ),
    0 < n → 1 ≤ W → W ≤ (2 : ℝ) ^ s → (2 : ℝ) ^ s ≤ W ^ n →
    ((2 * New.l₀ s : ℕ) : ℝ) ^ n ≤ W →
    (3 * New.l₀ s * n * 2 ^ n : ℝ) ≤ W ^ 3 →
    2 * New.l₀ s * (L + 1) < 2 ^ s →
    ∃ bPlaces : Finset (P.Φ s),
      (∀ τ ∈ bPlaces, P.placeRow s τ = P.basePlace) ∧
      (∀ τ ∈ bPlaces, P.placeClass (P.q₀.dvd_mul_right (New.towerDeg s)) τ = -1) ∧
      (New.towerDeg s : ℝ) ≤ bPlaces.card * W ^ 6 ∧
      ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ NumberField.discr k → ℓ ≤ L →
        ∀ i j : ℕ, 0 < i → i < j → j < New.l₀ s →
          let hm : ordCompl[ℓ] (P.q₁ s) ∣ P.q₁ s := Nat.ordCompl_dvd (P.q₁ s) ℓ
          ¬∃ σ ∈ bPlaces, ∃ τ ∈ bPlaces, ∃ ρ ∈ bPlaces, ∃ ε ε' : ℤˣ,
            (ZMod.unitsMap hm (P.placeCoord s τ / P.placeCoord s σ)).val = (ε : ℤ) * ℓ ^ i ∧
            (ZMod.unitsMap hm (P.placeCoord s ρ / P.placeCoord s σ)).val = (ε' : ℤ) * ℓ ^ j)

/-- Exact `ℓ`-adic valuation exponent of `χ_ℓ(γ)^a - 1` (`a ≥ 1`) for the simultaneous cyclotomic
generator `γ` (`erh-5` `target5-intrinsic-denominator-erh-5.md` §1 &
`target5-intrinsic-triangle-budget-erh-5.md` §1):
* if `ℓ ∣ q`, `padicValNat ℓ q + padicValNat ℓ a`;
* if `ℓ ∤ q`, `1 + padicValNat ℓ a` when `ℓ - 1 ∣ a` and `0` otherwise. -/
def cyclotomicTermExp (q a ℓ : ℕ) : ℕ :=
  if ℓ ∣ q then padicValNat ℓ q + padicValNat ℓ a
  else if ℓ - 1 ∣ a then 1 + padicValNat ℓ a else 0

/-- The exact cyclotomic-denominator valuation exponent `h_ℓ` for a cyclotomic conductor `q`
(`4 ∣ q`) and weight cutoff `t` (`L = t - 1`) at a prime `ℓ` (`erh-5` `0997b2fcebc`, R8 §1):
* if `ℓ ∣ q`, `h_ℓ = padicValNat ℓ q + Nat.log ℓ (t - 1)` (the unavoidable positive loss at `ℓ ∣ q`,
  including all `ℓ ∣ d_k` since `discrRad k ∣ P.q₀ ∣ P.q₁ s`);
* if `ℓ ∤ q`, `h_ℓ = max({0} ∪ {j ≥ 1 | (ℓ - 1) * ℓ^(j - 1) ≤ t - 1})`, equivalently
  `if ℓ ≤ t then 1 + Nat.log ℓ ((t - 1) / (ℓ - 1)) else 0` (which is `0` whenever `t < ℓ`). -/
def cyclotomicDenomExp (q t ℓ : ℕ) : ℕ :=
  if ℓ ∣ q then padicValNat ℓ q + Nat.log ℓ (t - 1)
  else if ℓ ≤ t then 1 + Nat.log ℓ ((t - 1) / (ℓ - 1)) else 0

/-- The `ℓ`-adic valuation exponent `v_ℓ(S_R) = ∑_{1 ≤ a ≤ R} cyclotomicTermExp q a ℓ` of the
finite linear-group stabilizer LCM `S_R` (`erh-5` `target5-intrinsic-denominator-erh-5.md` §2 &
`target5-intrinsic-triangle-budget-erh-5.md` §1):
* if `ℓ ∣ q`, `R * padicValNat ℓ q + padicValNat ℓ R.factorial`;
* if `ℓ ∤ q`, `w + padicValNat ℓ w.factorial` where `w = R / (ℓ - 1)`. -/
def stabilizerExp (q R ℓ : ℕ) : ℕ :=
  if ℓ ∣ q then R * padicValNat ℓ q + padicValNat ℓ R.factorial
  else R / (ℓ - 1) + padicValNat ℓ (R / (ℓ - 1)).factorial

/-- Target 5(b) (`prob:ram`(b), transcribing `erh/designs/target5-intrinsic-denominator-erh-5.md`
§1, commit `0997b2fcebc` / thread `#1199` / R8 item 1):
for every `P : New.Parameters k`, level `s`, and weight cutoff `t`, there is a single Galois
element `γ : Gal(New.Ω / P.E s)` such that for every prime `ℓ`:
1. `γ` topologically generates the image of `New.cyclotomicChar New.Ω ℓ` on `Gal(New.Ω / P.E s)`
   (`IsGeneratorModKer`), and
2. for every `0 < a < t`, `(New.cyclotomicChar New.Ω ℓ γ ^ a).val - 1` divides
   `(ℓ : ℤ_[ℓ]) ^ cyclotomicDenomExp (P.q₁ s * P.d) t ℓ` in `ℤ_[ℓ]`.

Notes on host, consumer, and R8 scope (`#1073` 07:00 UTC #4):
* **Proved unconditionally for every totally real `k`** (both `k = ℚ` and `[k : ℚ] > 1`) on the
  present `New.Parameters k` by `ERH.target5_ramifiedPrimes_unit`
  (`New/Congruences/LocalLoss/Basic.lean`), using `P.abelianConductor_dvd_q₀` and
  `exists_fixing_of_fixing_inf_cycloField`. Using `q = P.q₁ s * P.d` adds `1` only at `ℓ = P.d`,
  handling `k = ℚ` (`√(-P.d) ∈ P.E s ⊆ ℚ(μ_{q₁ d})`) and `[k : ℚ] > 1` uniformly; on the Stage 2
  intrinsic host `F = k(√-δ)` (`ERH-DESIGN.md` §2.1), `q = P.q₁ s` suffices for `[k : ℚ] > 1`
  because `F ∩ ℚ^ab = k ∩ ℚ^ab ⊆ ℚ(μ_{q₁})`.
* **Consumer status:** `New/Congruences/FirstOrder/DenominatorBound.lean`
  (`exists_isUnit_cyclotomicChar_pow_sub_one` and `exists_cyclotomicChar_pow_sub_one_dvd`) now
  directly consumes `ERH.target5_ramifiedPrimes_unit` on `Main`'s proof path to supply a single
  simultaneous generator `γ` for every prime `ℓ` with `h = 0` for `ℓ > D.halfGap ^ 2` and
  `h ≤ v_ℓ(D.chosenGroupOrder)` for all `ℓ`; thus no open Target 5 hypothesis is needed on the
  present `Parameters k`. The sharper `h_ℓ` here and the companion R8 pages
  (`target5-intrinsic-character-triangle-erh-5.md` `3b2d2c0a639` and
  `target5-intrinsic-triangle-budget-erh-5.md` `ec88deb3d30`, items 3–4 of `ERH-RESULTS.md` R8)
  become needed only in the deepened fixed-support conductor regime (`h_supp ≥ 4` / `h_supp ≥ 15`
  where `finrank ℚ E, rootDiscr E` or `4 n² + 2 n δ₂ + 3 n + 1` exceed `D.halfGap` / `(r⁸)⁸`). -/
def Target5_ramifiedPrimes_unit (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  ∀ (P : New.Parameters k) (s t : ℕ),
    ∃ γ : Gal(New.Ω / P.E s),
      ∀ (ℓ : ℕ) [New.ThePrime ℓ],
        (New.cyclotomicChar New.Ω ℓ).IsGeneratorModKer γ ∧
        ∀ a ∈ Set.Ioo 0 t,
          (New.cyclotomicChar New.Ω ℓ γ ^ a).val - 1 ∣
            (ℓ : ℤ_[ℓ]) ^ cyclotomicDenomExp (P.q₁ s * P.d) t ℓ

/-- Target 5(c) (`prob:ram`(c), Roadmap §10.5): for every prime `ℓ ∣ d_k`, every
`P : New.Parameters k`, level `s`, nonempty finite rank `n`, and place `w` of `E_k = P.E s` above
`ℓ`, the Galois representations attached to eigenforms on the standard definite unitary group of
maximal (spherical) level at `w` satisfy weak local-global compatibility and crystallinity at `w`
in the sense of [grh, Appendix A] (`New.GaloisRep.SphericalCompat`).

For `k = ℚ`, this holds vacuously (`(NumberField.discr ℚ).natAbs = 1`) and also via
`New.GaloisRep.sphericalCompat_std` (`Lib/GaloisRep/Main/AllRanks.lean:467`) + `instWeilDataE`
(`New/Derivatives/Field/WeilData.lean:288`). Over any totally real `k`, once `[New.WeilData (P.E s)]`
is provided (now proved unconditionally in `New/Derivatives/Field/WeilData.lean`),
`New.GaloisRep.sphericalCompat_std` proves this statement in one line
(`ERH.target5_ramifiedPrimes_crystalline` in `LocalLoss/Basic.lean`). -/
def Target5_ramifiedPrimes_crystalline (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  ∀ (P : New.Parameters k) (s : ℕ) (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ],
    (ℓ : ℤ) ∣ NumberField.discr k →
    ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (w : New.FinPlace (P.E s)),
      (ℓ : NumberField.RingOfIntegers (P.E s)) ∈ w.asIdeal →
      New.GaloisRep.SphericalCompat (ℓ := ℓ) (P.E s) n (Fintype.card n) w

/-- Target 5 (`prob:ram`, Roadmap §10.5): the three properties at primes ramified in `k`
(`_sign`, `_unit` [corrected per `erh-5` `0997b2fcebc` / R8], `_crystalline`). -/
def Target5_ramifiedPrimes (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  Target5_ramifiedPrimes_sign k ∧
  Target5_ramifiedPrimes_unit k ∧
  Target5_ramifiedPrimes_crystalline k

end ERH
