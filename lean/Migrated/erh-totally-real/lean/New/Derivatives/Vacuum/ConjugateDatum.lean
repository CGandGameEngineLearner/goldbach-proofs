import Lib.Weil.DualPair.GaloisLawTo
import New.Derivatives.Vacuum.CubicalSectionDegree
import New.Derivatives.Vacuum.CubicalVacuumMean
import New.Derivatives.Vacuum.FirstMapVacuumBound
import New.Derivatives.Vacuum.IntegralVacuum
import New.Derivatives.Vacuum.IntrinsicWeilObstructions
import New.Derivatives.Vacuum.PhysicalThetaTransport
import New.Reduction.Data.AdmissibleData
import New.Reduction.Lattices.Heights

/-!
# Concrete Conjugate-Datum Replacement Interface (`conjugate-datum-repair.md` §9)

This file defines the single unified, non-vacuous, two-space per-place conjugate-datum interface
`ERH.HasConjugateDatum P s s₀` replacing the refuted single-CM-type single-space predicate
`New.Parameters.HasJetConjugateTranslates` (`lead-c` 2026-11-26 17:48, 17:55, 17:56 UTC; Codex
`tools/crux/codex6/conjugate-datum-repair.md` §9; roadmap §10.12).

It sits strictly upstream of `New.UpperBound.Kernels.JetConjugatesAndBounds`,
`New.OneLift.HeckeValues.CharacterLift`, `New.OneLift.HeckeValues.AlgebraicPartSize`,
`New.UpperBound.Kernels.DefiniteKernelSize`, `New.UpperBound.Size.ArchimedeanSize`, and
`New.Reduction.OneSidedBound`, and does not duplicate the §§2–8 deduction lemmas already landed in
`New.Derivatives.Vacuum.PhysicalThetaTransport`:

* `New.Space.eq_zero_of_jetSeriesPi_eq_zero`: injectivity of per-place `V.jetSeriesPi s` on
  `V.finitePart` for any everywhere-nonzero `s : InfinitePlace E → ℂ`.
* `ERH.HasConjugateDatum P s s₀`: unified two-space, per-place replacement interface carrying:
  1. a finite coefficient field `F ⊆ ℂ` and embedding-indexed log-scale profile `μ_emb` whose mean
     over `F →ₐ[ℚ] ℂ` equals `-log (P.bigOmega s)` (preserving the Arakelov height normalization
     of `conjugate-datum-repair.md` §7 eq. (13));
  2. for every `σ : ℂ ≃+* ℂ`, the actual conjugate CM target `(E', CMType E', WeilData E')` with a
     field isomorphism `φE : P.E s ≃+* E'` (automatically star-preserving by `map_star_CM`),
     norm-equivalent pair `(σ₁, σ')`, and place bijection `e : P.Φ s ≃ InfinitePlace E'` satisfying
     `σ₁ (Φ v x) = Φ (e v) (φE x)` (ZERO `PreservesCMType`, so NOT refuted for `[k : ℚ] ≥ 2`);
  3. unit-lattice-preserving finite-adele transports `(β, β')` (up to unitary `(u, u')`, equal to
     `1` for normalized unit Tate multipliers of eq. (3)) with matrix intertwiners `(φ, φ')`;
  4. on every standard space `V`, a target standard space `V'`, nonzero per-place target scales
     `(t, t')` satisfying the exact scale equality
     `Real.log (‖t (e τ)‖ ^ 2) = μ_emb (σ|_F) τ` (`per-place-dictionary-verification.md` §6 eq. (5),
     serving both upper and lower bounds) and
     `μ_emb (σ|_F) τ ≤ Real.log (‖t' (e τ)‖ * ‖t (e τ)‖)` (serving `AlgebraicPartSize`'s lower bound),
     two-space semilinear `Space.IsJetConjugationToPi` maps `(Λ, Λ')` with `Λ V.vacElem ≠ 0`,
     `Λ' V.vacElem ≠ 0`, and the per-embedding Fock vacuum bound
     `‖Λ (V.ϱ (finVec x) (V.ω (1, g) (P.intVacuum V))) (realVec y)‖ ≤ exp (M_emb (σ|_F) (card n))`
     whose average over `F →ₐ[ℚ] ℂ` satisfies
     `avgOverComplexEmbs F (M_emb · C) ≤ P.constantBound * (P.q₁ s * C + 1) ^ 2` (ZERO sup over
     conjugates; matches `conjugate-datum-repair.md` §§5–6 & `archimedean-weighted-kernel.md`).
* `ERH.HasOneSidedConjugateDatumAt` & `ERH.HasOneSidedConjugateDatum`: one-sided two-`WeilData`
  per-`σ` conjugate-datum input of `ERH.main`, `ERH.dedekindZeta_ne_zero`,
  `ERH.main_of_centralConj`, and `ERH.uniformSign_of_targets` (`two-target-lower-witness.md`,
  `one-sided-conjugate-assembly.md`, `lead-c` 2026-11-26 23:25 UTC). For each `σ`, `σ₁` and
  `σ' = star ∘ σ₁ ∘ star` carry their own independent `WeilData` instances `W₁, W₂` and standard
  spaces `V₁, V₂` on the common typed CM field `(E', CMType E')`, related by
  `D : WeilDataChange W₁ W₂ r` (constructed from actual-class presentations via
  `WeilDataChange.exists_of_actualClass` / `TwoTargets.exists_twoTarget_join_of_actualClass`), with
  the actual one-sided maps `(L₁, L₂)`, the primitive marked-scale relation
  `μ_emb (σ|_F) τ ≤ log (‖t₂ (e τ)‖ * ‖t₁ (e τ)‖)`, and the first-map vacuum bound kept as explicit
  named inputs.
* `ERH.ConjugateDatum.hasConjugateDatumAt_of_oneSided` &
  `ERH.HasOneSidedConjugateDatum.toHasConjugateDatum`: transports ONLY the second map `L₂` onto
  `(W₁, V₁)` via `Space.IsJetConjugationToPi.comp_weilDataChange` (leaving `L₁`, its actual vacuum,
  and `(μ_emb, M_emb)` untouched; targets `ERH.HasConjugateDatumAt` directly, replacing the old
  paired `CMReciprocityInput` / `NativeNormFormDictInput` / `PrescribedVacuumBoundInput` /
  `hasConjugateDatum_of_citedInputs`). Called live by `OneSidedBound` → `ERH.main` → `New.grh`.
* `ERH.ConjugateDatum.hasOneSidedConjugateDatum_rat` & `ERH.ConjugateDatum.hasConjugateDatum_rat`:
  unconditional `k = ℚ` discharge directly from `CMLattice P.d`, `IsThetaProduct`, and
  `Parameters.hasIntegralVacuum_rat` (zero reference to `HasJetConjugateTranslates`). -/

noncomputable section

namespace ERH.ConjugateDatum

open New NumberField InfinitePlace RingOfIntegers Ideal Finset Fintype Complex Real
  MvPolynomial Submodule Space WeilData stdLattice Matrix

/-! ## Per-place injectivity & semilinear extension helper (upstream of `JetConjugatesAndBounds`) -/

section Helpers

/-- Injectivity of per-place `V.jetSeriesPi s` on `V.finitePart` for any everywhere-nonzero
per-place scale `s : InfinitePlace E → ℂ`. -/
lemma _root_.New.Space.eq_zero_of_jetSeriesPi_eq_zero {E : Type} [Field E] [CMType E] [WeilData E]
    {n : Type} [Fintype n] [DecidableEq n] {V : Space E n 1} {f : 𝒮 V} (hf : f ∈ V.finitePart)
    {s : InfinitePlace E → ℂ} (hs : ∀ τ : InfinitePlace E, s τ ≠ 0)
    (h_zero : V.jetSeriesPi s f = 0) : f = 0 := by
  have h1 : V.jetSeries 1 f = 0 := by
    ext α
    have hα : MvPowerSeries.coeff α (V.jetSeriesPi s f) = 0 := by rw [h_zero, map_zero]
    rw [V.jetSeriesPi_eq_rescale_jetSeries_one, MvPowerSeries.coeff_rescale] at hα
    have hprod_ne : (α.prod fun x k ↦ s x.1 ^ k) ≠ 0 :=
      Finsupp.prod_ne_zero_iff.2 fun x _ ↦ pow_ne_zero _ (hs x.1)
    exact (mul_eq_zero.1 hα).resolve_left hprod_ne
  exact eq_zero_of_jetSeries_eq_zero hf one_ne_zero h1

end Helpers

/-! ## Concrete non-vacuous replacement interface (`conjugate-datum-repair.md` §9) -/

section ReplacementContract

/-- **Per-embedding two-space, per-place conjugate-datum contract at a fixed finite field `F` and
log-scale / Fock-bound tables `(μ_emb, M_emb)` (`conjugate-datum-repair.md` §9,
`archimedean-weighted-kernel.md` §§1–6):**
Carries ZERO pointwise period sup (`‖t (e τ)‖ ^ 2 ≤ (P.bigOmega s)⁻¹`) and ZERO pointwise vacuum
sup (`M ≤ P.constantBound * (P.q₁ s * |n| + 1) ^ 2`): both are bounded by the all-extension tables
`μ_emb (σ|_F) τ` and `M_emb (σ|_F) |n|`, whose averages over `F →ₐ[ℚ] ℂ` are controlled in
`ERH.HasConjugateDatum`.

The lower clause `ν_emb (σ|_F) τ ≤ log (‖t' (e τ)‖ * ‖t (e τ)‖)` is stated on a separate table
`ν_emb` with `-log (P.bigOmega s) ≤ avg ν_emb` (`#1791`, `erh-13`/`erh-25`): with one table, the
equality clause and lower clause together force `‖t (e τ)‖ ≤ ‖t' (e τ)‖` for every `σ`, which
fails off `ℚ` (even for class group `ℤ/4`). A supplier may take `ν_emb = μ_emb` when that holds,
or `ν_emb (η) = (μ_emb (η) + μ_emb (c η c)) / 2` in general. -/
def _root_.ERH.HasConjugateDatumAt {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ) (M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ) : Prop :=
  ∃ ν_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ,
    (∀ τ : P.Φ s, -Real.log (P.bigOmega s) ≤ avgOverComplexEmbs F (fun emb ↦ ν_emb emb τ)) ∧
    ∀ σ : ℂ ≃+* ℂ,
    ∃ (E' : Type) (_ : Field E') (_ : CMType E') (_ : WeilData E')
      (φE : P.E s ≃+* E')
      (σ₁ σ' : ℂ ≃+* ℂ) (e : P.Φ s ≃ InfinitePlace E')
      (b b' : 𝔸f E'),
      (∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖) ∧
      (∀ z : ℂ, σ' z = star (σ₁ (star z))) ∧
      (∀ (v : P.Φ s) (x : P.E s), σ₁ (Φ v x) = Φ (e v) (φE x)) ∧
      (∀ z : 𝔸f (P.E s),
        σ₁ (selfDualAddChar (P.E s) z) =
          selfDualAddChar E' (b * star b * adeleMap φE.toRingHom z)) ∧
      (∀ z : 𝔸f (P.E s),
        σ' (selfDualAddChar (P.E s) z) =
          selfDualAddChar E' (b' * star b' * adeleMap φE.toRingHom z)) ∧
      ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
        (V : Space (P.E s) n ε) [V.IsStd],
        ∃ (V' : Space E' n ε) (_ : V'.IsStd)
          (t t' : InfinitePlace E' → ℂ)
          (Λ : 𝒮 V →ₛₗ[(σ₁ : ℂ →+* ℂ)] 𝒮 V')
          (Λ' : 𝒮 V →ₛₗ[(σ' : ℂ →+* ℂ)] 𝒮 V'),
          (∀ w : InfinitePlace E', t w ≠ 0) ∧
          (∀ w : InfinitePlace E', t' w ≠ 0) ∧
          (∀ τ : P.Φ s,
            Real.log (‖t (e τ)‖ ^ 2) =
              μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
          (∀ τ : P.Φ s,
            ν_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ ≤
              Real.log (‖t' (e τ)‖ * ‖t (e τ)‖)) ∧
          Λ V.vacElem ≠ 0 ∧
          Λ' V.vacElem ≠ 0 ∧
          V.IsJetConjugationToPi V' (σ₁ : ℂ →+* ℂ) e s₀ t
            ((AddMonoidHom.mulLeft b).comp (adeleMap φE.toRingHom).toAddMonoidHom) Λ ∧
          V.IsJetConjugationToPi V' (σ' : ℂ →+* ℂ) e s₀ t'
            ((AddMonoidHom.mulLeft b').comp (adeleMap φE.toRingHom).toAddMonoidHom) Λ' ∧
          (P.HasIntegralVacuum →
            ∀ (x : n → 𝔸f (P.E s)) (g : Gf (P.E s) n) (y : InfinitePlace E' × n → ℂ),
              ‖Λ (V.ϱ (finVec x) (V.ω (1, g) (P.intVacuum V))) (realVec y)‖ ≤
                Real.exp (M_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom (Fintype.card n)))

/-- **Concrete two-space, per-place mean-only conjugate-datum interface
(`conjugate-datum-repair.md` §9, `archimedean-weighted-kernel.md` §§1–6,
`lead-c` 2026-11-26 17:48, 20:02, 20:25 UTC):**
ONE general per-place definition replacing the refuted single-CM-type single-space predicate
`New.Parameters.HasJetConjugateTranslates` across all 13 main-path consumer files up through
`ERH.main`, with **ZERO sup-type bounds** over conjugates (both the per-place marked period scales
`μ_emb` and the Fock vacuum bounds `M_emb` are controlled purely in mean over `F →ₐ[ℚ] ℂ`).

Specialises directly (no bridges, no parallel predicates) from the one-sided input
`ERH.HasOneSidedConjugateDatum P s s₀` via `ERH.HasOneSidedConjugateDatum.toHasConjugateDatum`
(and unconditionally at `k = ℚ` via `hasOneSidedConjugateDatum_rat`). -/
def _root_.ERH.HasConjugateDatum {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F)
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ),
    (∀ τ : P.Φ s, avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ) = -Real.log (P.bigOmega s)) ∧
    (∀ C : ℕ, avgOverComplexEmbs F (fun emb ↦ M_emb emb C) ≤
      P.constantBound * (P.q₁ s * C + 1) ^ 2) ∧
    ERH.HasConjugateDatumAt P s s₀ F μ_emb M_emb

/-! ### One-sided two-`WeilData` conjugate datum (`one-sided-conjugate-assembly.md`, PR 1501) -/

/-- **One-sided per-embedding two-`WeilData` conjugate-datum contract at a fixed finite field `F`
and log-scale / Fock-bound tables `(μ_emb, M_emb)`** (`two-target-lower-witness.md`,
`one-sided-conjugate-assembly.md`, `lead-c` 2026-11-26 23:25 UTC):

For each `σ : ℂ ≃+* ℂ`, `σ₁` and `σ' = star ∘ σ₁ ∘ star` land in their own independent `WeilData`
instances `W₁, W₂` and standard spaces `V₁, V₂` on the common typed CM field `(E', CMType E')`,
related by `D : WeilDataChange W₁ W₂ r` (constructed from actual-class presentations via
`WeilDataChange.exists_of_actualClass` / `TwoTargets.exists_twoTarget_join_of_actualClass`) with
norm-unit finite factor `∀ w, Valued.v ((b₂ * star b₂) w) = 1` (automatic for `b₂ = 1`).
The actual one-sided maps `(L₁, L₂)`, the primitive marked-scale relation
`ν_emb (σ|_F) τ ≤ log (‖t₂ (e τ)‖ * ‖t₁ (e τ)‖)` on a lower table `ν_emb` with
`-log (P.bigOmega s) ≤ avg ν_emb` (`#1791`, `erh-13`/`erh-25`), and the first-map vacuum bound stay
explicit named inputs. -/
def _root_.ERH.HasOneSidedConjugateDatumAt {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ) (M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ) : Prop :=
  ∃ ν_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ,
    (∀ τ : P.Φ s, -Real.log (P.bigOmega s) ≤ avgOverComplexEmbs F (fun emb ↦ ν_emb emb τ)) ∧
    ∀ σ : ℂ ≃+* ℂ,
    ∃ (E' : Type) (_ : Field E') (_ : CMType E') (W₁ W₂ : WeilData E'),
      letI := W₁
      ∃ (φE : P.E s ≃+* E') (σ₁ σ' : ℂ ≃+* ℂ)
        (e : P.Φ s ≃ InfinitePlace E') (b₁ b₂ : 𝔸f E')
        (r : E'ˣ) (_ : WeilDataChange W₁ W₂ r),
        (∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖) ∧
        (∀ z : ℂ, σ' z = star (σ₁ (star z))) ∧
        (∀ (v : P.Φ s) (x : P.E s), σ₁ (Φ v x) = Φ (e v) (φE x)) ∧
        (∀ z : 𝔸f (P.E s), σ₁ (selfDualAddChar (P.E s) z) =
          selfDualAddChar E' (b₁ * star b₁ * adeleMap φE.toRingHom z)) ∧
        (∀ z : 𝔸f (P.E s), σ' (selfDualAddChar (P.E s) z) =
          @stdLattice.selfDualAddChar E' _ _ W₂
            (b₂ * star b₂ * adeleMap φE.toRingHom z)) ∧
        (∀ w : FinPlace E', Valued.v ((b₂ * star b₂) w) = 1) ∧
        ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
          (V : Space (P.E s) n ε) [V.IsStd],
          ∃ (V₁ V₂ : Space E' n ε) (_ : V₁.IsStd) (_ : V₂.IsStd)
            (t₁ t₂ : InfinitePlace E' → ℂ)
            (L₁ : 𝒮 V →ₛₗ[(σ₁ : ℂ →+* ℂ)] 𝒮 V₁)
            (L₂ : 𝒮 V →ₛₗ[(σ' : ℂ →+* ℂ)] @𝒮 E' _ _ W₂ n _ _ ε V₂),
            (∀ τ, t₁ τ ≠ 0) ∧ (∀ τ, t₂ τ ≠ 0) ∧
            (∀ τ : P.Φ s, Real.log (‖t₁ (e τ)‖ ^ 2) =
              μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
            (∀ τ : P.Φ s, ν_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ ≤
              Real.log (‖t₂ (e τ)‖ * ‖t₁ (e τ)‖)) ∧
            L₁ V.vacElem ≠ 0 ∧ L₂ V.vacElem ≠ 0 ∧
            V.IsJetConjugationToPi V₁ (σ₁ : ℂ →+* ℂ) e s₀ t₁
              ((AddMonoidHom.mulLeft b₁).comp (adeleMap φE.toRingHom).toAddMonoidHom) L₁ ∧
            @Space.IsJetConjugationToPi (P.E s) E' _ _ _ _ _ W₂ n _ _ ε V V₂
              (σ' : ℂ →+* ℂ) e s₀ t₂
              ((AddMonoidHom.mulLeft b₂).comp (adeleMap φE.toRingHom).toAddMonoidHom) L₂ ∧
            (P.HasIntegralVacuum →
              ∀ (x : n → 𝔸f (P.E s)) (g : Gf (P.E s) n)
                (y : InfinitePlace E' × n → ℂ),
              ‖L₁ (V.ϱ (finVec x) (V.ω (1, g) (P.intVacuum V))) (realVec y)‖ ≤
                Real.exp (M_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom
                  (Fintype.card n)))

/-- **One-sided conjugate-datum input of `ERH.main`** (`two-target-lower-witness.md`,
`one-sided-conjugate-assembly.md`, `lead-c` 2026-11-26 23:25 UTC): wraps
`ERH.HasOneSidedConjugateDatumAt` with the mean-only embedding tables `(μ_emb, M_emb)` over a
finite number field `F ⊆ ℂ`. Specialises unconditionally to `k = ℚ` via
`hasOneSidedConjugateDatum_rat`. -/
def _root_.ERH.HasOneSidedConjugateDatum {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F)
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ),
    (∀ τ : P.Φ s, avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ) = -Real.log (P.bigOmega s)) ∧
    (∀ C : ℕ, avgOverComplexEmbs F (fun emb ↦ M_emb emb C) ≤
      P.constantBound * (P.q₁ s * C + 1) ^ 2) ∧
    ERH.HasOneSidedConjugateDatumAt P s s₀ F μ_emb M_emb

/-- **One-sided conjugate-datum assembly (`one-sided-conjugate-assembly.md`, PR 1501):**
The two independently presented conjugate maps can be paired in the first target `(W₁, V₁)` via
`Space.IsJetConjugationToPi.comp_weilDataChange`. The first map `L₁`, its actual vacuum, and its
upper-bound tables `(μ_emb, M_emb)` are completely unchanged; targets `ERH.HasConjugateDatumAt`
directly (superseding the old paired `CMReciprocityInput` / `hasConjugateDatum_of_citedInputs`). -/
theorem hasConjugateDatumAt_of_oneSided
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ}
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    {M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ}
    (h_one : ERH.HasOneSidedConjugateDatumAt P s s₀ F μ_emb M_emb) :
    ERH.HasConjugateDatumAt P s s₀ F μ_emb M_emb := by
  obtain ⟨ν_emb, hν_avg, h_one⟩ := h_one
  refine ⟨ν_emb, hν_avg, fun σ ↦ ?_⟩
  obtain ⟨E', hField, hCM, W₁, W₂, h⟩ := h_one σ
  let : Field E' := hField
  let : CMType E' := hCM
  let : WeilData E' := W₁
  obtain ⟨φE, σ₁, σ', e, b₁, b₂, r, D, hσ₁, hσ', hφ, hsd₁, hsd₂, hb₂, hV⟩ := h
  have hbb : (D.u.val * b₂) * star (D.u.val * b₂) = b₂ * star b₂ := by
    have hu : D.u.val * star D.u.val = 1 := (Unitary.mem_iff.1 D.u.2).2
    rw [star_mul']
    calc D.u.val * b₂ * (star D.u.val * star b₂)
        = (D.u.val * star D.u.val) * (b₂ * star b₂) := by ring
      _ = b₂ * star b₂ := by rw [hu, one_mul]
  have hsd₂' (z : 𝔸f (P.E s)) : σ' (selfDualAddChar (P.E s) z) =
      selfDualAddChar E' ((D.u.val * b₂) * star (D.u.val * b₂) *
        adeleMap φE.toRingHom z) := by
    rw [hbb, D.selfDualAddChar_eq]
    exact hsd₂ z
  refine ⟨E', hField, hCM, W₁, φE, σ₁, σ', e, b₁, D.u.val * b₂,
    hσ₁, hσ', hφ, hsd₁, hsd₂', fun {n _ _ ε} V hstd ↦ ?_⟩
  obtain ⟨V₁, V₂, hstd₁, hstd₂, t₁, t₂, L₁, L₂, ht₁, ht₂, hμ, hμ', hv₁, hv₂,
    hj₁, hj₂, hbound⟩ := hV V
  obtain ⟨c, -, hn, hne, hv, -, hj⟩ :=
    Space.IsJetConjugationToPi.comp_weilDataChange (V₁ := V₁) D hj₂ hb₂
  refine ⟨V₁, hstd₁, t₁, (fun τ ↦ D.phase τ * t₂ τ), L₁,
    (c • D.modelMap V₁ V₂).toLinearMap ∘ₛₗ L₂,
    ht₁, (fun τ ↦ hne τ (ht₂ τ)), hμ, ?_, hv₁, hv hv₂, hj₁, hj, hbound⟩
  intro τ
  simpa only [hn] using hμ' τ

/-- Direct assembly from `ERH.HasOneSidedConjugateDatum` to `ERH.HasConjugateDatum`, preserving
the coefficient field `F` and both mean tables `(μ_emb, M_emb)` identically. -/
theorem _root_.ERH.HasOneSidedConjugateDatum.toHasConjugateDatum
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ}
    (h_one : ERH.HasOneSidedConjugateDatum P s s₀) :
    ERH.HasConjugateDatum P s s₀ :=
  let ⟨F, hF, μ_emb, M_emb, hμ, hM, h_at⟩ := h_one
  ⟨F, hF, μ_emb, M_emb, hμ, hM, hasConjugateDatumAt_of_oneSided h_at⟩

open scoped Classical in
/-- **Unified `HeckeThetaFold.{YuanZhangAveraged, YuanZhangMarked}` marked-height identity:**
for every totally real `k`, `P : Parameters k`, `s : ℕ`, and pointed bottom CM type `(Φ, τ)`,
`2 * h_mark Φ τ + Real.log (NumberField.rootDiscr (P.E s) / NumberField.rootDiscr P.F) = -Real.log (P.bigOmega s)`. -/
theorem two_mul_bottomMarkedHeight_add_log_rootDiscr_div_eq_neg_log_bigOmega
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ)
    {h_tot : P.BottomCMType → ℝ} {h_mark : ∀ Φ : P.BottomCMType, Φ.1 → ℝ}
    (hAvg : ERH.YuanZhangAveraged P h_tot)
    (hMark : ERH.YuanZhangMarked P h_tot h_mark)
    (Φ : P.BottomCMType) (τ : Φ.1) :
    2 * h_mark Φ τ + Real.log (NumberField.rootDiscr (P.E s) / NumberField.rootDiscr P.F) =
      -Real.log (P.bigOmega s) := by
  let h_E : ℝ := h_mark Φ τ +
    Real.log (NumberField.rootDiscr (P.E s) / NumberField.rootDiscr P.F) / 2
  have hshift : 2 * h_E - 2 * h_mark Φ τ =
      Real.log (NumberField.rootDiscr (P.E s) / NumberField.rootDiscr P.F) := by
    dsimp only [h_E]; ring
  have hres := (ERH.stageMarkedHeight_eq_neg_log_bigOmega P s hAvg hMark Φ τ hshift).1
  linarith [show 2 * h_E = 2 * h_mark Φ τ +
    Real.log (NumberField.rootDiscr (P.E s) / NumberField.rootDiscr P.F) by dsimp only [h_E]; ring]

/-- **Yuan–Zhang marked-height discharge of the `μ_emb` mean clause in
`ERH.HasOneSidedConjugateDatum`** on the ONE canonical packaging
`(ERH.YuanZhangAveraged, ERH.YuanZhangMarked)` (`HeckeThetaFold.lean:5255,5267`). -/
theorem hasOneSidedConjugateDatum_of_yuanZhang
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ}
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ)
    {h_tot : P.BottomCMType → ℝ} {h_mark : ∀ Φ : P.BottomCMType, Φ.1 → ℝ}
    (hAvg : ERH.YuanZhangAveraged P h_tot)
    (hMark : ERH.YuanZhangMarked P h_tot h_mark)
    (Φ_bot : P.BottomCMType) (τ_bot : Φ_bot.1)
    (hμ_mark : ∀ τ : P.Φ s,
      avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ) =
        2 * h_mark Φ_bot τ_bot + Real.log (NumberField.rootDiscr (P.E s) / NumberField.rootDiscr P.F))
    (hM_avg : ∀ C : ℕ, avgOverComplexEmbs F (fun emb ↦ M_emb emb C) ≤
      P.constantBound * (P.q₁ s * C + 1) ^ 2)
    (h_at : ERH.HasOneSidedConjugateDatumAt P s s₀ F μ_emb M_emb) :
    ERH.HasOneSidedConjugateDatum P s s₀ := by
  refine ⟨F, inferInstance, μ_emb, M_emb, fun τ ↦ ?_, hM_avg, h_at⟩
  rw [hμ_mark τ, two_mul_bottomMarkedHeight_add_log_rootDiscr_div_eq_neg_log_bigOmega P s
    hAvg hMark Φ_bot τ_bot]

/-- **Unconditional two-target `b_σ = 1` actual-class `WeilData` join for
`(σ₁, σ' = star ∘ σ₁ ∘ star)`** (`two-target-lower-witness.md` §§2–3, `lower-supplier-joins.md`
§§1–2, `one-sided-conjugate-assembly.md`, GoldbachResearch PR 1501):
Combines `ERH.PhysicalTransport.exists_actualClass_base_reciprocity_of_cyclotomic` (unconditionally
constructing the base-field reciprocity pair `(π₀, b₀)` on `P.F` via cyclotomic finite-adele units,
quadratic Gauss-sum sign reciprocity, global-to-local Artin reciprocity, and
`CMSplittingCharacters.exists_sign_eq_principalIdele_mul_adeleNorm`),
`ERH.IntrinsicWeil.exists_explicit_stageUniform_actualClass_weilData_conjBy_of_baseField`, and
`New.WeilDataChange.exists_of_actualClass_subfield` to produce the exact arithmetic input
`(W₁, W₂, r, D)` of `ERH.HasOneSidedConjugateDatumAt` / `hasConjugateDatumAt_of_oneSided` with ZERO
base-field or stage-`s` hypotheses for every totally real `k`, `P : Parameters k`, `s : ℕ`, and
`σ₁ : ℂ ≃+* ℂ`. -/
theorem exists_actualClass_twoWeilData_join
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (σ₁ : ℂ ≃+* ℂ) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding
    ∃ (W₁ W₂ : WeilData E') (r : E'ˣ),
      Nonempty (WeilDataChange W₁ W₂ r) ∧
      (∀ z : 𝔸f (P.E s),
        σ₁ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W₁ z) ∧
      (∀ z : 𝔸f (P.E s),
        (starRingAut * σ₁ * starRingAut : ℂ ≃+* ℂ) (stdLattice.selfDualAddChar (P.E s) z) =
          @stdLattice.selfDualAddChar E' _ _ W₂ z) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        σ₁ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W₁ _ x) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        (starRingAut * σ₁ * starRingAut : ℂ ≃+* ℂ) (stdLattice.semichar (E := P.E s) x) =
          @stdLattice.semichar E' n _ _ W₂ _ x) ∧
      (∀ w : InfinitePlace E',
        ERH.VacuumDescent.uniformGaussianRate P ≤ Real.pi * (Φ w (@WeilData.j E' _ _ W₁)).im) := by
  obtain ⟨π₀, b₀, hnorm₀, him₀⟩ :=
    ERH.PhysicalTransport.exists_actualClass_base_reciprocity_of_cyclotomic P σ₁
      (ERH.IntrinsicWeil.cyclotomicUnit σ₁) (ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit σ₁ P.F)
  let σ' : ℂ ≃+* ℂ := starRingAut * σ₁ * starRingAut
  let pe' : PlaceEmbedding (P.E s) := (CMType.conjBy σ₁).toPlaceEmbedding
  let e : InfinitePlace (P.E s) ≃ InfinitePlace (P.E s) := placeEquivOfRingEquiv (P.E s) σ₁
  have hσ' : ∀ z : ℂ, σ' z = star (σ₁ (star z)) := fun _ ↦ rfl
  have hcyc' : ERH.IntrinsicWeil.cyclotomicUnit σ' = ERH.IntrinsicWeil.cyclotomicUnit σ₁ :=
    ERH.IntrinsicWeil.cyclotomicUnit_star_conj σ₁
  have hnorm₀' : b₀.val * star b₀.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ').val.val *
        algebraMap P.F (𝔸f P.F) π₀.val := by
    rw [hcyc']
    exact hnorm₀
  have him₀' (φF : P.F →+* ℂ) (hφF : 0 < (φF P.rF).im) :
      0 < (σ' (φF (π₀.val⁻¹ * P.j₀))).im := by
    have h1 : star (φF (π₀.val⁻¹ * P.j₀)) = φF (star (π₀.val⁻¹ * P.j₀)) :=
      (map_star_complex φF _).symm
    have h2 : σ₁ (φF (star (π₀.val⁻¹ * P.j₀))) = star (σ₁ (φF (π₀.val⁻¹ * P.j₀))) := by
      simpa only [RingHom.comp_apply, RingEquiv.coe_toRingHom] using
        map_star_complex ((σ₁ : ℂ →+* ℂ).comp φF) (π₀.val⁻¹ * P.j₀)
    have h_eq : σ' (φF (π₀.val⁻¹ * P.j₀)) = σ₁ (φF (π₀.val⁻¹ * P.j₀)) := by
      rw [hσ', h1, h2, star_star]
    rw [h_eq]
    exact him₀ φF hφF
  obtain ⟨b₁, π₁, W₁, -, -, hπ₁_four, -, hW₁_j, hW₁_α, hf₁, hsd₁, hsemi₁, hrate₁⟩ :=
    ERH.IntrinsicWeil.exists_explicit_stageUniform_actualClass_weilData_conjBy_of_baseField P s σ₁
      pe'.Φ pe'.mk_Φ e (CMType.conjBy_Phi σ₁) hnorm₀ him₀
  obtain ⟨b₂, π₂, W₂, -, -, hπ₂_four, -, hW₂_j, hW₂_α, hf₂, hsd₂, hsemi₂, -⟩ :=
    ERH.IntrinsicWeil.exists_explicit_stageUniform_actualClass_weilData_conjBy_of_baseField P s σ'
      pe'.Φ pe'.mk_Φ e (CMType.conjBy_Phi_star_conj σ₁) hnorm₀' him₀'
  rw [hcyc'] at hf₂
  let E' := WithPlaceEmbedding (P.E s) pe'
  have hj₀ : IsIntegral ℤ (algebraMap P.F (P.E s) P.j₀)⁻¹ := by
    have h_eq : (WeilData.j : P.E s)⁻¹ = 1 - (1 + 1) * ((1 - (WeilData.j : P.E s)⁻¹) / 2) := by ring
    change IsIntegral ℤ (WeilData.j : P.E s)⁻¹
    rw [h_eq]
    exact isIntegral_one.sub ((isIntegral_one.add isIntegral_one).mul WeilData.isIntegral_traceOne)
  obtain ⟨r, hD⟩ := WeilDataChange.exists_of_actualClass_subfield (F := P.F) (E := E')
    (algebraMap P.F (P.E s)) W₁ W₂ (j₀ := algebraMap P.F (P.E s) P.j₀) (π₁ := π₁) (π₂ := π₂)
    (α₀ := P.α s)
    (f₁ := principalIdele (Units.map (algebraMap P.F (P.E s)).toMonoidHom b₁) *
      Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀)
    (f₂ := principalIdele (Units.map (algebraMap P.F (P.E s)).toMonoidHom b₂) *
      Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀)
    (κ := finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ₁).val.val)
    (σ := σ₁) (σ' := σ') hσ' (ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit σ₁ (P.E s)) hj₀
    hW₁_j hW₂_j hW₁_α hW₂_α hf₁ hf₂ hπ₁_four hπ₂_four
  exact ⟨W₁, W₂, r, hD, hsd₁, hsd₂, hsemi₁, hsemi₂, hrate₁⟩

/-- The finite part of a standard space is spanned by the finite translates `ϱ(x) vac` of the
vacuum (`erh-15` `#1786`). -/
lemma finitePart_le_span_rho_finVec_vacElem {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε) :
    V.finitePart ≤ Submodule.span ℂ (Set.range fun x : n → 𝔸f E ↦ V.ϱ (finVec x) V.vacElem) := by
  rw [Space.finitePart]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨z, rfl⟩
  exact Submodule.smul_mem _ (stdLattice.semichar z) (Submodule.subset_span ⟨z, rfl⟩)

/-- **Two-space, per-place semilinear jet conjugation from vacuum translates alone (`erh-15`
`#1786`):** given a finite-part vector `F' ∈ V'.finitePart` whose translates conjugate the jets of
`V.ϱ (finVec x) V.vacElem` at any everywhere-nonzero profile `s₀`, constructs the unique
`σ`-semilinear map `L : 𝒮 V →ₛₗ[σ] 𝒮 V'` with `V.IsJetConjugationToPi V' σ e s₀ t β L` and
automatic nonvanishing `L V.vacElem ≠ 0`. -/
theorem exists_isJetConjugationToPi_of_vacuum_translates
    {E E' n : Type} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E'] [Fintype n] [DecidableEq n]
    (V : Space E n 1) (V' : Space E' n 1)
    {σ : ℂ ≃+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} (hs₀ : ∀ τ : InfinitePlace E, s₀ τ ≠ 0)
    {t : InfinitePlace E' → ℂ} (ht : ∀ w : InfinitePlace E', t w ≠ 0)
    {β : 𝔸f E →+ 𝔸f E'}
    (h_semi : ∀ {x : n → 𝔸f E}, x ∈ stdLattice E n →
      σ (stdLattice.semichar x) = stdLattice.semichar (β ∘ x))
    (h_cocycle : ∀ x y : n → 𝔸f E,
      σ (stdLattice.selfDualAddChar E (stdLattice.half * star y ⬝ᵥ x)) =
        stdLattice.selfDualAddChar E' (stdLattice.half * star (β ∘ y) ⬝ᵥ (β ∘ x)))
    {F' : 𝒮 V'} (hF' : F' ∈ V'.finitePart)
    (hJ : ∀ x : n → 𝔸f E, Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t
      (V.ϱ (finVec x) V.vacElem) (V'.ϱ (finVec (β ∘ x)) F')) :
    ∃ L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V',
      V.IsJetConjugationToPi V' (σ : ℂ →+* ℂ) e s₀ t β L ∧ L V.vacElem ≠ 0 := by
  obtain ⟨L, hL, -⟩ := ERH.PhysicalTransport.exists_isJetConjugationToPi_of_translates V V' ht
    h_semi h_cocycle (finitePart_le_span_rho_finVec_vacElem V) hF' hJ
  refine ⟨L, hL, fun h0 ↦ ?_⟩
  have h_series : V.jetSeriesPi s₀ V.vacElem = 0 := by
    have h_eq := hL.isJetConjugate V.vacElem Space.vacElem_mem_finitePart
    dsimp only [IsJetConjugateToPi] at h_eq
    rw [h0, map_zero, map_zero] at h_eq
    exact MvPowerSeries.ext fun m ↦
      σ.injective (by simpa using congrArg (MvPowerSeries.coeff m) h_eq)
  have h_v0 : V.vacElem = 0 :=
    V.eq_zero_of_jetSeriesPi_eq_zero Space.vacElem_mem_finitePart hs₀ h_series
  simpa [h_v0] using V.dataInner_vacElem_vacElem

/-- **End-to-end base-field, rank-1 vacuum-translate actual-class assembly into
`ERH.HasOneSidedConjugateDatumAt` (`carbon-30` `35d02a24326`, `carbon-15` `bb4a950809e`,
`erh-15` `#1786`):**
Discharges `E'`, `W₁`, `W₂`, `φE`, `σ'`, `e`, `b₁ = 1`, `b₂ = 1`, `r`, `D : WeilDataChange W₁ W₂ r`,
both `selfDualAddChar` laws, `∀ w, Valued.v ((b₂ * star b₂) w) = 1`, ALL stage-`s` cyclotomic and
norm-transfer identities (via `exists_actualClass_twoWeilData_join`), BOTH semilinear maps
`(L₁₀, L₂₀)` and nonvanishing `Lᵢ₀ vac ≠ 0` (via `exists_isJetConjugationToPi_of_vacuum_translates`),
AND ALL finite ranks `n` (via `ERH.PhysicalTransport.exists_isJetConjugationToPi_of_rankOne_mulLeft`
& `ERH.VacuumDescent.norm_map_smul_vacElem_le_of_torsion_bound`), leaving ONLY base-field reciprocity
`(π₀₁, π₀₂, b₀₁, b₀₂)` on `P.F`, two rank-1 finite-part vectors `(F₁, F₂)` whose translates conjugate
the jets of `vacElem`, and the intrinsic rank-1 torsion-reading bound `h_torsion`. -/
theorem hasOneSidedConjugateDatumAt_of_actualClass
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} (hs₀ : ∀ τ : P.Φ s, s₀ τ ≠ 0)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    {M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ}
    (ν_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (hν_avg : ∀ τ : P.Φ s,
      -Real.log (P.bigOmega s) ≤ avgOverComplexEmbs F (fun emb ↦ ν_emb emb τ))
    (h_torsion : P.HasIntegralVacuum →
      ∀ σ : ℂ ≃+* ℂ, ∃ M₁ : ℝ, 0 ≤ M₁ ∧
        (∀ γ : Unit → P.E s,
          ‖σ (ratShift γ (P.vacuumScale s • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ M₁) ∧
        ∀ C : ℕ, M₁ ^ C *
          Real.exp (((Core.numInfPlaces (P.E s) : ℝ) * C + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) ≤
          Real.exp (M_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom C))
    (h_act : ∀ σ : ℂ ≃+* ℂ,
      ∃ (σ₁ : ℂ ≃+* ℂ),
        (∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖) ∧
        let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding
        let σ' : ℂ ≃+* ℂ := starRingAut * σ₁ * starRingAut
        let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ₁
        ∀ (W₁ W₂ : WeilData E'),
          letI := W₁
          (∀ z : 𝔸f (P.E s),
            σ₁ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W₁ z) →
          (∀ z : 𝔸f (P.E s),
            σ' (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W₂ z) →
          (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
            σ₁ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W₁ _ x) →
          (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
            σ' (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W₂ _ x) →
          (∀ w : InfinitePlace E',
            ERH.VacuumDescent.uniformGaussianRate P ≤ Real.pi * (Φ w (@WeilData.j E' _ _ W₁)).im) →
          ∃ (t₁ t₂ : InfinitePlace E' → ℂ)
            (F₁ : 𝒮 (stdSpace E' Unit))
            (F₂ : @𝒮 E' _ _ W₂ Unit _ _ 1 (stdSpace E' Unit)),
            (∀ τ, t₁ τ ≠ 0) ∧ (∀ τ, t₂ τ ≠ 0) ∧
            (∀ τ : P.Φ s, Real.log (‖t₁ (e τ)‖ ^ 2) =
              μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
            (∀ τ : P.Φ s, ν_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ ≤
              Real.log (‖t₂ (e τ)‖ * ‖t₁ (e τ)‖)) ∧
            F₁ ∈ (stdSpace E' Unit).finitePart ∧
            (letI := W₂; F₂ ∈ (stdSpace E' Unit).finitePart) ∧
            (∀ x : Unit → 𝔸f (P.E s), Space.IsJetConjugateToPi (σ₁ : ℂ →+* ℂ) e s₀ t₁
              ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
              ((stdSpace E' Unit).ϱ (finVec x) F₁)) ∧
            (letI := W₂; ∀ x : Unit → 𝔸f (P.E s), Space.IsJetConjugateToPi (σ' : ℂ →+* ℂ) e s₀ t₂
              ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
              ((stdSpace E' Unit).ϱ (finVec x) F₂))) :
    ERH.HasOneSidedConjugateDatumAt P s s₀ F μ_emb M_emb := by
  refine ⟨ν_emb, hν_avg, fun σ ↦ ?_⟩
  obtain ⟨σ₁, hσ₁, hmaps⟩ := h_act σ
  obtain ⟨W₁, W₂, r, ⟨D⟩, hsd₁, hsd₂, hsemi₁, hsemi₂, hrate₁⟩ :=
    exists_actualClass_twoWeilData_join P s σ₁
  let pe' : PlaceEmbedding (P.E s) := (CMType.conjBy σ₁).toPlaceEmbedding
  let E' := WithPlaceEmbedding (P.E s) pe'
  let φE : P.E s ≃+* E' := RingEquiv.refl (P.E s)
  let σ' : ℂ ≃+* ℂ := starRingAut * σ₁ * starRingAut
  let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ₁
  let β : 𝔸f (P.E s) →+ 𝔸f E' :=
    (AddMonoidHom.mulLeft (1 : 𝔸f E')).comp (adeleMap φE.toRingHom).toAddMonoidHom
  have hβ_id : ∀ z : 𝔸f (P.E s), β z = z := fun z ↦ by
    change (1 : 𝔸f E') * adeleMap φE.toRingHom z = z
    rw [one_mul]
    exact adeleMap_id (K := P.E s) z
  have hβ_comp (x : Unit → 𝔸f (P.E s)) : β ∘ x = x := funext fun i ↦ hβ_id (x i)
  have h_id (z : 𝔸f (P.E s)) :
      (1 : 𝔸f E') * star (1 : 𝔸f E') * adeleMap φE.toRingHom z = z := by
    rw [star_one, mul_one, one_mul]
    exact adeleMap_id (K := P.E s) z
  have hsd₁' (z : 𝔸f (P.E s)) :
      σ₁ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar E' _ _ W₁
          ((1 : 𝔸f E') * star (1 : 𝔸f E') * adeleMap φE.toRingHom z) := by
    rw [h_id z]; exact hsd₁ z
  have hsd₂' (z : 𝔸f (P.E s)) :
      σ' (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar E' _ _ W₂
          ((1 : 𝔸f E') * star (1 : 𝔸f E') * adeleMap φE.toRingHom z) := by
    rw [h_id z]; exact hsd₂ z
  let _ : WeilData E' := W₁
  obtain ⟨t₁, t₂, F₁, F₂, ht₁, ht₂, hμ₁, hμ₂, hF₁, hF₂, hJ₁, hJ₂⟩ :=
    hmaps W₁ W₂ hsd₁ hsd₂ hsemi₁ hsemi₂ hrate₁
  obtain ⟨L₁₀, hj₁₀, hv₁₀⟩ := exists_isJetConjugationToPi_of_vacuum_translates
    (stdSpace (P.E s) Unit) (stdSpace E' Unit) hs₀ ht₁
    (β := β) (fun {x} hx ↦ by rw [hβ_comp]; exact hsemi₁ x hx)
    (fun x y ↦ by rw [hβ_comp, hβ_comp]; exact hsd₁ _)
    hF₁ (fun x ↦ by rw [hβ_comp]; exact hJ₁ x)
  obtain ⟨L₂₀, hj₂₀, hv₂₀⟩ :=
    @exists_isJetConjugationToPi_of_vacuum_translates (P.E s) E' Unit _ _ _ _ _ W₂ _ _
      (stdSpace (P.E s) Unit) (stdSpace E' Unit) σ' e s₀ hs₀ t₂ ht₂ β
      (fun {x} hx ↦ by rw [hβ_comp]; exact hsemi₂ x hx)
      (fun x y ↦ by rw [hβ_comp, hβ_comp]; exact hsd₂ _)
      F₂ hF₂ (fun x ↦ by rw [hβ_comp]; exact hJ₂ x)
  refine ⟨E', inferInstance, inferInstance, W₁, W₂, φE, σ₁, σ', e, 1, 1,
    r, D, hσ₁, fun _ ↦ rfl, fun v x ↦ CMType.conjBy_Phi σ₁ v x,
    hsd₁', hsd₂', fun w ↦ by rw [star_one, mul_one]; exact map_one _,
    fun {n _ _ ε} V hstd ↦ ?_⟩
  obtain rfl : ε = 1 := hstd.signs_eq_one
  obtain ⟨L₁, hj₁, hv₁, -⟩ :=
    ERH.PhysicalTransport.exists_isJetConjugationToPi_of_rankOne_mulLeft
      φE ht₁ (1 : 𝔸f E') hsd₁' hj₁₀ hv₁₀ V (stdSpace E' n)
  obtain ⟨L₂, hj₂, hv₂, -⟩ :=
    @ERH.PhysicalTransport.exists_isJetConjugationToPi_of_rankOne_mulLeft
      (P.E s) E' _ _ _ _ _ W₂ σ' φE e s₀ t₂ ht₂ (1 : 𝔸f E') hsd₂' L₂₀ hj₂₀ hv₂₀
      n _ _ 1 V hstd (stdSpace E' n) inferInstance
  refine ⟨stdSpace E' n, stdSpace E' n, inferInstance, inferInstance, t₁, t₂, L₁, L₂,
    ht₁, ht₂, hμ₁, hμ₂, hv₁, hv₂, hj₁, hj₂, fun h_vac x g y ↦ ?_⟩
  obtain ⟨M₁, hM₁_nn, hM₁_val, hM₁_le⟩ := h_torsion h_vac σ
  exact (ERH.VacuumDescent.norm_map_smul_vacElem_le_of_torsion_bound φE hσ₁ e (1 : (Ô E')ˣ)
    hM₁_nn hM₁_val (ERH.VacuumDescent.uniformGaussianRate_pos P) hrate₁ V (stdSpace E' n)
    hj₁ x g (realVec y)).trans (hM₁_le (Fintype.card n))

open scoped Classical in
/-- **Complete one-call assembly of `ERH.HasOneSidedConjugateDatum P s s₀` from Yuan–Zhang marked
height (`hasOneSidedConjugateDatum_of_yuanZhang` on `(ERH.YuanZhangAveraged, ERH.YuanZhangMarked)`)
+ rank-1 vacuum-translate actual-class transport (`hasOneSidedConjugateDatumAt_of_actualClass`).** -/
theorem hasOneSidedConjugateDatum_of_actualClass_and_yuanZhang
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} (hs₀ : ∀ τ : P.Φ s, s₀ τ ≠ 0)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ)
    {h_tot : P.BottomCMType → ℝ} {h_mark : ∀ Φ : P.BottomCMType, Φ.1 → ℝ}
    (hAvg : ERH.YuanZhangAveraged P h_tot)
    (hMark : ERH.YuanZhangMarked P h_tot h_mark)
    (Φ_bot : P.BottomCMType) (τ_bot : Φ_bot.1)
    (hμ_mark : ∀ τ : P.Φ s,
      avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ) =
        2 * h_mark Φ_bot τ_bot + Real.log (NumberField.rootDiscr (P.E s) / NumberField.rootDiscr P.F))
    (ν_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (hν_avg : ∀ τ : P.Φ s,
      -Real.log (P.bigOmega s) ≤ avgOverComplexEmbs F (fun emb ↦ ν_emb emb τ))
    (hM_avg : ∀ C : ℕ, avgOverComplexEmbs F (fun emb ↦ M_emb emb C) ≤
      P.constantBound * (P.q₁ s * C + 1) ^ 2)
    (h_torsion : P.HasIntegralVacuum →
      ∀ σ : ℂ ≃+* ℂ, ∃ M₁ : ℝ, 0 ≤ M₁ ∧
        (∀ γ : Unit → P.E s,
          ‖σ (ratShift γ (P.vacuumScale s • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ M₁) ∧
        ∀ C : ℕ, M₁ ^ C *
          Real.exp (((Core.numInfPlaces (P.E s) : ℝ) * C + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) ≤
          Real.exp (M_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom C))
    (h_act : ∀ σ : ℂ ≃+* ℂ,
      ∃ (σ₁ : ℂ ≃+* ℂ),
        (∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖) ∧
        let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding
        let σ' : ℂ ≃+* ℂ := starRingAut * σ₁ * starRingAut
        let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ₁
        ∀ (W₁ W₂ : WeilData E'),
          letI := W₁
          (∀ z : 𝔸f (P.E s),
            σ₁ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W₁ z) →
          (∀ z : 𝔸f (P.E s),
            σ' (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W₂ z) →
          (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
            σ₁ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W₁ _ x) →
          (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
            σ' (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W₂ _ x) →
          (∀ w : InfinitePlace E',
            ERH.VacuumDescent.uniformGaussianRate P ≤ Real.pi * (Φ w (@WeilData.j E' _ _ W₁)).im) →
          ∃ (t₁ t₂ : InfinitePlace E' → ℂ)
            (F₁ : 𝒮 (stdSpace E' Unit))
            (F₂ : @𝒮 E' _ _ W₂ Unit _ _ 1 (stdSpace E' Unit)),
            (∀ τ, t₁ τ ≠ 0) ∧ (∀ τ, t₂ τ ≠ 0) ∧
            (∀ τ : P.Φ s, Real.log (‖t₁ (e τ)‖ ^ 2) =
              μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
            (∀ τ : P.Φ s, ν_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ ≤
              Real.log (‖t₂ (e τ)‖ * ‖t₁ (e τ)‖)) ∧
            F₁ ∈ (stdSpace E' Unit).finitePart ∧
            (letI := W₂; F₂ ∈ (stdSpace E' Unit).finitePart) ∧
            (∀ x : Unit → 𝔸f (P.E s), Space.IsJetConjugateToPi (σ₁ : ℂ →+* ℂ) e s₀ t₁
              ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
              ((stdSpace E' Unit).ϱ (finVec x) F₁)) ∧
            (letI := W₂; ∀ x : Unit → 𝔸f (P.E s), Space.IsJetConjugateToPi (σ' : ℂ →+* ℂ) e s₀ t₂
              ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
              ((stdSpace E' Unit).ϱ (finVec x) F₂))) :
    ERH.HasOneSidedConjugateDatum P s s₀ :=
  hasOneSidedConjugateDatum_of_yuanZhang F μ_emb M_emb hAvg hMark Φ_bot τ_bot hμ_mark hM_avg
    (hasOneSidedConjugateDatumAt_of_actualClass hs₀ ν_emb hν_avg h_torsion h_act)

/-! ### Discharging `hI_half`, `hM_avg`, `hν_avg`, and unit invariance of `hμ_mark` (`02:55 UTC` row) -/

/-- **Primitive-tangent unit-ratio invariance of `hμ_mark` (`c_cont = 0`):**
Multiplying any conjugated marked scale by a finite-place algebraic unit `u : F`
(`∀ p [PadicPlace p], ‖ιₚ (u : ℂ)‖ = 1`, e.g. the ratio of any two primitive quotient-dual marked
tangents) leaves `avgOverComplexEmbs F` of `log (‖·‖ ^ 2)` unchanged by the product formula
`New.sum_log_norm_eq_zero_of_forall_padicPlace_norm_eq_one`. -/
theorem avgOverComplexEmbs_log_sq_mul_unit_eq
    {F : IntermediateField ℚ ℂ} [NumberField F] (μ : (F →ₐ[ℚ] ℂ) → ℝ) (u : F)
    (hu : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (u : ℂ)‖ = 1) :
    avgOverComplexEmbs F (fun emb ↦ μ emb + Real.log (‖emb u‖ ^ 2)) =
      avgOverComplexEmbs F μ := by
  have hsum : ∑ emb : F →ₐ[ℚ] ℂ, Real.log ‖emb u‖ = 0 :=
    New.sum_log_norm_eq_zero_of_forall_padicPlace_norm_eq_one hu
  have hlog : avgOverComplexEmbs F (fun emb ↦ Real.log (‖emb u‖ ^ 2)) = 0 := by
    have hfun : (fun emb : F →ₐ[ℚ] ℂ ↦ Real.log (‖emb u‖ ^ 2)) =
        fun emb ↦ (2 : ℝ) * Real.log ‖emb u‖ := by
      ext emb
      rw [Real.log_pow, Nat.cast_ofNat]
    rw [hfun, New.avgOverComplexEmbs_const_mul, New.avgOverComplexEmbs, hsum, zero_div, mul_zero]
  change avgOverComplexEmbs F (μ + fun emb ↦ Real.log (‖emb u‖ ^ 2)) = avgOverComplexEmbs F μ
  rw [New.avgOverComplexEmbs_add F μ (fun emb ↦ Real.log (‖emb u‖ ^ 2)), hlog, add_zero]

/-- **Complex-conjugation invariance of `avgOverComplexEmbs F`:**
Post-composing embeddings `F →ₐ[ℚ] ℂ` by complex conjugation `starRingAut` is an involution on
`F →ₐ[ℚ] ℂ`, hence preserves `avgOverComplexEmbs F` identically. -/
theorem avgOverComplexEmbs_comp_starRingAut_eq
    {F : IntermediateField ℚ ℂ} [NumberField F] (f : (F →ₐ[ℚ] ℂ) → ℝ) :
    avgOverComplexEmbs F
        (fun emb ↦ f (starRingAut.toRingHom.comp emb.toRingHom).toRatAlgHom) =
      avgOverComplexEmbs F f := by
  let e : (F →ₐ[ℚ] ℂ) ≃ (F →ₐ[ℚ] ℂ) :=
    { toFun := fun emb ↦ (starRingAut.toRingHom.comp emb.toRingHom).toRatAlgHom
      invFun := fun emb ↦ (starRingAut.toRingHom.comp emb.toRingHom).toRatAlgHom
      left_inv := fun emb ↦ AlgHom.ext fun x ↦ by simp
      right_inv := fun emb ↦ AlgHom.ext fun x ↦ by simp }
  simp only [New.avgOverComplexEmbs]
  congr 1
  exact Equiv.sum_comp e f

/-- **Automatic discharge of `hν_avg` for the conjugate-symmetrized lower table (`#1791`):**
For `ν emb := (μ emb + μ (starRingAut ∘ emb)) / 2`, `avgOverComplexEmbs F ν = avgOverComplexEmbs F μ`. -/
theorem avgOverComplexEmbs_symmConj_eq
    {F : IntermediateField ℚ ℂ} [NumberField F] (μ : (F →ₐ[ℚ] ℂ) → ℝ) :
    avgOverComplexEmbs F
        (fun emb ↦ (μ emb + μ (starRingAut.toRingHom.comp emb.toRingHom).toRatAlgHom) / 2) =
      avgOverComplexEmbs F μ := by
  have hfun : (fun emb : F →ₐ[ℚ] ℂ ↦
        (μ emb + μ (starRingAut.toRingHom.comp emb.toRingHom).toRatAlgHom) / 2) =
      fun emb ↦ (2 : ℝ)⁻¹ *
        (μ + fun emb : F →ₐ[ℚ] ℂ ↦ μ (starRingAut.toRingHom.comp emb.toRingHom).toRatAlgHom) emb := by
    ext emb; simp only [Pi.add_apply]; ring
  rw [hfun, New.avgOverComplexEmbs_const_mul, New.avgOverComplexEmbs_add,
    avgOverComplexEmbs_comp_starRingAut_eq]
  ring

/-- **Canonical conservative vacuum-allowance table `M_emb`:**
Given a linear-mean log-height function `v_tot : (F →ₐ[ℚ] ℂ) → ℝ` at stage `s`, defines the exact
embedding-indexed table matching `ERH.VacuumDescent.avgOverComplexEmbs_conservative_vacuum_le_allowance`
and `norm_map_smul_vacElem_le_of_torsion_bound`. -/
noncomputable def conservativeVacuumTable
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {F : IntermediateField ℚ ℂ}
    (v_tot : (F →ₐ[ℚ] ℂ) → ℝ) (emb : F →ₐ[ℚ] ℂ) (C : ℕ) : ℝ :=
  (C : ℝ) * v_tot emb +
    (2 * (Core.numInfPlaces (P.E s) : ℝ) * (C : ℝ) + (C : ℝ) / 2 + 1 / 2) *
      Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))

/-- **Discharge of `hM_avg` for all ranks `C : ℕ` (including `C = 0`) from a linear embedding-mean
bound `avgOverComplexEmbs F v_tot ≤ C_lin * numInfPlaces (P.E s)` above the stage threshold.** -/
theorem avgOverComplexEmbs_conservativeVacuumTable_le_allowance
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {F : IntermediateField ℚ ℂ} [NumberField F]
    {v_tot : (F →ₐ[ℚ] ℂ) → ℝ} {C_lin : ℝ} (hClin_nn : 0 ≤ C_lin)
    (hv_avg : avgOverComplexEmbs F v_tot ≤ C_lin * (Core.numInfPlaces (P.E s) : ℝ))
    (h_stage :
      let Γ_u : ℝ := Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))
      ((Module.finrank ℚ k : ℝ) * (C_lin + 2 * Γ_u) + Γ_u) / 64 ≤ (P.q₁ s : ℝ))
    (C : ℕ) :
    avgOverComplexEmbs F (fun emb ↦ conservativeVacuumTable P s v_tot emb C) ≤
      P.constantBound * (P.q₁ s * C + 1) ^ 2 := by
  have h64 : (64 : ℝ) ≤ P.constantBound := by
    have hd : (64 : ℝ) < P.d := mod_cast P.sixty_four_lt_d
    have h_sum : 0 ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ,
        |Real.log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith [P.baseAndCyclotomic_le_constantBound, P.q₀.cast_nonneg (α := ℝ),
      (Module.finrank ℚ k).cast_nonneg (α := ℝ), (NumberField.discr k).natAbs.cast_nonneg (α := ℝ),
      (minkowskiNormBound k).cast_nonneg (α := ℝ), gainScalarConst_nonneg k]
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · have h_fun : (fun emb : F →ₐ[ℚ] ℂ ↦ conservativeVacuumTable P s v_tot emb 0) =
        fun _ ↦ (1 / 2 : ℝ) *
          Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4))) := by
      ext emb; simp [conservativeVacuumTable]
    rw [h_fun, New.avgOverComplexEmbs_const]
    have hΓ_le := P.gaussianConst_le_constantBound
    have hΓ_nn : 0 ≤ Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4))) := by
      have hsub : 0 < 1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4) :=
        sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith [ERH.VacuumDescent.uniformGaussianRate_pos P]))
      exact Real.log_nonneg ((one_le_div hsub).2 (sub_lt_self 1 (Real.exp_pos _)).le)
    simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, mul_one]
    linarith
  · exact (ERH.VacuumDescent.avgOverComplexEmbs_conservative_vacuum_le_allowance P s F v_tot
      hClin_nn hv_avg C hC).2 h64 h_stage

/-- **Unconditional eventual stage threshold for `hM_avg`:**
Since `2 ^ (s + 1) ∣ P.q₁ s` (`P.two_pow_dvd_q₁`), for any `C_lin : ℝ` there exists `s₀ : ℕ`
such that `((Module.finrank ℚ k : ℝ) * (C_lin + 2 * Γ_u) + Γ_u) / 64 ≤ P.q₁ s` for ALL `s ≥ s₀`. -/
theorem exists_stage_conservativeVacuumTable_le_allowance
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (C_lin : ℝ) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      let Γ_u : ℝ := Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))
      ((Module.finrank ℚ k : ℝ) * (C_lin + 2 * Γ_u) + Γ_u) / 64 ≤ (P.q₁ s : ℝ) := by
  let Γ_u : ℝ := Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))
  obtain ⟨s₀, hs₀⟩ := exists_nat_gt (((Module.finrank ℚ k : ℝ) * (C_lin + 2 * Γ_u) + Γ_u) / 64)
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have h2_le : 2 ^ (s + 1) ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos (P.q₁ s)) P.two_pow_dvd_q₁
  have hs_lt : s < 2 ^ (s + 1) := (Nat.lt_succ_self s).trans (Nat.lt_two_pow_self)
  have hcast : (s₀ : ℝ) ≤ (P.q₁ s : ℝ) := by
    exact_mod_cast hs.trans (hs_lt.le.trans h2_le)
  exact hs₀.le.trans hcast

/-- **Eventual `hM_avg` directly from `CubicalVacuumMean.cubicalEmbeddingMean_le_of_yuanZhang`:**
Given the averaged Colmez formula `Y : ERH.YuanZhangAveraged P h`, the Bost–Moret-Bailly
`keyFormula`, and the `stableProduct` height identity on a coefficient field `L ↪ K ⊆ ℂ`, supplies
a stage threshold `s₀(P)` from which `conservativeVacuumTable` meets `hM_avg` for ALL ranks `C : ℕ`
with `C_lin = max (cubicalColmezSlope P) 0` (ZERO separate `C_lin` or `h_stage` hypothesis). -/
theorem eventually_avgOverComplexEmbs_conservativeVacuumTable_le_allowance_of_cubicalMean
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) {h : P.BottomCMType → ℝ} (Y : ERH.YuanZhangAveraged P h)
    (L : ℕ → Type) [∀ s, Field (L s)] [∀ s, NumberField (L s)]
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (ι : ∀ s, L s →ₐ[ℚ] F s)
    (height : ∀ s, InfinitePlace (L s) → ℝ) (stageHeight : ℕ → ℝ)
    (types : ∀ s, Fin (Module.finrank P.F (P.E s)) → P.BottomCMType)
    (stableProduct : ∀ s, ∃ m : ℕ, 0 < m ∧
      (m : ℝ) * stageHeight s = ∑ i, (m : ℝ) * h (types s i))
    (keyFormula : ∀ s, (∑ w : InfinitePlace (L s), (w.mult : ℝ) * height s w) /
      Module.finrank ℚ (L s) ≤ stageHeight s / 2 +
        (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ C : ℕ,
      avgOverComplexEmbs (F s) (fun emb ↦ conservativeVacuumTable P s
          (fun η : F s →ₐ[ℚ] ℂ ↦ height s (InfinitePlace.mk (η.comp (ι s)).toRingHom)) emb C) ≤
        P.constantBound * (P.q₁ s * C + 1) ^ 2 := by
  let C_lin : ℝ := max (ERH.VacuumDescent.cubicalColmezSlope P) 0
  obtain ⟨s₀, hs₀⟩ := exists_stage_conservativeVacuumTable_le_allowance P C_lin
  refine ⟨s₀, fun s hs C ↦ ?_⟩
  have hv_raw := ERH.VacuumDescent.cubicalEmbeddingMean_le_of_yuanZhang P s Y (ι s) (height s)
    (types s) (stableProduct s) (keyFormula s)
  have hv_avg : avgOverComplexEmbs (F s)
      (fun η : F s →ₐ[ℚ] ℂ ↦ height s (InfinitePlace.mk (η.comp (ι s)).toRingHom)) ≤
      C_lin * (Core.numInfPlaces (P.E s) : ℝ) := by
    rw [New.avgOverComplexEmbs_eq_of]
    exact hv_raw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  exact avgOverComplexEmbs_conservativeVacuumTable_le_allowance P s (le_max_right _ _) hv_avg
    (hs₀ s hs) C

/-- **Algebraic reduction of `h_torsion` onto `conservativeVacuumTable`:**
Any pointwise bound `‖σ (ratShift γ (P.vacuumScale s • vacElem) 0)‖ ≤ exp (v_tot (σ|_F) + (numInfPlaces + 1/2) * Γ_u)`
automatically satisfies the full rank-`C` `h_torsion` hypothesis of
`hasOneSidedConjugateDatum_of_actualClass_and_yuanZhang` for `M_emb := conservativeVacuumTable P s v_tot`. -/
theorem torsionBound_of_conservativeVacuumTable
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {F : IntermediateField ℚ ℂ} [NumberField F]
    (v_tot : (F →ₐ[ℚ] ℂ) → ℝ)
    (h_pt : P.HasIntegralVacuum → ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
      ‖σ (ratShift γ (P.vacuumScale s • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤
        Real.exp (v_tot (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom +
          ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4))))) :
    P.HasIntegralVacuum → ∀ σ : ℂ ≃+* ℂ, ∃ M₁ : ℝ, 0 ≤ M₁ ∧
      (∀ γ : Unit → P.E s,
        ‖σ (ratShift γ (P.vacuumScale s • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ M₁) ∧
      ∀ C : ℕ, M₁ ^ C *
        Real.exp (((Core.numInfPlaces (P.E s) : ℝ) * C + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) ≤
        Real.exp (conservativeVacuumTable P s v_tot
          (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom C) := by
  intro h_vac σ
  let emb : F →ₐ[ℚ] ℂ := (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom
  let Γ_u : ℝ := Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))
  refine ⟨Real.exp (v_tot emb + ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) * Γ_u),
    (Real.exp_pos _).le, fun γ ↦ h_pt h_vac σ γ, fun C ↦ ?_⟩
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 (le_of_eq ?_)
  dsimp only [conservativeVacuumTable, Γ_u]
  ring

open scoped Classical in
/-- **Discharge of `hI_half`, `hM_avg`, and `hν_avg` (for the conjugate-symmetrized lower table)
inside `hasOneSidedConjugateDatum_of_actualClass_and_yuanZhang` on the ONE packaging
`(ERH.YuanZhangAveraged, ERH.YuanZhangMarked)`:** -/
theorem hasOneSidedConjugateDatum_of_actualClass_yuanZhang_and_linearMean
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} (hs₀ : ∀ τ : P.Φ s, s₀ τ ≠ 0)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (v_tot : (F →ₐ[ℚ] ℂ) → ℝ) {C_lin : ℝ} (hClin_nn : 0 ≤ C_lin)
    (hv_avg : avgOverComplexEmbs F v_tot ≤ C_lin * (Core.numInfPlaces (P.E s) : ℝ))
    (h_stage :
      let Γ_u : ℝ := Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))
      ((Module.finrank ℚ k : ℝ) * (C_lin + 2 * Γ_u) + Γ_u) / 64 ≤ (P.q₁ s : ℝ))
    {h_tot : P.BottomCMType → ℝ} {h_mark : ∀ Φ : P.BottomCMType, Φ.1 → ℝ}
    (hAvg : ERH.YuanZhangAveraged P h_tot)
    (hMark : ERH.YuanZhangMarked P h_tot h_mark)
    (Φ_bot : P.BottomCMType) (τ_bot : Φ_bot.1)
    (hμ_mark : ∀ τ : P.Φ s,
      avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ) =
        2 * h_mark Φ_bot τ_bot + Real.log (NumberField.rootDiscr (P.E s) / NumberField.rootDiscr P.F))
    (h_pt : P.HasIntegralVacuum → ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
      ‖σ (ratShift γ (P.vacuumScale s • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤
        Real.exp (v_tot (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom +
          ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))))
    (h_act : ∀ σ : ℂ ≃+* ℂ,
      ∃ (σ₁ : ℂ ≃+* ℂ),
        (∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖) ∧
        let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding
        let σ' : ℂ ≃+* ℂ := starRingAut * σ₁ * starRingAut
        let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ₁
        ∀ (W₁ W₂ : WeilData E'),
          letI := W₁
          (∀ z : 𝔸f (P.E s),
            σ₁ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W₁ z) →
          (∀ z : 𝔸f (P.E s),
            σ' (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W₂ z) →
          (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
            σ₁ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W₁ _ x) →
          (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
            σ' (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W₂ _ x) →
          (∀ w : InfinitePlace E',
            ERH.VacuumDescent.uniformGaussianRate P ≤ Real.pi * (Φ w (@WeilData.j E' _ _ W₁)).im) →
          ∃ (t₁ t₂ : InfinitePlace E' → ℂ)
            (F₁ : 𝒮 (stdSpace E' Unit))
            (F₂ : @𝒮 E' _ _ W₂ Unit _ _ 1 (stdSpace E' Unit)),
            (∀ τ, t₁ τ ≠ 0) ∧ (∀ τ, t₂ τ ≠ 0) ∧
            (∀ τ : P.Φ s, Real.log (‖t₁ (e τ)‖ ^ 2) =
              μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
            (∀ τ : P.Φ s,
              (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ +
                μ_emb (starRingAut.toRingHom.comp
                  (σ.toRingHom.comp F.val.toRingHom)).toRatAlgHom τ) / 2 ≤
                Real.log (‖t₂ (e τ)‖ * ‖t₁ (e τ)‖)) ∧
            F₁ ∈ (stdSpace E' Unit).finitePart ∧
            (letI := W₂; F₂ ∈ (stdSpace E' Unit).finitePart) ∧
            (∀ x : Unit → 𝔸f (P.E s), Space.IsJetConjugateToPi (σ₁ : ℂ →+* ℂ) e s₀ t₁
              ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
              ((stdSpace E' Unit).ϱ (finVec x) F₁)) ∧
            (letI := W₂; ∀ x : Unit → 𝔸f (P.E s), Space.IsJetConjugateToPi (σ' : ℂ →+* ℂ) e s₀ t₂
              ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
              ((stdSpace E' Unit).ϱ (finVec x) F₂))) :
    ERH.HasOneSidedConjugateDatum P s s₀ := by
  let ν_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ :=
    fun emb τ ↦ (μ_emb emb τ + μ_emb (starRingAut.toRingHom.comp emb.toRingHom).toRatAlgHom τ) / 2
  have hν_avg : ∀ τ : P.Φ s,
      -Real.log (P.bigOmega s) ≤ avgOverComplexEmbs F (fun emb ↦ ν_emb emb τ) := fun τ ↦ by
    rw [show (fun emb ↦ ν_emb emb τ) =
        fun emb ↦ (μ_emb emb τ + μ_emb (starRingAut.toRingHom.comp emb.toRingHom).toRatAlgHom τ) / 2
      from rfl, avgOverComplexEmbs_symmConj_eq (fun emb ↦ μ_emb emb τ), hμ_mark τ,
      two_mul_bottomMarkedHeight_add_log_rootDiscr_div_eq_neg_log_bigOmega P s hAvg hMark
        Φ_bot τ_bot]
  exact hasOneSidedConjugateDatum_of_actualClass_and_yuanZhang hs₀ F μ_emb
    (conservativeVacuumTable P s v_tot) hAvg hMark Φ_bot τ_bot hμ_mark
    ν_emb hν_avg
    (avgOverComplexEmbs_conservativeVacuumTable_le_allowance P s hClin_nn hv_avg h_stage)
    (torsionBound_of_conservativeVacuumTable P s v_tot h_pt) h_act

open scoped Classical in
/-- **Eventual-stage discharge matching `ERH.main`'s `∃ s₀, ∀ s ≥ s₀` signature on the ONE
packaging `(ERH.YuanZhangAveraged, ERH.YuanZhangMarked)`:** -/
theorem eventually_hasOneSidedConjugateDatum_of_actualClass_yuanZhang_and_linearMean
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (S : P.SourceProfile)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (v_tot : ∀ s, (F s →ₐ[ℚ] ℂ) → ℝ) {C_lin : ℝ} (hClin_nn : 0 ≤ C_lin)
    (hv_avg : ∀ s, avgOverComplexEmbs (F s) (v_tot s) ≤ C_lin * (Core.numInfPlaces (P.E s) : ℝ))
    {h_tot : P.BottomCMType → ℝ} {h_mark : ∀ Φ : P.BottomCMType, Φ.1 → ℝ}
    (hAvg : ERH.YuanZhangAveraged P h_tot)
    (hMark : ERH.YuanZhangMarked P h_tot h_mark)
    (Φ_bot : P.BottomCMType) (τ_bot : Φ_bot.1)
    (hμ_mark : ∀ s (τ : P.Φ s),
      avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
        2 * h_mark Φ_bot τ_bot + Real.log (NumberField.rootDiscr (P.E s) / NumberField.rootDiscr P.F))
    (h_pt : ∀ s, P.HasIntegralVacuum → ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
      ‖σ (ratShift γ (P.vacuumScale s • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤
        Real.exp (v_tot s (σ.toRingHom.comp (F s).val.toRingHom).toRatAlgHom +
          ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))))
    (h_act : ∀ s (σ : ℂ ≃+* ℂ),
      ∃ (σ₁ : ℂ ≃+* ℂ),
        (∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖) ∧
        let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding
        let σ' : ℂ ≃+* ℂ := starRingAut * σ₁ * starRingAut
        let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ₁
        ∀ (W₁ W₂ : WeilData E'),
          letI := W₁
          (∀ z : 𝔸f (P.E s),
            σ₁ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W₁ z) →
          (∀ z : 𝔸f (P.E s),
            σ' (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W₂ z) →
          (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
            σ₁ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W₁ _ x) →
          (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
            σ' (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W₂ _ x) →
          (∀ w : InfinitePlace E',
            ERH.VacuumDescent.uniformGaussianRate P ≤ Real.pi * (Φ w (@WeilData.j E' _ _ W₁)).im) →
          ∃ (t₁ t₂ : InfinitePlace E' → ℂ)
            (F₁ : 𝒮 (stdSpace E' Unit))
            (F₂ : @𝒮 E' _ _ W₂ Unit _ _ 1 (stdSpace E' Unit)),
            (∀ τ, t₁ τ ≠ 0) ∧ (∀ τ, t₂ τ ≠ 0) ∧
            (∀ τ : P.Φ s, Real.log (‖t₁ (e τ)‖ ^ 2) =
              μ_emb s (σ.toRingHom.comp (F s).val.toRingHom).toRatAlgHom τ) ∧
            (∀ τ : P.Φ s,
              (μ_emb s (σ.toRingHom.comp (F s).val.toRingHom).toRatAlgHom τ +
                μ_emb s (starRingAut.toRingHom.comp
                  (σ.toRingHom.comp (F s).val.toRingHom)).toRatAlgHom τ) / 2 ≤
                Real.log (‖t₂ (e τ)‖ * ‖t₁ (e τ)‖)) ∧
            F₁ ∈ (stdSpace E' Unit).finitePart ∧
            (letI := W₂; F₂ ∈ (stdSpace E' Unit).finitePart) ∧
            (∀ x : Unit → 𝔸f (P.E s), Space.IsJetConjugateToPi (σ₁ : ℂ →+* ℂ) e (S.val s) t₁
              ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
              ((stdSpace E' Unit).ϱ (finVec x) F₁)) ∧
            (letI := W₂; ∀ x : Unit → 𝔸f (P.E s), Space.IsJetConjugateToPi (σ' : ℂ →+* ℂ) e (S.val s) t₂
              ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
              ((stdSpace E' Unit).ϱ (finVec x) F₂))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (S.val s) := by
  obtain ⟨s₀, hs₀⟩ := exists_stage_conservativeVacuumTable_le_allowance P C_lin
  exact ⟨s₀, fun s hs ↦
    hasOneSidedConjugateDatum_of_actualClass_yuanZhang_and_linearMean (S.ne_zero s) (F s)
      (μ_emb s) (v_tot s) hClin_nn (hv_avg s) (hs₀ s hs) hAvg hMark Φ_bot τ_bot
      (hμ_mark s) (h_pt s) (h_act s)⟩

open scoped Classical in
/-- **Transfer of a primitive `ERH.ThetaModel` linear-mean vacuum bound from `M.F_vac` (`M.a`)
onto `P.vacuumScale s • entireTheta vacElem` (`carbon-29` `c29-to-c5-conj-torsion-from-vacuum`):**
Adjoins the zero-mean global algebraic unit `u = P.vacuumScale s / M.a` (from
`IsVacuumScale.norm_div_eq_one_and_isUnit`) to `K_v` to produce a finite extension `K' ≥ K_v` and
log-height function `v'_emb : (K' →ₐ[ℚ] ℂ) → ℝ` preserving `avgOverComplexEmbs K' v'_emb ≤ C_lin * g_s`
and supplying the exact pointwise `P.vacuumScale s` torsion bound `h_pt`. -/
theorem exists_linearMean_vacuum_of_thetaModel
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1)
    (K_v : IntermediateField ℚ ℂ) [NumberField K_v]
    (v_emb : (K_v →ₐ[ℚ] ℂ) → ℝ) {C_lin : ℝ} (hClin_nn : 0 ≤ C_lin)
    (h_avg : avgOverComplexEmbs K_v v_emb ≤ C_lin * (Core.numInfPlaces (P.E s) : ℝ))
    (h_arch : ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
      ‖σ (ratShift γ M.F_vac 0)‖ ≤
        Real.exp (v_emb (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom +
          ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4))))) :
    ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (v'_emb : (K' →ₐ[ℚ] ℂ) → ℝ),
      avgOverComplexEmbs K' v'_emb ≤ C_lin * (Core.numInfPlaces (P.E s) : ℝ) ∧
      (P.HasIntegralVacuum → ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
        ‖σ (ratShift γ (P.vacuumScale s • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤
          Real.exp (v'_emb (σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom +
            ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
              Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4))))) := by
  by_cases h_vac : P.HasIntegralVacuum
  · let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
    have h_mem : M.a • V₁.vacElem ∈ V₁.finitePart :=
      SMulMemClass.smul_mem M.a V₁.vacElem_mem_finitePart
    have h_eth : entireTheta (M.a • V₁.vacElem) = M.F_vac := by
      ext z; simp [V₁, entireTheta, ERH.ThetaModel.F_vac, mul_div_assoc]
    have h_range : Set.range (fun x : Unit → 𝔸f (P.E s) ↦ (M.a • V₁.vacElem) (finVec x)) =
        Set.range (fun γ : Unit → P.E s ↦ ratShift γ M.F_vac 0) := by
      rw [← h_eth]
      exact V₁.range_apply_finVec_eq_range_ratShift_entireTheta h_mem
    have hM_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (M.a * V₁.vacElem (finVec x))‖ ≤ 1 := by
      intro p _ _ x
      obtain ⟨γ, hγ⟩ : ∃ γ : Unit → P.E s, ratShift γ M.F_vac 0 = (M.a • V₁.vacElem) (finVec x) :=
        h_range.subset ⟨x, rfl⟩
      rw [← V₁.smul_apply, ← hγ]
      exact M.torsion_readings p γ
    have hM_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ∃ x : Unit → 𝔸f (P.E s), ‖ιₚ (M.a * V₁.vacElem (finVec x))‖ = 1 := by
      intro p _ _
      obtain ⟨γ, hγ⟩ := h_prim p
      obtain ⟨x, hx⟩ : ∃ x : Unit → 𝔸f (P.E s), (M.a • V₁.vacElem) (finVec x) = ratShift γ M.F_vac 0 :=
        h_range.symm.subset ⟨γ, rfl⟩
      exact ⟨x, by rw [← V₁.smul_apply, hx]; exact hγ⟩
    have h_unit := (P.isVacuumScale_vacuumScale h_vac s).norm_div_eq_one_and_isUnit M.ha_ne hM_int hM_unit
    let u : ℂ := P.vacuumScale s / M.a
    have hu_ne : u ≠ 0 := div_ne_zero (P.vacuumScale_ne_zero s) M.ha_ne
    let L_u : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {u}
    have _ : FiniteDimensional ℚ L_u :=
      IntermediateField.adjoin.finiteDimensional (h_unit.2.2.2.1.tower_top (A := ℚ))
    let K' : IntermediateField ℚ ℂ := K_v ⊔ L_u
    have _ : NumberField K' :=
      { to_finiteDimensional := IntermediateField.finiteDimensional_sup K_v L_u }
    have hKv_le_K' : K_v ≤ K' := le_sup_left
    have hu_mem_K' : u ∈ K' :=
      (le_sup_right : L_u ≤ K') (IntermediateField.mem_adjoin_simple_self ℚ u)
    have h_u_mean : avgOverComplexEmbs K' (fun η ↦ Real.log ‖η ⟨u, hu_mem_K'⟩‖) = 0 := by
      have h_u_inv : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ ((⟨u, hu_mem_K'⟩ : K') : ℂ)‖ = 1 :=
        h_unit.2.1
      rw [avgOverComplexEmbs,
        New.sum_log_norm_eq_zero_of_forall_padicPlace_norm_eq_one (u := ⟨u, hu_mem_K'⟩) h_u_inv,
        zero_div]
    let incl : K_v →ₐ[ℚ] K' := IntermediateField.inclusion hKv_le_K'
    let v'_emb : (K' →ₐ[ℚ] ℂ) → ℝ := fun η ↦ v_emb (η.comp incl) + Real.log ‖η ⟨u, hu_mem_K'⟩‖
    have h_v'_avg : avgOverComplexEmbs K' v'_emb ≤ C_lin * (Core.numInfPlaces (P.E s) : ℝ) := by
      have h_add : avgOverComplexEmbs K' v'_emb =
          avgOverComplexEmbs K' (fun η ↦ v_emb (η.comp incl)) +
            avgOverComplexEmbs K' (fun η ↦ Real.log ‖η ⟨u, hu_mem_K'⟩‖) :=
        avgOverComplexEmbs_add K' (fun η ↦ v_emb (η.comp incl))
          (fun η ↦ Real.log ‖η ⟨u, hu_mem_K'⟩‖)
      rw [h_add, avgOverComplexEmbs_comap hKv_le_K' v_emb, h_u_mean, add_zero]
      exact h_avg
    let Γ_u : ℝ := Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))
    refine ⟨K', inferInstance, v'_emb, h_v'_avg, fun _ σ γ ↦ ?_⟩
    have h_shift :
        ratShift γ (P.vacuumScale s • entireTheta V₁.vacElem) 0 = u * ratShift γ M.F_vac 0 := by
      have h_lhs : ratShift γ (P.vacuumScale s • entireTheta V₁.vacElem) 0 =
          P.vacuumScale s * ratShift γ (entireTheta V₁.vacElem) 0 := by
        simp [ratShift, thetaShift]
      have h_rhs : ratShift γ M.F_vac 0 = M.a * ratShift γ (entireTheta V₁.vacElem) 0 := by
        simp [ERH.ThetaModel.F_vac, V₁, ratShift, thetaShift]
      rw [h_lhs, h_rhs, ← mul_assoc]
      congr 1
      exact (div_mul_cancel₀ _ M.ha_ne).symm
    have h_comp : ((σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom).comp incl =
        (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom := by
      ext z; rfl
    have h_u_eval : (σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom ⟨u, hu_mem_K'⟩ = σ u := rfl
    have h_u_norm : ‖σ u‖ = Real.exp (Real.log ‖σ u‖) :=
      (Real.exp_log (norm_pos_iff.2 ((map_ne_zero σ).2 hu_ne))).symm
    calc ‖σ (ratShift γ (P.vacuumScale s • entireTheta V₁.vacElem) 0)‖
        = ‖σ u‖ * ‖σ (ratShift γ M.F_vac 0)‖ := by rw [h_shift, map_mul, norm_mul]
      _ ≤ Real.exp (Real.log ‖σ u‖) *
            Real.exp (v_emb (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom +
              ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) * Γ_u) := by
          rw [← h_u_norm]
          exact mul_le_mul_of_nonneg_left (h_arch σ γ) (norm_nonneg _)
      _ = Real.exp (v'_emb (σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom +
            ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) * Γ_u) := by
          rw [← Real.exp_add]
          congr 1
          simp only [v'_emb, h_comp, h_u_eval]
          ring
  · refine ⟨(⊥ : IntermediateField ℚ ℂ), New.numberField_bot, fun _ ↦ 0, ?_,
      fun hv ↦ (h_vac hv).elim⟩
    rw [avgOverComplexEmbs_const]
    positivity

open CategoryTheory AlgebraicGeometry in
open scoped Classical nonZeroDivisors in
/-- **Unified eventual-stage conjugate-datum assembly directly from `ThetaModelSection` on the
ONE packaging `(ERH.YuanZhangAveraged, ERH.YuanZhangMarked)`:**
reuses the SAME `hAvg : ERH.YuanZhangAveraged` already in scope alongside `hMark : ERH.YuanZhangMarked`
(ZERO duplicate `h_bar`, `h_yz`, `h_yz_thm1`, `h_conj`, `ε`, `ψ`). -/
theorem eventually_hasOneSidedConjugateDatum_of_actualClass_yuanZhang_and_cubicalSections
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0)
    (H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (sections : ∀ s : ℕ,
      ERH.VacuumDescent.CubicalFibreModel.ThetaModelSection P s (TM s) (H P.vacuumBottomCMType))
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {h_mark : ∀ Φ : P.BottomCMType, Φ.1 → ℝ}
    (hMark : ERH.YuanZhangMarked P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))) h_mark)
    (Φ_bot : P.BottomCMType) (τ_bot : Φ_bot.1)
    (hμ_mark : ∀ (s : ℕ) (τ : P.Φ s),
      avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
        2 * h_mark Φ_bot τ_bot + Real.log (NumberField.rootDiscr (P.E s) / NumberField.rootDiscr P.F))
    (h_act : ∀ (s : ℕ) (σ : ℂ ≃+* ℂ),
      ∃ (σ₁ : ℂ ≃+* ℂ),
        (∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖) ∧
        let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding
        let σ' : ℂ ≃+* ℂ := starRingAut * σ₁ * starRingAut
        let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ₁
        ∀ (W₁ W₂ : WeilData E'),
          letI := W₁
          (∀ z : 𝔸f (P.E s),
            σ₁ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W₁ z) →
          (∀ z : 𝔸f (P.E s),
            σ' (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W₂ z) →
          (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
            σ₁ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W₁ _ x) →
          (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
            σ' (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W₂ _ x) →
          (∀ w : InfinitePlace E',
            ERH.VacuumDescent.uniformGaussianRate P ≤ Real.pi * (Φ w (@WeilData.j E' _ _ W₁)).im) →
          ∃ (t₁ t₂ : InfinitePlace E' → ℂ)
            (F₁ : 𝒮 (stdSpace E' Unit))
            (F₂ : @𝒮 E' _ _ W₂ Unit _ _ 1 (stdSpace E' Unit)),
            (∀ τ, t₁ τ ≠ 0) ∧ (∀ τ, t₂ τ ≠ 0) ∧
            (∀ τ : P.Φ s, Real.log (‖t₁ (e τ)‖ ^ 2) =
              μ_emb s (σ.toRingHom.comp (F s).val.toRingHom).toRatAlgHom τ) ∧
            (∀ τ : P.Φ s,
              (μ_emb s (σ.toRingHom.comp (F s).val.toRingHom).toRatAlgHom τ +
                μ_emb s (starRingAut.toRingHom.comp
                  (σ.toRingHom.comp (F s).val.toRingHom)).toRatAlgHom τ) / 2 ≤
                Real.log (‖t₂ (e τ)‖ * ‖t₁ (e τ)‖)) ∧
            F₁ ∈ (stdSpace E' Unit).finitePart ∧
            (letI := W₂; F₂ ∈ (stdSpace E' Unit).finitePart) ∧
            (∀ x : Unit → 𝔸f (P.E s), Space.IsJetConjugateToPi (σ₁ : ℂ →+* ℂ) e (TM s).s_upper t₁
              ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
              ((stdSpace E' Unit).ϱ (finVec x) F₁)) ∧
            (letI := W₂; ∀ x : Unit → 𝔸f (P.E s), Space.IsJetConjugateToPi (σ' : ℂ →+* ℂ) e
              (TM s).s_upper t₂
              ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
              ((stdSpace E' Unit).ϱ (finVec x) F₂))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  let C_lin : ℝ := max (ERH.VacuumDescent.cubicalColmezSlope P) 0
  have hClin_nn : 0 ≤ C_lin := le_max_right _ _
  have h_prim_all :=
    (ERH.VacuumDescent.CubicalFibreModel.primitive_and_vacuumMeanBound_of_sectionLineMetric
      TM J hJ H hAvg sections).1
  obtain ⟨s₀, hs₀⟩ := exists_stage_conservativeVacuumTable_le_allowance P C_lin
  refine ⟨s₀, fun s hs ↦ ?_⟩
  let height := (sections s).metric.logNorm (sections s).section_mem
  have hact (q : ℕ) [Fact q.Prime] [PadicPlace q] :
      Nonempty (((sections s).chart.torsionCharts (sections s).section_mem).ResidueAction q
        (if q = 2 then 3 else 2)) :=
    ⟨((sections s).theta q).some.ofNonzeroReduction (sections s).section_mem
      (sections s).parallelogram (by split <;> decide) ((sections s).primitive q)⟩
  have hsurv (p : ℕ) [Fact p.Prime] [PadicPlace p] :
      (sections s).model.NonzeroOnSpecialFibre (TM s).K.val.toRingHom (sections s).S p :=
    ((sections s).chart.torsionCharts (sections s).section_mem).nonzeroOnSpecialFibre
      (sections s).section_mem (hact p).some (by split <;> decide)
  have h_avg : avgOverComplexEmbs (TM s).K (fun η ↦ height (InfinitePlace.mk η.toRingHom)) ≤
      C_lin * (Core.numInfPlaces (P.E s) : ℝ) := by
    have hmean := ERH.VacuumDescent.cubicalEmbeddingMean_le_of_yuanZhang P s hAvg
      (AlgHom.id ℚ (TM s).K) height (fun _ ↦ P.vacuumBottomCMType)
      (ERH.VacuumDescent.halfIdeal_stableHeightProduct P s J hJ (H P.vacuumBottomCMType))
      (by
        rw [(sections s).metric.mean_logNorm_eq_neg_degree (TM s).K.val (sections s).section_mem hsurv]
        exact neg_le.mp (sections s).degree)
    rw [avgOverComplexEmbs_eq_of]
    exact hmean.trans (mul_le_mul_of_nonneg_right (le_max_left _ 0) (Nat.cast_nonneg _))
  obtain ⟨K', _, v'_emb, hv'_avg, h_pt'⟩ :=
    exists_linearMean_vacuum_of_thetaModel (TM s) (h_prim_all s) (TM s).K
      (fun η ↦ height (InfinitePlace.mk η.toRingHom)) hClin_nn h_avg (sections s).arch
  let F_tot : IntermediateField ℚ ℂ := F s ⊔ K'
  have _ : NumberField F_tot :=
    { to_finiteDimensional := IntermediateField.finiteDimensional_sup (F s) K' }
  have hle_F : F s ≤ F_tot := le_sup_left
  have hle_K' : K' ≤ F_tot := le_sup_right
  let μ' : (F_tot →ₐ[ℚ] ℂ) → P.Φ s → ℝ :=
    fun emb τ ↦ μ_emb s (emb.comp (IntermediateField.inclusion hle_F)) τ
  let v_tot : (F_tot →ₐ[ℚ] ℂ) → ℝ :=
    fun emb ↦ v'_emb (emb.comp (IntermediateField.inclusion hle_K'))
  have hcomp_F (σ : ℂ ≃+* ℂ) :
      (σ.toRingHom.comp F_tot.val.toRingHom).toRatAlgHom.comp (IntermediateField.inclusion hle_F) =
        (σ.toRingHom.comp (F s).val.toRingHom).toRatAlgHom :=
    AlgHom.ext fun _ ↦ rfl
  have hcomp_F_star (σ : ℂ ≃+* ℂ) :
      (starRingAut.toRingHom.comp (σ.toRingHom.comp F_tot.val.toRingHom)).toRatAlgHom.comp
          (IntermediateField.inclusion hle_F) =
        (starRingAut.toRingHom.comp (σ.toRingHom.comp (F s).val.toRingHom)).toRatAlgHom :=
    AlgHom.ext fun _ ↦ rfl
  have hcomp_K' (σ : ℂ ≃+* ℂ) :
      (σ.toRingHom.comp F_tot.val.toRingHom).toRatAlgHom.comp (IntermediateField.inclusion hle_K') =
        (σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom :=
    AlgHom.ext fun _ ↦ rfl
  refine hasOneSidedConjugateDatum_of_actualClass_yuanZhang_and_linearMean (TM s).hs_upper_ne
    F_tot μ' v_tot hClin_nn ?_ (hs₀ s hs) hAvg hMark Φ_bot τ_bot ?_ ?_ ?_
  · rw [avgOverComplexEmbs_comap hle_K' v'_emb]
    exact hv'_avg
  · intro τ
    rw [avgOverComplexEmbs_comap hle_F (fun emb ↦ μ_emb s emb τ)]
    exact hμ_mark s τ
  · intro h_vac σ γ
    simpa only [v_tot, hcomp_K' σ] using h_pt' h_vac σ γ
  · intro σ
    simpa only [μ', hcomp_F σ, hcomp_F_star σ] using h_act s σ

/-! ### Grand unification: Stage-place transitivity, determinant-height elimination of `YuanZhangMarked`,
single-`σ` raw Shimura (`carbon-30`), and existential-`WeilData` one-target assembly (`carbon-5`/`carbon-15`/`carbon-21`) -/

private lemma star_map_star_eq_of_isOfFinOrder (σ : ℂ ≃+* ℂ) {z : ℂ} (hz : IsOfFinOrder z) :
    star (σ (star z)) = σ z := by
  have hz_mul : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz.norm_eq_one]; norm_num
  have hz_star : star z = z⁻¹ := eq_inv_of_mul_eq_one_right hz_mul
  have hσz : IsOfFinOrder (σ z) := (σ : ℂ →* ℂ).isOfFinOrder hz
  have hσ_mul : σ z * star (σ z) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hσz.norm_eq_one]; norm_num
  have hσ_star : star (σ z) = (σ z)⁻¹ := eq_inv_of_mul_eq_one_right hσ_mul
  rw [hz_star, map_inv₀, ← hσ_star, star_star]

/-- **Single-target existential-`W` assembly into `ERH.HasOneSidedConjugateDatumAt` (`carbon-15`
`db606edba5d` + `c02629ec4a5`, `carbon-5`, `carbon-30`):**
takes ONLY an existential `(W_raw, t_raw, F_raw)` per `σ : ℂ ≃+* ℂ` matching `selfDualAddChar` and
rank-1 `semichar` on `Ô (P.E s)` — **ZERO `uniformGaussianRate`, ZERO `(π₀, b₀)`, ZERO
`hnorm₀`/`him₀`/`hW_j`/`hW_α`, ZERO second target!**
Unconditionally constructs a Banaszczyk-bounded `W₁` via `exists_actualClass_twoWeilData_join`,
transports BOTH `σ` and `σ' = star * σ * star` onto `W₁` via
`ERH.PhysicalTransport.exists_isJetConjugationToPi_of_existential_rankOne`, and discharges the
first-map operator bound via `ERH.PhysicalTransport.norm_map_smul_vacElem_le_of_torsion_bound_unitary`
for the resulting unitary idele `D₁.u : unitary (𝔸f E')`. -/
theorem hasOneSidedConjugateDatumAt_of_oneTarget
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} (hs₀ : ∀ τ : P.Φ s, s₀ τ ≠ 0)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    {M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ}
    (hμ_ge : ∀ τ : P.Φ s,
      -Real.log (P.bigOmega s) ≤ avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ))
    (h_torsion : P.HasIntegralVacuum →
      ∀ σ : ℂ ≃+* ℂ, ∃ M₁ : ℝ, 0 ≤ M₁ ∧
        (∀ γ : Unit → P.E s,
          ‖σ (ratShift γ (P.vacuumScale s • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ M₁) ∧
        ∀ C : ℕ, M₁ ^ C *
          Real.exp (((Core.numInfPlaces (P.E s) : ℝ) * C + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) ≤
          Real.exp (M_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom C))
    (h_one : ∀ σ : ℂ ≃+* ℂ,
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
      ∃ (W : WeilData E') (t : InfinitePlace E' → ℂ)
        (F₁ : @𝒮 E' _ _ W Unit _ _ 1 (stdSpace E' Unit)),
        letI := W
        (∀ z : 𝔸f (P.E s),
          σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W z) ∧
        (∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
          σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
            @stdLattice.semichar E' Unit _ _ W _ (fun _ : Unit ↦ z)) ∧
        (∀ τ, t τ ≠ 0) ∧
        (∀ τ : P.Φ s, Real.log (‖t (e τ)‖ ^ 2) =
          μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
        F₁ ∈ (stdSpace E' Unit).finitePart ∧
        (∀ x : Unit → 𝔸f (P.E s), Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t
          ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
          ((stdSpace E' Unit).ϱ (finVec x) F₁))) :
    let inc : F →ₐ[ℚ] conjClosure F := IntermediateField.inclusion (le_conjClosure F)
    ERH.HasOneSidedConjugateDatumAt P s s₀ (conjClosure F)
      (fun emb τ ↦ μ_emb (emb.comp inc) τ) (fun emb C ↦ M_emb (emb.comp inc) C) := by
  let F' : IntermediateField ℚ ℂ := conjClosure F
  let inc : F →ₐ[ℚ] F' := IntermediateField.inclusion (le_conjClosure F)
  let μ_c : (F' →ₐ[ℚ] ℂ) → P.Φ s → ℝ := fun emb τ ↦ μ_emb (emb.comp inc) τ
  let conjEmb : (F' →ₐ[ℚ] ℂ) → (F' →ₐ[ℚ] ℂ) :=
    fun emb ↦ complexConjRatEquiv.toAlgHom.comp (emb.comp (conjClosureEquiv F).toAlgHom)
  let ν_c : (F' →ₐ[ℚ] ℂ) → P.Φ s → ℝ := fun emb τ ↦ (μ_c emb τ + μ_c (conjEmb emb) τ) / 2
  have hν_avg (τ : P.Φ s) :
      -Real.log (P.bigOmega s) ≤ avgOverComplexEmbs F' (fun emb ↦ ν_c emb τ) := by
    have hfun : (fun emb : F' →ₐ[ℚ] ℂ ↦ ν_c emb τ) =
        fun emb ↦ (2 : ℝ)⁻¹ *
          ((fun emb : F' →ₐ[ℚ] ℂ ↦ μ_c emb τ) +
            fun emb : F' →ₐ[ℚ] ℂ ↦ μ_c (conjEmb emb) τ) emb := by
      ext emb; simp only [ν_c, Pi.add_apply]; ring
    rw [hfun, avgOverComplexEmbs_const_mul, avgOverComplexEmbs_add,
      avgOverComplexEmbs_conjClosure F (fun emb ↦ μ_c emb τ),
      show (fun emb : F' →ₐ[ℚ] ℂ ↦ μ_c emb τ) =
        fun emb ↦ μ_emb (emb.comp (IntermediateField.inclusion (le_conjClosure F))) τ from rfl,
      avgOverComplexEmbs_comap (le_conjClosure F) (fun emb ↦ μ_emb emb τ)]
    linarith [hμ_ge τ]
  refine ⟨ν_c, hν_avg, fun σ ↦ ?_⟩
  let pe' : PlaceEmbedding (P.E s) := (CMType.conjBy σ).toPlaceEmbedding
  let E' := WithPlaceEmbedding (P.E s) pe'
  let φE : P.E s ≃+* E' := RingEquiv.refl (P.E s)
  let σ' : ℂ ≃+* ℂ := starRingAut * σ * starRingAut
  let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
  obtain ⟨W₁, -, -, -, hsd₁_base, -, hsemi₁_base, -, hrate₁⟩ :=
    exists_actualClass_twoWeilData_join P s σ
  obtain ⟨W₁_raw, t₁_raw, F₁_raw, hsd₁_raw, hsemi₁_raw, ht₁_raw, hμ₁_raw, hF₁_raw, hJ₁_raw⟩ :=
    h_one σ
  have h_one_σ' := h_one σ'
  dsimp only at h_one_σ'
  rw [ERH.IntrinsicWeil.conjBy_star_conj_toPlaceEmbedding_eq (E := P.E s) σ,
    placeEquivOfRingEquiv_star_conj (P.E s) (fun _ ↦ rfl)] at h_one_σ'
  obtain ⟨W₂_raw, t₂_raw, F₂_raw, hsd₂_raw, hsemi₂_raw, ht₂_raw, hμ₂_raw, hF₂_raw, hJ₂_raw⟩ :=
    h_one_σ'
  let _ : WeilData E' := W₁
  have hφ_adele (z : 𝔸f (P.E s)) : adeleMap φE.toRingHom z = z := adeleMap_id (K := P.E s) z
  have hsd₁_σ (z : 𝔸f (P.E s)) :
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar E' _ _ W₁ (adeleMap φE.toRingHom z) := by
    rw [hφ_adele z]; exact hsd₁_base z
  have hsemi₁_σ (z : 𝔸f (P.E s)) (hz : z ∈ Ô (P.E s)) :
      σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E' Unit _ _ W₁ _ (fun _ : Unit ↦ adeleMap φE.toRingHom z) := by
    rw [hφ_adele z]
    exact hsemi₁_base (fun _ : Unit ↦ z) (fun _ ↦ hz)
  have hsd₁_σ' (z : 𝔸f (P.E s)) :
      σ' (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar E' _ _ W₁ (adeleMap φE.toRingHom z) := by
    rw [hφ_adele z, ← hsd₁_base z]
    exact star_map_star_eq_of_isOfFinOrder σ (isOfFinOrder_ψf (E := P.E s) _)
  have hsemi₁_σ' (z : 𝔸f (P.E s)) (hz : z ∈ Ô (P.E s)) :
      σ' (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E' Unit _ _ W₁ _ (fun _ : Unit ↦ adeleMap φE.toRingHom z) := by
    rw [hφ_adele z, ← hsemi₁_base (fun _ : Unit ↦ z) (fun _ ↦ hz)]
    exact star_map_star_eq_of_isOfFinOrder σ (stdLattice.isOfFinOrder_semichar _)
  obtain ⟨r₁, D₁, ht₁_norm, ht₁, hL₁_all⟩ :=
    ERH.PhysicalTransport.exists_isJetConjugationToPi_of_existential_rankOne
      (σ := σ) (e := e) (s₀ := s₀) (t_raw := t₁_raw)
      W₁_raw φE hs₀ ht₁_raw hsd₁_σ
      (fun z ↦ by rw [hφ_adele z]; exact hsd₁_raw z)
      hsemi₁_σ
      (fun z hz ↦ by rw [hφ_adele z]; exact hsemi₁_raw z hz)
      hF₁_raw
      (fun x ↦ by
        have hx : (adeleMap φE.toRingHom ∘ x) = x := funext fun i ↦ hφ_adele (x i)
        simpa only [hx] using hJ₁_raw x)
  obtain ⟨r₂, D₂, ht₂_norm, ht₂, hL₂_all⟩ :=
    ERH.PhysicalTransport.exists_isJetConjugationToPi_of_existential_rankOne
      (σ := σ') (e := e) (s₀ := s₀) (t_raw := t₂_raw)
      W₂_raw φE hs₀ ht₂_raw hsd₁_σ'
      (fun z ↦ by rw [hφ_adele z]; exact hsd₂_raw z)
      hsemi₁_σ'
      (fun z hz ↦ by rw [hφ_adele z]; exact hsemi₂_raw z hz)
      hF₂_raw
      (fun x ↦ by
        have hx : (adeleMap φE.toRingHom ∘ x) = x := funext fun i ↦ hφ_adele (x i)
        simpa only [hx] using hJ₂_raw x)
  let t₁ : InfinitePlace E' → ℂ := fun w ↦ D₁.phase w * t₁_raw w
  let t₂ : InfinitePlace E' → ℂ := fun w ↦ D₂.phase w * t₂_raw w
  have hD₁_unit : D₁.u.val * star D₁.u.val = 1 := (Unitary.mem_iff.1 D₁.u.2).2
  have hD₂_unit : D₂.u.val * star D₂.u.val = 1 := (Unitary.mem_iff.1 D₂.u.2).2
  have hsd₁' (z : 𝔸f (P.E s)) :
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar E' _ _ W₁
          (D₁.u.val * star D₁.u.val * adeleMap φE.toRingHom z) := by
    rw [hD₁_unit, one_mul]; exact hsd₁_σ z
  have hsd₂' (z : 𝔸f (P.E s)) :
      σ' (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar E' _ _ W₁
          (D₂.u.val * star D₂.u.val * adeleMap φE.toRingHom z) := by
    rw [hD₂_unit, one_mul]; exact hsd₁_σ' z
  have h_res_σ :
      ((σ.toRingHom.comp F'.val.toRingHom).toRatAlgHom).comp inc =
      (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom :=
    AlgHom.ext fun _ ↦ rfl
  have h_res_σ' :
      (conjEmb (σ.toRingHom.comp F'.val.toRingHom).toRatAlgHom).comp inc =
      (σ'.toRingHom.comp F.val.toRingHom).toRatAlgHom :=
    AlgHom.ext fun _ ↦ rfl
  have hμ₁ (τ : P.Φ s) :
      Real.log (‖t₁ (e τ)‖ ^ 2) =
        μ_c (σ.toRingHom.comp F'.val.toRingHom).toRatAlgHom τ := by
    rw [ht₁_norm (e τ)]
    dsimp only [μ_c]
    rw [h_res_σ]
    exact hμ₁_raw τ
  have hμ₂ (τ : P.Φ s) :
      ν_c (σ.toRingHom.comp F'.val.toRingHom).toRatAlgHom τ ≤
        Real.log (‖t₂ (e τ)‖ * ‖t₁ (e τ)‖) := by
    rw [ht₂_norm (e τ), ht₁_norm (e τ)]
    have h1 : Real.log (‖t₁_raw (e τ)‖ ^ 2) = 2 * Real.log ‖t₁_raw (e τ)‖ := by
      rw [Real.log_pow]; norm_num
    have h2 : Real.log (‖t₂_raw (e τ)‖ ^ 2) = 2 * Real.log ‖t₂_raw (e τ)‖ := by
      rw [Real.log_pow]; norm_num
    have hprod : Real.log (‖t₂_raw (e τ)‖ * ‖t₁_raw (e τ)‖) =
        Real.log ‖t₂_raw (e τ)‖ + Real.log ‖t₁_raw (e τ)‖ :=
      Real.log_mul (norm_ne_zero_iff.2 (ht₂_raw (e τ))) (norm_ne_zero_iff.2 (ht₁_raw (e τ)))
    have h1' : μ_c (σ.toRingHom.comp F'.val.toRingHom).toRatAlgHom τ =
        2 * Real.log ‖t₁_raw (e τ)‖ := by
      dsimp only [μ_c]; rw [h_res_σ]; exact (hμ₁_raw τ).symm.trans h1
    have h2' : μ_c (conjEmb (σ.toRingHom.comp F'.val.toRingHom).toRatAlgHom) τ =
        2 * Real.log ‖t₂_raw (e τ)‖ := by
      dsimp only [μ_c]; rw [h_res_σ']; exact (hμ₂_raw τ).symm.trans h2
    dsimp only [ν_c]
    rw [h1', h2', hprod]
    linarith
  let D_refl : WeilDataChange W₁ W₁ 1 :=
    { j_eq := by simp
      u := 1
      alpha_eq := by simp
      selfDualAddChar_eq := fun _ ↦ rfl
      semichar_eq := fun _ _ ↦ rfl }
  refine ⟨E', inferInstance, inferInstance, W₁, W₁, φE, σ, σ', e, D₁.u.val, D₂.u.val,
    1, D_refl, fun _ ↦ rfl, fun _ ↦ rfl, fun v x ↦ CMType.conjBy_Phi σ v x,
    hsd₁', hsd₂', fun w ↦ by rw [hD₂_unit]; exact map_one _,
    fun {n _ _ ε} V hstd ↦ ?_⟩
  obtain rfl : ε = 1 := hstd.signs_eq_one
  obtain ⟨V₁, hstd₁, L₁, hv₁, hj₁⟩ := hL₁_all V
  obtain ⟨V₂, hstd₂, L₂, hv₂, hj₂⟩ := hL₂_all V
  refine ⟨V₁, V₂, hstd₁, hstd₂, t₁, t₂, L₁, L₂,
    ht₁, ht₂, hμ₁, hμ₂, hv₁, hv₂, hj₁, hj₂, fun h_vac x g y ↦ ?_⟩
  obtain ⟨M₁, hM₁_nn, hM₁_val, hM₁_le⟩ := h_torsion h_vac σ
  have hM_le := hM₁_le (Fintype.card n)
  rw [← h_res_σ] at hM_le
  exact (ERH.PhysicalTransport.norm_map_smul_vacElem_le_of_torsion_bound_unitary φE (fun _ ↦ rfl) e
    D₁.u hM₁_nn hM₁_val (ERH.VacuumDescent.uniformGaussianRate_pos P) hrate₁ V V₁
    hj₁ x g (realVec y)).trans hM_le

/-- **Minimal non-vacuous existential-`W` CM theta conjugation (`carbon-15` `c02629ec4a5` +
`carbon-5`):**
for each `σ : ℂ ≃+* ℂ`, asks ONLY for SOME `W : WeilData E'` matching `selfDualAddChar` and
rank-1 `semichar` on `Ô (P.E s)`, and ONE rank-1 finite-part vector whose translates conjugate the
jets of `vacElem` — **ZERO `(π₀, b₀)`, ZERO `hnorm₀`/`him₀`/`hW_j`/`hW_α`, ZERO bottom-descent,
ZERO `uniformGaussianRate`!** -/
def ExistentialCMThetaConjugation
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ) : Prop :=
  ∀ σ : ℂ ≃+* ℂ,
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
    ∃ (W : WeilData E') (t : InfinitePlace E' → ℂ),
      (∀ z : 𝔸f (P.E s),
        σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W z) ∧
      (∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
        σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
          @stdLattice.semichar E' Unit _ _ W _ (fun _ : Unit ↦ z)) ∧
      (∀ w, t w ≠ 0) ∧
      (∀ τ : P.Φ s, Real.log (‖t (e τ)‖ ^ 2) =
        μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
      @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ
        (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ e W t

/-- Direct assembly from `ExistentialCMThetaConjugation` into `ERH.HasOneSidedConjugateDatumAt`
(ZERO `(π₀, b₀)`, ZERO `uniformGaussianRate`!). -/
theorem hasOneSidedConjugateDatumAt_of_existential
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} (hs₀ : ∀ τ : P.Φ s, s₀ τ ≠ 0)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (hμ_ge : ∀ τ : P.Φ s,
      -Real.log (P.bigOmega s) ≤ avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ))
    {M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ}
    (h_torsion : P.HasIntegralVacuum →
      ∀ σ : ℂ ≃+* ℂ, ∃ M₁ : ℝ, 0 ≤ M₁ ∧
        (∀ γ : Unit → P.E s,
          ‖σ (ratShift γ (P.vacuumScale s • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ M₁) ∧
        ∀ C : ℕ, M₁ ^ C *
          Real.exp (((Core.numInfPlaces (P.E s) : ℝ) * C + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) ≤
          Real.exp (M_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom C))
    (h_ex : ExistentialCMThetaConjugation P s s₀ F μ_emb) :
    let inc : F →ₐ[ℚ] conjClosure F := IntermediateField.inclusion (le_conjClosure F)
    ERH.HasOneSidedConjugateDatumAt P s s₀ (conjClosure F)
      (fun emb τ ↦ μ_emb (emb.comp inc) τ) (fun emb C ↦ M_emb (emb.comp inc) C) := by
  refine hasOneSidedConjugateDatumAt_of_oneTarget hs₀ hμ_ge h_torsion (fun σ ↦ ?_)
  obtain ⟨W, t, hsd, hsemi, ht, hμ, F₁, hF₁, hJ⟩ := h_ex σ
  exact ⟨W, t, F₁, hsd, hsemi, ht, hμ, hF₁, hJ⟩

/-- Automatic `selfDualAddChar` conjugation from the raw actual-class norm & polarization equations
(`b₀ * star b₀ = κ_σ * π₀`, `W.j = π₀⁻¹ * j₀`, `W.α = b₀ * P.α s`). -/
theorem selfDualAddChar_eq_of_rawActualClass
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    (W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    {π₀ : P.Fˣ} {b₀ : (𝔸f P.F)ˣ}
    (hnorm₀ : b₀.val * star b₀.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
        algebraMap P.F (𝔸f P.F) π₀.val)
    (hW_j : @WeilData.j (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W =
      (algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀)
    (hW_α : @WeilData.α (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W =
      Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ * P.α s)
    (z : 𝔸f (P.E s)) :
    σ (stdLattice.selfDualAddChar (P.E s) z) =
      @stdLattice.selfDualAddChar
        (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W z := by
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  have hcomp : finAdeleIncl P.F (P.E s) (finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val) =
      finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val := by
    change adeleMap (algebraMap P.F (P.E s)) (adeleMap (algebraMap ℚ P.F) _) =
      adeleMap (algebraMap ℚ (P.E s)) _
    rw [adeleMap_adeleMap]
    exact congrArg (fun f : ℚ →+* P.E s ↦ adeleMap f _) (RingHom.ext fun x ↦ by simp)
  have hnorm_E :
      finAdeleIncl P.F (P.E s) b₀.val * star (finAdeleIncl P.F (P.E s) b₀.val) =
        finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
          algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val) := by
    have h1 := congrArg (finAdeleIncl P.F (P.E s)) hnorm₀
    rw [map_mul, map_mul, adeleMap_star, adeleMap_algebraMap, hcomp] at h1
    exact h1
  let jW : P.E s := @WeilData.j E' _ _ W
  let αW : (𝔸f (P.E s))ˣ := @WeilData.α E' _ _ W
  have hWj_coe : jW = (algebraMap P.F (P.E s) π₀.val)⁻¹ * (WeilData.j : P.E s) := hW_j
  have hWα_coe : αW.val = finAdeleIncl P.F (P.E s) b₀.val * (P.α s).val := by
    have h1 : αW = Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ * P.α s := hW_α
    simpa using congrArg Units.val h1
  have hπ_ne : algebraMap P.F (P.E s) π₀.val ≠ 0 := (map_ne_zero _).2 π₀.ne_zero
  have hinv : algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val)⁻¹ *
      algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hπ_ne, map_one]
  have h_coeff :
      finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
          (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) * (P.α s).val * star (P.α s).val * z) =
        algebraMap (P.E s) (𝔸f (P.E s)) jW * αW.val * star αW.val * z := by
    rw [hWj_coe, hWα_coe, map_mul, star_mul']
    calc finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
            (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) * (P.α s).val * star (P.α s).val * z)
        = (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val)⁻¹ *
            (finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
              algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val))) *
            (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
              (P.α s).val * star (P.α s).val * z) := by
          rw [mul_left_comm (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val)⁻¹),
            hinv, mul_one]
      _ = (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val)⁻¹ *
            (finAdeleIncl P.F (P.E s) b₀.val * star (finAdeleIncl P.F (P.E s) b₀.val))) *
            (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
              (P.α s).val * star (P.α s).val * z) := by rw [← hnorm_E]
      _ = algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val)⁻¹ *
            algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
            (finAdeleIncl P.F (P.E s) b₀.val * (P.α s).val) *
            (star (finAdeleIncl P.F (P.E s) b₀.val) * star (P.α s).val) * z := by ring
  rw [stdLattice.selfDualAddChar_apply, ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit σ (P.E s)]
  change (ψf (P.E s) (finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
      (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) * (P.α s).val * star (P.α s).val * z)) : ℂ) =
    (ψf (P.E s) (algebraMap (P.E s) (𝔸f (P.E s)) jW * αW.val * star αW.val * z) : ℂ)
  rw [h_coeff]

/-- `RawOneSidedCMThetaConjugation` implies the minimal `ExistentialCMThetaConjugation`
(deriving `selfDualAddChar` from `(π₀, b₀, hnorm₀, hW_j, hW_α)` and discarding the bottom-descent
clauses, which are no longer needed once `norm_map_smul_vacElem_le_of_torsion_bound_unitary`
transports onto a Banaszczyk-bounded `W₁`). -/
theorem existentialCMThetaConjugation_of_raw
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ}
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (h_raw : ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s s₀ F μ_emb) :
    ExistentialCMThetaConjugation P s s₀ F μ_emb := by
  intro σ
  obtain ⟨π₀, b₀, W, hnorm₀, _, hW_j, hW_α, hsemi, t, ht, hμ, hJ⟩ := h_raw σ
  exact ⟨W, t, selfDualAddChar_eq_of_rawActualClass P s σ W hnorm₀ hW_j hW_α, hsemi, ht, hμ, hJ⟩

/-- **Single-`σ` raw Shimura reduction into `ERH.HasOneSidedConjugateDatumAt` (`carbon-30` +
`carbon-15` + `carbon-5`):**
routes directly through `hasOneSidedConjugateDatumAt_of_existential` (using
`ERH.PhysicalTransport.exists_isJetConjugationToPi_of_existential_rankOne` &
`norm_map_smul_vacElem_le_of_torsion_bound_unitary` LIVE on `ERH.main_of_thetaModel_cubicalSections`!). -/
theorem hasOneSidedConjugateDatumAt_of_rawShimura
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} (hs₀ : ∀ τ : P.Φ s, s₀ τ ≠ 0)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (hμ_ge : ∀ τ : P.Φ s,
      -Real.log (P.bigOmega s) ≤ avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ))
    {M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ}
    (h_torsion : P.HasIntegralVacuum →
      ∀ σ : ℂ ≃+* ℂ, ∃ M₁ : ℝ, 0 ≤ M₁ ∧
        (∀ γ : Unit → P.E s,
          ‖σ (ratShift γ (P.vacuumScale s • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ M₁) ∧
        ∀ C : ℕ, M₁ ^ C *
          Real.exp (((Core.numInfPlaces (P.E s) : ℝ) * C + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) ≤
          Real.exp (M_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom C))
    (h_raw : ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s s₀ F μ_emb) :
    let inc : F →ₐ[ℚ] conjClosure F := IntermediateField.inclusion (le_conjClosure F)
    ERH.HasOneSidedConjugateDatumAt P s s₀ (conjClosure F)
      (fun emb τ ↦ μ_emb (emb.comp inc) τ) (fun emb C ↦ M_emb (emb.comp inc) C) :=
  hasOneSidedConjugateDatumAt_of_existential hs₀ hμ_ge h_torsion
    (existentialCMThetaConjugation_of_raw h_raw)

/-- **Automorphism invariance of `avgOverComplexEmbs F` (left action of `ℂ ≃+* ℂ`):**
Post-composing embeddings `F →ₐ[ℚ] ℂ` by any `σ : ℂ ≃+* ℂ` is a bijection on `F →ₐ[ℚ] ℂ`,
hence preserves `avgOverComplexEmbs F` identically (generalizing `avgOverComplexEmbs_comp_starRingAut_eq`). -/
theorem avgOverComplexEmbs_comp_ringEquiv_eq
    {F : IntermediateField ℚ ℂ} [NumberField F] (σ : ℂ ≃+* ℂ) (f : (F →ₐ[ℚ] ℂ) → ℝ) :
    avgOverComplexEmbs F (fun emb ↦ f (σ.toRingHom.comp emb.toRingHom).toRatAlgHom) =
      avgOverComplexEmbs F f := by
  let e : (F →ₐ[ℚ] ℂ) ≃ (F →ₐ[ℚ] ℂ) :=
    { toFun := fun emb ↦ (σ.toRingHom.comp emb.toRingHom).toRatAlgHom
      invFun := fun emb ↦ (σ.symm.toRingHom.comp emb.toRingHom).toRatAlgHom
      left_inv := fun emb ↦ AlgHom.ext fun x ↦ by simp
      right_inv := fun emb ↦ AlgHom.ext fun x ↦ by simp }
  simp only [New.avgOverComplexEmbs]
  congr 1
  exact Equiv.sum_comp e f

/-- **Automorphism invariance of `avgOverComplexEmbs F` (right action of `F ≃ₐ[ℚ] F`):**
Pre-composing embeddings `F →ₐ[ℚ] ℂ` by any `eF : F ≃ₐ[ℚ] F` is a bijection on `F →ₐ[ℚ] ℂ`,
hence preserves `avgOverComplexEmbs F` identically. -/
theorem avgOverComplexEmbs_comp_algEquiv_eq
    {F : IntermediateField ℚ ℂ} [NumberField F] (eF : F ≃ₐ[ℚ] F) (f : (F →ₐ[ℚ] ℂ) → ℝ) :
    avgOverComplexEmbs F (fun emb ↦ f (emb.comp eF.toAlgHom)) = avgOverComplexEmbs F f := by
  let e : (F →ₐ[ℚ] ℂ) ≃ (F →ₐ[ℚ] ℂ) :=
    { toFun := fun emb ↦ emb.comp eF.toAlgHom
      invFun := fun emb ↦ emb.comp eF.symm.toAlgHom
      left_inv := fun emb ↦ AlgHom.ext fun x ↦ by simp
      right_inv := fun emb ↦ AlgHom.ext fun x ↦ by simp }
  simp only [New.avgOverComplexEmbs]
  congr 1
  exact Equiv.sum_comp e f

open scoped Classical in
/-- **Unconditional stage-place transitivity on `P.Φ s` for EVERY totally real `k` (`carbon-21`):**
For any two places `τ₁ τ₂ : P.Φ s` of the induced CM type of `P.E s`, there exist
`σ : ℂ ≃+* ℂ` preserving the stage CM type (`P.PreservesCMType s σ`) and
`g : P.E s ≃ₐ[P.F] P.E s` such that `∀ x : P.E s, σ (Φ τ₁ x) = Φ τ₂ (g x)`. -/
theorem exists_aut_and_gal_map_stagePlace
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (τ₁ τ₂ : P.Φ s) :
    ∃ (σ : ℂ ≃+* ℂ) (_ : P.PreservesCMType s σ) (g : P.E s ≃ₐ[P.F] P.E s),
      ∀ x : P.E s, σ (Φ τ₁ x) = Φ τ₂ (g x) := by
  let φ₁ : P.F →ₐ[ℚ] ℂ := ((Φ τ₁).comp (algebraMap P.F (P.E s))).toRatAlgHom
  let φ₂ : P.F →ₐ[ℚ] ℂ := ((Φ τ₂).comp (algebraMap P.F (P.E s))).toRatAlgHom
  have hφ₁ : φ₁ ∈ P.vacuumBottomCMType.1 := by
    simp only [Parameters.vacuumBottomCMType, Finset.mem_filter, Finset.mem_univ, true_and]
    exact P.phi_rE_im_pos s τ₁
  have hφ₂ : φ₂ ∈ P.vacuumBottomCMType.1 := by
    simp only [Parameters.vacuumBottomCMType, Finset.mem_filter, Finset.mem_univ, true_and]
    exact P.phi_rE_im_pos s τ₂
  obtain ⟨γ, hγΦ, hγφ⟩ := P.exists_gal_map_pointedBottomCMType
    P.vacuumBottomCMType P.vacuumBottomCMType hφ₁ hφ₂
  let L := New.galoisClosureC P.F
  have h_incl_inj : Function.Injective L.val.toRingHom := L.val.injective
  have h_γ_inj : Function.Injective (L.val.comp γ.toAlgHom).toRingHom :=
    L.val.injective.comp γ.injective
  obtain ⟨σ, hσ_ext⟩ := New.exists_ringEquiv_extend rfl L.val.toRingHom
    (L.val.comp γ.toAlgHom).toRingHom h_incl_inj h_γ_inj
  have hσ_gal (φ : P.F →ₐ[ℚ] ℂ) (x : P.F) : σ (φ x) = P.galActEmb γ φ x :=
    hσ_ext (New.toGaloisClosureC P.F φ.toRingHom x)
  have hσ_pres : P.PreservesCMType s σ := by
    intro v
    let φv : P.F →ₐ[ℚ] ℂ := ((Φ v).comp (algebraMap P.F (P.E s))).toRatAlgHom
    have hφv : φv ∈ P.vacuumBottomCMType.1 := by
      simp only [Parameters.vacuumBottomCMType, Finset.mem_filter, Finset.mem_univ, true_and]
      exact P.phi_rE_im_pos s v
    have hmem : P.galActEmb γ φv ∈ P.vacuumBottomCMType.1 := by
      have h1 : P.galActEmb γ φv ∈ (P.galActCMType γ P.vacuumBottomCMType).1 :=
        Finset.mem_image_of_mem _ hφv
      rwa [hγΦ] at h1
    simp only [Parameters.vacuumBottomCMType, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    change 0 < (σ (φv P.rF)).im
    rw [hσ_gal φv P.rF]
    exact hmem
  have h_on_F (y : P.F) : σ (Φ τ₁ (algebraMap P.F (P.E s) y)) = Φ τ₂ (algebraMap P.F (P.E s) y) := by
    change σ (φ₁ y) = φ₂ y
    rw [hσ_gal φ₁ y, hγφ]
  let : Algebra P.F ℂ := ((Φ τ₂).comp (algebraMap P.F (P.E s))).toAlgebra
  let f₂ : P.E s →ₐ[P.F] ℂ := { toRingHom := Φ τ₂, commutes' := fun _ ↦ rfl }
  let f₁ : P.E s →ₐ[P.F] ℂ :=
    { toRingHom := σ.toRingHom.comp (Φ τ₁)
      commutes' := fun y ↦ h_on_F y }
  have h_mem (x : P.E s) : f₁ x ∈ f₂.fieldRange := by
    let fP : Polynomial P.F := minpoly P.F x
    have hmon : fP.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
    have hspl : (fP.map (algebraMap P.F (P.E s))).Splits :=
      Normal.splits (F := P.F) (K := P.E s) inferInstance x
    have hev : ((fP.map (algebraMap P.F (P.E s))).map f₂.toRingHom).eval (f₁ x) = 0 := by
      rw [Polynomial.map_map, show f₂.toRingHom.comp (algebraMap P.F (P.E s)) =
          algebraMap P.F ℂ from RingHom.ext fun c ↦ f₂.commutes c,
        Polynomial.eval_map, ← Polynomial.aeval_def]
      have h0 : Polynomial.aeval x fP = 0 := minpoly.aeval P.F x
      simpa [Polynomial.aeval_algHom_apply] using congrArg f₁ h0
    obtain ⟨y, hy⟩ := New.exists_map_eq_of_splits f₂.toRingHom (hmon.map _) hspl hev
    exact ⟨y, hy⟩
  let g₀ : P.E s →ₐ[P.F] P.E s :=
    (AlgEquiv.ofInjectiveField f₂).symm.toAlgHom.comp
      (f₁.codRestrict f₂.fieldRange.toSubalgebra h_mem)
  let g : P.E s ≃ₐ[P.F] P.E s :=
    AlgEquiv.ofBijective g₀
      ⟨g₀.injective, LinearMap.surjective_of_injective (f := g₀.toLinearMap) g₀.injective⟩
  refine ⟨σ, hσ_pres, g, fun x ↦ ?_⟩
  have happ : f₂ ((AlgEquiv.ofInjectiveField f₂).symm ⟨f₁ x, h_mem x⟩) = f₁ x :=
    congrArg Subtype.val
      (AlgEquiv.apply_symm_apply (AlgEquiv.ofInjectiveField f₂) ⟨f₁ x, h_mem x⟩)
  exact happ.symm

/-- **Place-independence of `avgOverComplexEmbs F` from Galois equivariance (right `F`-action):** -/
theorem avgOverComplexEmbs_const_of_stagePlace_equivariant
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {F : IntermediateField ℚ ℂ} [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (h_eqv : ∀ (σ : ℂ ≃+* ℂ) (_ : P.PreservesCMType s σ) (g : P.E s ≃ₐ[P.F] P.E s)
      (τ₁ τ₂ : P.Φ s), (∀ x : P.E s, σ (Φ τ₁ x) = Φ τ₂ (g x)) →
      ∃ eF : F ≃ₐ[ℚ] F, ∀ emb : F →ₐ[ℚ] ℂ, μ_emb (emb.comp eF.toAlgHom) τ₂ = μ_emb emb τ₁)
    (τ₁ τ₂ : P.Φ s) :
    avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ₁) =
      avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ₂) := by
  obtain ⟨σ, hσ, g, hmap⟩ := exists_aut_and_gal_map_stagePlace P s τ₁ τ₂
  obtain ⟨eF, heF⟩ := h_eqv σ hσ g τ₁ τ₂ hmap
  rw [← avgOverComplexEmbs_comp_algEquiv_eq eF (fun emb ↦ μ_emb emb τ₂)]
  exact congrArg (avgOverComplexEmbs F) (funext fun emb ↦ (heF emb).symm)

/-- **Place-independence of `avgOverComplexEmbs F` from left `ℂ`-action equivariance:** -/
theorem avgOverComplexEmbs_const_of_stagePlace_left_equivariant
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {F : IntermediateField ℚ ℂ} [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (h_eqv : ∀ (σ : ℂ ≃+* ℂ) (_ : P.PreservesCMType s σ) (g : P.E s ≃ₐ[P.F] P.E s)
      (τ₁ τ₂ : P.Φ s), (∀ x : P.E s, σ (Φ τ₁ x) = Φ τ₂ (g x)) →
      ∀ emb : F →ₐ[ℚ] ℂ,
        μ_emb ((σ.toRingHom.comp emb.toRingHom).toRatAlgHom) τ₂ = μ_emb emb τ₁)
    (τ₁ τ₂ : P.Φ s) :
    avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ₁) =
      avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ₂) := by
  obtain ⟨σ, hσ, g, hmap⟩ := exists_aut_and_gal_map_stagePlace P s τ₁ τ₂
  rw [← avgOverComplexEmbs_comp_ringEquiv_eq σ (fun emb ↦ μ_emb emb τ₂)]
  exact congrArg (avgOverComplexEmbs F) (funext fun emb ↦ (h_eqv σ hσ g τ₁ τ₂ hmap emb).symm)

/-- **Unconditional discriminant-ratio identity for the stage determinant height (`carbon-21`):** -/
theorem detHeight_discrRatio_eq_halfIdeal_add_discrK
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {I_half : Ideal (𝓞 (P.E s))}
    (hI_half : I_half * I_half.map (starRingEnd (𝓞 (P.E s))) =
      differentIdeal (𝓞 P.F) (𝓞 (P.E s))) :
    (1 / 2 : ℝ) * Real.log ((NumberField.discr (P.E s)).natAbs : ℝ) -
        (Module.finrank P.F (P.E s) : ℝ) / 2 *
          Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) =
      Real.log (I_half.absNorm : ℝ) +
        (Module.finrank P.F (P.E s) : ℝ) / 2 * Real.log ((NumberField.discr k).natAbs : ℝ) := by
  obtain ⟨I₀, _, _, hI₀_sq, hI₀_log⟩ := ERH.VacuumDescent.exists_halfRelDifferent_ideal P s
  have h_norm_eq : I_half.absNorm = I₀.absNorm := by
    let conjE_alg : P.E s ≃ₐ[ℚ] P.E s := (IsCMField.complexConj (P.E s)).restrictScalars ℚ
    let conjE : 𝓞 (P.E s) ≃+* 𝓞 (P.E s) :=
      NumberField.RingOfIntegers.mapRingEquiv conjE_alg.toRingEquiv
    have hconjE_eq : conjE.toRingHom = starRingEnd (𝓞 (P.E s)) := by
      ext x
      change IsCMField.complexConj (P.E s) x.val = (star x : 𝓞 (P.E s)).val
      rw [New.coe_star_ringOfIntegers]; rfl
    have hnorm_conj : Ideal.absNorm (I_half.map conjE.toRingHom) = I_half.absNorm := by
      have hq : (𝓞 (P.E s) ⧸ I_half) ≃+* (𝓞 (P.E s) ⧸ I_half.map conjE.toRingHom) :=
        Ideal.quotientEquiv I_half (I_half.map conjE.toRingHom) conjE rfl
      rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot, Submodule.cardQuot,
        AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
      exact (Nat.card_congr hq.toEquiv).symm
    have h_sq : I_half.absNorm ^ 2 = I₀.absNorm ^ 2 := by
      have h1 := congrArg Ideal.absNorm hI_half
      rw [map_mul, ← hconjE_eq, hnorm_conj, ← sq] at h1
      exact h1.trans hI₀_sq.symm
    nlinarith
  have h_dk_pos : (0 : ℝ) < ((NumberField.discr k).natAbs : ℝ) :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero k))
  have h_Pd_pos : (0 : ℝ) < (P.d : ℝ) := Nat.cast_pos.2 P.d_prime.pos
  have h_fin_E : (Module.finrank ℚ (P.E s) : ℝ) =
      2 * (Core.numInfPlaces (P.E s) : ℝ) := by
    exact_mod_cast (New.finrank_eq_two_mul_card_infinitePlace (P.E s))
  have h_fin_F : Module.finrank ℚ P.F = 2 * Module.finrank ℚ k := by
    rw [← Module.finrank_mul_finrank ℚ k P.F, P.finrank_k_F, mul_comm]
  have h_num_E : Core.numInfPlaces (P.E s) =
      Module.finrank ℚ k * Module.finrank P.F (P.E s) := by
    have h2 : 2 * Core.numInfPlaces (P.E s) =
        2 * (Module.finrank ℚ k * Module.finrank P.F (P.E s)) := by
      calc 2 * Core.numInfPlaces (P.E s) = Module.finrank ℚ (P.E s) :=
            (New.finrank_eq_two_mul_card_infinitePlace (P.E s)).symm
        _ = Module.finrank ℚ P.F * Module.finrank P.F (P.E s) :=
            (Module.finrank_mul_finrank ℚ P.F (P.E s)).symm
        _ = 2 * (Module.finrank ℚ k * Module.finrank P.F (P.E s)) := by rw [h_fin_F]; ring
    exact Nat.eq_of_mul_eq_mul_left two_pos h2
  have h_log_dE : Real.log ((NumberField.discr (P.E s)).natAbs : ℝ) =
      2 * (Core.numInfPlaces (P.E s) : ℝ) * Real.log (NumberField.rootDiscr (P.E s)) := by
    have hdisc := New.abs_discr_eq_rootDiscr_pow (K := P.E s)
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ← pow_mul, mul_comm _ 2] at hdisc
    rw [hdisc, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have h_log_dF : Real.log ((NumberField.discr P.F).natAbs : ℝ) =
      2 * (Module.finrank ℚ k : ℝ) * Real.log (NumberField.rootDiscr P.F) := by
    have hdisc := New.abs_discr_eq_rootDiscr_pow (K := P.F)
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ← pow_mul, mul_comm _ 2,
      ← New.finrank_eq_two_mul_card_infinitePlace, h_fin_F] at hdisc
    rw [hdisc, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have h_log_sq : Real.log ((NumberField.discr P.F).natAbs : ℝ) =
      Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) +
        Real.log ((NumberField.discr k).natAbs : ℝ) := by
    rw [← Real.log_mul (mul_pos h_dk_pos h_Pd_pos).ne' h_dk_pos.ne', P.natAbs_discr_F_eq,
      Nat.cast_mul, Nat.cast_pow, sq]
    congr 1; ring
  have h_rd_div : Real.log (NumberField.rootDiscr (P.E s) / NumberField.rootDiscr P.F) =
      Real.log (NumberField.rootDiscr (P.E s)) - Real.log (NumberField.rootDiscr P.F) :=
    Real.log_div (New.rootDiscr_pos (K := P.E s)).ne' (New.rootDiscr_pos (K := P.F)).ne'
  have hI_log : Real.log (I_half.absNorm : ℝ) =
      (Core.numInfPlaces (P.E s) : ℝ) *
        (Real.log (NumberField.rootDiscr (P.E s)) - Real.log (NumberField.rootDiscr P.F)) := by
    rw [h_norm_eq]
    have hne : (Core.numInfPlaces (P.E s) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (by
        rw [h_num_E]
        exact mul_ne_zero Module.finrank_pos.ne' Module.finrank_pos.ne')
    rw [h_rd_div, h_fin_E] at hI₀_log
    have h1 : Real.log (I₀.absNorm : ℝ) / (Core.numInfPlaces (P.E s) : ℝ) =
        Real.log (NumberField.rootDiscr (P.E s)) - Real.log (NumberField.rootDiscr P.F) := by
      have : 2 * (Real.log (I₀.absNorm : ℝ) / (2 * (Core.numInfPlaces (P.E s) : ℝ))) =
          Real.log (I₀.absNorm : ℝ) / (Core.numInfPlaces (P.E s) : ℝ) := by field_simp [hne]
      linarith
    rw [mul_comm]
    exact (div_eq_iff hne).1 h1
  rw [h_log_dE, hI_log]
  have h_num_cast : (Core.numInfPlaces (P.E s) : ℝ) =
      (Module.finrank ℚ k : ℝ) * (Module.finrank P.F (P.E s) : ℝ) := by
    exact_mod_cast h_num_E
  rw [h_num_cast]
  nlinarith [h_log_dF, h_log_sq]

/-- **Unconditional stage determinant-height identity from `YuanZhangAveraged` ALONE (ZERO `YuanZhangMarked`, `carbon-21`):** -/
theorem two_mul_stageHeight_add_discrRatio_eq_card_mul_neg_log_bigOmega
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {h_tot : P.BottomCMType → ℝ}
    (hAvg : ERH.YuanZhangAveraged P h_tot) :
    2 * (Module.finrank P.F (P.E s) : ℝ) * h_tot P.vacuumBottomCMType +
        (1 / 2 : ℝ) * Real.log ((NumberField.discr (P.E s)).natAbs : ℝ) -
        (Module.finrank P.F (P.E s) : ℝ) / 2 *
          Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) =
      (Core.numInfPlaces (P.E s) : ℝ) * (-Real.log (P.bigOmega s)) := by
  have h_dk_pos : (0 : ℝ) < ((NumberField.discr k).natAbs : ℝ) :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero k))
  have h_Pd_pos : (0 : ℝ) < (P.d : ℝ) := Nat.cast_pos.2 P.d_prime.pos
  have h_ratio : ((NumberField.discr P.F).natAbs : ℝ) / ((NumberField.discr k).natAbs : ℝ) =
      ((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ) := by
    rw [P.natAbs_discr_F_eq, Nat.cast_mul, Nat.cast_pow, sq]
    field_simp [h_dk_pos.ne']
  have h_tot_val : h_tot P.vacuumBottomCMType =
      (1 / 4 : ℝ) * Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) +
        (Module.finrank ℚ k : ℝ) / 2 * (-P.colmezConst - Real.log (2 * Real.pi)) := by
    have hbot := ERH.VacuumDescent.bottomTotalHeight_eq_of_yuanZhang hAvg P.vacuumBottomCMType
    have hrefl := P.averagedColmez_reflection_quadChar
    have habs : ((|NumberField.discr k| : ℤ) : ℝ) = ((NumberField.discr k).natAbs : ℝ) := by
      rw [Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs] at hrefl
    rw [h_ratio] at hbot
    linarith
  have h_num_E : (Core.numInfPlaces (P.E s) : ℝ) =
      (Module.finrank ℚ k : ℝ) * (Module.finrank P.F (P.E s) : ℝ) := by
    have h_fin_F : Module.finrank ℚ P.F = 2 * Module.finrank ℚ k := by
      rw [← Module.finrank_mul_finrank ℚ k P.F, P.finrank_k_F, mul_comm]
    have h2 : 2 * Core.numInfPlaces (P.E s) =
        2 * (Module.finrank ℚ k * Module.finrank P.F (P.E s)) := by
      calc 2 * Core.numInfPlaces (P.E s) = Module.finrank ℚ (P.E s) :=
            (New.finrank_eq_two_mul_card_infinitePlace (P.E s)).symm
        _ = Module.finrank ℚ P.F * Module.finrank P.F (P.E s) :=
            (Module.finrank_mul_finrank ℚ P.F (P.E s)).symm
        _ = 2 * (Module.finrank ℚ k * Module.finrank P.F (P.E s)) := by rw [h_fin_F]; ring
    exact_mod_cast Nat.eq_of_mul_eq_mul_left two_pos h2
  have h_log_dE : Real.log ((NumberField.discr (P.E s)).natAbs : ℝ) =
      2 * (Core.numInfPlaces (P.E s) : ℝ) * Real.log (NumberField.rootDiscr (P.E s)) := by
    have hdisc := New.abs_discr_eq_rootDiscr_pow (K := P.E s)
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ← pow_mul, mul_comm _ 2] at hdisc
    rw [hdisc, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have h_log_big : Real.log (P.bigOmega s) =
      P.colmezConst + Real.log (2 * Real.pi) - Real.log (NumberField.rootDiscr (P.E s)) := by
    rw [Parameters.bigOmega, Real.log_mul (Real.exp_pos _).ne'
      (div_pos (by positivity) (New.rootDiscr_pos (K := P.E s))).ne', Real.log_exp,
      Real.log_div (by positivity) (New.rootDiscr_pos (K := P.E s)).ne']
    ring
  rw [h_tot_val, h_log_dE, h_log_big, h_num_E]
  ring

open CategoryTheory in
open scoped nonZeroDivisors in
/-- **Discharge of `hμ_mark` AND complete elimination of `YuanZhangMarked` from `YuanZhangAveraged`
alone + place-symmetry + stage cotangent determinant height on `halfIdealModule P s` (`carbon-21`):** -/
theorem avgOverComplexEmbs_eq_neg_log_bigOmega_of_detHeight
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {F : IntermediateField ℚ ℂ} [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0)
    (H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (hμ_const : ∀ τ₁ τ₂ : P.Φ s,
      avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ₁) =
        avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ₂))
    (hμ_det :
      ∑ τ : P.Φ s, avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ) =
        2 * (H P.vacuumBottomCMType).height
            (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)) +
          (1 / 2 : ℝ) * Real.log ((NumberField.discr (P.E s)).natAbs : ℝ) -
          (Module.finrank P.F (P.E s) : ℝ) / 2 *
            Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)))
    (τ : P.Φ s) :
    avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ) = -Real.log (P.bigOmega s) := by
  have hstage :
      (H P.vacuumBottomCMType).height
          (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)) =
        (Module.finrank P.F (P.E s) : ℝ) *
          (H P.vacuumBottomCMType).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F)) := by
    have h1 := ERH.VacuumDescent.inducedHeight_eq_finrank_mul_colmez P s hAvg
      (fun _ ↦ P.vacuumBottomCMType)
      (ERH.VacuumDescent.halfIdeal_stableHeightProduct P s J hJ (H P.vacuumBottomCMType))
    have h2 := ERH.VacuumDescent.bottomTotalHeight_eq_of_yuanZhang hAvg P.vacuumBottomCMType
    rw [h1, h2]
    rfl
  have hsum : ∑ τ' : P.Φ s, avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ') =
      (Core.numInfPlaces (P.E s) : ℝ) * avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ) := by
    rw [Finset.sum_congr rfl fun τ' _ ↦ hμ_const τ' τ, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have h_id := two_mul_stageHeight_add_discrRatio_eq_card_mul_neg_log_bigOmega P s hAvg
  have hcard_ne : (Core.numInfPlaces (P.E s) : ℝ) ≠ 0 := by
    have hpos : 0 < Core.numInfPlaces (P.E s) := by
      have : 2 * Core.numInfPlaces (P.E s) = Module.finrank ℚ (P.E s) :=
        (New.finrank_eq_two_mul_card_infinitePlace (P.E s)).symm
      have hfin : 0 < Module.finrank ℚ (P.E s) := Module.finrank_pos
      omega
    exact Nat.cast_ne_zero.2 hpos.ne'
  apply mul_left_cancel₀ hcard_ne
  rw [← hsum, hμ_det, hstage, ← mul_assoc, h_id]

open scoped Classical in
/-- **Profile-uniform, model-free, bottom-descent-free eventual `ERH.HasOneSidedConjugateDatum`
directly from minimal `ExistentialCMThetaConjugation` (`∃ W`, ZERO `π₀, b₀, hnorm₀, him₀, hW_j,
hW_α, hrate`) + `hμ_avg` (`carbon-29` `FirstMapVacuumBound` + `carbon-15`
`norm_map_smul_vacElem_le_of_torsion_bound_unitary`):** -/
theorem eventually_hasOneSidedConjugateDatum_of_existential
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} (S : P.SourceProfile)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {s₁ : ℕ}
    (hμ_avg : ∀ s : ℕ, s₁ ≤ s → ∀ τ : P.Φ s,
      avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) = -Real.log (P.bigOmega s))
    (h_ex : ∀ s : ℕ, s₁ ≤ s →
      ExistentialCMThetaConjugation P s (S.val s) (F s) (μ_emb s)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (S.val s) := by
  obtain ⟨s₁', hs₁'⟩ := ERH.FirstMapVacuumBound.exists_firstMap_torsionBound P
  refine ⟨max s₁' s₁, fun s hs ↦ ?_⟩
  have hs₁'_le : s₁' ≤ s := (le_max_left s₁' s₁).trans hs
  have hs₁_le : s₁ ≤ s := (le_max_right s₁' s₁).trans hs
  obtain ⟨K_v, _, M_v, hM_v_avg, h_tor_v⟩ := hs₁' s hs₁'_le
  let F_tot : IntermediateField ℚ ℂ := F s ⊔ K_v
  have _ : NumberField F_tot :=
    { to_finiteDimensional := IntermediateField.finiteDimensional_sup (F s) K_v }
  have hle_F : F s ≤ F_tot := le_sup_left
  have hle_K : K_v ≤ F_tot := le_sup_right
  let μ_tot : (F_tot →ₐ[ℚ] ℂ) → P.Φ s → ℝ :=
    fun emb τ ↦ μ_emb s (emb.comp (IntermediateField.inclusion hle_F)) τ
  let M_tot : (F_tot →ₐ[ℚ] ℂ) → ℕ → ℝ :=
    fun emb C ↦ M_v (emb.comp (IntermediateField.inclusion hle_K)) C
  have hcomp_F (σ : ℂ ≃+* ℂ) :
      (σ.toRingHom.comp F_tot.val.toRingHom).toRatAlgHom.comp (IntermediateField.inclusion hle_F) =
        (σ.toRingHom.comp (F s).val.toRingHom).toRatAlgHom :=
    AlgHom.ext fun _ ↦ rfl
  have hcomp_K (σ : ℂ ≃+* ℂ) :
      (σ.toRingHom.comp F_tot.val.toRingHom).toRatAlgHom.comp (IntermediateField.inclusion hle_K) =
        (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom :=
    AlgHom.ext fun _ ↦ rfl
  have hM_tot_avg (C : ℕ) :
      avgOverComplexEmbs F_tot (fun emb ↦ M_tot emb C) ≤ P.constantBound * (P.q₁ s * C + 1) ^ 2 := by
    rw [avgOverComplexEmbs_comap hle_K (fun emb ↦ M_v emb C)]
    exact hM_v_avg C
  have hμ_tot_eq (τ : P.Φ s) :
      avgOverComplexEmbs F_tot (fun emb ↦ μ_tot emb τ) = -Real.log (P.bigOmega s) := by
    rw [avgOverComplexEmbs_comap hle_F (fun emb ↦ μ_emb s emb τ)]
    exact hμ_avg s hs₁_le τ
  have h_ex_tot : ExistentialCMThetaConjugation P s (S.val s) F_tot μ_tot := by
    intro σ
    obtain ⟨W_raw, t_raw, hsd, hsemi, ht_raw, hμ_raw, hJ_raw⟩ := h_ex s hs₁_le σ
    refine ⟨W_raw, t_raw, hsd, hsemi, ht_raw, fun τ ↦ ?_, hJ_raw⟩
    simpa only [μ_tot, hcomp_F σ] using hμ_raw τ
  have h_torsion_tot : P.HasIntegralVacuum → ∀ σ : ℂ ≃+* ℂ, ∃ M₁ : ℝ, 0 ≤ M₁ ∧
      (∀ γ : Unit → P.E s,
        ‖σ (ratShift γ (P.vacuumScale s • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ M₁) ∧
      ∀ C : ℕ, M₁ ^ C *
        Real.exp (((Core.numInfPlaces (P.E s) : ℝ) * C + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) ≤
        Real.exp (M_tot (σ.toRingHom.comp F_tot.val.toRingHom).toRatAlgHom C) := by
    intro h_vac σ
    simpa only [M_tot, hcomp_K σ] using h_tor_v h_vac σ
  let inc : F_tot →ₐ[ℚ] conjClosure F_tot := IntermediateField.inclusion (le_conjClosure F_tot)
  exact ⟨conjClosure F_tot, inferInstance,
    fun emb τ ↦ μ_tot (emb.comp inc) τ,
    fun emb C ↦ M_tot (emb.comp inc) C,
    fun τ ↦ (avgOverComplexEmbs_comap (le_conjClosure F_tot)
      (fun emb ↦ μ_tot emb τ)).trans (hμ_tot_eq τ),
    fun C ↦ (avgOverComplexEmbs_comap (le_conjClosure F_tot)
      (fun emb ↦ M_tot emb C)).le.trans (hM_tot_avg C),
    hasOneSidedConjugateDatumAt_of_existential (S.ne_zero s) (fun τ ↦ (hμ_tot_eq τ).ge)
      h_torsion_tot h_ex_tot⟩

open scoped Classical in
/-- **Profile-uniform, model-free eventual `ERH.HasOneSidedConjugateDatum` directly from
non-vacuous `RawOneSidedCMThetaConjugation` (`∃ W`) + `hμ_avg` (`carbon-29` `FirstMapVacuumBound`):**
works for **every** `S : P.SourceProfile` with **zero** `ERH.ThetaModel`, **zero** `h_prim`,
**zero** `ThetaModelSection`, **zero** Bost–Moret-Bailly, and **zero** archimedean stage-bound
hypotheses — discharging `h_torsion` and `hM_avg` via
`ERH.FirstMapVacuumBound.exists_firstMap_torsionBound` (self-bootstrapped from `P.HasIntegralVacuum`
at stage `0` + Lagrange 4-square tight frame + algebraic-integer log-mean positivity). -/
theorem eventually_hasOneSidedConjugateDatum_of_rawShimura
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} (S : P.SourceProfile)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {s₁ : ℕ}
    (hμ_avg : ∀ s : ℕ, s₁ ≤ s → ∀ τ : P.Φ s,
      avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) = -Real.log (P.bigOmega s))
    (h_raw : ∀ s : ℕ, s₁ ≤ s →
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (S.val s) (F s) (μ_emb s)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (S.val s) :=
  eventually_hasOneSidedConjugateDatum_of_existential S F μ_emb hμ_avg
    (fun s hs ↦ existentialCMThetaConjugation_of_raw (h_raw s hs))

open CategoryTheory AlgebraicGeometry in
open scoped Classical nonZeroDivisors in
/-- **Profile-uniform, model-free eventual `ERH.HasOneSidedConjugateDatum` from
`RawOneSidedCMThetaConjugation` (`∃ W`) + `detHeight` + `YuanZhangAveraged` (`carbon-29`):**
works for **every** `S : P.SourceProfile` with **zero** `ERH.ThetaModel`, **zero** `h_prim`,
**zero** `ThetaModelSection`, and **zero** archimedean stage-bound hypotheses. -/
theorem eventually_hasOneSidedConjugateDatum_of_rawShimura_and_detHeight
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} (S : P.SourceProfile)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0)
    (H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {s₁ : ℕ}
    (hμ_const : ∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
      avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂))
    (hμ_det : ∀ s : ℕ, s₁ ≤ s →
      ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
        2 * (H P.vacuumBottomCMType).height
            (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)) +
          (1 / 2 : ℝ) * Real.log ((NumberField.discr (P.E s)).natAbs : ℝ) -
          (Module.finrank P.F (P.E s) : ℝ) / 2 *
            Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)))
    (h_raw : ∀ s : ℕ, s₁ ≤ s →
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (S.val s) (F s) (μ_emb s)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (S.val s) :=
  eventually_hasOneSidedConjugateDatum_of_rawShimura S F μ_emb
    (fun s hs τ ↦ avgOverComplexEmbs_eq_neg_log_bigOmega_of_detHeight P s (μ_emb s) J hJ H hAvg
      (hμ_const s hs) (hμ_det s hs) τ)
    h_raw

open CategoryTheory AlgebraicGeometry in
open scoped Classical nonZeroDivisors in
/-- **Core single-`σ` raw Shimura + cubical-sections constructor (from some stage `s₁` on,
`lead-c 04:30 UTC` Item 4) taking ONLY
`hμ_avg : ∀ s, s₁ ≤ s → ∀ τ, avgOverComplexEmbs (F s) (μ_emb s · τ) = -Real.log (P.bigOmega s)` and
`h_raw : ∀ s, s₁ ≤ s → RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)`:** -/
theorem eventually_hasOneSidedConjugateDatum_of_rawShimura_avgNegLogBigOmega_and_cubicalSections
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (_J : FractionalIdeal (𝓞 P.F)⁰ P.F) (_hJ : _J ≠ 0)
    (_H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (_hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (_H Φ).height (ModuleCat.of (𝓞 P.F) ↥(_J : Submodule (𝓞 P.F) P.F))))
    (_sections : ∀ s : ℕ,
      ERH.VacuumDescent.CubicalFibreModel.ThetaModelSection P s (TM s) (_H P.vacuumBottomCMType))
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {s₁ : ℕ}
    (hμ_avg : ∀ s : ℕ, s₁ ≤ s → ∀ τ : P.Φ s,
      avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) = -Real.log (P.bigOmega s))
    (h_raw : ∀ s : ℕ, s₁ ≤ s →
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper :=
  eventually_hasOneSidedConjugateDatum_of_rawShimura (ERH.ThetaModel.sourceProfile TM) F μ_emb
    hμ_avg h_raw

open CategoryTheory AlgebraicGeometry in
open scoped Classical nonZeroDivisors in
/-- **Unified single-`σ` raw Shimura + `YuanZhangMarked` cubical-sections constructor (from some
stage `s₁` on):** -/
theorem eventually_hasOneSidedConjugateDatum_of_rawShimura_yuanZhangMarked_and_cubicalSections
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0)
    (H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (sections : ∀ s : ℕ,
      ERH.VacuumDescent.CubicalFibreModel.ThetaModelSection P s (TM s) (H P.vacuumBottomCMType))
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {h_mark : ∀ Φ : P.BottomCMType, Φ.1 → ℝ}
    (hMark : ERH.YuanZhangMarked P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))) h_mark)
    (Φ_bot : P.BottomCMType) (τ_bot : Φ_bot.1)
    {s₁ : ℕ}
    (hμ_mark : ∀ s : ℕ, s₁ ≤ s → ∀ τ : P.Φ s,
      avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
        2 * h_mark Φ_bot τ_bot +
          Real.log (NumberField.rootDiscr (P.E s) / NumberField.rootDiscr P.F))
    (h_raw : ∀ s : ℕ, s₁ ≤ s →
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper :=
  eventually_hasOneSidedConjugateDatum_of_rawShimura_avgNegLogBigOmega_and_cubicalSections
    TM J hJ H hAvg sections F μ_emb
    (fun s hs τ ↦ by
      rw [hμ_mark s hs τ, two_mul_bottomMarkedHeight_add_log_rootDiscr_div_eq_neg_log_bigOmega P s
        hAvg hMark Φ_bot τ_bot])
    h_raw

open CategoryTheory AlgebraicGeometry in
open scoped Classical nonZeroDivisors in
/-- **FLAGSHIP `YuanZhangMarked`-FREE, single-`σ` raw Shimura cubical-sections constructor (from
some stage `s₁` on, `carbon-30` + `carbon-21` + `carbon-15` + `carbon-29` + `carbon-5`,
`lead-c 04:30 UTC` Item 4):**
Eliminates ALL 30+ auxiliary conjugate-datum hypotheses (`π₀ᵢ, b₀ᵢ, hnorm₀ᵢ, him₀ᵢ, I_half, hI_half,
M_emb, hM_avg, h_torsion, ν_emb, hν_avg, s₀/h_stage`, the ENTIRE second target `σ₁, σ', W₂, t₂, F₂`
and lower-scale inequality, `4 ∣ π₀ - 1`, `uniformGaussianRate`, `selfDualAddChar`, rank-`n` `semichar`,
AND ALL 7 marked-height Yuan–Zhang fields `h_mark, h_conj, h_bar, h_yz, h_yz_thm1, ε, ψ` /
`YuanZhangMarked`), leaving ONLY (for `s ≥ s₁`):
1. `hμ_const` (place-independence of `avgOverComplexEmbs (F s) (μ_emb s · τ)`, reduced to Galois
   equivariance via `exists_aut_and_gal_map_stagePlace`),
2. `hμ_det` (total stage cotangent determinant height comparison on `halfIdealModule P s`), and
3. `h_raw : ∀ s ≥ s₁, ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)`
   (superseding the retired vacuous `*_of_singleSigma_*` wrappers). -/
theorem eventually_hasOneSidedConjugateDatum_of_rawShimura_detHeight_and_cubicalSections
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0)
    (H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (sections : ∀ s : ℕ,
      ERH.VacuumDescent.CubicalFibreModel.ThetaModelSection P s (TM s) (H P.vacuumBottomCMType))
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {s₁ : ℕ}
    (hμ_const : ∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
      avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂))
    (hμ_det : ∀ s : ℕ, s₁ ≤ s →
      ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
        2 * (H P.vacuumBottomCMType).height
            (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)) +
          (1 / 2 : ℝ) * Real.log ((NumberField.discr (P.E s)).natAbs : ℝ) -
          (Module.finrank P.F (P.E s) : ℝ) / 2 *
            Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)))
    (h_raw : ∀ s : ℕ, s₁ ≤ s →
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper :=
  eventually_hasOneSidedConjugateDatum_of_rawShimura_avgNegLogBigOmega_and_cubicalSections
    TM J hJ H hAvg sections F μ_emb
    (fun s hs τ ↦ avgOverComplexEmbs_eq_neg_log_bigOmega_of_detHeight P s (μ_emb s) J hJ H hAvg
      (hμ_const s hs) (hμ_det s hs) τ)
    h_raw

/-- **Zero-order + cubical/Rosati discharge of `ERH.IntrinsicWeil.IsRankOneVacuumJetConj`
(`carbon-15` `f103bd01c9e` `PhysicalThetaTransport` §10):**
instantiates `ERH.PhysicalTransport.isJetConjugateToPi_finVec_of_zeroOrder_and_cubicalRosati` at
`β = id` and the canonical CM-element pair `(a, b) = (Φ (P.rF), Φ (star P.rF))` (discharging `ha`,
`hb`, and `hab` unconditionally via `CMType.conjBy_Phi` and `ERH.PhysicalTransport.phi_rE_ne_phi_star_rE`),
eliminating ALL higher-derivative conjugation hypotheses and the finite-part witness `F_tgt`
(taking `F_tgt := c • (stdSpace E' Unit).vacElem`). -/
theorem isRankOneVacuumJetConj_of_zeroOrder_and_cubicalRosati
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} (σ : ℂ ≃+* ℂ)
    (W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (hsd : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W z)
    (hsemi : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) Unit _ _ W _
          (fun _ : Unit ↦ z))
    {t : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) → ℂ}
    (f : (MvPowerSeries (P.Φ s × Unit) ℂ)ˣ)
    (f' : (MvPowerSeries (InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) × Unit) ℂ)ˣ)
    (hf0 : MvPowerSeries.constantCoeff f.val = 1)
    (hf'0 : MvPowerSeries.constantCoeff f'.val = 1)
    {g : MvPowerSeries (P.Φ s × Unit) ℂ}
    {g' : MvPowerSeries (InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) × Unit) ℂ}
    (h_cub : f.val ^ 4 = g * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f.val)
    (h_cub' : f'.val ^ 4 = g' * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f'.val)
    (hg : g.map (σ : ℂ →+* ℂ) = g'.rename (Prod.map (placeEquivOfRingEquiv (P.E s) σ).symm id))
    (h_rosati :
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
      let rE : P.E s := algebraMap P.F (P.E s) P.rF
      (ERH.PhysicalTransport.rosatiRatio f
        (fun i : P.Φ s × Unit ↦ Φ i.1 rE)
        (fun j : P.Φ s × Unit ↦ Φ j.1 (star rE))).val.map (σ : ℂ →+* ℂ) =
      (ERH.PhysicalTransport.rosatiRatio f'
        (fun i : InfinitePlace E' × Unit ↦ Φ i.1 (rE : E'))
        (fun j : InfinitePlace E' × Unit ↦ Φ j.1 (star rE : E'))).val.rename
        (Prod.map id (Prod.map e.symm id)))
    {c : ℂ}
    (h_tor :
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
      let β : 𝔸f (P.E s) →+ 𝔸f E' := AddMonoidHom.id (𝔸f (P.E s))
      letI : WeilData E' := W
      ∀ γ : Unit → P.E s,
        ∃ (γ' : Unit → E')
          (_ : β ∘ finiteImage γ - finiteImage γ' ∈ stdLattice E' Unit)
          (N : ℕ) (_ : N ≠ 0)
          (B : MvPowerSeries (P.Φ s × Unit) ℂ)
          (B' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
          (F : MvPowerSeries (P.Φ s × Unit) ℂ)
          (F' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
          (S : MvPowerSeries (P.Φ s × Unit) ℂ)
          (S' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
          (val val' : ℂ),
          MvPowerSeries.constantCoeff B = 1 ∧
          MvPowerSeries.constantCoeff B' = 1 ∧
          IsUnit F ∧
          F.map (σ : ℂ →+* ℂ) = F'.rename (Prod.map e.symm id) ∧
          B ^ (N ^ 2) * F = MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f.val ∧
          B' ^ (N ^ 2) * F' = MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f'.val ∧
          S.map (σ : ℂ →+* ℂ) = S'.rename (Prod.map e.symm id) ∧
          (stdSpace (P.E s) Unit).jetSeriesPi s₀
            ((stdSpace (P.E s) Unit).ϱ (finVec (finiteImage γ)) (stdSpace (P.E s) Unit).vacElem) =
            val • (B * S) ∧
          (stdSpace E' Unit).jetSeriesPi t
            ((stdSpace E' Unit).ϱ (finVec (finiteImage γ')) (stdSpace E' Unit).vacElem) =
            val' • (B' * S') ∧
          σ val = c *
            ((@stdLattice.selfDualAddChar E' _ _ W
              (stdLattice.half (E := E') * star (β ∘ finiteImage γ - finiteImage γ') ⬝ᵥ
                finiteImage γ') : ℂ)⁻¹ *
              (@stdLattice.semichar E' Unit _ _ W _
                (β ∘ finiteImage γ - finiteImage γ'))⁻¹) * val') :
    @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ
      (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
      (placeEquivOfRingEquiv (P.E s) σ) W t := by
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
  let : WeilData E' := W
  refine ⟨c • (stdSpace E' Unit).vacElem,
    (stdSpace E' Unit).finitePart.smul_mem c Space.vacElem_mem_finitePart, ?_⟩
  let β : 𝔸f (P.E s) →+ 𝔸f E' := AddMonoidHom.id (𝔸f (P.E s))
  have h_semi' {u : Unit → 𝔸f (P.E s)} (hu : u ∈ stdLattice (P.E s) Unit) :
      σ (stdLattice.semichar (E := P.E s) u) =
        @stdLattice.semichar E' Unit _ _ W _ (β ∘ u) := by
    have hu_eq : u = fun _ : Unit ↦ u () := funext fun () ↦ rfl
    change σ (stdLattice.semichar (E := P.E s) u) = @stdLattice.semichar E' Unit _ _ W _ u
    rw [hu_eq]
    exact hsemi (u ()) (hu ())
  exact ERH.PhysicalTransport.isJetConjugateToPi_finVec_of_zeroOrder_and_cubicalRosati
    (stdSpace (P.E s) Unit) (stdSpace E' Unit) (σ := σ) (e := e) (s₀ := s₀) (t := t)
    (β := β) (fun hu ↦ hu) h_semi' (fun x y ↦ hsd _)
    f f' hf0 hf'0 h_cub h_cub' hg
    (a := fun i : P.Φ s × Unit ↦ Φ i.1 (algebraMap P.F (P.E s) P.rF))
    (b := fun j : P.Φ s × Unit ↦ Φ j.1 (star (algebraMap P.F (P.E s) P.rF)))
    (a' := fun i : InfinitePlace E' × Unit ↦ Φ i.1 (algebraMap P.F (P.E s) P.rF : E'))
    (b' := fun j : InfinitePlace E' × Unit ↦ Φ j.1 (star (algebraMap P.F (P.E s) P.rF) : E'))
    (fun i ↦ CMType.conjBy_Phi σ i.1 (algebraMap P.F (P.E s) P.rF))
    (fun j ↦ CMType.conjBy_Phi σ j.1 (star (algebraMap P.F (P.E s) P.rF)))
    (fun i j ↦ ERH.PhysicalTransport.phi_rE_ne_phi_star_rE P s i.1 j.1)
    h_rosati h_tor

/-- **Zero-order + cubical + 1-variable trace-one discharge of `IsRankOneVacuumJetConj` (`carbon-15`
`c02629ec4a5` `PhysicalThetaTransport` §10):**
instantiates `ERH.PhysicalTransport.isJetConjugateToPi_finVec_of_zeroOrder_and_cubicalTraceOne` at
`β = Φ (P.betaFInE s)` (discharging `hβ` via `CMType.conjBy_Phi` and `hβ_ne : Φ i β + Φ j β ≠ 1`
unconditionally from `0 < (Φ i (P.rE s)).im`!), eliminating ALL `A × A` Rosati hypotheses! -/
theorem isRankOneVacuumJetConj_of_zeroOrder_and_cubicalTraceOne
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} (σ : ℂ ≃+* ℂ)
    (W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (hsd : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W z)
    (hsemi : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) Unit _ _ W _
          (fun _ : Unit ↦ z))
    {t : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) → ℂ}
    (m : ℕ) (hm : m ≠ 0)
    (f : (MvPowerSeries (P.Φ s × Unit) ℂ)ˣ)
    (f' : (MvPowerSeries (InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) × Unit) ℂ)ˣ)
    (hf0 : MvPowerSeries.constantCoeff f.val = 1)
    (hf'0 : MvPowerSeries.constantCoeff f'.val = 1)
    {g : MvPowerSeries (P.Φ s × Unit) ℂ}
    {g' : MvPowerSeries (InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) × Unit) ℂ}
    (h_cub : f.val ^ 4 = g * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f.val)
    (h_cub' : f'.val ^ 4 = g' * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f'.val)
    (hg : g.map (σ : ℂ →+* ℂ) = g'.rename (Prod.map (placeEquivOfRingEquiv (P.E s) σ).symm id))
    (h_tr :
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
      let βE : P.E s := (P.betaFInE s : P.E s)
      (ERH.PhysicalTransport.traceOneRatioPow m f (fun i : P.Φ s × Unit ↦ Φ i.1 βE)).val.map
          (σ : ℂ →+* ℂ) =
        (ERH.PhysicalTransport.traceOneRatioPow m f'
          (fun i : InfinitePlace E' × Unit ↦ Φ i.1 (βE : E'))).val.rename (Prod.map e.symm id))
    {c : ℂ}
    (h_tor :
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
      let β : 𝔸f (P.E s) →+ 𝔸f E' := AddMonoidHom.id (𝔸f (P.E s))
      letI : WeilData E' := W
      ∀ γ : Unit → P.E s,
        ∃ (γ' : Unit → E')
          (_ : β ∘ finiteImage γ - finiteImage γ' ∈ stdLattice E' Unit)
          (N : ℕ) (_ : N ≠ 0)
          (B : MvPowerSeries (P.Φ s × Unit) ℂ)
          (B' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
          (F : MvPowerSeries (P.Φ s × Unit) ℂ)
          (F' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
          (S : MvPowerSeries (P.Φ s × Unit) ℂ)
          (S' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
          (val val' : ℂ),
          MvPowerSeries.constantCoeff B = 1 ∧
          MvPowerSeries.constantCoeff B' = 1 ∧
          IsUnit F ∧
          F.map (σ : ℂ →+* ℂ) = F'.rename (Prod.map e.symm id) ∧
          B ^ (N ^ 2) * F = MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f.val ∧
          B' ^ (N ^ 2) * F' = MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f'.val ∧
          S.map (σ : ℂ →+* ℂ) = S'.rename (Prod.map e.symm id) ∧
          (stdSpace (P.E s) Unit).jetSeriesPi s₀
            ((stdSpace (P.E s) Unit).ϱ (finVec (finiteImage γ)) (stdSpace (P.E s) Unit).vacElem) =
            val • (B * S) ∧
          (stdSpace E' Unit).jetSeriesPi t
            ((stdSpace E' Unit).ϱ (finVec (finiteImage γ')) (stdSpace E' Unit).vacElem) =
            val' • (B' * S') ∧
          σ val = c *
            ((@stdLattice.selfDualAddChar E' _ _ W
              (stdLattice.half (E := E') * star (β ∘ finiteImage γ - finiteImage γ') ⬝ᵥ
                finiteImage γ') : ℂ)⁻¹ *
              (@stdLattice.semichar E' Unit _ _ W _
                (β ∘ finiteImage γ - finiteImage γ'))⁻¹) * val') :
    @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ
      (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
      (placeEquivOfRingEquiv (P.E s) σ) W t := by
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
  let : WeilData E' := W
  refine ⟨c • (stdSpace E' Unit).vacElem,
    (stdSpace E' Unit).finitePart.smul_mem c Space.vacElem_mem_finitePart, ?_⟩
  let β_ad : 𝔸f (P.E s) →+ 𝔸f E' := AddMonoidHom.id (𝔸f (P.E s))
  have h_semi' {u : Unit → 𝔸f (P.E s)} (hu : u ∈ stdLattice (P.E s) Unit) :
      σ (stdLattice.semichar (E := P.E s) u) =
        @stdLattice.semichar E' Unit _ _ W _ (β_ad ∘ u) := by
    have hu_eq : u = fun _ : Unit ↦ u () := funext fun () ↦ rfl
    change σ (stdLattice.semichar (E := P.E s) u) = @stdLattice.semichar E' Unit _ _ W _ u
    rw [hu_eq]
    exact hsemi (u ()) (hu ())
  have hβ_im (τ : P.Φ s) : 0 < (Φ τ (P.betaFInE s : P.E s)).im := by
    have h2 : (2 : P.E s) * (P.betaFInE s : P.E s) - 1 = P.rE s := by
      have h : (2 * P.betaFInE s - 1 : 𝓞 (P.E s)) = P.rEInt s := by
        simp [New.Parameters.rEInt, New.Parameters.rFInt, New.Parameters.betaFInE, map_ofNat]
      have hval := congrArg (algebraMap (𝓞 (P.E s)) (P.E s)) h
      simpa only [map_sub, map_mul, map_ofNat, map_one, P.coe_rEInt] using hval
    have hφ := congrArg (fun x : P.E s ↦ (Φ τ x).im) h2
    simp only [map_sub, map_mul, map_ofNat, map_one, Complex.sub_im, Complex.mul_im,
      Complex.im_ofNat, Complex.re_ofNat, zero_mul, add_zero, Complex.one_im, sub_zero] at hφ
    linarith [P.phi_rE_im_pos s τ]
  exact ERH.PhysicalTransport.isJetConjugateToPi_finVec_of_zeroOrder_and_cubicalTraceOne
    (stdSpace (P.E s) Unit) (stdSpace E' Unit) (σ := σ) (e := e) (s₀ := s₀) (t := t)
    (β_ad := β_ad) (fun hu ↦ hu) h_semi' (fun x y ↦ hsd _)
    m hm f f' hf0 hf'0 h_cub h_cub' hg
    (β := fun i : P.Φ s × Unit ↦ Φ i.1 (P.betaFInE s : P.E s))
    (β' := fun i : InfinitePlace E' × Unit ↦ Φ i.1 ((P.betaFInE s : P.E s) : E'))
    (fun i ↦ CMType.conjBy_Phi σ i.1 (P.betaFInE s : P.E s))
    (fun i j h1 ↦ by
      have him := congrArg Complex.im h1
      simp only [Complex.add_im, Complex.one_im] at him
      linarith [hβ_im i.1, hβ_im j.1])
    h_tr h_tor

/-- **Zero-order + cubical + 1-variable trace-one discharge of `ExistentialCMThetaConjugation`:**
ZERO `A × A`, ZERO `h_rosati`, ZERO `(π₀, b₀, hnorm₀, him₀, hW_j, hW_α)`, ZERO `uniformGaussianRate`! -/
theorem existentialCMThetaConjugation_of_zeroOrder_and_cubicalTraceOne
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ}
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (h_zero : ∀ σ : ℂ ≃+* ℂ,
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
      let β_ad : 𝔸f (P.E s) →+ 𝔸f E' := AddMonoidHom.id (𝔸f (P.E s))
      ∃ (W : WeilData E'),
        letI : WeilData E' := W
        (∀ z : 𝔸f (P.E s),
          σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W z) ∧
        (∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
          σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
            @stdLattice.semichar E' Unit _ _ W _ (fun _ : Unit ↦ z)) ∧
        ∃ (t : InfinitePlace E' → ℂ) (m : ℕ) (_ : m ≠ 0)
          (f : (MvPowerSeries (P.Φ s × Unit) ℂ)ˣ)
          (f' : (MvPowerSeries (InfinitePlace E' × Unit) ℂ)ˣ)
          (g : MvPowerSeries (P.Φ s × Unit) ℂ)
          (g' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
          (c : ℂ),
          (∀ w, t w ≠ 0) ∧
          (∀ τ : P.Φ s, Real.log (‖t (e τ)‖ ^ 2) =
            μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
          MvPowerSeries.constantCoeff f.val = 1 ∧
          MvPowerSeries.constantCoeff f'.val = 1 ∧
          f.val ^ 4 = g * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f.val ∧
          f'.val ^ 4 = g' * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f'.val ∧
          g.map (σ : ℂ →+* ℂ) = g'.rename (Prod.map e.symm id) ∧
          (let βE : P.E s := (P.betaFInE s : P.E s)
          (ERH.PhysicalTransport.traceOneRatioPow m f (fun i : P.Φ s × Unit ↦ Φ i.1 βE)).val.map
              (σ : ℂ →+* ℂ) =
            (ERH.PhysicalTransport.traceOneRatioPow m f'
              (fun i : InfinitePlace E' × Unit ↦ Φ i.1 (βE : E'))).val.rename (Prod.map e.symm id)) ∧
          ∀ γ : Unit → P.E s,
            ∃ (γ' : Unit → E')
              (_ : β_ad ∘ finiteImage γ - finiteImage γ' ∈ stdLattice E' Unit)
              (N : ℕ) (_ : N ≠ 0)
              (B : MvPowerSeries (P.Φ s × Unit) ℂ)
              (B' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
              (F_ser : MvPowerSeries (P.Φ s × Unit) ℂ)
              (F_ser' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
              (S : MvPowerSeries (P.Φ s × Unit) ℂ)
              (S' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
              (val val' : ℂ),
              MvPowerSeries.constantCoeff B = 1 ∧
              MvPowerSeries.constantCoeff B' = 1 ∧
              IsUnit F_ser ∧
              F_ser.map (σ : ℂ →+* ℂ) = F_ser'.rename (Prod.map e.symm id) ∧
              B ^ (N ^ 2) * F_ser = MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f.val ∧
              B' ^ (N ^ 2) * F_ser' = MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f'.val ∧
              S.map (σ : ℂ →+* ℂ) = S'.rename (Prod.map e.symm id) ∧
              (stdSpace (P.E s) Unit).jetSeriesPi s₀
                ((stdSpace (P.E s) Unit).ϱ (finVec (finiteImage γ)) (stdSpace (P.E s) Unit).vacElem) =
                val • (B * S) ∧
              (stdSpace E' Unit).jetSeriesPi t
                ((stdSpace E' Unit).ϱ (finVec (finiteImage γ')) (stdSpace E' Unit).vacElem) =
                val' • (B' * S') ∧
              σ val = c *
                ((@stdLattice.selfDualAddChar E' _ _ W
                  (stdLattice.half (E := E') * star (β_ad ∘ finiteImage γ - finiteImage γ') ⬝ᵥ
                    finiteImage γ') : ℂ)⁻¹ *
                  (@stdLattice.semichar E' Unit _ _ W _
                    (β_ad ∘ finiteImage γ - finiteImage γ'))⁻¹) * val') :
    ExistentialCMThetaConjugation P s s₀ F μ_emb := by
  intro σ
  obtain ⟨W, hsd, hsemi, t, m, hm, f, f', g, g', c, ht, hμ, hf0, hf'0, hcub, hcub', hg, htr, htor⟩ :=
    h_zero σ
  exact ⟨W, t, hsd, hsemi, ht, hμ,
    isRankOneVacuumJetConj_of_zeroOrder_and_cubicalTraceOne σ W hsd hsemi m hm f f' hf0 hf'0
      hcub hcub' hg htr htor⟩

/-- **Zero-order + cubical/Rosati discharge of the non-vacuous flagship target
`ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation`** (`erh-31` check record 56; existential
`(π₀, b₀, W_raw)`, ZERO `∀ W`, ZERO `uniformGaussianRate`, ZERO `hsd` hypothesis — `hsd` is
discharged automatically by `selfDualAddChar_eq_of_rawActualClass`):
reduces `RawOneSidedCMThetaConjugation P s s₀ F μ_emb` directly to existential `(π₀, b₀, W_raw)`,
0-th order torsion values, and algebraic `N = 2` cubical & `P.rF` Rosati frames. -/
theorem rawOneSidedCMThetaConjugation_of_zeroOrder_and_cubicalRosati
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ}
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (h_zero : ∀ σ : ℂ ≃+* ℂ,
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
      let β : 𝔸f (P.E s) →+ 𝔸f E' := AddMonoidHom.id (𝔸f (P.E s))
      ∃ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (W : WeilData E'),
        letI : WeilData E' := W
        b₀.val * star b₀.val =
          finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
            algebraMap P.F (𝔸f P.F) π₀.val ∧
        (∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im → 0 < (σ (φF (π₀.val⁻¹ * P.j₀))).im) ∧
        @WeilData.j E' _ _ W = (algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀ ∧
        @WeilData.α E' _ _ W = Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ * P.α s ∧
        (∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
          σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
            @stdLattice.semichar E' Unit _ _ W _ (fun _ : Unit ↦ z)) ∧
        ∃ (t : InfinitePlace E' → ℂ)
          (f : (MvPowerSeries (P.Φ s × Unit) ℂ)ˣ)
          (f' : (MvPowerSeries (InfinitePlace E' × Unit) ℂ)ˣ)
          (g : MvPowerSeries (P.Φ s × Unit) ℂ)
          (g' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
          (c : ℂ),
          (∀ w, t w ≠ 0) ∧
          (∀ τ : P.Φ s, Real.log (‖t (e τ)‖ ^ 2) =
            μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
          MvPowerSeries.constantCoeff f.val = 1 ∧
          MvPowerSeries.constantCoeff f'.val = 1 ∧
          f.val ^ 4 = g * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f.val ∧
          f'.val ^ 4 = g' * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f'.val ∧
          g.map (σ : ℂ →+* ℂ) = g'.rename (Prod.map e.symm id) ∧
          (let rE : P.E s := algebraMap P.F (P.E s) P.rF
          (ERH.PhysicalTransport.rosatiRatio f
            (fun i : P.Φ s × Unit ↦ Φ i.1 rE)
            (fun j : P.Φ s × Unit ↦ Φ j.1 (star rE))).val.map (σ : ℂ →+* ℂ) =
          (ERH.PhysicalTransport.rosatiRatio f'
            (fun i : InfinitePlace E' × Unit ↦ Φ i.1 (rE : E'))
            (fun j : InfinitePlace E' × Unit ↦ Φ j.1 (star rE : E'))).val.rename
            (Prod.map id (Prod.map e.symm id))) ∧
          ∀ γ : Unit → P.E s,
            ∃ (γ' : Unit → E')
              (_ : β ∘ finiteImage γ - finiteImage γ' ∈ stdLattice E' Unit)
              (N : ℕ) (_ : N ≠ 0)
              (B : MvPowerSeries (P.Φ s × Unit) ℂ)
              (B' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
              (F_ser : MvPowerSeries (P.Φ s × Unit) ℂ)
              (F_ser' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
              (S : MvPowerSeries (P.Φ s × Unit) ℂ)
              (S' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
              (val val' : ℂ),
              MvPowerSeries.constantCoeff B = 1 ∧
              MvPowerSeries.constantCoeff B' = 1 ∧
              IsUnit F_ser ∧
              F_ser.map (σ : ℂ →+* ℂ) = F_ser'.rename (Prod.map e.symm id) ∧
              B ^ (N ^ 2) * F_ser = MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f.val ∧
              B' ^ (N ^ 2) * F_ser' = MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f'.val ∧
              S.map (σ : ℂ →+* ℂ) = S'.rename (Prod.map e.symm id) ∧
              (stdSpace (P.E s) Unit).jetSeriesPi s₀
                ((stdSpace (P.E s) Unit).ϱ (finVec (finiteImage γ)) (stdSpace (P.E s) Unit).vacElem) =
                val • (B * S) ∧
              (stdSpace E' Unit).jetSeriesPi t
                ((stdSpace E' Unit).ϱ (finVec (finiteImage γ')) (stdSpace E' Unit).vacElem) =
                val' • (B' * S') ∧
              σ val = c *
                ((@stdLattice.selfDualAddChar E' _ _ W
                  (stdLattice.half (E := E') * star (β ∘ finiteImage γ - finiteImage γ') ⬝ᵥ
                    finiteImage γ') : ℂ)⁻¹ *
                  (@stdLattice.semichar E' Unit _ _ W _
                    (β ∘ finiteImage γ - finiteImage γ'))⁻¹) * val') :
    ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s s₀ F μ_emb := by
  intro σ
  obtain ⟨π₀, b₀, W, hnorm₀, him₀, hW_j, hW_α, hsemi, t, f, f', g, g', c,
    ht, hμ, hf0, hf'0, hcub, hcub', hg, hros, htor⟩ := h_zero σ
  have hsd := selfDualAddChar_eq_of_rawActualClass P s σ W hnorm₀ hW_j hW_α
  exact ⟨π₀, b₀, W, hnorm₀, him₀, hW_j, hW_α, hsemi, t, ht, hμ,
    isRankOneVacuumJetConj_of_zeroOrder_and_cubicalRosati σ W hsd hsemi f f' hf0 hf'0
      hcub hcub' hg hros htor⟩

/-- **Unconditional `k = ℚ` discharge of `ERH.HasOneSidedConjugateDatum`:**
At `k = ℚ` (`F = ⊥`, `E' = P.E s`, `W₁ = W₂ = P.instWeilData s`, `φE = RingEquiv.refl`,
`s₀ = fun _ ↦ P.jetScale s`), proves `ERH.HasOneSidedConjugateDatum P s (fun _ ↦ P.jetScale s)`
directly from `CMLattice P.d`, `IsThetaProduct`, and `P.hasIntegralVacuum_rat` via
`GaloisLawTo.Space.ScalesTranslationsTo.norm_map_smul_vac_sq_le`. -/
theorem hasOneSidedConjugateDatum_rat (P : Parameters ℚ) (s : ℕ) :
    ERH.HasOneSidedConjugateDatum P s (fun _ ↦ P.jetScale s) := by
  let : NumberField (⊥ : IntermediateField ℚ ℂ) := New.numberField_bot
  refine ⟨(⊥ : IntermediateField ℚ ℂ), New.numberField_bot,
    fun _ _ ↦ -Real.log (P.bigOmega s),
    fun _ C ↦ P.constantBound * (P.q₁ s * C + 1) ^ 2,
    fun _ ↦ avgOverComplexEmbs_const _ _,
    fun _ ↦ (avgOverComplexEmbs_const _ _).le,
    fun _ _ ↦ -Real.log (P.bigOmega s),
    fun _ ↦ (avgOverComplexEmbs_const _ _).ge, fun σ ↦ ?_⟩
  have h_fix (τ : ℂ ≃+* ℂ) (hτ : P.PreservesCMType s τ) :
      τ (Complex.I * √P.d) = Complex.I * √P.d := by
    have h1 : τ (Φ (P.basePlaceE s) (algebraMap P.F (P.E s)
        ⟨Complex.I * √P.d, P.I_mul_sqrt_d_mem_F_rat⟩)) =
        Φ (P.placePerm s τ hτ (P.basePlaceE s)) (algebraMap P.F (P.E s)
          ⟨Complex.I * √P.d, P.I_mul_sqrt_d_mem_F_rat⟩) :=
      P.apply_Phi_eq_Phi_placePerm _ _
    simpa only [P.phi_algebraMap_F_rat] using h1
  let FixAut := {τ : ℂ ≃+* ℂ // τ (Complex.I * √P.d) = Complex.I * √P.d}
  let C (τ : FixAut) : CMLattice P.d := P.cmCurve.galConjugateOfFix τ.1 τ.2
  have h_cm (τ : FixAut) : ∃ (Ω : ℂˣ) (β : 𝔸f P.F),
      (C τ).area = ‖Ω.val‖ ^ 2 * √P.d / 2 ∧ (∃ e : ℕ+, Ω.val * e ∈ (C τ).latticeModule) ∧
      ∀ x : P.F, ∃ U ∈ nhds (β * x), ∀ x' : P.F, ↑x' ∈ U →
        taylorVia τ.1 (P.cmCurve.twistedTranslate 1 (x * P.cmPeriod) P.cmCurve.θ) =
          taylorAtZero ((C τ).twistedTranslate 1 (x' * Ω) (C τ).θ) :=
    CMLattice.complex_multiplication_theta_principal P.d P.I_mul_sqrt_d_mem_F_rat
      P.finrank_rat_F τ.1 τ.2
  choose Ω β h_area h_multiple U hU h_translate using h_cm
  set N : ℕ := P.q₁ s
  have hN_ne : N ≠ 0 := NeZero.ne (P.q₁ s)
  let I : Type := Fin (P.q₁ s)
  let w : I → P.E s := fun p ↦ P.ζ s ^ p.val
  let m : I → ℕ := 1
  have hw : IsTightFrame w m N := Parameters.isTightFrame_pow P.isPrimitiveRoot_zeta
  have h_one (τ : ℂ ≃+* ℂ) (hτ : P.PreservesCMType s τ)
      {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd]
      {F : 𝒮 V} (hF : Parameters.IsThetaProduct V P.cmCurve P.cmPeriod 1 w m N F) :
      ∃ t : ℂ, ∃ F' ∈ V.finitePart, ‖t‖ ^ 2 = (P.bigOmega s)⁻¹ ∧
        ∀ x : n → 𝔸f (P.E s), IsJetConjugate τ (P.placePerm s τ hτ) (P.jetScale s) t
          (V.ϱ (finVec x) F)
          (V.ϱ (finVec (finAdeleIncl P.F (P.E s) (β ⟨τ, h_fix τ hτ⟩) • x)) F') := by
    let τK : FixAut := ⟨τ, h_fix τ hτ⟩
    obtain ⟨e, he⟩ := h_multiple τK
    obtain ⟨F', hF'⟩ : ∃ F' : 𝒮 V, Parameters.IsThetaProduct V (C τK) (Ω τK) e w m N F' :=
      P.exists_isThetaProduct V hN_ne hw he (h_area τK)
    let B : 𝔸f (P.E s) := finAdeleIncl P.F (P.E s) (β τK)
    let t : ℂ := τ (P.periodFactor s) / Ω τK * P.areaScale
    refine ⟨t, F', hF'.mem_finitePart,
      P.norm_gal_periodFactor_div_mul_areaScale_sq (Module.finrank_self ℚ) s τK.2 (h_area τK),
      fun y ↦ ?_⟩
    have h_lc : IsLocallyConstant
        fun y : n → 𝔸f (P.E s) ↦ (V.ϱ (finVec y) F, V.ϱ (finVec (B • y)) F') :=
      (isLocallyConstant_rho_finVec hF.mem_finitePart).prodMk
        ((isLocallyConstant_rho_finVec hF'.mem_finitePart).comp_continuous (by fun_prop))
    refine denseRange_finiteImage.induction_on y
      ⟨h_lc {f | ¬IsJetConjugate τ (P.placePerm s τ hτ) (P.jetScale s) t f.1 f.2}⟩ fun γ ↦ ?_
    obtain ⟨x₀, h_rational, h_coord⟩ : ∃ x₀ : P.F,
        V.ϱ (finVec (B • finiteImage γ)) F' = V.ϱ (finVec (finiteImage (x₀ • γ))) F' ∧
        ∀ (p : I) (i : n),
          ↑(x₀ * P.frameCoord s N (w p) (γ i)) ∈ U τK (P.frameCoord s N (w p) (γ i)) :=
      P.exists_rational_translate_eq hF'.mem_finitePart w N (hU τK) γ
    rw [h_rational]
    refine hF.isJetConjugate_of_map_taylorAtZero_eq τK.2 hτ hF' fun p j ↦ ?_
    rw [Parameters.frameCoordThetaTranslate, Parameters.frameCoordThetaTranslate, Pi.smul_apply,
      P.frameCoord_smul]
    exact h_translate τK _ _ (h_coord p j)
  obtain ⟨σ₁, hσ₁_cm, h_norm⟩ := P.exists_preservesCMType_norm_eq_rat s σ
  let σ' : ℂ ≃+* ℂ := starRingAut * σ₁ * starRingAut
  have hσ'_cm : P.PreservesCMType s σ' := hσ₁_cm.star_conj
  have h_perm : P.placePerm s σ' hσ'_cm = P.placePerm s σ₁ hσ₁_cm := P.placePerm_star_conj hσ₁_cm
  let e : Equiv.Perm (P.Φ s) := P.placePerm s σ₁ hσ₁_cm
  let B₁ : 𝔸f (P.E s) := finAdeleIncl P.F (P.E s) (β ⟨σ₁, h_fix σ₁ hσ₁_cm⟩)
  let B' : 𝔸f (P.E s) := finAdeleIncl P.F (P.E s) (β ⟨σ', h_fix σ' hσ'_cm⟩)
  have h_star : ∀ z : ℂ, σ' z = star (σ₁ (star z)) := fun _ ↦ rfl
  have h_phi : ∀ (v : P.Φ s) (x : P.E s), σ₁ (Φ v x) = Φ (e v) x := P.apply_Phi_eq_Phi_placePerm
  have h_all : ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
      (V : Space (P.E s) n ε) [V.IsStd],
      ∃ F ∈ V.finitePart, V.θ F = 1 ∧
        V.finitePart ≤ Submodule.span ℂ (Set.range fun x : n → 𝔸f (P.E s) ↦ V.ϱ (finVec x) F) ∧
        (∃ t : ℂ, ∃ F' ∈ V.finitePart, ‖t‖ ^ 2 = (P.bigOmega s)⁻¹ ∧
          ∀ x : n → 𝔸f (P.E s), IsJetConjugate σ₁ e (P.jetScale s) t
            (V.ϱ (finVec x) F) (V.ϱ (finVec (B₁ • x)) F')) ∧
        (∃ t' : ℂ, ∃ F'' ∈ V.finitePart, ‖t'‖ ^ 2 = (P.bigOmega s)⁻¹ ∧
          ∀ x : n → 𝔸f (P.E s), IsJetConjugate σ' e (P.jetScale s) t'
            (V.ϱ (finVec x) F) (V.ϱ (finVec (B' • x)) F'')) := by
    intro n _ _ ε V _
    obtain ⟨F, hF⟩ : ∃ F : 𝒮 V, Parameters.IsThetaProduct V P.cmCurve P.cmPeriod 1 w m N F :=
      P.exists_isThetaProduct_cmCurve V hN_ne hw
    obtain ⟨c, hc_ne, Γ, _, a, b, -, hc⟩ := hF.exists_smul_vacElem_eq_sum hN_ne
    refine ⟨F, hF.mem_finitePart, hF.theta_eq_one,
      Parameters.finitePart_le_span_translates hc_ne hc, h_one σ₁ hσ₁_cm V hF, ?_⟩
    simpa only [h_perm] using h_one σ' hσ'_cm V hF
  obtain ⟨F₁, hF₁, hθ₁, h_span₁, ⟨t₁, F₁', hF₁', ht₁_sq, hJ₁⟩, ⟨t₁', F₁'', hF₁'', ht₁'_sq, hJ₁'⟩⟩ :=
    h_all (stdSpace (P.E s) Unit)
  have hF₁_ne : F₁ ≠ 0 := fun h0 ↦ by simp [h0] at hθ₁
  have h_selfDual (σ₀ : ℂ ≃+* ℂ) (B₀ : 𝔸f (P.E s)) (t₀ : ℂ) (G' : 𝒮 (stdSpace (P.E s) Unit))
      (hG' : G' ∈ (stdSpace (P.E s) Unit).finitePart)
      (hJ₀ : ∀ x : Unit → 𝔸f (P.E s), IsJetConjugate σ₀ e (P.jetScale s) t₀
        ((stdSpace (P.E s) Unit).ϱ (finVec x) F₁)
        ((stdSpace (P.E s) Unit).ϱ (finVec (B₀ • x)) G'))
      (z : 𝔸f (P.E s)) :
      σ₀ (selfDualAddChar (P.E s) z) = selfDualAddChar (P.E s) (B₀ * star B₀ * z) := by
    let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
    have h_lc : IsLocallyConstant fun x : Unit → 𝔸f (P.E s) ↦ (V₁.ϱ (finVec x) F₁, V₁.ϱ (finVec x) G') :=
      (isLocallyConstant_rho_finVec hF₁).prodMk (isLocallyConstant_rho_finVec hG')
    obtain ⟨N, hN, h_fix⟩ := exists_natCast_smul_mem_of_isCompact (P.E s)
      (Set.toFinite {1, B₀ • 1}).isCompact (h_lc.eventually_eq 0)
    have h_fixF : V₁.ϱ (finVec ((N : 𝔸f (P.E s)) • 1)) F₁ = F₁ := by
      simpa using congrArg Prod.fst (h_fix 1 (.inl rfl))
    have h_fixG : V₁.ϱ (finVec ((N : 𝔸f (P.E s)) • B₀ • 1)) G' = G' := by
      simpa using congrArg Prod.snd (h_fix (B₀ • 1) (.inr rfl))
    obtain ⟨x, rfl⟩ : (N : 𝔸f (P.E s)) ∣ z := (isUnit_natCast_finAdele hN).dvd
    have h_jet : IsJetConjugate σ₀ e (P.jetScale s) t₀
        (V₁.ϱ (finVec (x • 2)) (V₁.ϱ (finVec ((N : 𝔸f (P.E s)) • 1)) F₁))
        (V₁.ϱ (finVec (B₀ • x • 2)) (V₁.ϱ (finVec ((N : 𝔸f (P.E s)) • B₀ • 1)) G')) := by
      simpa only [h_fixF, h_fixG] using hJ₀ (x • 2)
    have h_jet_ne : V₁.jetSeries (P.jetScale s) (V₁.ϱ (finVec (x • 2 + (N : 𝔸f (P.E s)) • 1)) F₁) ≠ 0 :=
      fun h_zero ↦ hF₁_ne <| by
        rw [← norm_eq_zero, ← V₁.heisenbergRep.norm_map,
          eq_zero_of_jetSeries_eq_zero (rho_finVec_mem_finitePart _ hF₁) P.jetScale_ne_zero h_zero,
          norm_zero]
    have h_cmp : σ₀ (selfDualAddChar (P.E s) (half * (x * ((N : 𝔸f (P.E s)) * 2)))) =
        selfDualAddChar (P.E s) (half * (B₀ * (x * (star B₀ * ((N : 𝔸f (P.E s)) * 2))))) := by
      have h_sum := hJ₀ (x • 2 + (N : 𝔸f (P.E s)) • 1)
      rw [rho_finVec_rho_finVec, rho_finVec_rho_finVec, smul_comm _ B₀, ← smul_add] at h_jet
      simpa [V₁, IsJetConjugate, MvPowerSeries.smul_eq_C_mul, -smul_add, ← h_sum, h_jet_ne] using
        h_jet
    have h_left : half * (x * ((N : 𝔸f (P.E s)) * 2)) = (N : 𝔸f (P.E s)) * x := by
      linear_combination (N : 𝔸f (P.E s)) * x * two_mul_half (E := P.E s)
    have h_right : half * (B₀ * (x * (star B₀ * ((N : 𝔸f (P.E s)) * 2)))) =
        B₀ * star B₀ * ((N : 𝔸f (P.E s)) * x) := by
      linear_combination B₀ * star B₀ * ((N : 𝔸f (P.E s)) * x) * two_mul_half (E := P.E s)
    rwa [h_left, h_right] at h_cmp
  have hχ₁ := h_selfDual σ₁ B₁ t₁ F₁' hF₁' hJ₁
  have hχ' := h_selfDual σ' B' t₁' F₁'' hF₁'' hJ₁'
  have hB'_norm : ∀ w : FinPlace (P.E s), Valued.v ((B' * star B') w) = 1 :=
    v_eq_one_of_map_selfDualAddChar (σ := (σ' : ℂ →+* ℂ)) hχ'
  obtain ⟨u₁, a₁, hB₁_eq, -⟩ := exists_unitary_mul_unit (R := ∅) (by simp [Set.IsConjDisjoint])
    (v_eq_one_of_map_selfDualAddChar (σ := (σ₁ : ℂ →+* ℂ)) hχ₁)
  have hΩ_pos : 0 < P.bigOmega s := P.bigOmega_pos
  have h_rat_bound : ∀ {n : Type} [Fintype n],
      (Real.exp ((P.vacuumBoundConst : ℝ) * (P.q₁ s : ℝ) ^ 2) ^ card n) ^ 2 *
          (1 / (1 - Real.exp (-(π / Real.sqrt P.d) / 4)) ^
            (2 * (card (P.Φ s) * card n) + 1)) ≤
        Real.exp (P.constantBound * (P.q₁ s * card n + 1) ^ 2) ^ 2 := by
    intro n _
    have hd_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 (lt_trans (by omega) P.sixty_four_lt_d)
    have hsqrt_pos : 0 < Real.sqrt P.d := Real.sqrt_pos.2 hd_pos
    have hsqrt_gt8 : (8 : ℝ) < Real.sqrt P.d := by
      rw [Real.lt_sqrt (by norm_num)]
      have h64 : (64 : ℝ) < P.d := by exact_mod_cast P.sixty_four_lt_d
      linarith
    set x : ℝ := π / Real.sqrt P.d / 4
    have hx_pos : 0 < x := by positivity
    have h_inv_le_exp : 1 / (1 - Real.exp (-x)) ≤ Real.exp x⁻¹ := by
      have hexp_ge : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      have h_sub_ge : x / (1 + x) ≤ 1 - Real.exp (-x) := by
        have h1 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ (by positivity) hexp_ge
        have h2 : x / (1 + x) = 1 - (1 + x)⁻¹ := by field_simp; ring
        linarith
      calc 1 / (1 - Real.exp (-x))
        _ ≤ 1 / (x / (1 + x)) := one_div_le_one_div_of_le (by positivity) h_sub_ge
        _ = x⁻¹ + 1 := by field_simp
        _ ≤ Real.exp x⁻¹ := Real.add_one_le_exp x⁻¹
    have hx_inv_le : x⁻¹ ≤ (P.d : ℝ) / 2 := by
      have hpi_gt : (3 : ℝ) < π := Real.pi_gt_three
      have hx_inv : x⁻¹ = 4 * Real.sqrt P.d / π := by simp [x]; field_simp
      rw [hx_inv, div_le_div_iff₀ pi_pos two_pos]
      have hsq : Real.sqrt P.d * 8 < P.d := by
        calc Real.sqrt P.d * 8 < Real.sqrt P.d * Real.sqrt P.d :=
              mul_lt_mul_of_pos_left hsqrt_gt8 hsqrt_pos
          _ = P.d := Real.mul_self_sqrt hd_pos.le
      nlinarith
    have h_num_le : (card (P.Φ s) : ℝ) ≤ P.q₁ s := by
      have h_le : Core.numInfPlaces (P.E s) ≤ Module.finrank ℚ ℚ * P.q₁ s := by
        rw [P.numInfPlaces_E, Parameters.q₁, mul_comm P.q₀]
        have h_ab : Module.finrank (abelianSubfield ℚ) ℚ ≤ Module.finrank ℚ ℚ := by
          rw [← Module.finrank_mul_finrank ℚ (abelianSubfield ℚ) ℚ]
          exact Nat.le_mul_of_pos_left _ Module.finrank_pos
        exact Nat.mul_le_mul h_ab (Nat.mul_le_mul_left _ (Nat.totient_le _))
      simpa [Core.numInfPlaces] using (Nat.cast_le (α := ℝ)).2 h_le
    have h_lin_le : (2 * (card (P.Φ s) * card n) + 1 : ℝ) ≤ 2 * (P.q₁ s * card n + 1) ^ 2 := by
      have h1 : (card (P.Φ s) : ℝ) * card n ≤ P.q₁ s * card n :=
        mul_le_mul_of_nonneg_right h_num_le (Nat.cast_nonneg _)
      have hnn : (0 : ℝ) ≤ P.q₁ s * card n := by positivity
      have h2 : (P.q₁ s * card n + 1 : ℝ) ≤ (P.q₁ s * card n + 1) ^ 2 := by nlinarith
      nlinarith
    have h_rank : (card n : ℝ) * (P.q₁ s : ℝ) ^ 2 ≤ (P.q₁ s * card n + 1) ^ 2 := by
      have h_sq : (card n : ℝ) ≤ (card n : ℝ) ^ 2 := mod_cast Nat.le_self_pow two_ne_zero _
      have hq_nonneg : (0 : ℝ) ≤ (P.q₁ s : ℝ) ^ 2 := sq_nonneg _
      have h_m : (card n : ℝ) * (P.q₁ s : ℝ) ^ 2 ≤ (P.q₁ s * card n) ^ 2 := by
        rw [mul_pow, mul_comm ((P.q₁ s : ℝ) ^ 2)]
        exact mul_le_mul_of_nonneg_right h_sq hq_nonneg
      have hnn : (0 : ℝ) ≤ P.q₁ s * card n := by positivity
      nlinarith
    have h_cb : (P.vacuumBoundConst : ℝ) + (P.d : ℝ) ≤ P.constantBound := by
      unfold Parameters.constantBound
      have h_δ : 0 ≤ ∑ ς : InfinitePlace ℚ, |Real.log (ς.embedding (P.δ : ℚ)).re| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h_sum : 0 ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ,
          |Real.log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h_sq : 0 ≤ ((∑ ς : InfinitePlace ℚ, Real.sqrt (ς.embedding (P.δ : ℚ)).re) /
          (2 * Real.pi) + 3 / 2) * (Module.finrank ℚ ℚ : ℝ) ^ 2 := by positivity
      linarith [P.q₀.cast_nonneg (α := ℝ), abs_nonneg P.colmezConst,
        (Module.finrank ℚ ℚ).cast_nonneg (α := ℝ),
        (NumberField.discr ℚ).natAbs.cast_nonneg (α := ℝ),
        (minkowskiNormBound ℚ).cast_nonneg (α := ℝ), gainScalarConst_nonneg ℚ]
    have h_sub_pos : 0 < 1 - Real.exp (-x) :=
      sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx_pos))
    have h_pow_inv :
        1 / (1 - Real.exp (-x)) ^ (2 * (card (P.Φ s) * card n) + 1) ≤
          Real.exp ((P.d : ℝ) * (P.q₁ s * card n + 1) ^ 2) := by
      rw [← _root_.one_div_pow]
      calc (1 / (1 - Real.exp (-x))) ^ (2 * (card (P.Φ s) * card n) + 1)
        _ ≤ (Real.exp x⁻¹) ^ (2 * (card (P.Φ s) * card n) + 1) :=
            pow_le_pow_left₀ (by positivity) h_inv_le_exp _
        _ = Real.exp ((2 * (card (P.Φ s) * card n) + 1 : ℕ) * x⁻¹) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp ((2 * (P.q₁ s * card n + 1) ^ 2) * ((P.d : ℝ) / 2)) := by
            refine Real.exp_le_exp.2 ?_
            have h_cast : ((2 * (card (P.Φ s) * card n) + 1 : ℕ) : ℝ) =
                2 * (card (P.Φ s) * card n) + 1 := by push_cast; ring
            rw [h_cast]
            exact mul_le_mul h_lin_le hx_inv_le (by positivity) (by positivity)
        _ = Real.exp ((P.d : ℝ) * (P.q₁ s * card n + 1) ^ 2) := by congr 1; ring
    have h_pow_vac :
        (Real.exp ((P.vacuumBoundConst : ℝ) * (P.q₁ s : ℝ) ^ 2) ^ card n) ^ 2 ≤
          Real.exp (2 * (P.vacuumBoundConst : ℝ) * (P.q₁ s * card n + 1) ^ 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have : (2 : ℝ) * ((card n : ℝ) * ((P.vacuumBoundConst : ℝ) * (P.q₁ s : ℝ) ^ 2)) =
          2 * (P.vacuumBoundConst : ℝ) * ((card n : ℝ) * (P.q₁ s : ℝ) ^ 2) := by ring
      rw [Nat.cast_ofNat, this]
      exact mul_le_mul_of_nonneg_left h_rank (by positivity)
    rw [show -(π / Real.sqrt P.d) / 4 = -x by simp [x]; ring]
    calc (Real.exp ((P.vacuumBoundConst : ℝ) * (P.q₁ s : ℝ) ^ 2) ^ card n) ^ 2 *
            (1 / (1 - Real.exp (-x)) ^ (2 * (card (P.Φ s) * card n) + 1))
      _ ≤ Real.exp (2 * (P.vacuumBoundConst : ℝ) * (P.q₁ s * card n + 1) ^ 2) *
            Real.exp ((P.d : ℝ) * (P.q₁ s * card n + 1) ^ 2) :=
          mul_le_mul h_pow_vac h_pow_inv (one_div_nonneg.2 (pow_nonneg h_sub_pos.le _)) (by positivity)
      _ = Real.exp ((2 * (P.vacuumBoundConst : ℝ) + (P.d : ℝ)) * (P.q₁ s * card n + 1) ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (2 * P.constantBound * (P.q₁ s * card n + 1) ^ 2) := by
          refine Real.exp_le_exp.2 ?_
          have hd_nonneg : (0 : ℝ) ≤ (P.d : ℝ) := Nat.cast_nonneg _
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = Real.exp (P.constantBound * (P.q₁ s * card n + 1) ^ 2) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have h_adele_refl : (adeleMap (RingEquiv.refl (P.E s)).toRingHom).toAddMonoidHom = AddMonoidHom.id (𝔸f (P.E s)) :=
    AddMonoidHom.ext fun z ↦ adeleMap_id z
  have h_mul_comp (B₀ : 𝔸f (P.E s)) :
      (AddMonoidHom.mulLeft B₀).comp (adeleMap (RingEquiv.refl (P.E s)).toRingHom).toAddMonoidHom =
        AddMonoidHom.mulLeft B₀ := by
    rw [h_adele_refl, AddMonoidHom.comp_id]
  let W₀ : WeilData (P.E s) := inferInstance
  let D_refl : WeilDataChange W₀ W₀ 1 := WeilDataChange.refl W₀
  -- Build the two rank-one jet conjugations on `stdSpace (P.E s) Unit` once, then ascend to
  -- arbitrary finite rank `n` via `ERH.PhysicalTransport.exists_isJetConjugationToPi_of_rankOne_mulLeft`.
  have ht₁_ne : t₁ ≠ 0 := fun h0 ↦ by simpa [h0, hΩ_pos.ne'] using ht₁_sq.symm
  have ht₁'_ne : t₁' ≠ 0 := fun h0 ↦ by simpa [h0, hΩ_pos.ne'] using ht₁'_sq.symm
  have h_semi_unit (σ₀ : ℂ ≃+* ℂ) (B₀ : 𝔸f (P.E s))
      (hχ₀ : ∀ z, σ₀ (selfDualAddChar (P.E s) z) = selfDualAddChar (P.E s) (B₀ * star B₀ * z)) :
      (∀ {x : Unit → 𝔸f (P.E s)}, x ∈ stdLattice (P.E s) Unit →
        σ₀ (stdLattice.semichar x) = stdLattice.semichar (AddMonoidHom.mulLeft B₀ ∘ x)) ∧
      (∀ x y : Unit → 𝔸f (P.E s),
        σ₀ (selfDualAddChar (P.E s) (half * star y ⬝ᵥ x)) =
          selfDualAddChar (P.E s)
            (half * star (AddMonoidHom.mulLeft B₀ ∘ y) ⬝ᵥ (AddMonoidHom.mulLeft B₀ ∘ x))) := by
    have h_comp (x : Unit → 𝔸f (P.E s)) : AddMonoidHom.mulLeft B₀ ∘ x = B₀ • x := rfl
    refine ⟨fun {x} _ ↦ ?_, fun x y ↦ ?_⟩
    · simp only [h_comp, stdLattice.semichar, hχ₀, star_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      congr 1; ring
    · simp only [h_comp, hχ₀, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      congr 1; ring
  obtain ⟨h_semi₁, h_bichar₁⟩ := h_semi_unit σ₁ B₁ hχ₁
  obtain ⟨h_semi', h_bichar'⟩ := h_semi_unit σ' B' hχ'
  obtain ⟨Λ₀, hΛ₀, -⟩ := ERH.PhysicalTransport.exists_isJetConjugationToPi_of_translates
    (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) (fun _ ↦ ht₁_ne)
    (fun {x} hx ↦ h_semi₁ hx) h_bichar₁ h_span₁ hF₁'
    (fun x ↦ (Space.isJetConjugate_iff_isJetConjugateToPi ..).1 (hJ₁ x))
  obtain ⟨Λ'₀, hΛ'₀, -⟩ := ERH.PhysicalTransport.exists_isJetConjugationToPi_of_translates
    (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) (fun _ ↦ ht₁'_ne)
    (fun {x} hx ↦ h_semi' hx) h_bichar' h_span₁ hF₁''
    (fun x ↦ (Space.isJetConjugate_iff_isJetConjugateToPi ..).1 (hJ₁' x))
  have hΛ₀_vac : Λ₀ (stdSpace (P.E s) Unit).vacElem ≠ 0 := fun h0 ↦ by
    have h_series : (stdSpace (P.E s) Unit).jetSeriesPi (fun _ ↦ P.jetScale s)
        (stdSpace (P.E s) Unit).vacElem = 0 := by
      have h_eq := hΛ₀.isJetConjugate _ Space.vacElem_mem_finitePart
      dsimp only [IsJetConjugateToPi] at h_eq
      rw [h0, map_zero, map_zero] at h_eq
      exact MvPowerSeries.ext fun m ↦ σ₁.injective (by simpa using congrArg (MvPowerSeries.coeff m) h_eq)
    have h_v0 : (stdSpace (P.E s) Unit).vacElem = 0 :=
      (stdSpace (P.E s) Unit).eq_zero_of_jetSeriesPi_eq_zero Space.vacElem_mem_finitePart
        (fun _ ↦ P.jetScale_ne_zero) h_series
    simpa [h_v0] using (stdSpace (P.E s) Unit).dataInner_vacElem_vacElem
  have hΛ'₀_vac : Λ'₀ (stdSpace (P.E s) Unit).vacElem ≠ 0 := fun h0 ↦ by
    have h_series : (stdSpace (P.E s) Unit).jetSeriesPi (fun _ ↦ P.jetScale s)
        (stdSpace (P.E s) Unit).vacElem = 0 := by
      have h_eq := hΛ'₀.isJetConjugate _ Space.vacElem_mem_finitePart
      dsimp only [IsJetConjugateToPi] at h_eq
      rw [h0, map_zero, map_zero] at h_eq
      exact MvPowerSeries.ext fun m ↦ σ'.injective (by simpa using congrArg (MvPowerSeries.coeff m) h_eq)
    have h_v0 : (stdSpace (P.E s) Unit).vacElem = 0 :=
      (stdSpace (P.E s) Unit).eq_zero_of_jetSeriesPi_eq_zero Space.vacElem_mem_finitePart
        (fun _ ↦ P.jetScale_ne_zero) h_series
    simpa [h_v0] using (stdSpace (P.E s) Unit).dataInner_vacElem_vacElem
  refine ⟨P.E s, inferInstance, inferInstance, W₀, W₀,
    RingEquiv.refl (P.E s), σ₁, σ', e, B₁, B', 1, D_refl,
    h_norm, h_star, h_phi,
    fun z ↦ by simpa [adeleMap_id] using hχ₁ z,
    fun z ↦ by simpa [adeleMap_id] using hχ' z,
    hB'_norm,
    fun {n _ _ ε} V hV ↦ ?_⟩
  obtain ⟨Λ, hΛ_comp, hΛ_vac, -⟩ := ERH.PhysicalTransport.exists_isJetConjugationToPi_of_rankOne_mulLeft
    (RingEquiv.refl (P.E s)) (fun _ ↦ ht₁_ne) B₁
    (fun z ↦ by simpa [adeleMap_id] using hχ₁ z)
    (by rwa [h_mul_comp B₁]) hΛ₀_vac V V
  obtain ⟨Λ', hΛ'_comp, hΛ'_vac, -⟩ := ERH.PhysicalTransport.exists_isJetConjugationToPi_of_rankOne_mulLeft
    (RingEquiv.refl (P.E s)) (fun _ ↦ ht₁'_ne) B'
    (fun z ↦ by simpa [adeleMap_id] using hχ' z)
    (by rwa [h_mul_comp B']) hΛ'₀_vac V V
  have hΛ : V.IsJetConjugationToPi V (σ₁ : ℂ →+* ℂ) e (fun _ ↦ P.jetScale s) (fun _ ↦ t₁)
      (AddMonoidHom.mulLeft B₁) Λ := by rwa [← h_mul_comp B₁]
  obtain rfl : ε = 1 := hV.signs_eq_one
  have h_unit_lat (B₀ : 𝔸f (P.E s)) (u₀ : unitary (𝔸f (P.E s))) (a₀ : (Ô (P.E s))ˣ)
      (hB₀ : B₀ = u₀.val * a₀.val.val) :
      (∀ x ∈ stdLattice (P.E s) n,
        ⇑((AddMonoidHom.mulLeft (u₀⁻¹ : unitary (𝔸f (P.E s))).val).comp (AddMonoidHom.mulLeft B₀)) ∘ x ∈
          stdLattice (P.E s) n) ∧
      (∀ y ∈ stdLattice (P.E s) n, ∃ x ∈ stdLattice (P.E s) n,
        ⇑((AddMonoidHom.mulLeft (u₀⁻¹ : unitary (𝔸f (P.E s))).val).comp (AddMonoidHom.mulLeft B₀)) ∘ x = y) ∧
      (∀ x : n → 𝔸f (P.E s),
        ⇑((AddMonoidHom.mulLeft (u₀⁻¹ : unitary (𝔸f (P.E s))).val).comp (AddMonoidHom.mulLeft B₀)) ∘ x ∈
          stdLattice (P.E s) n → x ∈ stdLattice (P.E s) n) ∧
      (∀ (g : Gf (P.E s) n) (x : n → 𝔸f (P.E s)),
        AddMonoidHom.mulLeft B₀ ∘ (g.val.val *ᵥ x) = g.val.val *ᵥ (AddMonoidHom.mulLeft B₀ ∘ x)) := by
    have h_eq_a :
        (AddMonoidHom.mulLeft (u₀⁻¹ : unitary (𝔸f (P.E s))).val).comp (AddMonoidHom.mulLeft B₀) =
          AddMonoidHom.mulLeft a₀.val.val := by
      refine AddMonoidHom.ext fun z ↦ ?_
      change (u₀⁻¹ : unitary (𝔸f (P.E s))).val * (B₀ * z) = a₀.val.val * z
      have hu : (u₀⁻¹ : unitary (𝔸f (P.E s))).val * u₀.val = 1 :=
        congrArg Subtype.val (inv_mul_cancel u₀)
      rw [hB₀, ← mul_assoc, ← mul_assoc, hu, one_mul]
    have h_smul (z : n → 𝔸f (P.E s)) : AddMonoidHom.mulLeft a₀.val.val ∘ z = a₀.val.val • z := rfl
    refine ⟨fun x hx ↦ by rw [h_eq_a]; exact smul_mem_stdLattice a₀.val.2 hx,
      fun y hy ↦ ⟨a₀⁻¹.val.val • y, smul_mem_stdLattice a₀⁻¹.val.2 hy, by
        rw [h_eq_a, h_smul, smul_smul, ← Subring.coe_mul, a₀.mul_inv, Subring.coe_one, one_smul]⟩,
      fun x hx ↦ by
        rw [h_eq_a, h_smul] at hx
        simpa only [smul_smul, ← Subring.coe_mul, a₀.inv_mul, Subring.coe_one, one_smul] using
          smul_mem_stdLattice a₀⁻¹.val.2 hx,
      fun g x ↦ by
        change B₀ • (g.val.val *ᵥ x) = g.val.val *ᵥ (B₀ • x)
        rw [Matrix.mulVec_smul]⟩
  obtain ⟨hβ₁, hβ₁_surj, hβ₁_refl, hφ₁⟩ := h_unit_lat B₁ u₁ a₁ hB₁_eq
  have hB₁_unit : IsUnit B₁ := by
    rw [hB₁_eq]
    have hu₁_unit : IsUnit u₁.val :=
      isUnit_iff_exists_inv.2 ⟨(u₁⁻¹ : unitary (𝔸f (P.E s))).val,
        congrArg Subtype.val (mul_inv_cancel u₁)⟩
    exact hu₁_unit.mul (a₁.map (Ô (P.E s)).subtype.toMonoidHom).isUnit
  have h_fin_val (v : n → 𝔸f (P.E s)) :
      ‖Λ (P.intVacuum V) (finVec v)‖ ≤ Real.exp ((P.vacuumBoundConst : ℝ) * (P.q₁ s : ℝ) ^ 2) ^ card n := by
    obtain ⟨v', rfl⟩ : ∃ v' : n → 𝔸f (P.E s), B₁ • v' = v :=
      hB₁_unit.smul_bijective.surjective v
    have h_mem : P.intVacuum V ∈ V.finitePart :=
      V.finitePart.smul_mem _ V.vacElem_mem_finitePart
    have h_apply : σ₁ (P.intVacuum V (finVec v')) = Λ (P.intVacuum V) (finVec (B₁ • v')) := by
      have h_jet := hΛ.isJetConjugate (V.ϱ (finVec v') (P.intVacuum V))
        (rho_finVec_mem_finitePart v' h_mem)
      rw [hΛ.scalesTranslations.map_rho h_mem] at h_jet
      have h_const := congrArg MvPowerSeries.constantCoeff h_jet
      change σ₁ (P.intVacuum V (finVec v')) = Λ (P.intVacuum V) (finVec (AddMonoidHom.mulLeft B₁ ∘ v'))
      simpa [constantCoeff_jetSeriesPi, rho_finVec_mem_finitePart, h_mem,
        hΛ.scalesTranslations.map_mem h_mem] using h_const
    rw [← h_apply]
    exact P.norm_ringEquiv_intVacuum_le P.hasIntegralVacuum_rat σ₁
  have h_im_j (w : P.Φ s) : π / Real.sqrt P.d ≤ π * (Φ w (WeilData.j : P.E s)).im := by
    rw [P.phi_weilData_j, Complex.div_ofReal_im, Complex.I_im, one_div]
    have h_δ_eq : ((P.placeRow s w).embedding (P.δ : ℚ)).re = (P.d : ℝ) := by
      have h_emb : (P.placeRow s w).embedding = algebraMap ℚ ℂ := Subsingleton.elim _ _
      rw [h_emb]
      have hpos : 0 < ((P.δ : ℚ) : ℝ) := by
        simpa [h_emb] using P.δ_totPos (P.placeRow s w).embedding
      obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℚ) = P.δ := IsIntegrallyClosed.isIntegral_iff.1 P.δ.2
      have hm_eq : P.δ = (m : 𝓞 ℚ) := Subtype.ext hm.symm
      have h_d_nat : P.d = m.natAbs := by
        change (Ideal.span {P.δ}).absNorm = m.natAbs
        rw [hm_eq, Ideal.absNorm_span_singleton]
        have h_nm : Algebra.norm ℤ (m : 𝓞 ℚ) = m := by
          have h1 := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 ℚ) m
          have hr : Module.finrank ℤ (𝓞 ℚ) = 1 := by
            rw [NumberField.RingOfIntegers.rank ℚ, Module.finrank_self]
          simpa [hr] using h1
        rw [h_nm]
      have hm_pos : 0 < m := by
        have h1 : (0 : ℝ) < (m : ℝ) := by simpa [← hm] using hpos
        exact_mod_cast h1
      have h_m_eq : (m : ℝ) = P.d := by
        rw [h_d_nat]
        have h2 : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_pos.le
        simpa using congrArg (Int.cast (R := ℝ)) h2.symm
      simpa [← hm] using h_m_eq
    rw [h_δ_eq, div_eq_mul_inv]
  have hd_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 (lt_trans (by omega) P.sixty_four_lt_d)
  refine ⟨V, V, hV, hV, fun _ ↦ t₁, fun _ ↦ t₁', Λ, Λ',
    fun _ ↦ ht₁_ne, fun _ ↦ ht₁'_ne,
    fun _ ↦ by rw [ht₁_sq, Real.log_inv],
    fun _ ↦ le_of_eq ?_,
    hΛ_vac, hΛ'_vac,
    hΛ_comp,
    hΛ'_comp, fun _ x g y ↦ ?_⟩
  · have ht_n : ‖t₁‖ = (Real.sqrt (P.bigOmega s))⁻¹ := by
      rw [← Real.sqrt_sq (norm_nonneg t₁), ht₁_sq, Real.sqrt_inv]
    have ht'_n : ‖t₁'‖ = (Real.sqrt (P.bigOmega s))⁻¹ := by
      rw [← Real.sqrt_sq (norm_nonneg t₁'), ht₁'_sq, Real.sqrt_inv]
    rw [ht'_n, ht_n, ← mul_inv, Real.mul_self_sqrt hΩ_pos.le, Real.log_inv]
  · have h_sq :=
      (hΛ.scalesTranslations.norm_map_smul_vac_sq_le u₁ hβ₁ hβ₁_surj hβ₁_refl hφ₁
        (P.vacuumScale s ^ card n) h_fin_val (by positivity) h_im_j x g (realVec y)).trans
        h_rat_bound
    exact le_of_sq_le_sq h_sq (Real.exp_nonneg _)

/-- **Unconditional `k = ℚ` discharge of `ERH.HasConjugateDatum`** (derived directly from
`hasOneSidedConjugateDatum_rat` via `toHasConjugateDatum`, feeding `MainInequality.star_inequality_rat`). -/
theorem hasConjugateDatum_rat (P : Parameters ℚ) (s : ℕ) :
    ERH.HasConjugateDatum P s (fun _ ↦ P.jetScale s) :=
  (hasOneSidedConjugateDatum_rat P s).toHasConjugateDatum

/-- **Direct two-space, per-place weighted Cauchy/Gaussian bound from `ERH.HasConjugateDatumAt`:**
Takes an arbitrary per-place log-scale profile `u : P.Φ s → ℝ` dominating
`‖σ (c τ)‖ ^ 2 * exp (μ_emb (σ|_F) τ)` and outputs the per-embedding Fock bound
`exp (M_emb (σ|_F) (card (n' × n)) + w) * (2 * L + 2) ^ card (P.Φ s × n' × n) * A`
with ZERO sup over conjugates (`archimedean-weighted-kernel.md` §§1–4). Strictly supersedes the
old uniform-sup `ERH.HasConjugateDatum.norm_jet_finHeisenbergOp_le` removed in `c9719486590`
(together with `JetConjugatesAndBounds.Parameters.norm_jet_translate_le`). -/
theorem _root_.ERH.HasConjugateDatumAt.norm_jet_translate_weighted_le
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ}
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ} {M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ}
    (h_vac : P.HasIntegralVacuum) (h_at : ERH.HasConjugateDatumAt P s s₀ F μ_emb M_emb)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (V : Space (P.E s) (n' × n) (homSigns (n := n) (n' := n') 1 1)) [V.IsStd]
    (σ : ℂ ≃+* ℂ) {c : P.Φ s → ℂ} {Q : MvPolynomial (P.Φ s × n' × n) ℂ} {L : ℕ} {w A : ℝ}
    (u : P.Φ s → ℝ)
    (hu : ∀ τ : P.Φ s,
      ‖σ (c τ)‖ ^ 2 * Real.exp (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ≤
        Real.exp (u τ))
    (hQ : ∀ (z : P.Φ s × n' × n → ℂ) (R : ℝ),
      ∑ τ : P.Φ s, Real.exp (-u τ) * ∑ i : n' × n, ‖σ (z (τ, i))‖ ^ 2 ≤ (2 * L + 2) * R →
        ‖σ (MvPolynomial.eval z Q)‖ ≤ A * Real.exp (w + L * R))
    (x : n' × n → 𝔸f (P.E s)) (g : Gf (P.E s) (n' × n)) :
    ‖σ (jet ℂ Q (V.jetSeriesPi (fun τ ↦ c τ * s₀ τ)
        (V.ϱ (finVec x) (V.ω (1, g) (P.intVacuum V)))))‖ ≤
      Real.exp (M_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom (Fintype.card (n' × n)) + w) *
        (2 * L + 2) ^ Fintype.card (P.Φ s × n' × n) * A := by
  obtain ⟨_, -, h_at⟩ := h_at
  obtain ⟨E', _, _, _, φE, σ₁, σ', e, b, b', hσ₁, -, -, -, -, hV⟩ := h_at σ
  obtain ⟨V', _, t, t', Λ, Λ', ht_ne, -, hμ_eq, -, -, -, hΛ, -, hM⟩ := hV V
  have hF : V.ϱ (finVec x) (V.ω (1, g) (P.intVacuum V)) ∈ V.finitePart :=
    Space.rho_finVec_mem_finitePart x
      (Space.omega_mem_finitePart g (Submodule.smul_mem _ _ V.vacElem_mem_finitePart))
  have hu' : ∀ τ : P.Φ s, ‖σ₁ (c τ)‖ ^ 2 * ‖t (e τ)‖ ^ 2 ≤ Real.exp (u τ) := fun τ ↦ by
    have ht_pos : 0 < ‖t (e τ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (ht_ne (e τ)))
    have ht_exp : ‖t (e τ)‖ ^ 2 ≤
        Real.exp (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) :=
      (Real.log_le_iff_le_exp ht_pos).1 (le_of_eq (hμ_eq τ))
    rw [← hσ₁ (c τ)]
    exact (mul_le_mul_of_nonneg_left ht_exp (sq_nonneg _)).trans (hu τ)
  rw [hσ₁]
  exact Space.norm_jet_jetSeriesPi_le_of_weighted_growth
    (hε := by ext; simp [homSigns, pairSign])
    (hΛ.isJetConjugate _ hF) (hM h_vac x g) u hu'
    (fun z R hz ↦ by rw [← hσ₁]; exact hQ z R (by simpa only [hσ₁] using hz))

/-- **Direct two-space, per-place weighted Cauchy/Gaussian bound for `finHeisenbergOp` from
`ERH.HasConjugateDatumAt` (`archimedean-weighted-kernel.md` §§1–4):**
Strict mean-only arbitrary-`(s₀, c, u)` superseder of the old uniform-sup
`ERH.HasConjugateDatum.norm_jet_finHeisenbergOp_le` (removed in `c9719486590`), consumed live by
`JetConjugatesAndBounds.Parameters.norm_jet_le_of_isVacuumCombination`. -/
theorem _root_.ERH.HasConjugateDatumAt.norm_jet_finHeisenbergOp_weighted_le
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ}
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ} {M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ}
    (h_vac : P.HasIntegralVacuum) (h_at : ERH.HasConjugateDatumAt P s s₀ F μ_emb M_emb)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (V : Space (P.E s) (n' × n) (homSigns (n := n) (n' := n') 1 1)) [V.IsStd]
    (σ : ℂ ≃+* ℂ) {c : P.Φ s → ℂ} {Q : MvPolynomial (P.Φ s × n' × n) ℂ} {L : ℕ} {w A : ℝ}
    (u : P.Φ s → ℝ)
    (hu : ∀ τ : P.Φ s,
      ‖σ (c τ)‖ ^ 2 * Real.exp (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ≤
        Real.exp (u τ))
    (hQ : ∀ (z : P.Φ s × n' × n → ℂ) (R : ℝ),
      ∑ τ : P.Φ s, Real.exp (-u τ) * ∑ i : n' × n, ‖σ (z (τ, i))‖ ^ 2 ≤ (2 * L + 2) * R →
        ‖σ (MvPolynomial.eval z Q)‖ ≤ A * Real.exp (w + L * R))
    (x : n' × n → 𝔸f (P.E s)) (g : Gf (P.E s) (n' × n)) :
    ‖σ (jet ℂ Q (V.jetSeriesPi (fun τ ↦ c τ * s₀ τ)
        (V.finHeisenbergOp x (V.ω (1, g) (P.intVacuum V)))))‖ ≤
      Real.exp (M_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom (Fintype.card (n' × n)) + w) *
        (2 * L + 2) ^ Fintype.card (P.Φ s × n' × n) * A := by
  obtain ⟨ζ, hζ, h_fin⟩ := V.exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho x
  have h_unit : ‖σ ζ‖ = 1 := (MonoidHom.isOfFinOrder (σ : ℂ →* ℂ) hζ).norm_eq_one
  rw [h_fin, _root_.smul_apply, map_smul, map_smul, smul_eq_mul, map_mul, norm_mul,
    h_unit, one_mul]
  exact h_at.norm_jet_translate_weighted_le h_vac V σ u hu hQ x g

/-- **Direct two-space, per-place weighted Schur-jet Gram norm bound from
`ERH.HasConjugateDatumAt` (`archimedean-weighted-kernel.md` §§1–4, eqs. (4)–(5)):**
Feeds `JetConjugatesAndBounds.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`
directly via `GaloisLawTo.Space.sqrt_weylNormSq_schurJet_jetSeriesPi_le_of_vacBound` with ZERO
pointwise period sup and ZERO pointwise vacuum sup. -/
theorem _root_.ERH.HasConjugateDatumAt.sqrt_weylNormSq_schurJet_le
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ}
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ} {M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ}
    (h_vac : P.HasIntegralVacuum) (h_at : ERH.HasConjugateDatumAt P s s₀ F μ_emb M_emb)
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {ea eb : P.Φ s → ℤ} {a_ch b_ch : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a_ch ea ψ] [AutChar.HasWeight b_ch eb ψ']
    (σ : ℂ ≃+* ℂ) {c : P.Φ s → ℂ}
    (r : (n' × n → 𝔸f (P.E s)) →₀ ℂ) {B : ℝ} (hB : ∑ x ∈ r.support, ‖σ (r x)‖ ≤ B)
    (g : Gf (P.E s) n) (h : Gf (P.E s) n') (L : ℕ+)
    {κ : P.Φ s → ℕ → ℕ} {e_wt : P.Φ s → ℤ}
    (hκ : IsLiftWeight n n' κ eb e_wt) (u : P.Φ s → ℝ)
    (hu : ∀ τ : P.Φ s,
      ‖σ (c τ)‖ ^ 2 * Real.exp (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ≤
        Real.exp (u τ))
    (ξ : WeylIndex n κ → ℂ) :
    √(weylNormSq (σ ∘ (schurJet κ
        (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi (fun τ ↦ c τ * s₀ τ)
          (pairWeil (stdSpace (P.E s) n) (stdSpace (P.E s) n') a_ch b_ch ((1, g), 1, h)
            (∑ x ∈ r.support, r x •
              ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finHeisenbergOp x
                (P.intVacuum ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')))))) *ᵥ ξ))) ≤
      B * (Real.exp (M_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom (Fintype.card (n' × n)) +
          schurGrowthExponentPi n n' κ L u) *
        (2 * (L : ℝ) + 2) ^ Fintype.card (P.Φ s × n' × n)) * √(weylNormSq (σ ∘ ξ)) := by
  obtain ⟨_, -, h_at⟩ := h_at
  obtain ⟨E', _, _, _, φE, σ₁, σ', e, b, b', hσ₁, -, -, -, -, hV⟩ := h_at σ
  let V : Space (P.E s) (n' × n) (homSigns (n := n) (n' := n') 1 1) :=
    (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  obtain ⟨V', _, t, t', Λ, Λ', ht_ne, -, hμ_eq, -, -, -, hΛ, -, hM⟩ := hV V
  have hu' : ∀ τ : P.Φ s, ‖σ₁ (c τ)‖ ^ 2 * ‖t (e τ)‖ ^ 2 ≤ Real.exp (u τ) := fun τ ↦ by
    have ht_pos : 0 < ‖t (e τ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (ht_ne (e τ)))
    have ht_exp : ‖t (e τ)‖ ^ 2 ≤
        Real.exp (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) :=
      (Real.log_le_iff_le_exp ht_pos).1 (le_of_eq (hμ_eq τ))
    rw [← hσ₁ (c τ)]
    exact (mul_le_mul_of_nonneg_left ht_exp (sq_nonneg _)).trans (hu τ)
  refine sqrt_weylNormSq_le_of_dual σ fun y hy ↦ ?_
  rw [dotProduct_schurJet_mulVec, hσ₁]
  exact Space.norm_jet_pairWeil_jetSeriesPi_le_of_vacBound hΛ
    (P.vacuumScale s ^ Fintype.card (n' × n)) (hM h_vac) r
    (by simpa only [← hσ₁] using hB) g h u hu'
    (fun z R hz ↦ by
      rw [← hσ₁]
      exact hasWeightedConjugateGrowth_schurCoeffPoly hκ hy ξ L u z R
        (by simpa only [hσ₁] using hz))

/-- Averaging over `conjClosure F →ₐ[ℚ] ℂ` is invariant under precomposition with
`conjClosureEquiv F` (`emb ↦ emb.comp (conjClosureEquiv F).toAlgHom`). -/
lemma avgOverComplexEmbs_comp_conjClosureEquiv (F : IntermediateField ℚ ℂ) [NumberField F]
    (a : (conjClosure F →ₐ[ℚ] ℂ) → ℝ) :
    avgOverComplexEmbs (conjClosure F) (fun emb ↦ a (emb.comp (conjClosureEquiv F).toAlgHom)) =
      avgOverComplexEmbs (conjClosure F) a := by
  let e : (conjClosure F →ₐ[ℚ] ℂ) ≃ (conjClosure F →ₐ[ℚ] ℂ) :=
    { toFun emb := emb.comp (conjClosureEquiv F).toAlgHom
      invFun emb := emb.comp (conjClosureEquiv F).symm.toAlgHom
      left_inv emb := AlgHom.ext fun x ↦ by simp
      right_inv emb := AlgHom.ext fun x ↦ by simp }
  rw [avgOverComplexEmbs, avgOverComplexEmbs]
  congr 1
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Pullback invariance of `avgOverPrimesAbove` along any inclusion `F ≤ L` of number fields
inside `ℂ`. -/
lemma avgOverPrimesAbove_comap_inclusion {F L : IntermediateField ℚ ℂ} [NumberField F]
    [NumberField L] (hFL : F ≤ L) (l : ℕ) (h : FinPlace F → ℝ) :
    avgOverPrimesAbove L l (fun v ↦ h (FinPlace.comap (IntermediateField.inclusion hFL).toRingHom v)) =
      avgOverPrimesAbove F l h := by
  by_cases hl : l.Prime
  · have : Fact l.Prime := ⟨hl⟩
    classical
    let inc : F →ₐ[ℚ] L := IntermediateField.inclusion hFL
    let : Algebra F L := inc.toRingHom.toAlgebra
    have : IsScalarTower ℚ F L := .of_algebraMap_eq' inc.comp_algebraMap.symm
    let res : (L →ₐ[ℚ] PadicAlgCl l) → (F →ₐ[ℚ] PadicAlgCl l) := fun ψ ↦ ψ.comp inc
    have h_fiber (φ : F →ₐ[ℚ] PadicAlgCl l) :
        (Finset.univ.filter fun ψ : L →ₐ[ℚ] PadicAlgCl l ↦ res ψ = φ).card =
          Module.finrank F L := by
      let : Algebra F (PadicAlgCl l) := φ.toRingHom.toAlgebra
      have : IsScalarTower ℚ F (PadicAlgCl l) := .of_algebraMap_eq' φ.comp_algebraMap.symm
      let e : {ψ : L →ₐ[ℚ] PadicAlgCl l // res ψ = φ} ≃ (L →ₐ[F] PadicAlgCl l) :=
        { toFun ψ := { ψ.1 with commutes' := fun x ↦ AlgHom.congr_fun ψ.2 x }
          invFun ψ := ⟨ψ.restrictScalars ℚ, AlgHom.ext fun x ↦ ψ.commutes x⟩
          left_inv _ := Subtype.ext (AlgHom.ext fun _ ↦ rfl)
          right_inv _ := AlgHom.ext fun _ ↦ rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e, AlgHom.card F L (PadicAlgCl l)]
    have h_sum :
        ∑ ψ : L →ₐ[ℚ] PadicAlgCl l,
            h (FinPlace.comap inc.toRingHom (placeOfEmb ψ.toRingHom)) =
          Module.finrank F L * ∑ φ : F →ₐ[ℚ] PadicAlgCl l, h (placeOfEmb φ.toRingHom) := by
      have h_eq : ∀ ψ : L →ₐ[ℚ] PadicAlgCl l,
          FinPlace.comap inc.toRingHom (placeOfEmb ψ.toRingHom) =
            placeOfEmb (res ψ).toRingHom := fun ψ ↦ (placeOfEmb_comp inc.toRingHom ψ.toRingHom).symm
      simp_rw [h_eq]
      rw [← Finset.sum_fiberwise_of_maps_to (g := res) (t := Finset.univ)
        fun _ _ ↦ Finset.mem_univ _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      rw [Finset.sum_congr rfl fun ψ hψ ↦ by rw [(Finset.mem_filter.1 hψ).2],
        Finset.sum_const, h_fiber φ, nsmul_eq_mul]
    have hF_pos : (Module.finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have hFL_pos : (Module.finrank F L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have h_mul : (Module.finrank ℚ L : ℝ) = Module.finrank F L * Module.finrank ℚ F := by
      rw [mul_comm]
      exact_mod_cast (Module.finrank_mul_finrank ℚ F L).symm
    have hL_eq := sum_placeOfEmb_eq_finrank_mul_avgOverPrimesAbove (l := l) L
      (fun v ↦ h (FinPlace.comap inc.toRingHom v))
    have hF_eq := sum_placeOfEmb_eq_finrank_mul_avgOverPrimesAbove (l := l) F h
    rw [h_sum, hF_eq, h_mul] at hL_eq
    have h_prod_ne : (Module.finrank F L : ℝ) * Module.finrank ℚ F ≠ 0 :=
      mul_ne_zero hFL_pos hF_pos
    apply mul_left_cancel₀ h_prod_ne
    linarith
  · simp [avgOverPrimesAbove, finPlacesAbove, hl]

end ReplacementContract

end ERH.ConjugateDatum

end
