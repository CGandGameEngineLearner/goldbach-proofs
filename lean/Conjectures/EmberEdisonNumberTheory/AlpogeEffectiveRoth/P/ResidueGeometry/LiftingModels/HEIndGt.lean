module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.GoodRuleTower

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PrimeCharPCondition_3
open RadialMetricAction IsCompleteCAT0
variable {Γ Δ Θ : Type} [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]

private theorem fEqCoeff (φ : Γ →+ Δ) (hφ : Function.Surjective φ) : ∃ (s : Δ → Γ) (ψ : Γ → φ.ker),
    (∀ x, s (φ x) + ψ x = x) ∧ (∀ x (k : φ.ker), ψ (x + k) = k + ψ x) ∧ Function.Bijective fun x => (ψ x, φ x) := by
  obtain ⟨s, hs⟩ := hφ.hasRightInverse
  have ker : ∀ k : φ.ker, φ k = 0 := fun k => k.2
  refine ⟨s, fun x => ⟨x - s (φ x), by simp [hs _]⟩, fun x => by simp, fun x k => Subtype.ext ?_,
    fun x y e => ?_, fun ⟨k, a⟩ => ⟨k + s a, ?_⟩⟩
  · simp only [map_add, ker, add_zero, AddSubgroup.coe_add]
    abel
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact sub_left_injective ((congrArg Subtype.val e₁).trans (congrArg (y - s ·) e₂.symm))
  · simp [ker, hs _]

variable [Fintype Γ] [Fintype Δ] [Fintype Θ] {E E' : MixedSampleSpace → Γ}
omit [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ] in
private theorem indepInProof_20 (hE : IsUniformLocal E) {ψ : Γ → Θ} {φ : Γ → Δ} (bij : Function.Bijective fun x => (ψ x, φ x))
    {Λ : Type} {Z : MixedSampleSpace → Λ} (h : Indep Z E) : IsUniformLocal (ψ ∘ E) ∧ Indep (ψ ∘ E) (pairVariables Z (φ ∘ E)) := by
  have parts : IsUniformLocal (pairVariables (ψ ∘ E) (φ ∘ E)) := hE.comp (uniqueApplySymmApply (Equiv.ofBijective _ bij))
  exact ⟨parts.computableGt, ((h.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e).elimInProof parts.pEqZero).2⟩

variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense]
theorem addIdentity_142 {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {χ : Γ →+ Θ} (hχ : Function.Surjective χ) {μ : Γ →+ Γ}
    (maps : ∀ x, χ x = 0 → φ (μ x) = 0) (gEqInl : ∀ y, φ y = 0 → ∃ x, χ x = 0 ∧ μ x = y) (hE : IsUniformLocal (pairVariables E E'))
    (c : ℝ≥0) {y : W.M.F} (hy : IsFixedByStabilizer (χ ∘ E') y) : projFixedByStabilizer E (c • entropyFiltration W (fun ω => E ω + μ (E' ω)) ⊞₂ y) =
      projFixedByStabilizer (φ ∘ E) (c • entropyFiltration W (fun ω => φ (E ω + μ (E' ω))) ⊞₂ y) := by
  classical
  obtain ⟨s, ψ, -, add, bij⟩ := fEqCoeff φ hφ
  obtain ⟨s', ψ', sum, -, hSum_6⟩ := fEqCoeff χ hχ
  let μ' : χ.ker →+ φ.ker := (μ.comp χ.ker.subtype).codRestrict φ.ker fun x => maps x x.2
  have coeffEqP : Function.Surjective μ' := fun y =>
    let ⟨x, hx, e⟩ := gEqInl y y.2
    ⟨⟨x, hx⟩, Subtype.ext e⟩
  obtain ⟨u', algebraicIndependentNeZero⟩ := indepInProof_20 hE.snd hSum_6 hE.pEqZero
  have high : Indep (fun ω => ψ (E ω + μ (E' ω))) (pairVariables E (χ ∘ E')) := by
    convert ((algebraicIndependentNeZero.mono (fun _ _ e => congrArg μ' e) fun _ _ e => e).mvPolynomialDvdAeval (u'.comp (cardEqFintypeCardCardSubtype μ' coeffEqP))
      fun a => Equiv.addRight (ψ (a.1 + μ (s' a.2)))).2 using 2 with ω
    conv_lhs => rw [← sum (E' ω), map_add, ← add_assoc]
    exact add _ (μ' (ψ' (E' ω)))
  have low : IsDeterminedBy (fun ω => φ (E ω + μ (E' ω))) (pairVariables (χ ∘ E') (φ ∘ E)) := fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have := maps (E' ω - E' ω') (by rw [map_sub]; exact sub_eq_zero.2 e₁)
    rw [map_sub, map_sub, sub_eq_zero] at this
    simp only [map_add, this]
    exact congrArg (· + _) e₂
  have relativeInequalityAt_6 : IsDeterminedBy (pairVariables (χ ∘ E') (φ ∘ E)) (pairVariables E (χ ∘ E')) := fun _ _ e =>
    congrArg (fun a => (a.2, φ a.1)) e
  have split : entropyFiltration W (fun ω => E ω + μ (E' ω)) =
      entropyFiltration W (fun ω => ψ (E ω + μ (E' ω))) ⊞₂ entropyFiltration W fun ω => φ (E ω + μ (E' ω)) := by
    rw [← (entropyFiltration_pair_and_orthogonal_of_indep (high.mono (fun _ _ e => e) fun _ _ e => low _ _ (relativeInequalityAt_6 _ _ e))).1]
    exact leAntisymmSetoidBoundEq (fun _ _ e => bij.1 e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e
  have ind := (indepInProof_20 hE.computableGt bij (hE.pEqZero.symm.mono (fun _ _ e => congrArg χ e) fun _ _ e => e)).2
  have zMemF := (submoduleMatrixIsClosed _).1.smul c _ ((submoduleMatrix_3 (W := W) (ind.2.1.rootSharpMordellConjecture low)).mono low)
  have hSubmoduleMatrixEqMono_11 : IsFixedByStabilizer (pairVariables (χ ∘ E') (φ ∘ E)) y := hy.mono fun _ _ e => congrArg Prod.fst e
  have fix := (submoduleMatrixIsClosed _).1.box _ zMemF _ hSubmoduleMatrixEqMono_11
  have topInProof_2 := (matrixCondition (W := W) high.1).smul c
  have fix' := (submoduleMatrixIsClosed _).1.smul c _ (submoduleMatrix_3 (W := W) high.1)
  have zero : IsPolarToInvariants (0 : W.M.F) := fun u _ => (matrixEqZero_2 u).le
  have drop := distBoundUIdentityEq (Z := φ ∘ E) ind (fun _ _ e => congrArg Prod.snd e) zero (submoduleMatrixIsClosed _).1.zero fix
  rw [xIdentity, xIdentity] at drop
  rw [split, boxIdentity, ← (distIdentity_3 high topInProof_2 fix' (IsFixedByStabilizer.mono zMemF relativeInequalityAt_6) (hSubmoduleMatrixEqMono_11.mono relativeInequalityAt_6)).2,
    projectionToBaseCongrMatrixEq high (fun _ _ e => congrArg Prod.fst e) topInProof_2 fix' (IsFixedByStabilizer.mono fix relativeInequalityAt_6), ← drop]
  exact projMonoEq (fun _ _ e => bij.1 e) (fun _ _ e => congrArg (fun x => (ψ x, φ x)) e) _

theorem hEIndGt {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {y : (MixedSampleSpace → Δ) → W.M.F} (hy : Eqv y) (c : ℝ≥0)
    (hE : IsUniformLocal E) : shiftProj W c (fun E => y (φ ∘ E)) E = shiftProj W c y (φ ∘ E) := by
  obtain ⟨E', hEImpl, ind⟩ := isRatLeSqrt Γ hE.1
  have bal := cardEqFintypeCardCardSubtype φ hφ
  have u : IsUniformLocal (pairVariables E E') := indepIff.2 ⟨hE, hEImpl, ind.symm⟩
  have u' : IsUniformLocal (pairVariables (φ ∘ E) (φ ∘ E')) := indepIff.2 ⟨hE.comp bal, hEImpl.comp bal,
    ind.symm.mono (fun _ _ e => congrArg φ e) fun _ _ e => congrArg φ e⟩
  have := addIdentity_142 (μ := AddMonoidHom.id Γ) hφ hφ (fun _ e => e) (fun y e => ⟨y, e, rfl⟩) u c (hy.aevalEqU u'.snd)
  rw [addIdentity_17 (hy.comp bal) c u, addIdentity_17 hy c u', boxMidIdentityEq, boxMidIdentityEq (y _)]
  simpa only [AddMonoidHom.id_apply, map_add, Function.comp_apply] using this

end ArithmeticProofFramework.ResidueGeometry.PrimeCharPCondition_3
