import New.Derivatives.Sharpness.OriginalIndicatorFourier
import New.Derivatives.Sharpness.PhysicalIndicatorJetMatrix

/-!
# The cleared integral section of an original indicator

The `R`-section evaluated by `physicalJetMatrix` is the unique integral lift
of the cleared physical Weil indicator once the integral weight basis and the
generic deck comparison are specified.
-/

noncomputable section

namespace New.LevelPrimeJetImage

open CategoryTheory AlgebraicGeometry NumberField Space Module

variable {R : Type} [CommRing R] [Algebra R ℂ]
  {A : Over (Spec (CommRingCat.of R))} {ι : Type} (L : LineBundle A.left ι)
  {P C B H : Type} [CommGroup P] [Fintype P] [CommGroup C] [Fintype C]
  [Fintype B] [DecidableEq B] [CommGroup H] [Fintype H]
  {Ξₚ Ξ : Type} (e : ((P × C) × B) → L.H0 R)
  (u : Rˣ) (χₚ : Ξₚ → P →* Rˣ) (χ : Ξ → C →* Rˣ)

/-- The generic character on the constant part of the split weight basis. -/
def splitWeightCharacter (t : Ξₚ × Ξ) : P × C →* ℂˣ :=
  (Units.map (algebraMap R ℂ).toMonoidHom).comp
    (((χₚ t.1).comp (MonoidHom.fst P C)) * ((χ t.2).comp (MonoidHom.snd P C)))

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  (generic : L.H0 R →ₛₗ[algebraMap R ℂ] W)

private theorem generic_clearedWeightSection (t : (Ξₚ × Ξ) × B) :
    generic (clearedWeightSection L e u χₚ χ t) =
      algebraMap R ℂ (u : R) • ∑ x : P × C,
        (((splitWeightCharacter χₚ χ t.1 x)⁻¹ : ℂˣ) : ℂ) • generic (e (x, t.2)) := by
  classical
  simp only [clearedWeightSection, map_sum, map_smulₛₗ, Fintype.sum_prod_type,
    clearedIndicator, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  simp [splitWeightCharacter, mul_assoc, mul_comm]

/-- The generic realization of the cleared level section is the original
residue indicator, with its common vacuum scalar and half-level determinant. -/
theorem modDatum_eq_generic_clearedWeightSection
    (b : Basis ((P × C) × B) ℂ W) (basis : ∀ w, generic (e w) = b w)
    {n n' E : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {s' : n' → ℤˣ} (V : Space E n s) (V' : Space E n' s') (𝔪 : Modulus E)
    (label : ((Ξₚ × Ξ) × B) ≃ Matrix n' n 𝔪.ResidueRing)
    (transport : 𝒮 (V.hom V') →ₗ[ℂ] W) (D : (P × C) × H →* Module.End ℂ W)
    (c δ : ℂ) (hc : c ≠ 0) (determinant : δ = algebraMap R ℂ (u : R) * Fintype.card (P × C))
    (η : B → H →* ℂˣ)
    (orth : ∀ i j : B, ∑ h : H, (((η i h)⁻¹ : ℂˣ) : ℂ) * (η j h : ℂ) =
      if i = j then (Fintype.card H : ℂ) else 0)
    (vac : ∀ x h, D (x, h) (transport (V.hom V').vacElem) =
      c • ∑ d : B, (η d h : ℂ) • b (x, d))
    (lam : Matrix n' n 𝔪.ResidueRing → ((P × C) × H →* ℂˣ))
    (eig : ∀ t y, D y (transport (modDatum V V' 𝔪 (Pi.single t 1) Fock.vacVector)) =
      (lam t y : ℂ) • transport (modDatum V V' 𝔪 (Pi.single t 1) Fock.vacVector))
    (distinct : Function.Injective lam)
    (phase : ∀ t (y : (P × C) × H),
      lam (label t) y = splitWeightCharacter χₚ χ t.1 y.1 * η t.2 y.2)
    (t : (Ξₚ × Ξ) × B) :
    transport (modDatum V V' 𝔪 (Pi.single (label t) 1) Fock.vacVector) =
      (c / δ) • generic (clearedWeightSection L e u χₚ χ t) := by
  classical
  let Ψ := Finset.univ.image lam
  have card : Ψ.card = Fintype.card (Matrix n' n 𝔪.ResidueRing) := by
    simp [Ψ, Finset.card_image_of_injective _ distinct]
  have mem (j) : lam j ∈ Ψ := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have split (ψ) (hψ : ψ ∈ Ψ) :
      ∃ (ξ : P × C →* ℂˣ) (d : B), ∀ y : (P × C) × H, ψ y = ξ y.1 * η d y.2 := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hψ
    refine ⟨splitWeightCharacter χₚ χ (label.symm j).1, (label.symm j).2, ?_⟩
    simpa only [label.apply_symm_apply] using phase (label.symm j)
  have hcol := (modDatum_eq_weightBasis_sum V V' 𝔪 transport D b c hc η orth vac lam eig Ψ
    card mem split).2 (label t) _ _ (phase t)
  have hscale : (c / δ) * algebraMap R ℂ (u : R) = c / Fintype.card (P × C) := by
    rw [determinant]
    have hu : algebraMap R ℂ (u : R) ≠ 0 := (u.isUnit.map (algebraMap R ℂ)).ne_zero
    field_simp
  rw [generic_clearedWeightSection, smul_smul, hscale]
  simpa only [basis] using hcol

section Uniqueness

variable [Module R W] [IsScalarTower R ℂ W] (generic : L.H0 R →ₗ[R] W)

/-- In the level-line model the actual label `t` has the cleared integral lift
used for the matrix `U`. The normalization is `Dβ = |P×C|·u`, as an equality in
the generic coefficient field. Injectivity of the generic-section comparison
gives uniqueness on the chosen integral model. -/
theorem modDatum_unique_integral_weightSection
    (b : Basis ((P × C) × B) ℂ W) (basis : ∀ w, generic (e w) = b w)
    (faithful : Function.Injective generic)
    {n n' E : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {s' : n' → ℤˣ} (V : Space E n s) (V' : Space E n' s') (𝔪 : Modulus E)
    (label : ((Ξₚ × Ξ) × B) ≃ Matrix n' n 𝔪.ResidueRing)
    (transport : 𝒮 (V.hom V') →ₗ[ℂ] W) (D : (P × C) × H →* Module.End ℂ W)
    (c δ : ℂ) (hc : c ≠ 0) (determinant : δ = algebraMap R ℂ (u : R) * Fintype.card (P × C))
    (η : B → H →* ℂˣ)
    (orth : ∀ i j : B, ∑ h : H, (((η i h)⁻¹ : ℂˣ) : ℂ) * (η j h : ℂ) =
      if i = j then (Fintype.card H : ℂ) else 0)
    (vac : ∀ x h, D (x, h) (transport (V.hom V').vacElem) =
      c • ∑ d : B, (η d h : ℂ) • b (x, d))
    (lam : Matrix n' n 𝔪.ResidueRing → ((P × C) × H →* ℂˣ))
    (eig : ∀ t y, D y (transport (modDatum V V' 𝔪 (Pi.single t 1) Fock.vacVector)) =
      (lam t y : ℂ) • transport (modDatum V V' 𝔪 (Pi.single t 1) Fock.vacVector))
    (distinct : Function.Injective lam)
    (phase : ∀ t (y : (P × C) × H),
      lam (label t) y = splitWeightCharacter χₚ χ t.1 y.1 * η t.2 y.2)
    (t : (Ξₚ × Ξ) × B) :
    ∀ v : L.H0 R, transport (modDatum V V' 𝔪 (Pi.single (label t) 1) Fock.vacVector) =
        (c / δ) • generic v ↔ v = clearedWeightSection L e u χₚ χ t := by
  let real : L.H0 R →ₛₗ[algebraMap R ℂ] W :=
    { toFun := generic
      map_add' := map_add generic
      map_smul' := fun r v ↦ by simp }
  have hphysical := modDatum_eq_generic_clearedWeightSection L e u χₚ χ real b basis
    V V' 𝔪 label transport D c δ hc determinant η orth vac lam eig distinct phase t
  have hu : algebraMap R ℂ (u : R) ≠ 0 := (u.isUnit.map (algebraMap R ℂ)).ne_zero
  have hcard : (Fintype.card (P × C) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hδ : δ ≠ 0 := determinant ▸ mul_ne_zero hu hcard
  intro v
  rw [hphysical]
  change (c / δ) • generic _ = (c / δ) • generic v ↔ _
  rw [(smul_right_injective W (div_ne_zero hc hδ)).eq_iff, faithful.eq_iff, eq_comm]

end Uniqueness

end New.LevelPrimeJetImage

end
