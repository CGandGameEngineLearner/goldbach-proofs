import Lib.Shimura.AbelianScheme.DivisionFixedField
import New.Derivatives.Vacuum.PhysicalCMTameInertia

/-! # Rational torsion counts in the inertia field of the marked variety -/

noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory New New.Variety NumberField
namespace ERH.CMReduction

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)

/-- Count division points over an algebraic closure using the actual complex period lattice. -/
theorem card_geometric_division_of_uniformisation {K : IntermediateField ℚ ℂ} [NumberField K]
    {O : Type} [CommRing O] {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj O X]
    {C : Over (Spec (.of ℂ))} [IsAbelianScheme C] [ModuleObj O C]
    {π : (Over.map (specMap K.val.toRingHom)).obj C ⟶ X} (hp : IsGroupBaseChange (R := O) _ π)
    {V : Type} [FinComplexSpace V] (u : Uniformisation C V)
    {g : ℕ} (dim : SmoothOfRelativeDimension g X.hom) (rank : Module.finrank ℂ V = g)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L] (m : ℕ) (hm : 0 < m) :
    Nat.card (divisionPoints (O := O) X L m) = m ^ (2 * g) := by
  obtain ⟨j, bij, _⟩ := division_embedding_and_open_kernel (L := L) (O := O) X dim m hm
  let e := (LinearEquiv.ofBijective _ bij).trans (divisionEquiv_of_complex_fibre hp m).symm
  let d : Submodule.torsionBy O (ComplexPoint C) (m : O) ≃ {x : ComplexPoint C // m • x = 0} :=
    Equiv.subtypeEquivRight fun x ↦ by
      change (m : O) • x = 0 ↔ m • x = 0
      rw [Nat.cast_smul_eq_nsmul]
  rw [Nat.card_congr (e.toEquiv.trans d), u.card_torsion hm.ne', rank, Nat.mul_comm]

/-- The entire geometric m-division group has the cardinality of the complex
period lattice modulo m. -/
theorem card_geometric_division {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p)
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) X.hom)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L] (m : ℕ) (hm : 0 < m) :
    Nat.card (divisionPoints (O := 𝓞 (P.E s)) X L m) =
      m ^ (2 * Fintype.card (InfinitePlace (P.E s))) :=
  card_geometric_division_of_uniformisation hp (P.cmVarietyUniformisation s) dim
    (by simp [Module.finrank_fintype_fun_eq_card]) L m hm

/-- At a potentially ramified place choose a single field after which the
fixed field of inertia has all m^(2g) torsion points, simultaneously
for every power m of the chosen auxiliary prime. The points here are
morphisms over that fixed field. -/
theorem physicalDivision_rational_inertiaField {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p)
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) X.hom)
    [Algebra K Ω] [IsAlgClosure K Ω] {v : FinPlace K} {A : ClosurePlace} (hA : IsPlaceOver A v)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (unit : A.valuation (ℓ : Ω) = 1) :
    ∃ T : IntermediateField K Ω, FiniteDimensional K T ∧
      let F := (IntermediateField.fixedField (inertiaGroup Gal(Ω/T) A)).restrictScalars K
      ∀ n : ℕ, let m := ℓ ^ (n+1)
        Function.Bijective (divisionMap (O := 𝓞 (P.E s)) X F.val m) ∧
        Nat.card (divisionPoints (O := 𝓞 (P.E s)) X F m) = m ^ (2 * Fintype.card (InfinitePlace (P.E s))) := by
  obtain ⟨T,fin,fixed⟩ := physicalDivision_potentially_unramified P s hp dim hA ℓ hℓ unit
  let H := inertiaGroup Gal(Ω/T) A
  let F := (IntermediateField.fixedField H).restrictScalars K
  refine ⟨T,fin,fun n ↦ ?_⟩
  let m := ℓ ^ (n+1)
  have bij : Function.Bijective (divisionMap (O := 𝓞 (P.E s)) X F.val m) :=
    ⟨divisionMap_injective X F.val m, fun x ↦ (division_fixedField X dim T H m (pow_pos hℓ _) x).mp
      fun σ hσ ↦ LinearMap.congr_fun (fixed σ hσ n) x⟩
  exact ⟨bij,(Nat.card_congr (Equiv.ofBijective _ bij)).trans (card_geometric_division P s hp dim Ω m (pow_pos hℓ _))⟩

end ERH.CMReduction
