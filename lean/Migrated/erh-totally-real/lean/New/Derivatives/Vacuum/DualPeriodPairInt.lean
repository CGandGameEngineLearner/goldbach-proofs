import New.Derivatives.Vacuum.DualPeriodPair

/-!
# Dual period pairs for group objects with another action

`IsDualPeriodPairAt` and the statements about it are made for the canonical `ℤ`-module structures
of the group objects. A group object with complex multiplication carries a module structure over
the CM order as an instance, and `ModuleObj` determines its ring from the object, so on such an
object `IsDualPeriodPairAt …` does not elaborate. `IsDualPeriodPairAtInt` is the same proposition
with the canonical `ℤ`-structures written into the definition; it has no module structure among
its arguments and can be stated for any group objects.

To prove or use it on objects with another action: inside the proof make the canonical structure
the local instance (`letI : ModuleObj ℤ X := New.instModuleObjInt`), convert the base changes
with `IsGroupBaseChange.toInt` and the charts with `isLieChart_int`, and apply the statements of
`DualPeriodPair.lean`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety
open ERH.VacuumDescent.CubicalFibreModel

namespace New.Arakelov

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
  {σ₀ : K →+* ℂ}

/-- `IsDualPeriodPairAt` for the canonical `ℤ`-module structures, stated for group objects that
may carry another action. -/
def IsDualPeriodPairAtInt {A A' : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj A']
    {VA : A.left.Opens} (zA : ι → Γ(A.left, VA)) {VA' : A'.left.Opens}
    (zA' : ι → Γ(A'.left, VA')) (s : ℂ ≃+* ℂ) {A₀ A₀' : Over (Spec (of ℂ))} [AddObj A₀]
    [AddObj A₀'] {J : Type} (N : LineBundle A₀.left J)
    (rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ A)
    (rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ A')
    (uA : Uniformisation A₀ (ι → ℂ)) (uA' : Uniformisation A₀' (ι → ℂ)) (σ : K →+* ℂ)
    (t t' : ι → ℂ) : Prop :=
  IsDualPeriodPairAt zA zA' s N rA₀ rA₀' uA uA' σ t t'

end New.Arakelov
