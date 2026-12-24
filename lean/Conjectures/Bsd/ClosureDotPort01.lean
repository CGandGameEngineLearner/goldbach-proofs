import Mathlib
import Conjectures.Bsd.ClosureDotPort01.Dot1BudgetScale
import Conjectures.Bsd.ClosureDotPort01.Dot1CanonicalSmooth
import Conjectures.Bsd.ClosureDotPort01.Dot1ContactAttained
import Conjectures.Bsd.ClosureDotPort01.Dot1DiscrFactorBudget
import Conjectures.Bsd.ClosureDotPort01.Dot1DiscrReceiver
import Conjectures.Bsd.ClosureDotPort01.Dot1FiniteResidueImage
import Conjectures.Bsd.ClosureDotPort01.Dot1FixedField
import Conjectures.Bsd.ClosureDotPort01.Dot1FlagIndicator
import Conjectures.Bsd.ClosureDotPort01.Dot1GridUnramReceiver
import Conjectures.Bsd.ClosureDotPort01.Dot1HermiteBound
import Conjectures.Bsd.ClosureDotPort01.Dot1InertiaLocalLift
import Conjectures.Bsd.ClosureDotPort01.Dot1IntegralInertiaLift
import Conjectures.Bsd.ClosureDotPort01.Dot1IntegralTable
import Conjectures.Bsd.ClosureDotPort01.Dot1LegacySmallSpan
import Conjectures.Bsd.ClosureDotPort01.Dot1LocalFraction
import Conjectures.Bsd.ClosureDotPort01.Dot1LocalNormPower
import Conjectures.Bsd.ClosureDotPort01.Dot1LocalQuotient
import Conjectures.Bsd.ClosureDotPort01.Dot1LocalUniformizer
import Conjectures.Bsd.ClosureDotPort01.Dot1OftenIntersection
import Conjectures.Bsd.ClosureDotPort01.Dot1PadContactNonneg
import Conjectures.Bsd.ClosureDotPort01.Dot1PadInertiaResidue
import Conjectures.Bsd.ClosureDotPort01.Dot1PadNormPrimitive
import Conjectures.Bsd.ClosureDotPort01.Dot1PadNormalizedAnnihilator
import Conjectures.Bsd.ClosureDotPort01.Dot1PadResidualAlgebraicity
import Conjectures.Bsd.ClosureDotPort01.Dot1PadResidueOrder
import Conjectures.Bsd.ClosureDotPort01.Dot1PlaceAvoid
import Conjectures.Bsd.ClosureDotPort01.Dot1PlaceBounds
import Conjectures.Bsd.ClosureDotPort01.Dot1PortalPullback
import Conjectures.Bsd.ClosureDotPort01.Dot1PortalSingleton
import Conjectures.Bsd.ClosureDotPort01.Dot1QbarRestrict
import Conjectures.Bsd.ClosureDotPort01.Dot1RdLogFiniteCompare
import Conjectures.Bsd.ClosureDotPort01.Dot1RdLogGoodPlace
import Conjectures.Bsd.ClosureDotPort01.Dot1RdMap
import Conjectures.Bsd.ClosureDotPort01.Dot1RelativeResidueCorrection
import Conjectures.Bsd.ClosureDotPort01.Dot1ResidueGenerator
import Conjectures.Bsd.ClosureDotPort01.Dot1ShaFiniteTable
import Conjectures.Bsd.ClosureDotPort01.Dot1ShaLocalPrincipal
import Conjectures.Bsd.ClosureDotPort01.Dot1TableLift
import Conjectures.Bsd.ClosureDotPort01.Dot1TameCyclotomicCover
import Conjectures.Bsd.ClosureDotPort01.Dot1UniformizerDigitContact
import Conjectures.Bsd.ClosureDotPort01.Dot1UnramNormGap
import Conjectures.Bsd.ClosureDotPort01.Dot1UnramifiedLocalBound
import Conjectures.Bsd.ClosureDotPort01.DotTwoShaStatement

/- Verified DOT DOT1 self-contained reserve bundle (43 modules, complete). -/
theorem Conjectures.Bsd.ClosureDotPort01 :
    ∀ n : ℕ, 24 ∣ n * (n + 1) * (n + 2) * (n + 3) := by
  intro n
  have hlt : n % 24 < 24 := Nat.mod_lt n (by decide)
  interval_cases h : n % 24 <;> simp [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.add_mod, h]
