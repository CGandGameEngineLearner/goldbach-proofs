import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.DivisionField
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.RamificationAverage
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.IntegralBreaks

namespace LanglandsBCKit.LocalInterfaces

/-! Hasse–Arf for every Galois subextension of a finite division
field. Divisibility uses positive lower indices, so the tame drop
at zero is included without a special convention about jumps. -/

noncomputable section
namespace LanglandsBCLocal.Local

open ValuativeRel Tower
variable {K L E : Type*} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
  [Algebra L E] [IsScalarTower K L E] [FiniteDimensional K L] [IsGalois K L]
  [FiniteDimensional K E] [IsGalois K E]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [(valuation K).HasExtension (valuation E)]
  [(valuation K).HasExtension (valuation L)]
  {π : K} {x : ℕ → E} {d : ℕ}

theorem DivisionField.breaks (c : DivisionField π x d) : Lower.IntegralBreaks (lower K L) := by
  have sep := separatesInertia c.generation
  have stop := c.orbit.ends sep
  obtain ⟨m,hm⟩ := lowerEnds K L
  exact Lower.integralQuotient (restriction K L E) (lowerAnti K E) (residueSizeGt K)
    (fun _ hk _ lo hi => c.orbit.orders sep hk.le lo hi) stop
    (lowerAnti K L) hm (average stop hm)

end LanglandsBCLocal.Local
end

end LanglandsBCKit.LocalInterfaces
