import Mathlib
import Conjectures.Bsd.ClosureUpperAssemblyCoreV1

theorem Conjectures.Bsd.UpperAsmCoreFreightV1 : (Conjectures.Bsd.UpperAssemblyCoreV1.AsmCoreFreightProp) := by
  refine ⟨?_, ?_⟩
  · intro m r₁ r₀ charge hc p₁ p₀ w ε hm _ _ hε h
    subst hc
    have h1 := mul_le_mul_of_nonneg_left h hm
    have h2 : 0 ≤ ε ^ 3 := pow_nonneg hε 3
    linarith
  · intro α Slow Hi Lo h1 h2
    exact h1.and h2
