import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureC08OptimizerTheory.M22_Wave

/- The verified optimizer library proves the tensor formulas in the
   SeedC03 namespace (hengbote, ClosureC08OptimizerTheory, ea16e57a6,
   adapting openai/math, Apache-2.0).  The separate C07/C08 interface
   packages the same formulas with its own cylinder and capacity names. -/

namespace Conjectures.Bsd

private theorem transferPressureCylinder {W : SeedC03.Coh}
    {S A B : W.C.Ob} {f : W.G.Cut → W.G.Cut}
    (c : SeedC03.Coh.PCylinder W S A B f) :
    RadcomMegaC07C08.PCylinder W S A B f where
  formula_fin hp hle := by
    have a := c.formula_fin hp hle
    exact {
      slope := a.slope
      whole := a.whole
      neutral := a.neutral
      le := a.le
      dev := a.dev
      hard hx t := a.hard hx t
      hard_neutral h _ hx t := a.hard_neutral h hx t
    }
  facts hx := by
    have a := c.facts hx
    exact {
      pinCost h _ _ ht := a.pinCost h ht
      reg_iff := a.reg_iff
      cap := a.cap
      cap_neutral := a.cap_neutral
    }

end Conjectures.Bsd

theorem Conjectures.Bsd.ClosureTensorPressureTheory : (Conjectures.Bsd.RadcomMegaC07C08.TensorPressureTheory) := by
  have h := Conjectures.Bsd.SeedC03.tensorPressureTheory
  exact {
    full_mul hs ha := Conjectures.Bsd.transferPressureCylinder (h.full_mul hs ha)
    mul_full ha hs := Conjectures.Bsd.transferPressureCylinder (h.mul_full ha hs)
  }
