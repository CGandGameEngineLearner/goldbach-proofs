import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1

theorem Conjectures.Bsd.ShaAvInitP269GlueLayerOne : (Conjectures.Bsd.ShaAvInitialBaseV1.GlueInitialLayerOne) := by
  intro effective prism seam star line hecke artin
  exact ⟨effective, @seam prism, star, hecke line, artin line⟩
