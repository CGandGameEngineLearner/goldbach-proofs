import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaAvImpossibleV2
import Conjectures.Bsd.ShaAvImpossibleV2OpsTheory

theorem Conjectures.Bsd.ShaAvImpossibleV1OpsTheory : (Conjectures.Bsd.ShaAvImpossibleV1.BlockOpsTheory) := by
  intro hTape hFlag
  have hV2 : Conjectures.Bsd.ShaAvImpossibleV2.OpsTheoryV2 :=
    @Conjectures.Bsd.ShaAvImpossibleV2OpsTheory hTape hFlag
  refine { toPriceTheory := hV2.toPriceTheory, space := ?_ }
  intro D p hp M hc
  have hs := hV2.space (D := D) (p := p) hp hc
  exact {
    compact := hs.compact
    main := fun m e d hd r =>
      let ⟨m', f, h1, _⟩ := hs.main m e d hd r
      ⟨m', f, h1⟩
    auxiliary := hs.auxiliary
  }
