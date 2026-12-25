import Conjectures.Bsd.ClosureShaAvBgKitsV1.N04

/-!
Public entry point for Conjectures.Bsd.ShaAvNnV1: unconditional proof of
NNTheory directly on Conjectures.Bsd.ClosureShaAvCoarseV1.SAV.{PV, AV}.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvNnV1

theorem exists_nnTheory_uncond : ∃ D : NNData, @NNTheory D := SAV.NN.exists_nnTheory

end Conjectures.Bsd.ShaAvNnV1
