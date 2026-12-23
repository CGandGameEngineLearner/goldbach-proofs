import Conjectures.Bsd.ClosureOaiPort05.OAI_NumberTheory_BSD_RADCOM_C11_Spectrum_Channel
import Mathlib.GroupTheory.FreeAbelianGroup

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/BSD/RADCOM/C11/Spectrum/ThetaWord.lean
   Original module: OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.ThetaWord -/
section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

abbrev PairChannel (ι : Type*) := Channel ι × Channel ι

abbrev ThetaWord (ι : Type*) := FreeAbelianGroup (PairChannel ι)

variable {ι : Type*}

def zipChannel (z : Fin 2 → ℤ) (c : PairChannel ι) : Channel ι :=
  z 0 • c.1 + z 1 • c.2

def Channel.ofInt (a : ι → ℤ) : Channel ι := fun i => ↑(a i)

@[simp] lemma Channel.ofInt_apply (a : ι → ℤ) (i) : Channel.ofInt a i = a i := rfl

end OAI.NumberTheory.BSD.RADCOM.C11
