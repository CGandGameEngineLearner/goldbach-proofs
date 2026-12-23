import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/BSD/RADCOM/C11/Spectrum/Channel.lean
   Original module: OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Channel -/
section
namespace OAI.NumberTheory.BSD.RADCOM.C11

 
abbrev gi : GaussianInt := Zsqrtd.sqrtd

instance : Countable GaussianInt :=
  (show Function.Injective (fun x : GaussianInt => (x.re, x.im)) from
    fun _ _ h => Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)).countable

 
abbrev Channel (ι : Type*) := ι → GaussianInt

end OAI.NumberTheory.BSD.RADCOM.C11
