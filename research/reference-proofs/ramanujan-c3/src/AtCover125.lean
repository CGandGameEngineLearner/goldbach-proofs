import SquareCont125
namespace ResearchSupport.Defs.Ramanujan.C3
open Field Module
noncomputable section
variable {F : Type} [Field F] {m : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {L : Submodule ℂ (Fin m → ℂ)} (hl : SimpleBlock (labelAction s) L)
    (χ : absoluteGaloisGroup F →* ℂ)

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Y : ∀ w : Ramanujan.Place F, PlaceLift w)

theorem open_cover_weight (mid : MiddleWeight Y ι) (ho : OpenPure Y (labelAction s))
    (v : Ramanujan.Place F) : CoverWeight s (Y v) := by
  have hp : OpenPure Y (tensorLabel s) :=
    ho.subset (fun _ hw he => hw (tensor_roots he))
  have e := mid s.different _ (tensorLabel s) (tensor_continuous s) (tensor_ramification s) hp v
  intro E hE hg d hd hfix y hy hin z hz
  apply e E hE hg d hd hfix y hy hin z
  rw [← map_pow (Y v).toGlobal]
  exact hz

#print axioms open_cover_weight
