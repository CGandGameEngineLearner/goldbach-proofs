import TensorRoots125
namespace ResearchSupport.Defs.Ramanujan.C3
open Field Module
noncomputable section
variable {F : Type} [Field F] {m : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {L : Submodule ℂ (Fin m → ℂ)} (hl : SimpleBlock (labelAction s) L)
    (χ : absoluteGaloisGroup F →* ℂ)

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Y : ∀ w : Ramanujan.Place F, PlaceLift w)

open TensorProduct Integration

def tensorLabel : Representation ℂ (absoluteGaloisGroup F)
    ((Fin m → ℂ) ⊗[ℂ] (Fin m → ℂ)) where
  toFun g := TensorProduct.map (labelAction s g) (labelAction s g)
  map_one' := by rw [map_one,← side_mul,map_one,map_one,one_mul]
  map_mul' g h := by rw [map_mul,square_mul]

theorem tensor_ramification :
    Set.Finite {v : Place F | ¬ UnramifiedAt (tensorLabel s).toHomUnits v} := by
  apply s.ramification.subset
  intro v hv hu
  apply hv
  intro A hA g
  apply Units.ext
  change TensorProduct.map (labelAction s g.val.val) (labelAction s g.val.val) =
    (1 : End ℂ ((Fin m → ℂ) ⊗[ℂ] (Fin m → ℂ)))
  have e : labelAction s g.val.val = 1 := by
    change (s.σ g.val.val).val.val = _
    rw [hu A hA g]
    rfl
  rw [e,← side_mul,map_one,map_one,one_mul]

#print axioms tensor_ramification
