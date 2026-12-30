import SquareLisse125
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

theorem tensor_continuous (x : (Fin m → ℂ) ⊗[ℂ] (Fin m → ℂ))
    (l : (Fin m → ℂ) ⊗[ℂ] (Fin m → ℂ) →ₗ[ℂ] ℂ) :
    Continuous fun g => ι.symm (l (tensorLabel s g x)) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ ih jh => simp only [map_add]; exact ih.add jh
  | tmul x y =>
    change Continuous fun g => ι.symm (l (labelAction s g x ⊗ₜ[ℂ] labelAction s g y))
    let b := Module.finBasis ℂ (Fin m → ℂ)
    have e (g : absoluteGaloisGroup F) :
        ι.symm (l (labelAction s g x ⊗ₜ[ℂ] labelAction s g y)) =
        ∑ i, ι.symm (b.coord i (labelAction s g x)) *
          ι.symm (l (b i ⊗ₜ[ℂ] labelAction s g y)) := by
      conv_lhs => rw [← b.sum_repr (labelAction s g x)]
      simp only [TensorProduct.sum_tmul,← TensorProduct.smul_tmul',map_sum,map_smul,
        smul_eq_mul,map_mul,Module.Basis.coord_apply]
    simp_rw [e]
    exact continuous_finsetSum _ fun i _ => (s.continuous x (b.coord i)).mul
      (s.continuous y (l.comp (TensorProduct.mk ℂ _ _ (b i))))

#print axioms tensor_continuous
