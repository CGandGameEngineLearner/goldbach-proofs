import BlockContinuous
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
noncomputable section
variable {F : Type} [Field F] {m n r : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {v u : Ramanujan.Place F} (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))
    {U : Submodule ℂ (Fin m → ℂ)} (hl : StableAt (labelAction s) U)


def UnramifiedImageInput : Prop :=
  ∀ (F k : Type) [Field F] [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (ℓ : ℕ) [Fact ℓ.Prime] (_h : ringChar F ≠ ℓ) (ι : PadicAlgCl ℓ ≃+* ℂ)
    (δ : Field.absoluteGaloisGroup F →* ℂ),
    Continuous (fun g => ι.symm (δ g)) →
    (∀ v : ResearchSupport.Defs.Ramanujan.C3.Place F, ∃ p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v, ∀ a : p.frame.degree.ker, δ (p.toGlobal a.val) = 1) →
    Set.Finite (δ '' {g | ∀ (q n : ℕ) [ExpChar (AlgebraicClosure F) q], 1 < q^n →
      ∀ x : AlgebraicClosure F, x^(q^n) = x →
        (show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from g) x = x})

theorem geometric_det_of_unramified (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F]
    (Y : ∀ w : Ramanujan.Place F, PlaceLift w) (h : UnramifiedImageInput) : FiniteGeomDet s := by
  let : Algebra k F := ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k))).toAlgebra
  intro L hL
  obtain ⟨d,hd,he⟩ := uniform_block_power s hL.1 k Y
  apply finite_of_power _ _ d hd
  apply h F k ℓ s.different ι ((blockCharacter s hL.1)^d)
  · simp only [MonoidHom.pow_apply,map_pow]
    exact (block_continuous s hL.1).pow d
  · exact fun w => ⟨Y w,he w⟩
