import PrimitiveEquivalence
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
noncomputable section
variable {F : Type} [Field F] {m n r : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {v u : Ramanujan.Place F} (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))
    {U : Submodule ℂ (Fin m → ℂ)} (hl : StableAt (labelAction s) U)



theorem based_primitive_iff {G : QuasiSplitModel F n} (D : BasedDual G B r) :
    PureZero P ↔ ∀ a : ℂ, PrimitiveValue P ⊤ a → ‖a‖ = 1 := by
  rw [primitive_pure_iff]
  exact and_iff_right (based_completion D p P)
