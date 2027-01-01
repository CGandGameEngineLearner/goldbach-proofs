import GaloisCover124
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration TensorProduct
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
open Field Conjectures.GeneralizedRamanujan
variable {F : Type} [Field F] {v : Place F} {ℓ : ℕ} [Fact ℓ.Prime]
    {B : DualFrame (absoluteGaloisGroup F) V} {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))

def CoverWeight : Prop :=
  ∀ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E → IsGalois F E →
    ∀ d : ℕ, 0 < d → (p.toGlobal p.geometricFrob)^d ∈ E.fixingSubgroup →
    ∀ y : V ⊗[ℂ] V, y ≠ 0 →
      (∀ a : p.frame.degree.ker, p.toGlobal a.val ∈ E.fixingSubgroup →
        TensorProduct.map (rawLocal s p a.val) (rawLocal s p a.val) y = y) →
      ∀ z : ℂ, TensorProduct.map (rawLocal s p (p.geometricFrob^d))
        (rawLocal s p (p.geometricFrob^d)) y = z • y → ‖z‖ ≤ 1

theorem cover_bound (hb : CoverWeight s p) : RawTensorBound s p := by
  rintro y hy ⟨H,ho,hh⟩ z hz
  obtain ⟨E,hE,hg,hs⟩ := galois_cover p H ho
  obtain ⟨d,hd,he⟩ := frob_cover_power p E
  have hp (n : ℕ) : TensorProduct.map (rawLocal s p (p.geometricFrob^n))
        (rawLocal s p (p.geometricFrob^n)) y = z^n • y := by
    induction n with
    | zero =>
      rw [pow_zero,pow_zero,map_one,one_smul,← side_mul,map_one,map_one,one_mul,one_apply_eq_self]
    | succ n ih =>
      rw [pow_succ,pow_succ,map_mul,square_mul,mul_apply_eq_comp,hz,map_smul,ih,smul_smul,mul_comm z]
  have h := hb E hE hg d hd he y hy (fun a ha => hh a (hs a ha)) _ (hp d)
  rw [norm_pow] at h
  exact le_of_not_gt fun h' => (not_lt_of_ge h) (one_lt_pow₀ h' hd.ne')

#print axioms cover_bound
