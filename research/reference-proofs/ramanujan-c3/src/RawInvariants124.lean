import MoveExp124
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration TensorProduct
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
open Field Conjectures.GeneralizedRamanujan
variable {F : Type} [Field F] {v : Place F} {ℓ : ℕ} [Fact ℓ.Prime]
    {B : DualFrame (absoluteGaloisGroup F) V} {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))

def rawLocal : p.weil →* End ℂ V :=
  (Units.coeHom _).comp (B.G.subtype.comp (s.σ.comp p.toGlobal))

theorem raw_on_kernel (hw : WDRestriction s p t P) (y : V ⊗[ℂ] V) (hy : nilSquare P.N y = 0)
    (a : p.frame.degree.ker) (ha : a ∈ (P.r.comp p.frame.degree.ker.subtype).ker) :
    TensorProduct.map (rawLocal s p a.val) (rawLocal s p a.val) y = y := by
  obtain ⟨_,n,_,_,he⟩ := hw
  have aux (b : p.frame.degree.ker) (hb : b ∈ (P.r.comp p.frame.degree.ker.subtype).ker) :
      rawLocal s p b.val = truncated n P.N (tameValue t ι b) := by
    have e : P.r b.val = 1 := hb
    exact (he b).trans (by rw [e];exact one_mul _)
  have slide : sideL (rawLocal s p a.val) y = sideR (rawLocal s p a.val⁻¹) y := by
    have hneg : tameValue t ι a⁻¹ = -tameValue t ι a := by simp [tameValue]
    rw [aux a ha,show rawLocal s p a.val⁻¹ = _ from aux (a⁻¹) (Subgroup.inv_mem _ ha),
      hneg,slide_exp P.N y hy]
  rw [← side_mul,(sides_commute _ _).eq,mul_apply_eq_comp,slide,← mul_apply_eq_comp,
    ← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,one_apply_eq_self]

#print axioms raw_on_kernel
