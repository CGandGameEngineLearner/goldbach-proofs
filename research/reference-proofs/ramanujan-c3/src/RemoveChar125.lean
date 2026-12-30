import InertiaConstant125
namespace ResearchSupport.Defs.Ramanujan.C3
open Field Module
noncomputable section
variable {A V : Type} [Group A] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ A V)
    (χ : A →* ℂ)

def removeChar : Representation ℂ A V where
  toFun g := (χ g)⁻¹ • ρ g
  map_one' := by rw [map_one,map_one,inv_one,one_smul]
  map_mul' a b := by
    rw [map_mul,map_mul,mul_inv,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem remove_stable (L : Submodule ℂ V) : StableAt (removeChar ρ χ) L ↔ StableAt ρ L := by
  constructor
  · intro h a x hx
    have e : (χ a)⁻¹ • ρ a x ∈ L := h a x hx
    have hn := ((Group.isUnit a).map χ).ne_zero
    simpa [smul_smul,hn] using L.smul_mem (χ a) e
  · exact fun h a x hx => L.smul_mem _ (h a x hx)

theorem remove_simple (L : Submodule ℂ V) : SimpleBlock (removeChar ρ χ) L ↔ SimpleBlock ρ L := by
  simp only [SimpleBlock,remove_stable]

theorem remove_det [FiniteDimensional ℂ V] (g : A) :
    LinearMap.det (removeChar ρ χ g) = LinearMap.det (ρ g) / (χ g)^finrank ℂ V := by
  change LinearMap.det ((χ g)⁻¹ • ρ g) = _
  rw [LinearMap.det_smul,inv_pow,div_eq_mul_inv,mul_comm]

#print axioms remove_simple
#print axioms remove_det
