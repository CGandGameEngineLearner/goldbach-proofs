import Regular164
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]


variable {m : ℕ} (D : Lattice r →ₗ[ℤ] Lattice m)

theorem retract_center :
    ∃ L : Lattice r →ₗ[ℤ] LinearMap.ker D, ∀ a : LinearMap.ker D, L a = a := by
  obtain ⟨g,hg⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  let L := LinearMap.id - g.comp D.rangeRestrict
  have hl (a) : L a ∈ LinearMap.ker D := by
    have h : D.rangeRestrict (g (D.rangeRestrict a)) = D.rangeRestrict a :=
      DFunLike.congr_fun hg _
    change D (a - g (D.rangeRestrict a)) = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val h.symm
  refine ⟨L.codRestrict _ hl,fun a => Subtype.ext ?_⟩
  change a.val - g (D.rangeRestrict a.val) = a.val
  rw [show D.rangeRestrict a.val = 0 from Subtype.ext a.property,map_zero,sub_zero]

theorem extend_center (ω : LinearMap.ker D →+ Additive Circle) :
    ∃ t : Fin r → Circle, ∀ a : LinearMap.ker D, frequency a.val t = ((ω a).toMul : ℂ) := by
  obtain ⟨L,hL⟩ := retract_center D
  let t := fun i => (ω (L (axis164 i))).toMul
  refine ⟨t,fun a => ?_⟩
  have he : (ω a).toMul = ∏ i, t i ^ a.val i := by
    have h := congrArg (fun v => ω (L v)) ((Pi.basisFun ℤ (Fin r)).sum_repr a.val)
    rw [hL] at h
    rw [← h,map_sum,map_sum,toMul_sum]
    simp only [Pi.basisFun_repr,map_smul,map_zsmul,toMul_zsmul,t,axis164]
  rw [he]
  change (∏ i, (↑(Circle.toUnits (t i)) : ℂ) ^ a.val i) =
    (↑(Circle.toUnits (∏ i, t i ^ a.val i)) : ℂ)
  simp only [map_prod,Units.coe_prod,map_zpow,Units.val_zpow_eq_zpow_val]
#print axioms extend_center
