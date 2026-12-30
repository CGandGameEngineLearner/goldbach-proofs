import RadicalProjection
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

open MvPolynomial
variable {d : ℕ}

open PolySection
namespace RootProjection
variable {s : PolySection U d} {A : RadicalData Q U} (p : RootProjection s A)

theorem base_section [Algebra F E] (f : F →ₐ[F] E) (x : Fin d → F) :
    coords p.read (algebraMap F E) (Matrix.GeneralLinearGroup.map f.toRingHom (s.point x).val) =
      f ∘ x := by
  have he : entriesInv (Matrix.GeneralLinearGroup.map f.toRingHom (s.point x).val) =
      f.toRingHom ∘ entriesInv (s.point x).val := by
    funext j
    unfold entriesInv
    rw [← map_inv,Function.comp_apply]
    split <;> rfl
  funext i
  change _ = f.toRingHom (x i)
  conv_rhs => rw [← congrFun (p.section_eq x) i]
  unfold coords
  rw [he,eval₂_comp_left,show f.toRingHom.comp (algebraMap F F) = algebraMap F E from
    RingHom.ext fun c => f.commutes c]

include p in
theorem additive : s.AdditiveMod A.derived := by
  intro x y
  let f : F →ₐ[F] AlgebraicClosure F := Algebra.ofId _ _
  have h (z : Fin d → F) := (modelBaseChange A.radical f _).mpr (p.inside z)
  rw [← modelBaseChange A.derived f,map_mul,map_inv,map_mul]
  apply p.same (A.radical.geom.mul_mem (h x) (h y)) (h (x+y))
  rw [p.add _ (h x) _ (h y),p.base_section,p.base_section,p.base_section]
  exact funext fun i => (map_add f (x i) (y i)).symm
end RootProjection
