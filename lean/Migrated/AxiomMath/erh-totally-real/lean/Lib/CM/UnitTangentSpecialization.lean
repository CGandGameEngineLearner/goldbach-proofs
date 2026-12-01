import Lib.Shimura.AbelianScheme.TangentCoordinates
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Specialization on the kernel of a CM scalar with invertible differential -/

noncomputable section
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory IsLocalRing Ideal Ideal.Quotient
  Spec AddMonObj MonoidalCategory
open scoped Classical

open New.Variety

namespace New.CMGoodReduction

variable {R F O : Type} [CommRing R] [IsLocalRing R] [CommRing F] [Nontrivial F] [Ring O]
    {A : Over (Spec (CommRingCat.of R))} [IsAbelianScheme A] [ModuleObj O A]
    {I : Type} [Fintype I] [DecidableEq I] {V : A.left.Opens} {z : I → Γ(A.left,V)}
    {m : O → Matrix I I R}

/-- A scalar with invertible matrix on the integral Lie chart has no
nonzero kernel section reducing to the origin. The scalar may have
degree divisible by the residue characteristic. -/
theorem section_eq_zero_of_unit_tangent (chart : IsLieChart A (𝟙 _) V z m) {a : O}
    (ha : IsUnit (m a)) {x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A} (hx : a • x = 0)
    (b : R →+* F) (hb : toUnit (Over.mk (specMap b)) ≫ x = 0) : x = 0 := by
  obtain ⟨J, hfg, hJ⟩ := exists_ideal_le_ker_iff_factors ζ[A].left x.left
  have fg : J.FG := hfg (locallyOfFinitePresentation_left
    (h := inferInstanceAs (LocallyOfFinitePresentation (𝟙 (Spec (CommRingCat.of R))))))
  let C := R ⧸ J * J
  let q := CommRingCat.ofHom (factor (mul_le_right : J * J ≤ J))
  have sq : IsSqZeroExt q := by
    refine ⟨factor_surjective mul_le_right, fun {c d} ↦ ?_⟩
    obtain ⟨c,rfl⟩ := mk_surjective c
    obtain ⟨d,rfl⟩ := mk_surjective d
    simpa [q, eq_zero_iff_mem, ← map_mul] using mul_mem_mul
  let t := specOver R C
  let y := toUnit t ≫ x
  have hy : IsInfinitesimal q y := by
    simpa [q, y, t, C, IsInfinitesimal, eq_zero_iff_factors_zero_section, -map_comp, ← map_comp_assoc] using! hJ (mk J)
  let φ := CommRingCat.ofHom (algebraMap R C)
  have base : Spec.map φ ≫ 𝟙 _ = t.hom := Category.comp_id _
  have kill : a • y = 0 := by rw [← ModuleObj.comp_smul, hx, comp_zero]
  have tangent := chart.tangentCoords_smul base hy a
  rw [kill, tangentCoords_zero] at tangent
  have inj := Matrix.mulVec_injective_of_isUnit (ha.map φ.hom.mapMatrix)
  have zero : y = 0 := chart.isEtaleChart.eq_zero_of_tangentCoords_eq_zero (chart.zero_landsIn base) hy
    (inj (tangent.symm.trans (Matrix.mulVec_zero _).symm))
  have sqle : J ≤ J • J :=
    ((hJ (mk (J*J))).2 (eq_zero_iff_factors_zero_section.1 zero)).trans_eq mk_ker
  have leKer : J ≤ RingHom.ker b := (hJ b).2 (eq_zero_iff_factors_zero_section.1 hb)
  have bot : J = ⊥ := J.eq_bot_of_le_smul_of_le_jacobson J fg sqle
    (by rw [← Ideal.jacobson_bot]; exact leKer.trans ((le_maximalIdeal (RingHom.ker_ne_top _)).trans (maximalIdeal_le_jacobson _)))
  simpa [eq_zero_iff_factors_zero_section, bot] using hJ (.id R)

/-- Reduction on the actual group fibre embeds the indicated ideal-torsion
sections into its p-torsion, provided one element of the ideal acts
invertibly on the integral tangent space. -/
def idealTorsionSpecialization {O' : Type} [CommRing O'] [ModuleObj O' A]
    {m' : O' → Matrix I I R} (chart : IsLieChart A (𝟙 _) V z m')
    {J : Ideal O'} {a : O'} (ha : a ∈ J) (hu : IsUnit (m' a))
    {p : ℕ} (hp : (p : O') ∈ J) (b : R →+* F)
    {B : Over (Spec (CommRingCat.of F))} [AddObj B] [ModuleObj O' B]
    {j : (Over.map (specMap b)).obj B ⟶ A} (H : IsGroupBaseChange (R := O') (specMap b) j) :
    Submodule.torsionBySet O' (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A) J ↪
      {y : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ B // y ≫ (p • 𝟙 B) = 0} where
  toFun x := ⟨H.pullSection x.val, by
    have hx := (Submodule.mem_torsionBySet_iff _ _).mp x.property ⟨(p : O'), hp⟩
    simpa only [comp_nsmul, Category.comp_id, Nat.cast_smul_eq_nsmul, map_nsmul, map_zero] using
      congrArg H.pullSection (show p • x.val = 0 by simpa only [Nat.cast_smul_eq_nsmul] using hx)⟩
  inj' := by
    intro x y h
    have hz : H.pullSection (x.val - y.val) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val h
    have hres : toUnit (Over.mk (specMap b)) ≫ (x.val - y.val) = 0 := by
      have eq := congrArg H.pointEquiv hz
      rw [IsGroupBaseChange.pullSection, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, map_zero] at eq
      apply Over.OverMorphism.ext
      exact congrArg CommaMorphism.left eq
    have hk : a • (x.val - y.val) = 0 := by
      rw [smul_sub, (Submodule.mem_torsionBySet_iff _ _).mp x.property ⟨a,ha⟩,
        (Submodule.mem_torsionBySet_iff _ _).mp y.property ⟨a,ha⟩, sub_zero]
    exact Subtype.ext (sub_eq_zero.mp (section_eq_zero_of_unit_tangent chart hu hk b hres))

end New.CMGoodReduction
