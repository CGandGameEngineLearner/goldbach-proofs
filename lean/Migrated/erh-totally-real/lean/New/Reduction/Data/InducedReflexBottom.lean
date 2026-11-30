import New.Reduction.Data.TateReflexArtin
import New.Reduction.Data.FieldsAndPlaces

/-! # The reflex norm of the physical CM type takes values in the bottom field

The stage type is induced by the sign of the fixed bottom element. In the
Galois closure, the inverse type is therefore stable under every automorphism
fixing the bottom field. This descends the whole finite reflex norm, including
its unit factors. -/

noncomputable section
open NumberField Finset
open scoped Classical
namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)
local notation "E" => P.E s
local notation "L" => galoisClosureC E
local notation "R" => CMType.reflexField E
local notation "G" => Gal(L/ℚ)

private theorem marks_iff_positive (j : E →ₐ[ℚ] L) :
    j ∈ CMType.marks E ↔ 0 < (j (P.rE s) : ℂ).im := by
  constructor
  · rintro ⟨v,rfl⟩
    exact P.phi_rE_im_pos s v
  · intro h
    let φ := (galoisClosureC E).val.toRingHom.comp j.toRingHom
    refine ⟨InfinitePlace.mk φ,AlgHom.ext fun x ↦ Subtype.ext ?_⟩
    exact RingHom.congr_fun (P.embOfPlace_eq_of_mk_eq s (φ := φ) rfl h).symm x


private theorem stable_post (j : E →ₐ[ℚ] L) {g : G} (hg : g (j (P.rE s)) = j (P.rE s)) {a : R →ₐ[ℚ] L}
    (ha : a ∈ CMType.inverseMarks E j) : g.toAlgHom.comp a ∈ CMType.inverseMarks E j := by
  obtain ⟨t,ht,rfl⟩ := (CMType.mem_inverseMarks E j).1 ha
  refine (CMType.mem_inverseMarks E j).2 ⟨t*g⁻¹,?_,AlgHom.ext fun _ ↦ rfl⟩
  apply (P.marks_iff_positive s _).2
  change 0 < (t (g.symm (j (P.rE s))) : ℂ).im
  rw [g.symm_apply_eq.mpr hg.symm]
  exact (P.marks_iff_positive s _).1 ht

private theorem reflexProduct_fixed_of_bottom (j : E →ₐ[ℚ] L) (g : G) (hg : g (j (P.rE s)) = j (P.rE s)) (x : 𝔸f R) :
    adeleMap g.toRingHom (CMType.reflexFiniteProduct E j x) = CMType.reflexFiniteProduct E j x := by
  let e : (R →ₐ[ℚ] L) ≃ (R →ₐ[ℚ] L) :=
    { toFun := fun a ↦ g.toAlgHom.comp a
      invFun := fun a ↦ g.symm.toAlgHom.comp a
      left_inv := fun _ ↦ AlgHom.ext fun _ ↦ g.symm_apply_apply _
      right_inv := fun _ ↦ AlgHom.ext fun _ ↦ g.apply_symm_apply _ }
  simp only [CMType.reflexFiniteProduct, MonoidHom.finsetProd_apply, RingHom.toMonoidHom_eq_coe, map_prod]
  apply prod_equiv e
  · intro a
    refine ⟨P.stable_post s j hg,fun h ↦ ?_⟩
    exact e.left_inv a ▸ P.stable_post s j (g.symm_apply_eq.mpr hg.symm) h
  · exact fun a _ ↦ adeleMap_adeleMap g.toRingHom a.toRingHom x

private theorem reflexNorm_from_bottom (j : E →ₐ[ℚ] L) (x : 𝔸f R) :
    ∃ b : 𝔸f P.F, finAdeleIncl P.F E b = CMType.reflexFiniteNorm E j x := by
  let i := j.toRingHom.comp (algebraMap P.F E)
  let := i.toAlgebra
  let : IsGalois P.F L := IsGalois.tower_top_of_isGalois ℚ P.F L
  have mem : CMType.reflexFiniteProduct E j x ∈ (finAdeleIncl P.F L).range := by
    apply mem_range_finAdeleIncl_iff.mpr
    intro g
    exact P.reflexProduct_fixed_of_bottom s j (g.restrictScalars ℚ) (g.commutes P.rF) x
  obtain ⟨b,hb⟩ := mem
  refine ⟨b,adeleMap_injective j.toRingHom ?_⟩
  rw [CMType.apply_reflexFiniteNorm]
  exact (adeleMap_adeleMap j.toRingHom (algebraMap P.F E) b).trans hb

/-- The finite reflex norm in the bottom field of the induced stage type. -/
def bottomReflexFiniteNorm (j : E →ₐ[ℚ] L) : 𝔸f R →* 𝔸f P.F where
  toFun x := (P.reflexNorm_from_bottom s j x).choose
  map_one' := adeleMap_injective (algebraMap P.F E)
    ((P.reflexNorm_from_bottom s j 1).choose_spec.trans (by simp))
  map_mul' x y := adeleMap_injective (algebraMap P.F E) (by
    change finAdeleIncl P.F E _ = finAdeleIncl P.F E (_ * _)
    rw [(P.reflexNorm_from_bottom s j (x*y)).choose_spec,map_mul,map_mul,
      (P.reflexNorm_from_bottom s j x).choose_spec,(P.reflexNorm_from_bottom s j y).choose_spec])

/-- Extension of the bottom idele recovers exactly the stage reflex norm. -/
theorem map_bottomReflexFiniteNorm (j : E →ₐ[ℚ] L) (a : (𝔸f R)ˣ) :
    (a.map (P.bottomReflexFiniteNorm s j)).map (finAdeleIncl P.F E).toMonoidHom =
      a.map (CMType.reflexFiniteNorm E j) :=
  Units.ext (P.reflexNorm_from_bottom s j a.val).choose_spec

end New.Parameters
