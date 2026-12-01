import Lib.CM.ReflexNorm

/-! # Reflex field and inverse type of a marked CM field

Inside the normal closure the reflex field is the fixed field of the left
stabilizer of the marked embeddings. Restricting inverse lifts to that fixed
field gives the embeddings of the reflex type, counted without multiplicity.
See Milne, *Complex Multiplication*, §§1.9, 1.16 and 1.23–1.27. -/

noncomputable section
open NumberField Finset
open scoped Classical

namespace New.CMType
variable (E : Type) [Field E] [CMType E]

local notation "L" => galoisClosureC E
local notation "G" => Gal(L/ℚ)

/-- Marked embeddings in the Galois closure, with the orientations of the given type. -/
def marks : Set (E →ₐ[ℚ] L) := Set.range fun v : InfinitePlace E ↦ toGaloisClosureC E (Φ v)

/-- Left stabilizer of the type in the absolute Galois group of the normal closure. -/
def reflexStabilizer : Subgroup G where
  carrier := {g | ∀ j : E →ₐ[ℚ] L, g.toAlgHom.comp j ∈ marks E ↔ j ∈ marks E}
  one_mem' := fun _ ↦ Iff.rfl
  mul_mem' := by
    intro g h hg hh j
    exact (hg (h.toAlgHom.comp j)).trans (hh j)
  inv_mem' := by
    intro g hg j
    have he : g.toAlgHom.comp (g.symm.toAlgHom.comp j) = j := AlgHom.ext fun x ↦ g.apply_symm_apply _
    change g.symm.toAlgHom.comp j ∈ marks E ↔ j ∈ marks E
    have hh := (hg (g.symm.toAlgHom.comp j)).symm
    rw [he] at hh
    exact hh

/-- The reflex field inside the same normal closure as the marked embeddings. -/
def reflexField : IntermediateField ℚ L := IntermediateField.fixedField (reflexStabilizer E)

local notation "R" => reflexField E

variable (baseEmb : E →ₐ[ℚ] galoisClosureC E)

/-- Distinct restrictions of the inverse lifts of the selected embeddings.
The embedding baseEmb identifies the output field inside the normal closure. -/
def inverseMarks : Finset (R →ₐ[ℚ] L) :=
  univ.filter fun j ↦ ∃ g : G, g.toAlgHom.comp baseEmb ∈ marks E ∧ g.symm.toAlgHom.comp (reflexField E).val = j

theorem mem_inverseMarks {j : R →ₐ[ℚ] L} :
    j ∈ inverseMarks E baseEmb ↔ ∃ g : G, g.toAlgHom.comp baseEmb ∈ marks E ∧ g.symm.toAlgHom.comp (reflexField E).val = j := by
  simp [inverseMarks]

private def postEquiv {F : Type} [Field F] [CharZero F] (g : G) :
    (F →ₐ[ℚ] L) ≃ (F →ₐ[ℚ] L) where
  toFun j := g.toAlgHom.comp j
  invFun j := g.symm.toAlgHom.comp j
  left_inv _ := AlgHom.ext fun _ ↦ g.symm_apply_apply _
  right_inv _ := AlgHom.ext fun _ ↦ g.apply_symm_apply _

private theorem inverseMarks_map {g : G} (hg : g.toAlgHom.comp baseEmb = baseEmb) {j : R →ₐ[ℚ] L}
    (hj : j ∈ inverseMarks E baseEmb) : g.toAlgHom.comp j ∈ inverseMarks E baseEmb := by
  obtain ⟨s, hs, rfl⟩ := (mem_inverseMarks E baseEmb).mp hj
  have hi (x : E) : g.symm (baseEmb x) = baseEmb x :=
    g.symm_apply_eq.mpr (congrArg (fun f : E →ₐ[ℚ] L ↦ f x) hg).symm
  refine (mem_inverseMarks E baseEmb).mpr ⟨s * g⁻¹, ?_, AlgHom.ext fun _ ↦ rfl⟩
  have he : (s * g⁻¹).toAlgHom.comp baseEmb = s.toAlgHom.comp baseEmb := AlgHom.ext fun x ↦ congrArg s (hi x)
  exact he.symm ▸ hs

private theorem inverseMarks_stable {g : G} (hg : g.toAlgHom.comp baseEmb = baseEmb) (j : R →ₐ[ℚ] L) :
    j ∈ inverseMarks E baseEmb ↔ postEquiv E g j ∈ inverseMarks E baseEmb := by
  refine ⟨inverseMarks_map E baseEmb hg, fun hj ↦ ?_⟩
  have hi : g.symm.toAlgHom.comp baseEmb = baseEmb := AlgHom.ext fun x ↦
    g.symm_apply_eq.mpr (congrArg (fun f : E →ₐ[ℚ] L ↦ f x) hg).symm
  have hh := inverseMarks_map E baseEmb hi hj
  simpa only [show g.symm.toAlgHom.comp (postEquiv E g j) = j from (postEquiv E g).left_inv j] using hh

/-- Product over the reflex type before descending it to the output field. -/
def reflexProduct : R →* L := ∏ j ∈ inverseMarks E baseEmb, j.toRingHom.toMonoidHom

/-- Product on the finite adeles before descent. -/
def reflexFiniteProduct : 𝔸f R →* 𝔸f L :=
  ∏ j ∈ inverseMarks E baseEmb, (adeleMap j.toRingHom).toMonoidHom

theorem reflexProduct_fixed {g : G} (hg : g.toAlgHom.comp baseEmb = baseEmb) (x : R) :
    g (reflexProduct E baseEmb x) = reflexProduct E baseEmb x := by
  simp only [reflexProduct, MonoidHom.finsetProd_apply, map_prod]
  exact prod_equiv (postEquiv E g) (fun j ↦ inverseMarks_stable E baseEmb hg j) (fun _ _ ↦ rfl)

theorem reflexFiniteProduct_fixed {g : G} (hg : g.toAlgHom.comp baseEmb = baseEmb) (x : 𝔸f R) :
    adeleMap g.toRingHom (reflexFiniteProduct E baseEmb x) = reflexFiniteProduct E baseEmb x := by
  simp only [reflexFiniteProduct, MonoidHom.finsetProd_apply, RingHom.toMonoidHom_eq_coe, map_prod]
  exact prod_equiv (postEquiv E g) (fun j ↦ inverseMarks_stable E baseEmb hg j)
    (fun j _ ↦ adeleMap_adeleMap g.toRingHom j.toRingHom x)

private theorem reflexProduct_mem (x : R) : ∃ y : E, baseEmb y = reflexProduct E baseEmb x := by
  let _ := baseEmb.toRingHom.toAlgebra
  let _ : IsGalois E L := IsGalois.tower_top_of_isGalois ℚ E L
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro g
  exact reflexProduct_fixed E baseEmb (g := g.restrictScalars ℚ) (AlgHom.ext g.commutes) x

private theorem reflexFiniteProduct_mem (x : 𝔸f R) :
    ∃ y : 𝔸f E, adeleMap baseEmb.toRingHom y = reflexFiniteProduct E baseEmb x := by
  let _ := baseEmb.toRingHom.toAlgebra
  let _ : IsGalois E L := IsGalois.tower_top_of_isGalois ℚ E L
  apply (mem_range_finAdeleIncl_iff (K := E) («L» := L)).mpr
  intro g
  exact reflexFiniteProduct_fixed E baseEmb (g := g.restrictScalars ℚ) (AlgHom.ext g.commutes) x

/-- The reflex norm of an element of the reflex field, valued in the original CM field. -/
def reflexNorm : R →* E where
  toFun x := (reflexProduct_mem E baseEmb x).choose
  map_one' := baseEmb.injective ((reflexProduct_mem E baseEmb 1).choose_spec.trans (by simp))
  map_mul' x y := baseEmb.injective (by
    change baseEmb _ = baseEmb (_ * _)
    rw [(reflexProduct_mem E baseEmb (x*y)).choose_spec, map_mul, map_mul,
    (reflexProduct_mem E baseEmb x).choose_spec, (reflexProduct_mem E baseEmb y).choose_spec])

/-- The reflex norm of finite adeles, obtained by Galois descent of the same inverse type. -/
def reflexFiniteNorm : 𝔸f R →* 𝔸f E where
  toFun x := (reflexFiniteProduct_mem E baseEmb x).choose
  map_one' := adeleMap_injective _ ((reflexFiniteProduct_mem E baseEmb 1).choose_spec.trans (by simp))
  map_mul' x y := adeleMap_injective _ (by rw [(reflexFiniteProduct_mem E baseEmb (x*y)).choose_spec,
    map_mul, map_mul, (reflexFiniteProduct_mem E baseEmb x).choose_spec, (reflexFiniteProduct_mem E baseEmb y).choose_spec])

theorem apply_reflexNorm (x : R) : baseEmb (reflexNorm E baseEmb x) = reflexProduct E baseEmb x :=
  (reflexProduct_mem E baseEmb x).choose_spec

theorem apply_reflexFiniteNorm (x : 𝔸f R) :
    adeleMap baseEmb.toRingHom (reflexFiniteNorm E baseEmb x) = reflexFiniteProduct E baseEmb x :=
  (reflexFiniteProduct_mem E baseEmb x).choose_spec

theorem reflexFiniteNorm_diagonal (x : R) :
    reflexFiniteNorm E baseEmb (algebraMap R (𝔸f R) x) = algebraMap E (𝔸f E) (reflexNorm E baseEmb x) := by
  apply adeleMap_injective baseEmb.toRingHom
  rw [apply_reflexFiniteNorm, adeleMap_algebraMap]
  change _ = algebraMap L (𝔸f L) (baseEmb (reflexNorm E baseEmb x))
  rw [apply_reflexNorm]
  simp [reflexProduct, reflexFiniteProduct, MonoidHom.finsetProd_apply]

theorem reflexFiniteNorm_principalIdele (x : Rˣ) :
    (principalIdele x).map (reflexFiniteNorm E baseEmb) = principalIdele (x.map (reflexNorm E baseEmb)) :=
  Units.ext (reflexFiniteNorm_diagonal E baseEmb _)

theorem reflexFiniteNorm_integral {x : 𝔸f R} (hx : x ∈ Ô R) : reflexFiniteNorm E baseEmb x ∈ Ô E := by
  apply (adeleMap_mem_Ô baseEmb.toRingHom).mp
  rw [apply_reflexFiniteNorm, reflexFiniteProduct, MonoidHom.finsetProd_apply]
  exact Subring.prod_mem _ fun j _ ↦ (adeleMap_mem_Ô j.toRingHom).mpr hx

/-- Inclusions of finite adele rings reflect topology. At zero use the
neighborhoods given by rational multiples of the integral adeles. -/
theorem isInducing_adeleMap {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    (f : K →+* F) : Topology.IsInducing (adeleMap f) := by
  apply IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr
  refine le_antisymm ((continuous_adeleMap f).tendsto' 0 0 (map_zero _)).le_comap ?_
  intro U hU
  obtain ⟨n, hn, h⟩ := mem_nhds_zero_finAdele_iff.mp hU
  let u := (isUnit_natCast_finAdele (E := K) hn).unit
  let t := adeleMap f (u⁻¹.val)
  have hopen : {z : 𝔸f F | t * z ∈ Ô F} ∈ nhds 0 :=
    (isOpen_Ô.preimage (continuous_const_mul t)).mem_nhds (by simp)
  filter_upwards [Filter.preimage_mem_comap hopen] with x hx
  change adeleMap f u⁻¹.val * adeleMap f x ∈ Ô F at hx
  have hi : u⁻¹.val * x ∈ Ô K := (adeleMap_mem_Ô f).mp (by simpa only [map_mul] using hx)
  have he : (n : 𝔸f K) * (u⁻¹.val * x) = x := by
    change u.val * (u⁻¹.val * x) = x
    simp [← mul_assoc]
  exact he ▸ h _ hi

@[fun_prop] theorem continuous_reflexFiniteProduct : Continuous (reflexFiniteProduct E baseEmb) := by
  change Continuous fun x ↦ reflexFiniteProduct E baseEmb x
  simp only [reflexFiniteProduct, MonoidHom.finsetProd_apply]
  exact continuous_finsetProd _ fun j _ ↦ continuous_adeleMap j.toRingHom

@[fun_prop] theorem continuous_reflexFiniteNorm : Continuous (reflexFiniteNorm E baseEmb) := by
  apply (isInducing_adeleMap baseEmb.toRingHom).continuous_iff.mpr
  simpa only [Function.comp_def, apply_reflexFiniteNorm] using continuous_reflexFiniteProduct E baseEmb

end New.CMType
