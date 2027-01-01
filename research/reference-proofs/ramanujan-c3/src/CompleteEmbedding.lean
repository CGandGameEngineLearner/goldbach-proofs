import PlaceBelow
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

open scoped nonZeroDivisors
variable {w : Ramanujan.Place E} {v : Ramanujan.Place F}

theorem small_scalar (hw : w.val.comap (algebraMap F E) = v.val) (a : E) :
    ∃ c : F, c ≠ 0 ∧ algebraMap F E c * a ∈ w.val := by
  let : Algebra v.val E := ((algebraMap F E).comp (algebraMap v.val F)).toAlgebra
  let : IsScalarTower v.val F E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hi (b : v.val) : algebraMap v.val E b ∈ w.val :=
    ValuationSubring.mem_comap.mp (hw.ge b.property)
  let : Algebra v.val w.val :=
    ((algebraMap v.val E).codRestrict w.val.toSubring hi).toAlgebra
  let : IsScalarTower v.val w.val E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨c,hc⟩ := (IsIntegral.of_finite F a).exists_multiple_integral_of_isLocalization
    (v.val)⁰ a
  refine ⟨c.val.val,fun e => nonZeroDivisors.ne_zero c.property (Subtype.ext e),?_⟩
  exact (Subring.isIntegrallyClosed_iff (S := w.val)).mp inferInstance
    (hc.tower_top (A := w.val))

theorem completion_map (hw : w.val.comap (algebraMap F E) = v.val) :
    ∃ j : LocalField v →+ LocalField w, Continuous j ∧
      ∀ x, j (embedLocal v x) = embedLocal w (algebraMap F E x) := by
  let f := ((embedLocal w).comp (algebraMap F E)).toAddMonoidHom
  refine extend_additive (embedLocal v).toAddMonoidHom (embed_dense v) f ?_
  intro s hs
  obtain ⟨a,_,h⟩ := rational_ball w hs
  obtain ⟨c,hc,hi⟩ := small_scalar hw a⁻¹
  let j (x : LocalField v) := x / embedLocal v c
  have ho := (Valued.isOpen_valuationSubring (LocalField v)).preimage
    (show Continuous j from continuous_id.div_const _)
  have hz : j 0 ∈ LocalIntegers v := by simp [j]
  rw [mem_map]
  refine mem_comap.mpr ⟨_,ho.mem_nhds hz,?_⟩
  intro x hx
  apply h (algebraMap F E x)
  have hq : x / c ∈ v.val := (embed_integral v _).mp (by rw [map_div₀];exact hx)
  have e := mul_mem (ValuationSubring.mem_comap.mp (hw.ge hq)) hi
  rwa [map_div₀,← mul_assoc,div_mul_cancel₀ _ ((map_ne_zero _).mpr hc),← div_eq_mul_inv] at e
