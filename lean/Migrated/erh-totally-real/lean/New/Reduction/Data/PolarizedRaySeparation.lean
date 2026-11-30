import Lib.CM.ReflexArtin
import Lib.CM.PolarizedPrincipals
import New.Reduction.Data.ReflexRayArtin

/-! # Separating polarized scalars by finite ray tests

Rational levels give a neighbourhood basis at one in the finite idele group.
Consequently bounded-level congruences by rational polarized scalars at
every level give one equality by a global polarized scalar. -/

noncomputable section
open NumberField Set Filter
open scoped Classical
namespace New
variable (K : Type) [Field K] [NumberField K]

/-- The ray groups with positive rational integer modulus form a neighbourhood
basis at one, including in the topology on ideles (which controls the inverse). -/
theorem exists_finiteRayUnits_subset {V : Set (𝔸f K)ˣ} (hV : V ∈ nhds 1) :
    ∃ q : ℕ, q ≠ 0 ∧ (finiteRayUnits K q : Set (𝔸f K)ˣ) ⊆ V := by
  obtain ⟨W,hWV,hW,h1⟩ := mem_nhds_iff.mp hV
  let U := idelesUnitOff (K := K) ∅
  let B := Units.val '' ((U : Set (𝔸f K)ˣ) \ W)
  have hB : IsClosed B := ((isCompact_idelesUnitOff_empty.diff hW).image Units.continuous_val).isClosed
  have hO : Bᶜ ∈ nhds (1 : 𝔸f K) := hB.isOpen_compl.mem_nhds (by
    rintro ⟨y,⟨_,hy⟩,he⟩
    exact hy ((Units.ext he : y = 1) ▸ h1))
  obtain ⟨q,hq,h⟩ : ∃ q : ℕ, q ≠ 0 ∧ ∀ x ∈ Ô K, q*x+1 ∈ Bᶜ :=
    mem_nhds_zero_finAdele_iff.mp ((map_add_right_nhds_zero 1).le hO)
  refine ⟨q,hq,fun a ha ↦ hWV ?_⟩
  let d := (isUnit_natCast_finAdele (E := K) hq).unit
  let z := d⁻¹.val * (a.val-1)
  have hz : z ∈ Ô K := by
    apply mem_Ô.mpr
    intro v
    have hd : d⁻¹.val v = (q : LocField v)⁻¹ := by
      rw [(idele_inv_apply_and_ne_zero v d).1]
      rfl
    change Valued.v (d⁻¹.val v * (a.val v-1)) ≤ 1
    rw [map_mul, hd, map_inv₀]
    calc _ ≤ (Valued.v (q : LocField v))⁻¹ * Valued.v (q : LocField v) :=
              mul_le_mul_right (ha v).2 _
         _ = 1 := inv_mul_cancel₀ (by simp [hq])
  have he : (q : 𝔸f K) * z + 1 = a.val := by
    change d.val * (d⁻¹.val * (a.val-1)) + 1 = _
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, sub_add_cancel]
  by_contra hn
  exact (he ▸ h z hz) ⟨a,⟨mem_idelesUnitOff.mpr fun v _ ↦ (ha v).1,hn⟩,rfl⟩

theorem mem_closure_iff_forall_ray (P : Subgroup (𝔸f K)ˣ) (a : (𝔸f K)ˣ) :
    a ∈ P.topologicalClosure ↔ ∀ q : ℕ, q ≠ 0 → a ∈ P ⊔ finiteRayUnits K q := by
  constructor
  · intro ha q hq
    have ho : (P ⊔ finiteRayUnits K q).IsOpen :=
      Subgroup.isOpen_mono le_sup_right (finiteRayUnits_isOpen K hq)
    exact (P.topologicalClosure_minimal le_sup_left ((P ⊔ finiteRayUnits K q).isClosed_of_isOpen ho)) ha
  · intro h
    apply mem_closure_iff.mpr
    intro V hV ha
    obtain ⟨q,hq,hs⟩ := exists_finiteRayUnits_subset K
      ((hV.preimage (show Continuous (fun u : (𝔸f K)ˣ ↦ a/u) by fun_prop)).mem_nhds (by simpa using ha))
    obtain ⟨x,hx,u,hu,hxu⟩ := Subgroup.mem_sup_of_normal_right.mp (h q hq)
    exact ⟨x,by simpa [← hxu] using hs hu,hx⟩

namespace CMType
variable (E : Type) [Field E] [CMType E] (baseEmb : E →ₐ[ℚ] galoisClosureC E)

/-- Polarized ray equivalence at every level yields a single rational
polarized scalar for all division levels simultaneously. -/
theorem exists_polarized_scalar_of_forall_ray (a b : (𝔸f E)ˣ)
    (h : ∀ q : ℕ, q ≠ 0 → a/b ∈ polarizedPrincipals E ⊔ finiteRayUnits E q) :
    ∃ x ∈ polarizedScalars E, a = principalIdele x * b := by
  have ha := (mem_closure_iff_forall_ray E (polarizedPrincipals E) (a/b)).mpr h
  obtain ⟨x,hx,he⟩ := (polarizedPrincipals E).topologicalClosure_minimal le_rfl (isClosed_polarizedPrincipals E) ha
  exact ⟨x,hx,by rw [he,div_mul_cancel]⟩

/-- The arithmetic character at each modulus is the projection of the
inverse of the single idelic class, in the library's Artin convention. -/
theorem project_idelicReflexClass [Algebra (reflexField E) Ω] (q : ℕ) [NeZero q]
    (g : Gal(Ω/(reflexField E))) :
    QuotientGroup.map _ _ (MonoidHom.id (𝔸f E)ˣ)
      (show (principalIdele (K := E)).range ≤ _ from le_sup_left)
      ((idelicReflexClass E baseEmb (g : TopologicalAbelianization _))⁻¹) = reflexArithmeticClass E baseEmb q g := by
  obtain ⟨a,ha⟩ := artinMap_surjective Gal(Ω/(reflexField E)) (g : TopologicalAbelianization _)
  rw [reflexArithmeticClass_artin E baseEmb q a g ha, ← ha, idelicReflexClass_artin]
  rfl

end CMType
end New
