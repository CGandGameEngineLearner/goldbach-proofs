import Lib.CM.ReflexField
import New.Reduction.Data.RayCyclotomicDegree

/-! # Reflex norms at a finite ray level

The valuation of an extended local element is the original valuation raised
to its ramification index. Thus inclusions of finite ideles both preserve
and reflect a rational ray congruence, even at ramified primes. -/

noncomputable section

open NumberField Valued
open scoped Classical
namespace New

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]

theorem adeleMap_mem_finiteRayUnits_iff (f : E →+* K) (q : ℕ) (a : (𝔸f E)ˣ) :
    a.map (adeleMap f) ∈ finiteRayUnits K q ↔ a ∈ finiteRayUnits E q := by
  change (∀ w : FinPlace K, _ ∧ _) ↔ ∀ v : FinPlace E, _ ∧ _
  refine Iff.trans ?_ (FinPlace.comap_surjective f).forall.symm
  apply forall_congr'
  intro w
  let v := w.comap f
  let i := locMap f (u := v) (w := w) rfl
  have h := isEquiv_comap_locMap f (u := v) (w := w) rfl
  change (Valued.v (adeleMap f a.val w) = 1 ∧ Valued.v (adeleMap f a.val w - 1) ≤ _)
    ↔ Valued.v (a.val v) = 1 ∧ Valued.v (a.val v - 1) ≤ _
  rw [adeleMap_apply f (u := v) rfl]
  change (Valued.v (i (a.val v)) = 1 ∧ Valued.v (i (a.val v) - 1) ≤ _) ↔ _
  have hu := and_congr (h (a.val v) 1) (h 1 (a.val v))
  have hc := h (a.val v - 1) (q : LocField v)
  simpa [i, Valuation.comap_apply, le_antisymm_iff] using and_congr hu hc

theorem adeleNorm_mem_finiteRayUnits [Algebra E K] [IsGalois E K] {q : ℕ}
    {a : (𝔸f K)ˣ} (ha : a ∈ finiteRayUnits K q) :
    a.map (adeleNorm E K) ∈ finiteRayUnits E q := by
  apply (adeleMap_mem_finiteRayUnits_iff (algebraMap E K) q _).mp
  have eq : (a.map (adeleNorm E K)).map (finAdeleIncl E K) =
      ∏ g : Gal(K/E), a.map (adeleMap (g : K →+* K)).toMonoidHom := by
    apply Units.ext
    simpa using finAdeleIncl_adeleNorm E K a.val
  rw [eq]
  exact Subgroup.prod_mem _ fun g _ ↦ (adeleMap_mem_finiteRayUnits_iff _ q _).mpr ha

namespace CMType
variable (F : Type) [Field F] [CMType F]

theorem splittingFiniteNorm_mem_finiteRayUnits {q : ℕ} {a : (𝔸f (galoisClosureC F))ˣ}
    (ha : a ∈ finiteRayUnits (galoisClosureC F) q) :
    a.map (splittingFiniteNorm F) ∈ finiteRayUnits F q := by
  have eq : a.map (splittingFiniteNorm F) =
      ∏ v : InfinitePlace F, a.map (finiteNormAlong (normalMark F v)) := by
    apply Units.ext
    simp [splittingFiniteNorm, MonoidHom.finsetProd_apply]
  rw [eq]
  apply Subgroup.prod_mem
  intro v _
  let _ := (normalMark F v).toAlgebra
  let _ : IsGalois F (galoisClosureC F) := IsGalois.tower_top_of_isGalois ℚ F _
  exact adeleNorm_mem_finiteRayUnits ha

variable (baseEmb : F →ₐ[ℚ] galoisClosureC F)

/-- The reflex norm respects the rational level, at every prime of the modulus. -/
theorem reflexFiniteNorm_mem_finiteRayUnits {q : ℕ} {a : (𝔸f (reflexField F))ˣ}
    (ha : a ∈ finiteRayUnits (reflexField F) q) :
    a.map (reflexFiniteNorm F baseEmb) ∈ finiteRayUnits F q := by
  apply (adeleMap_mem_finiteRayUnits_iff baseEmb.toRingHom q _).mp
  have eq : (a.map (reflexFiniteNorm F baseEmb)).map (adeleMap baseEmb.toRingHom) =
      ∏ j ∈ inverseMarks F baseEmb, a.map (adeleMap j.toRingHom).toMonoidHom := by
    apply Units.ext
    simpa [reflexFiniteProduct, MonoidHom.finsetProd_apply] using apply_reflexFiniteNorm F baseEmb a.val
  rw [eq]
  exact Subgroup.prod_mem _ fun j _ ↦ (adeleMap_mem_finiteRayUnits_iff j.toRingHom q _).mpr ha

/-- Reflex norm on the finite idelic presentation of a ray class group. A CM
field has no real-place signs to add to these finite ray conditions. -/
def reflexRayClassNorm (q : ℕ) :=
  QuotientGroup.map (principalIdele.range ⊔ finiteRayUnits (reflexField F) q)
    (principalIdele.range ⊔ finiteRayUnits F q) (Units.map (reflexFiniteNorm F baseEmb)) (by
      apply sup_le
      · rintro _ ⟨x, rfl⟩
        exact (le_sup_left : principalIdele.range ≤ _)
          ⟨x.map (reflexNorm F baseEmb), (reflexFiniteNorm_principalIdele F baseEmb x).symm⟩
      · exact fun _ ha ↦ (le_sup_right : finiteRayUnits F q ≤ _) (reflexFiniteNorm_mem_finiteRayUnits F baseEmb ha))

theorem reflexRayClassNorm_mk (q : ℕ) (a : (𝔸f (reflexField F))ˣ) :
    reflexRayClassNorm F baseEmb q (QuotientGroup.mk a) =
      QuotientGroup.mk (a.map (reflexFiniteNorm F baseEmb)) := rfl

end CMType
end New
