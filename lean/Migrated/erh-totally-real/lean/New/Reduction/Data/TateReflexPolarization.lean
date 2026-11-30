import New.Reduction.Data.TateReflexArtin
import New.Reduction.Data.TateReciprocityClass

/-! # The reflex idele represents the normalized Tate class

The intersection of the principal closure with the rational finite ideles
consists of principals. Relative norm followed by inclusion lands in the
closed polarized scalars on the closure and acts by the degree on rational
ideles. Torsion freeness then removes the degree. -/

noncomputable section
open NumberField Module
open scoped Classical
namespace New.CMType
variable (E : Type) [Field E] [CMType E]

/-- A rational finite idele in the closure of the CM field scalars is a field scalar. -/
theorem principal_rational_of_mem_closure (u : (𝔸f ℚ)ˣ)
    (hu : u.map (finAdeleIncl ℚ E).toMonoidHom ∈ principalIdele.range.topologicalClosure) :
    u.map (finAdeleIncl ℚ E).toMonoidHom ∈ principalIdele.range := by
  let i := Units.map (finAdeleIncl ℚ E).toMonoidHom
  let f := i.comp (Units.map (adeleNorm ℚ E))
  have hf : Continuous f := ((continuous_adeleMap (algebraMap ℚ E)).units_map _).comp
    ((continuous_adeleNorm ℚ E).units_map _)
  have hm : principalIdele.range ≤ (polarizedPrincipals E).comap f := by
    rintro _ ⟨x,rfl⟩
    let r := x.map (Algebra.norm ℚ)
    let y := r.map (algebraMap ℚ E).toMonoidHom
    refine ⟨y, ⟨r*r,Units.ext ?_⟩, Units.ext ?_⟩
    · change algebraMap ℚ E (r.val * r.val) = y.val * star y.val
      rw [map_mul]
      simp [y]
    · change algebraMap E (𝔸f E) (algebraMap ℚ E r.val) =
        finAdeleIncl ℚ E (adeleNorm ℚ E (algebraMap E (𝔸f E) x.val))
      rw [adeleNorm_algebraMap,adeleMap_algebraMap]
      rfl
  have hcl : principalIdele.range.topologicalClosure ≤ (polarizedPrincipals E).comap f :=
    Subgroup.topologicalClosure_minimal _ hm ((isClosed_polarizedPrincipals E).preimage hf)
  have he : f (i u) = (i u) ^ finrank ℚ E := by
    apply Units.ext
    change finAdeleIncl ℚ E (adeleNorm ℚ E (finAdeleIncl ℚ E u.val)) = (finAdeleIncl ℚ E u.val)^_
    rw [adeleNorm_finAdeleIncl,map_pow]
  obtain ⟨x,_,hx⟩ := hcl hu
  have : NeZero (finrank ℚ E) := ⟨Module.finrank_pos.ne'⟩
  exact principal_of_pow_mem_principal E hu (finrank ℚ E) ⟨x,hx.trans he⟩

variable [Algebra E Ω]
local notation "L" => galoisClosureC E
local notation "R" => reflexField E
local instance : Algebra L Ω := tateSplittingAlgebra E
local instance : Algebra R Ω := tateReflexAlgebra E

/-- Milne 10.9: every reflex Artin preimage gives the actual normalized Tate
multiplier, uniquely modulo a single field scalar. -/
theorem reflexFiniteNorm_represents_tate (b : E →ₐ[ℚ] L) (σ : ℂ ≃+* ℂ)
    (g : Gal(Ω/R)) (hg : g.toRingEquiv.toRatAlgEquiv = tateRestrict σ)
    (a : (𝔸f R)ˣ) (ha : artinMap Gal(Ω/R) a = g) :
    let f := a.map (reflexFiniteNorm E b)
    artinMap Gal(Ω/E) f = tateHalfTransfer E (tateRestrict σ) ∧
      (f * star f) / tateCyclotomicIdele E σ ∈ principalIdele.range ∧
      ∀ c : (𝔸f E)ˣ, artinMap Gal(Ω/E) c = tateHalfTransfer E (tateRestrict σ) →
        (c * star c) / tateCyclotomicIdele E σ ∈ principalIdele.range →
        ∃ x : Eˣ, c = principalIdele x * f := by
  intro f
  have hf := (tateHalfTransfer_reflex E b g a ha).symm.trans (congrArg (tateHalfTransfer E) hg)
  have h := (artin_mul_star_of_tateHalfTransfer E _ f hf).trans (tateTransfer_eq_artin_cyclotomic E σ)
  let u := a.map (adeleNorm ℚ R) / (ERH.IntrinsicWeil.cyclotomicUnit σ).map (Ô ℚ).subtype.toMonoidHom
  have he : u.map (finAdeleIncl ℚ E).toMonoidHom = (f * star f) / tateCyclotomicIdele E σ := by
    change Units.map _ (_ / _) = _
    rw [map_div]
    congr 1
    exact Units.ext (reflexFiniteNorm_mul_star E b a.val).symm
  have hn : (f * star f) / tateCyclotomicIdele E σ ∈ principalIdele.range := by
    rw [← he]
    apply principal_rational_of_mem_closure
    rw [he,← artin_ker_eq_principal_closure E,MonoidHom.mem_ker,map_div,h,div_self']
  refine ⟨hf,hn, fun c hc hc' ↦ ?_⟩
  have hratio := principalIdele.range.div_mem hc' hn
  rw [div_div_div_cancel_right] at hratio
  obtain ⟨x,hx⟩ := principal_of_same_artin_and_polarization E c f (hc.trans hf.symm) hratio
  exact ⟨x,div_eq_iff_eq_mul.mp hx.symm⟩

/-- Restrict a complex automorphism fixing the actual embedded reflex field. -/
def tateRestrictReflex (σ : ℂ ≃+* ℂ) (hσ : ∀ x : R, σ (x.val : ℂ) = (x.val : ℂ)) : Gal(Ω/R) :=
  { tateRestrict σ with
    commutes' := fun x ↦ by
      apply isComplexConj_cmConj.choose.injective
      refine (tateRestrict_commutes σ (algebraMap R Ω x)).trans ?_
      have hx : isComplexConj_cmConj.choose (algebraMap R Ω x) = (x.val : ℂ) :=
        tateComplexLift_on (galoisClosureC E).val x.val
      rw [hx, hσ] }

/-- Arithmetic reciprocity for both conditions on the physical multiplier, with
the Artin preimage supplied over the embedded reflex field. -/
theorem exists_reflex_representative (b : E →ₐ[ℚ] L) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ x : R, σ (x.val : ℂ) = (x.val : ℂ)) :
    ∃ a : (𝔸f R)ˣ, artinMap Gal(Ω/R) a = tateRestrictReflex E σ hσ ∧
      ∀ f : (𝔸f E)ˣ, artinMap Gal(Ω/E) f = tateHalfTransfer E (tateRestrict σ) →
        (f * star f) / tateCyclotomicIdele E σ ∈ principalIdele.range →
        ∃ x : Eˣ, f = principalIdele x * a.map (reflexFiniteNorm E b) := by
  obtain ⟨a,ha⟩ := artinMap_surjective Gal(Ω/R) (tateRestrictReflex E σ hσ : TopologicalAbelianization _)
  exact ⟨a,ha,(reflexFiniteNorm_represents_tate E b σ (tateRestrictReflex E σ hσ) rfl a ha).2.2⟩

end New.CMType
