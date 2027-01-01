import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.UnitLayers
import Mathlib.Algebra.Polynomial.Roots

namespace LanglandsBCKit.LocalInterfaces

/-! Integral generation gives a single polynomial test on every
conjugate. Distinct points in a fiber contribute a product of linear
factors, with divisibility in the ring of integers. -/

noncomputable section
namespace LanglandsBCLocal.Local

open Polynomial ValuativeRel
variable {K E : Type*} [Field K] [ValuativeRel K] [Field E] [ValuativeRel E] [Algebra K E]

def IntegralGenerator (K : Type*) [Field K] [ValuativeRel K] [Algebra K E] (x : E) : Prop :=
  ∀ y : E, valuation E y ≤ 1 → ∃ p : Polynomial (integers K),
    p.eval₂ ((algebraMap K E).comp (integers K).subtype) x = y

def Interpolates (z : (E ≃ₐ[K] E) → integers E) : Prop :=
  ∀ y : E, valuation E y ≤ 1 → ∃ p : Polynomial (integers E),
    ∀ g, (integers E).subtype (p.eval (z g)) = g y

theorem interpolation (compat : ∀ u : K,
    valuation E (algebraMap K E u) ≤ 1 ↔ valuation K u ≤ 1)
    {x : E} (gen : IntegralGenerator K x)
    (bound : ∀ g : E ≃ₐ[K] E, valuation E (g x) ≤ 1) :
    Interpolates (fun g : E ≃ₐ[K] E => ⟨g x,bound g⟩) := by
  let i := (algebraMap K E).comp (integers K).subtype
  let j := i.codRestrict (integers E) (fun a => (compat _).mpr a.property)
  intro y hy
  obtain ⟨p,hp⟩ := gen y hy
  refine ⟨p.map j,fun g => ?_⟩
  let s := g.toAlgHom.toRingHom
  have e : s.comp i = (integers E).subtype.comp j := by
    ext a
    exact g.commutes _
  change (integers E).subtype (eval _ (p.map j)) = s y
  rw [eval_map, hom_eval₂, ← hp, hom_eval₂]
  change _ = p.eval₂ (s.comp i) _
  rw [e]
  rfl

variable {z : (E ≃ₐ[K] E) → integers E} (h : Interpolates z)
include h
omit [ValuativeRel K]

theorem Interpolates.stable (g : E ≃ₐ[K] E) {y : E} (hy : valuation E y ≤ 1) :
    valuation E (g y) ≤ 1 := by
  obtain ⟨p,hp⟩ := h y hy
  rw [← hp]
  exact (p.eval (z g)).property

theorem Interpolates.injective : Function.Injective z := by
  intro a b e
  have agree (x : E) (hx : valuation E x ≤ 1) : a x = b x := by
    obtain ⟨p,hp⟩ := h x hx
    rw [← hp a, ← hp b, e]
  ext x
  rcases le_total (valuation E x) 1 with hx|hx
  · exact agree _ hx
  · have he := agree x⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hx)
    rwa [map_inv₀, map_inv₀, inv_inj] at he

omit h in
theorem integralBound {a b : integers E} (hab : a ∣ b) :
    valuation E (b : E) ≤ valuation E (a : E) := by
  obtain ⟨c,rfl⟩ := hab
  rw [Subring.coe_mul, map_mul]
  exact (mul_le_mul_of_nonneg_left (show valuation E (c : E) ≤ 1 from c.property)
    zero_le).trans_eq (mul_one _)

omit h in
theorem integralDifference (p : Polynomial (integers E)) (a b : integers E) :
    valuation E ((integers E).subtype (p.eval a) - (integers E).subtype (p.eval b)) ≤ valuation E ((a : E) - b) := by
  have h := (evalRingHom a).map_dvd (X_sub_C_dvd_sub_C_eval (p := p) (a := b))
  change eval a (X - C b) ∣ eval a (p - C (p.eval b)) at h
  rw [eval_sub,eval_X,eval_C,eval_sub,eval_C] at h
  exact integralBound (E := E) h

theorem Interpolates.controls (g : E ≃ₐ[K] E) (y : E) (hy : valuation E y ≤ 1) :
    valuation E (g y - y) ≤ valuation E ((z g : E) - z 1) := by
  obtain ⟨p,hp⟩ := h y hy
  simpa only [hp, AlgEquiv.one_apply] using integralDifference p (z g) (z 1)

omit h in
theorem productDivides {A I : Type*} [CommRing A] [IsDomain A] (u : I → A)
    (inj : Function.Injective u) (T : Finset I) (p : Polynomial A)
    (roots : ∀ i ∈ T, p.eval (u i) = 0) : (∏ i ∈ T, (X - C (u i))) ∣ p := by
  classical
  induction T using Finset.induction_on generalizing p with
  | empty => simp
  | @insert i T hi ih =>
    obtain ⟨q,hq⟩ := (dvd_iff_isRoot.mpr (IsRoot.def.mpr (roots i (Finset.mem_insert_self _ _))))
    rw [Finset.prod_insert hi,hq]
    apply mul_dvd_mul_left
    refine ih q fun j hj => ?_
    have e := roots j (Finset.mem_insert_of_mem hj)
    rw [hq,eval_mul,eval_sub,eval_X,eval_C] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (fun hji => hi (inj hji ▸ hj)))

end LanglandsBCLocal.Local
end

end LanglandsBCKit.LocalInterfaces
