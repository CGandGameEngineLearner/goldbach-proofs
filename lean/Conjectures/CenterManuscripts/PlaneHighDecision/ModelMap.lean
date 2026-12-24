import Conjectures.CenterManuscripts.PlaneHighDecision.Generation

namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
open scoped Polynomial.Bivariate

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem inverse_model (E : Affine K) (x y : F) (hx : Transcendental K x)
    (he : E.polynomial.eval₂ (aeval (R := K) x).toRingHom y = 0)
    (hg : ∀ L : IntermediateField K F, x ∈ L → y ∈ L → L = ⊤) :
    ∃ f : F →ₐ[K] E.FunctionField, ∃ u, f u = U E := by
  let g : E.CoordinateRing →ₐ[K] F := AdjoinRoot.liftAlgHom E.polynomial (aeval x) y he
  have hpoly (p : K[X]) : g (algebraMap K[X] E.CoordinateRing p) = aeval x p :=
    AdjoinRoot.liftAlgHom_of _ _ _ _ _
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro b hb
    by_contra hn
    obtain ⟨d, hd, r, hr⟩ := clear_denom E b hn
    exact hx ⟨d, hd, by rw [← hpoly, hr, map_mul, hb, zero_mul]⟩
  let f : E.FunctionField →ₐ[K] F := IsFractionRing.liftAlgHom hi
  have hf (a : E.CoordinateRing) : f (algebraMap E.CoordinateRing E.FunctionField a) = g a :=
    IsFractionRing.lift_algebraMap (g := g.toRingHom) hi a
  have ht : f.fieldRange = ⊤ := by
    apply hg
    · exact ⟨_, (hf (algebraMap K[X] E.CoordinateRing X)).trans
        ((hpoly X).trans (aeval_X _))⟩
    · exact ⟨_, (hf (AdjoinRoot.root E.polynomial)).trans (AdjoinRoot.liftAlgHom_root _ _ _ _)⟩
  let b := AlgEquiv.ofBijective f ⟨f.injective, AlgHom.fieldRange_eq_top.mp ht⟩
  exact ⟨b.symm.toAlgHom, b (U E), b.symm_apply_apply _⟩

namespace SimplePole

variable [IsAlgClosed K] [CharZero K] (P : SimplePole K F)

include P in
theorem low_cover (h : dimensionOne K F) (hn : ¬obstructionCert K F) :
    ∃ a b : K, let E := (shortCurve a b).toAffine
      E.IsElliptic ∧ ∃ f : F →ₐ[K] E.FunctionField, ∃ u, f u = U E := by
  by_cases hg : ∃ x, P.leading 0 x
  · obtain ⟨x, hx⟩ := hg
    let E := (shortCurve (-1 : K) 0).toAffine
    have hE : E.IsElliptic := by
      refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
      simp only [E, shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      norm_num
    have ht := P.generates_one h hx K⟮x⟯ (mem_adjoin_simple_self _ _)
    let e := (RatFunc.algEquivOfTranscendental x (P.leading_transcendental hx)).trans
      ((IntermediateField.equivOfEq ht).trans IntermediateField.topEquiv)
    let f : RatFunc K →ₐ[K] E.FunctionField :=
      IsFractionRing.liftAlgHom (transcendental_iff_injective.mp (trU E))
    refine ⟨-1, 0, hE, f.comp e.symm.toAlgHom, e (algebraMap K[X] (RatFunc K) X), ?_⟩
    change f (e.symm (e _)) = U E
    rw [e.symm_apply_apply]
    exact (IsFractionRing.lift_algebraMap (g := (aeval (R := K) (U E)).toRingHom)
      (transcendental_iff_injective.mp (trU E)) X).trans (aeval_X _)
  · obtain ⟨x, y, hx, hy⟩ := (P.pole_cases hn).resolve_left hg
    obtain ⟨u, v, p, q, hu, hv, he⟩ := P.short_model hg hx hy
    refine ⟨p, q, P.smooth hg hu hv he, inverse_model _ u v (P.leading_transcendental hu)
      ?_ (P.generates_two h hg hu hv)⟩
    simp only [Affine.polynomial, shortCurve, eval₂_sub, eval₂_add, eval₂_pow, eval₂_mul,
      eval₂_C, eval₂_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_add, map_mul,
      map_pow, aeval_X, aeval_C, map_zero, zero_mul, add_zero, sub_eq_zero]
    exact he

include P in
theorem low_model (h : dimensionOne K F) (hn : ¬obstructionCert K F) :
    ∃ E : Affine K, E.IsElliptic ∧ Nonempty (F →ₐ[K] E.FunctionField) := by
  obtain ⟨a, b, he, f, _⟩ := P.low_cover h hn
  exact ⟨_, he, ⟨f⟩⟩

end SimplePole
end Conjectures.CenterManuscripts.PlaneHighAux
