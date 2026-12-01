import Lib.General.Geometry.ProperModelCover
import Lib.Shimura.WeakNeron.FibreConnected.Connected

/-! # Connectedness descends along an integral local valuation cover -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
namespace New.WeakNeron.FibreConnected
open Variety

/-- Take the reduced closure of one lift of the generic point to the integral cover.
It still surjects onto the original scheme, including on its closed fibre. -/
theorem isConnected_special_of_integral_cover {V W : Type} [CommRing V] [IsLocalRing V]
    [CommRing W] [IsAbsIntegrallyClosedLocal W] [PreValuationRing W] (a : V →+* W)
    [IsLocalHom a] (ha : Function.Injective a) (integral : a.IsIntegral)
    {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ Spec (.of V)) [IsProper f] :
    _root_.IsConnected (f ⁻¹' {closedPoint V}) := by
  let g := specMap a
  have : IsIntegralHom g := IsIntegralHom.SpecMap_iff.mpr integral
  have : Surjective g := ⟨integral.comap_surjective ha⟩
  let π := pullback.fst f g
  let s := pullback.snd f g
  obtain ⟨η,hη⟩ := π.surjective (genericPoint X)
  let Z : TopologicalSpace.Closeds ↥(pullback f g) := ⟨closure {η},isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have : IsIntegral I.subscheme := ModelDescent.isIntegral_subscheme_vanishingIdeal Z isIrreducible_singleton.closure
  let j := I.subschemeι
  let p := j ≫ π
  let q := j ≫ s
  have surj : Function.Surjective p := by
    have hz : η ∈ Set.range j := by
      rw [show Set.range j = (Z : Set _) by rw [Scheme.IdealSheafData.range_subschemeι,Scheme.IdealSheafData.coe_support_vanishingIdeal]]
      exact subset_closure (Set.mem_singleton η)
    obtain ⟨z,hz⟩ := hz
    have mem : genericPoint X ∈ Set.range p := ⟨z,by rw [Scheme.Hom.comp_apply,hz,hη]⟩
    exact fun x ↦ (genericPoint_specializes x).mem_closed p.isClosedMap.isClosed_range mem
  have fac : p ≫ f = q ≫ g := by simp only [p,q,π,s,Category.assoc,pullback.condition]
  have centre (w : PrimeSpectrum W) : g w = closedPoint V ↔ w = closedPoint W := by
    refine ⟨fun e ↦ ?_,fun e ↦ e ▸ comap_closedPoint a⟩
    algebraize [a]
    have m : (w.asIdeal.under V).IsMaximal := by
      change (g w).asIdeal.IsMaximal
      rw [e]
      exact maximalIdeal.isMaximal V
    exact PrimeSpectrum.ext ((Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := V) w.asIdeal m).eq_of_le
      (maximalIdeal.isMaximal W).ne_top (le_maximalIdeal w.isPrime.ne_top))
  have image : p '' (q ⁻¹' {closedPoint W}) = f ⁻¹' {closedPoint V} := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (congrArg (fun i : I.subscheme ⟶ Spec (.of V) ↦ i z) fac).trans ((centre (q z)).mpr hz)
    · intro hx
      obtain ⟨z,rfl⟩ := surj x
      exact ⟨z,(centre (q z)).mp ((congrArg (fun i : I.subscheme ⟶ Spec (.of V) ↦ i z) fac.symm).trans hx),rfl⟩
  rw [← image]
  exact (isConnected_special q).image p p.continuous.continuousOn

end New.WeakNeron.FibreConnected
