import Lib.Shimura.WeakNeron.TorsionDegree.ValuationDegree
import Lib.General.Geometry.LineBundles
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! # Coordinate degrees of regular sections on a proper variety

A valuation of the fraction field of the affine coordinate cone has a centre on a
proper variety. Regularity in a frame containing this centre implies an affine-linear
bound on the coordinate degree of a section divided by a power of a fixed section.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace New.WeakNeron.TorsionDegree

variable {k L : Type} [Field k] [PerfectField k] [Field L] [Algebra k L]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [IsProper f]
  (p : Spec (.of L) ⟶ X) (hp : p ≫ f = specMap (algebraMap k L))
  {m : ℕ} (r : Fin m → L)
  [IsFractionRing (MvPolynomial.aeval r : MvPolynomial (Fin m) k →ₐ[k] L).range L]

include f hp in
/-- A bound depending only on the coordinates and the reference frame values. The
choice of the neighbourhood on which the section is regular may vary with the centre. -/
theorem exists_proper_degree_bound {I : Type} [Finite I] (u : I → L) :
    ∃ (a b : ℕ) (c d : L), c ≠ 0 ∧ d ≠ 0 ∧ ∀ n (x : L),
      (∀ (V : ValuationSubring (RatFunc L)) (l : Spec (.of V) ⟶ X),
        specMap V.subtype ≫ l = specMap (RatFunc.C : L →+* RatFunc L) ≫ p →
        ∃ (i : I) (W : X.Opens) (v : PointFn X), u i ≠ 0 ∧ LandsIn l W ∧ LandsIn p W ∧
          v.IsRegularOn W ∧ v (.of L) p = u i ^ n * x) →
      c * d ^ n * x ∈ coordinateSpace k r (a + b * n) := by
  obtain ⟨a,b,c,d,hc,hd,h⟩ := exists_valuation_degree_bound (k := k) r u
  refine ⟨a,b,c,d,hc,hd,fun n x hx ↦ h n x fun V hV ↦ ?_⟩
  let ρ := (RatFunc.C : L →+* RatFunc L).comp (algebraMap k L)
  have incl (y : k) : ρ y ∈ V := by
    simpa only [ρ, RingHom.comp_apply, Polynomial.algebraMap_apply, RatFunc.algebraMap_C] using
      hV ⟨_, (coordinateCone k r).algebraMap_mem y⟩
  let ρ₀ := ρ.codRestrict V incl
  let z := specMap (RatFunc.C : L →+* RatFunc L) ≫ p
  have comm : z ≫ f = specMap V.subtype ≫ specMap ρ₀ := by
    rw [show z ≫ f = specMap (RatFunc.C : L →+* RatFunc L) ≫ (p ≫ f) from Category.assoc .., hp]
    rw [specMap, specMap, specMap, specMap, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  let sq : ValuativeCommSq f :=
    { R := V, K := RatFunc L, i₁ := z, i₂ := specMap ρ₀, commSq := ⟨comm⟩ }
  have h_val : ValuativeCriterion.Existence f :=
    (UniversallyClosed.eq_valuativeCriterion.le X (Spec _) f inferInstance).left
  obtain ⟨⟨lift⟩⟩ := h_val sq
  have hl : specMap V.subtype ≫ lift.l = z := lift.fac_left
  obtain ⟨i,W,v,hi,hW,hpW,hv,he⟩ := hx V lift.l hl
  refine ⟨i,hi,?_⟩
  have val₁ : v _ z = RatFunc.C (v _ p) := hv (CommRingCat.ofHom RatFunc.C) p hpW
  have val₂ : v _ (specMap V.subtype ≫ lift.l) = (v _ lift.l : RatFunc L) :=
    hv (CommRingCat.ofHom V.subtype) _ hW
  rw [← he, ← val₁, ← hl, val₂]
  exact (v _ lift.l).2

end New.WeakNeron.TorsionDegree
