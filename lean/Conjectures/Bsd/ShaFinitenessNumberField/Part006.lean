import Conjectures.Bsd.ShaFinitenessNumberField.Part005
import Conjectures.Bsd.ClosurePatchShaFaithful
-- SPDX-License-Identifier: Apache-2.0

-- TransportH1
section
/- SPDX-License-Identifier: Apache-2.0
Modified for the number-field Sha statement.
Based on openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
and CGandGameEngineLearner/goldbach-proofs (Apache 2.0).
See https://www.apache.org/licenses/LICENSE-2.0
-/
/- Adapted from the fleet Apache-2.0 bsd-sha-transport package and its UniverseLift. -/

noncomputable section

namespace Conjectures.Bsd.UniverseTransport
universe u v
open CategoryTheory Limits Topology Filter
open IsDedekindDomain NumberField TopRep ContinuousCohomology Field

section Restriction
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    {A : TopRep.{u} ℤ (absoluteGaloisGroup K)}
    {B : TopRep.{v} ℤ (absoluteGaloisGroup L)}
    (f : A →+ B) (hact : ∀ g P, f (A.ρ (resG K L g) P) = B.ρ g (f P))

def Models (f : A →+ B) (x : continuousCohomology 1 A) (z : cocycles B 1) : Prop :=
  ∀ g, evalCocycle z g = f (evalCocycle (repCocycle x) (resG K L g))

include hact
theorem model_exists (hcont : Continuous f) (x : continuousCohomology 1 A) :
    ∃ z, Models (B:=B) f x z := by
  let q : C(absoluteGaloisGroup L,B) :=
    ⟨fun g => f (evalCocycle (repCocycle x) (resG K L g)),
      hcont.comp ((evalCocycle (repCocycle x)).continuous.comp (resG K L).continuous)⟩
  apply realize q
  intro g h
  change f (evalCocycle (repCocycle x) (resG K L (g*h))) =
    f (evalCocycle (repCocycle x) (resG K L g)) + B.ρ g (f (evalCocycle (repCocycle x) (resG K L h)))
  rw [map_mul,crossed_cocycle,map_add,hact]

theorem local_model {x : continuousCohomology 1 A} {z : cocycles B 1} (hz : Models f x z)
    {V : Type u} {W : Type v} [Field V] [Field W] (v : K →+* V) (w : L →+* W) (b : V →+* W)
    (comm : ∀ a, w (algebraMap K L a) = b (v a))
    (hx : (ContinuousCohomology.map (absoluteGaloisGroup.map v) (𝟙 _) (X := A) 1).hom x = 0) :
    (ContinuousCohomology.map (absoluteGaloisGroup.map w) (𝟙 _) (X := B) 1).hom
      ((π B 1).hom z) = 0 := by
  let j := (liftRingHom w).comp (liftRingHom (algebraMap K L))
  let r := fun g => resG K L (absoluteGaloisGroup.map w g)
  have base : ∀ u, j (algebraMap K _ u) = algebraMap W _ (b (v u)) := by
    intro a
    unfold j
    rw [RingHom.comp_apply,liftRingHom_base,liftRingHom_base,comm]
  have act : ∀ g u, j ((r g).toAlgHom u) = g.toAlgHom (j u) := by
    intro g u
    unfold r j resG
    rw [RingHom.comp_apply,liftRingHom_action,liftRingHom_action]
    rfl
  obtain ⟨P,hP⟩ := local_coboundary x v hx b j base r act
  apply local_zero _ _ (f P)
  intro g
  rw [hz]
  change f (evalCocycle (repCocycle x) (r g)) = _
  rw [hP,map_sub]
  exact congrArg (· - f P) (hact _ _)

theorem sha_model [NumberField K] [NumberField L] {x : continuousCohomology 1 A}
    (hx : x ∈ localKernel A) {z : cocycles B 1} (hz : Models f x z) :
    (π B 1).hom z ∈ localKernel B := by
  constructor
  · apply (mem_tateShafarevich _ _ _ _).2
    intro w
    obtain ⟨v,b,hb⟩ := arch (K:=K) w
    exact local_model f hact hz (algebraMap K v.Completion) _ b hb
      ((mem_tateShafarevich _ _ _ _).1 hx.1 v)
  · apply (mem_tateShafarevich _ _ _ _).2
    intro w
    obtain ⟨v,b,hb⟩ := finitePlace (K:=K) w
    exact local_model f hact hz (algebraMap K (v.adicCompletion K)) _ b hb
      ((mem_tateShafarevich _ _ _ _).1 hx.2 v)

theorem reflect (honto : Function.Surjective (resG K L)) (hb : Function.Bijective f)
    {x y : continuousCohomology 1 A} {z w : cocycles B 1}
    (hz : Models f x z) (hw : Models f y w) (he : (π B 1).hom z = (π B 1).hom w) :
    x = y := by
  have hzw : (π B 1).hom (z-w) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨Q,hQ⟩ := (zero_iff_cocycle _).mp hzw
  obtain ⟨P,rfl⟩ := hb.2 Q
  apply eq_of_sub_cocycle P
  intro g
  obtain ⟨h,rfl⟩ := honto g
  apply hb.1
  have hc := hQ h
  rw [eval_sub,hz,hw] at hc
  rw [map_sub,map_sub,hact]
  exact hc

/-- The two groups may be in different universes. We compare representatives
and use the coboundary test both at each place and for global injectivity. -/
theorem finite_change [NumberField K] [NumberField L] (hcont : Continuous f)
    (honto : Function.Surjective (resG K L)) (hb : Function.Bijective f)
    (hh : Finite (localKernel B)) : Finite (localKernel A) := by
  let z (x : localKernel A) := (model_exists f hact hcont x).choose
  have hz (x : localKernel A) : Models f x.val (z x) := (model_exists f hact hcont x).choose_spec
  let g : localKernel A → localKernel B :=
    fun x => ⟨(π B 1).hom (z x),sha_model f hact x.property (hz x)⟩
  refine Finite.of_injective g ?_
  intro x y he
  exact Subtype.ext (reflect f hact honto hb (hz x) (hz y) (congrArg Subtype.val he))

end Restriction
end Conjectures.Bsd.UniverseTransport
end
end

-- SmallModel
section
/- SPDX-License-Identifier: Apache-2.0
Modified for the number-field Sha statement.
Based on openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
and CGandGameEngineLearner/goldbach-proofs (Apache 2.0).
See https://www.apache.org/licenses/LICENSE-2.0
-/
/- Adapted from the fleet Apache-2.0 bsd-sha-transport package and its UniverseLift. -/

noncomputable section
namespace Conjectures.Bsd.UniverseTransport
universe u v
open IsDedekindDomain NumberField Field WeierstrassCurve.Affine
open scoped Classical

theorem small_model (K : Type u) [Field K] [NumberField K] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L), Function.Surjective (algebraMap K L) := by
  let a : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let L := a.fieldRange
  let f : K →+* L := a.rangeRestrict.toRingHom
  exact ⟨L,inferInstance,f.toAlgebra,(AlgEquiv.ofInjectiveField a).surjective⟩

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

theorem finite_points (hm : Function.Surjective (algebraMap K L))
    [DecidableEq K] [DecidableEq L] (E : WeierstrassCurve.Affine K)
    [Module.Finite ℤ E.Point] : Module.Finite ℤ (E.baseChange L).Point := by
  let f : K ≃ₐ[K] L := AlgEquiv.ofBijective (IsScalarTower.toAlgHom K K L)
    ⟨(algebraMap K L).injective,hm⟩
  have h : E.baseChange K = E := WeierstrassCurve.map_id E
  have : Module.Finite ℤ (E.baseChange K).Point := by rw [h];infer_instance
  apply Module.Finite.of_surjective (Point.map (W':=E) f.toAlgHom).toIntLinearMap
  intro P
  refine ⟨Point.map (W':=E) f.symm.toAlgHom P,?_⟩
  cases P with
  | zero => rfl
  | some x y h => exact (Point.some.injEq ..).mpr ⟨f.apply_symm_apply x,f.apply_symm_apply y⟩

theorem finite_transfer [NumberField K] [NumberField L] [FiniteDimensional K L]
    (hm : Function.Surjective (algebraMap K L))
    (E : WeierstrassCurve.Affine K)
    (h : Finite (localKernel (geometric (E.baseChange L)))) :
    Finite (localKernel (geometric E)) := by
  have : DiscreteTopology (geometric E) := ⟨rfl⟩
  exact finite_change (push E L) (push_acts E L) continuous_of_discreteTopology
    (res_onto K L hm) (push_bijective E L) h

def GeoFinite.{w} : Prop :=
  ∀ (k : Type w) [Field k] [NumberField k] [DecidableEq k],
    ∀ (E : WeierstrassCurve.Affine k) [E.IsElliptic] [Module.Finite ℤ E.Point],
      Finite (localKernel (geometric E))

theorem resize (h : GeoFinite.{0}) : GeoFinite.{u} := by
  intro k _ _ _ E _ _
  obtain ⟨l,hl,hkl,hs⟩ := small_model k
  have : Module.Finite k l := FiniteDimensional.of_surjective (Algebra.linearMap k l) hs
  have : NumberField l := NumberField.of_module_finite k l
  have := finite_points hs E
  have : (E.baseChange l).IsElliptic := by
    change (WeierstrassCurve.map E (algebraMap k l)).IsElliptic
    infer_instance
  exact finite_transfer hs E (h l (E.baseChange l))

end Conjectures.Bsd.UniverseTransport
end
end

-- UniverseLift
section
/- SPDX-License-Identifier: Apache-2.0
Modified for the number-field Sha statement.
Based on openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
and CGandGameEngineLearner/goldbach-proofs (Apache 2.0).
See https://www.apache.org/licenses/LICENSE-2.0
-/
/- Adapted from the fleet Apache-2.0 bsd-sha-transport package and its UniverseLift. -/

namespace Conjectures.Bsd.UniverseTransport

universe v

/-- Transport of the exact Sha finiteness statement to arbitrary universe. -/
theorem frozen_lift : PatchShaFaithful.FrozenShaNumberFieldUnivLift.{v} := by
  change GeoFinite.{0} → GeoFinite.{v}
  exact resize

end Conjectures.Bsd.UniverseTransport
end
