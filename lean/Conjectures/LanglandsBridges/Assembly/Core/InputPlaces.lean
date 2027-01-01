import Conjectures.LanglandsBridges.Assembly.Core.WeilTwist
open Conjectures.LanglandsBridges LiuInput
noncomputable section
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
  [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
attribute [local instance] Atlas.ring Atlas.dedekind Atlas.algebra Atlas.fractions Atlas.constants Atlas.ft
local notation "O₁" => (Atlas.R (reciprocalChart k F))
variable {G H : Type} [Group G] [Group H]
    (α : W k F →* MulAut G) (β : W k F →* MulAut H)
    (r : SemidirectProduct G (W k F) α →* SemidirectProduct H (W k F) β)

def inputPlaces (S : Set (Point F k)) :=
  {v | v ∈ S ∧ ∀ i ∈ inertiaAt k F v, α i = 1 ∧ β i = 1 ∧ (r ⟨1,i⟩).left = 1}

def Twisted {X : Type} [Group X] (θ : MulAut X) (x y : X) : Prop :=
  ∃ u, y = u * x * (θ u)⁻¹

/-- v1 Theorem 3.1 on the function-field side. S records the source
spherical places and the local group conditions. Keep every place where
the two pinned actions and the Weil twist kill inertia. -/
theorem all_input_places [TopologicalSpace H]
    {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    (π : H →* A) (hp : Continuous π) (hi : Function.Injective π)
    (hr : ∀ x, (r x).right = x.right)
    (hc : Continuous fun w => (r ⟨1,w⟩).left)
    (ha : IsOpen (α.ker : Set (W k F))) (hb : IsOpen (β.ker : Set (W k F)))
    (S : Set (Point F k)) (hS : (Sᶜ).Finite) :
    let U := inputPlaces k F α β r S
    let B := twist α β r
    U.Infinite ∧ (Uᶜ).Finite ∧ U ⊆ S ∧
    ∀ v ∈ U, inertiaAt k F v ≤ B.ker ∧
      ∀ z z' : LiftAt k F v,
        let w := z.geometric
        let w' := z'.geometric
        α w' = α w ∧ β w' = β w ∧ B w' = B w ∧
        (∀ x, (r ⟨x,w'⟩).left = (r ⟨x,w⟩).left) ∧
        ∀ x y, Twisted (α w) x y →
          Twisted (β w) (r ⟨x,w⟩).left (r ⟨y,w'⟩).left := by
  intro U B
  let ν := fun i => (charts k F O₁ i).valuation
  let J := kernel α β r
  obtain ⟨O,ho,h1,hI⟩ := small_open α β r π hp hi hr hc ha hb
  have hf := inertia_cofinite k F ν (poles F (FunctionField.ringOfIntegers k F)
    (infinity k F O₁) (fun j => above F O₁ j.val)) O ho h1
  have hfin : (Uᶜ).Finite := by
    apply (hS.union hf).subset
    intro v hv
    by_cases h : v ∈ S
    · exact Or.inr (fun hs => hv ⟨h,fun i hi => (in_kernel α β r hr i).mp (hI _ hs hi)⟩)
    · exact Or.inl h
  refine ⟨good_places k F U hfin,hfin,fun _ h => h.1,?_⟩
  intro v hv
  have hj : inertiaAt k F v ≤ J := fun i h => (in_kernel α β r hr i).mpr (hv.2 i h)
  refine ⟨fun _ h => (hj h).2,?_⟩
  intro z z' w w'
  have hh : w' * w⁻¹ ∈ J := hj (ArithmeticLift.difference ν v z' z)
  have e : B w' = B w := by
    have q : B (w' * w⁻¹) = 1 := hh.2
    rwa [map_mul,map_inv,mul_inv_eq_one] at q
  have hw : w⁻¹ * w' ∈ J := by
    have h : α (w'*w⁻¹) = 1 := hh.1
    rw [map_mul,map_inv,mul_inv_eq_one] at h
    exact ⟨show α (w⁻¹*w') = 1 by rw [map_mul,map_inv,h,inv_mul_cancel],
      show B (w⁻¹*w') = 1 by rw [map_mul,map_inv,e,inv_mul_cancel]⟩
  have h0 (i) (h : i ∈ J) := (in_kernel α β r hr i).mp h
  obtain ⟨e₁,e₂,hx,hy⟩ := V2SatakeLiftIndependence G H (W k F) α β r J hr
    (fun i h => (h0 i h).1) (fun i h => (h0 i h).2.1) (fun i h => (h0 i h).2.2) w w' hw
  exact ⟨e₁,e₂,e,hx,hy⟩
end DanusWeil.Places
#print axioms DanusWeil.Places.all_input_places
