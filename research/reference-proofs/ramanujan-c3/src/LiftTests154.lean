import Actual154
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

attribute [local instance] SmoothModule.add SmoothModule.linear
variable {I : Type}

def LiftTests (π : G →* End ℂ V) (T : I → BernsteinOperator G)
    (target : Set (I → ℂ)) : Prop :=
  letI : MeasurableSpace (ModCenter G) := borel _
  ∀ (μ : Measure (ModCenter G)) [μ.IsHaarMeasure] (x : V), x ≠ 0 →
  ∀ c : ModCenter G → ℝ, (∀ g : G, c ↑g = ‖diagonal π x g‖) → MemLp c 2 μ.inv →
  ∀ K : Subgroup G, IsOpen (K : Set G) → (∀ a ∈ K, π a x = x) →
  ∀ s : Finset I, ∃ (K' : Subgroup G) (hk : IsOpen (K' : Set G))
    (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
    (J : Type) (t : Finset J) (U : J → End ℂ L)
    (d : J → ℂ) (good : Set (J → ℂ)) (η : ℝ) (z : L),
    K' ≤ K ∧ 0 < η ∧ (∀ w, error t w d < η^2 → w ∈ good) ∧
    residual t U d z < (η/3)^2 * ‖z‖^2 ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (R : Translation G E),
    L2Norm R μ.inv → ∀ (a : Finset G) (v : E), R.eval v = cut K' a (diagonal π x) →
    v ≠ 0 → Lifts s (fun i => convolve hk R (T i)) v t U z good target


theorem right_of_lifts {π : G →* End ℂ V} (h : HasUnitaryCenter π)
    {T : I → BernsteinOperator G} {target : Set (I → ℂ)}
    (hp : LiftTests π T target) : RightTests π T target := by
  let : MeasurableSpace (ModCenter G) := borel _
  let : BorelSpace (ModCenter G) := ⟨rfl⟩
  intro μ hm x hx c he hi K ho hk s
  obtain ⟨K',ho',L,_,_,J,t,U,d,S,η,z,le,ht,hs,hu,hl⟩ := hp μ x hx c he hi K ho hk s
  obtain ⟨E,_,_,R,f,b,hr,hf,hb⟩ := realize_diagonal h hx ho' (fun a ha => hk a (le ha)) hi he
  exact ⟨K',ho',E,_,_,R,f,b,L,_,_,J,t,U,d,S,η,z,le,hr,hf,hb,ht,hs,hu,
    fun a => hl E R hr a _ (hb a)⟩

#print axioms right_of_lifts
