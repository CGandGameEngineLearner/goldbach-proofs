import Center152
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

attribute [local instance] SmoothModule.add SmoothModule.linear
variable {I : Type}

def PeriodTests (π : G →* End ℂ V) (T : I → BernsteinOperator G)
    (target : Set (I → ℂ)) : Prop :=
  letI : MeasurableSpace (ModCenter G) := borel _
  ∀ (μ : Measure (ModCenter G)) [μ.IsHaarMeasure] (x : V), x ≠ 0 →
  ∀ K : Subgroup G, IsOpen (K : Set G) → (∀ a ∈ K, π a x = x) →
  ∀ s : Finset I, ∃ (K' : Subgroup G) (hk : IsOpen (K' : Set G))
    (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (R : Translation G E) (f : E) (b : Finset G → E)
    (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
    (J : Type) (t : Finset J) (U : J → End ℂ L)
    (d : J → ℂ) (good : Set (J → ℂ)) (η : ℝ) (z : L),
    K' ≤ K ∧ L2Norm R μ ∧ R.eval f = diagonal π x ∧
    (∀ a, R.eval (b a) = cut K' a (diagonal π x)) ∧
    0 < η ∧ (∀ w, error t w d < η^2 → w ∈ good) ∧
    residual t U d z < (η/3)^2 * ‖z‖^2 ∧
    ∀ a, b a ≠ 0 → Lifts s (fun i => convolve hk R (T i)) (b a) t U z good target

variable [SecondCountableTopology (ModCenter G)] [T2Space (ModCenter G)]
  [LocallyCompactSpace (ModCenter G)]

theorem samples_of_periods {π : G →* End ℂ V} (h : SquareIntegrableModCenter π)
    {T : I → BernsteinOperator G} {target : Set (I → ℂ)}
    (hp : PeriodTests π T target) :
    Samples { V := V, π := π, smooth := h.1.2.1 } T target := by
  let : MeasurableSpace (ModCenter G) := borel _
  obtain ⟨μ,hm,x,K,hx,ho,hk,hc⟩ := square_diagonal h
  intro s
  obtain ⟨K',ho',E,_,_,R,f,b,L,_,_,J,t,U,d,S,η,z,le,hr,hf,hb,ht,he,hu,hl⟩ :=
    hp μ x hx K ho hk s
  refine ⟨K',ho',x,(innerSL ℂ x).toLinearMap,E,_,_,R,Set.range b,f,L,_,_,J,t,U,d,S,η,z,
    fun a ha => hk a (le ha),?_,hf,hc K' ho' E R hr f hf b hb,ht,he,hu,?_⟩
  · exact inner_self_ne_zero.mpr hx
  · rintro _ ⟨a,rfl⟩
    exact hl a

#print axioms samples_of_periods
