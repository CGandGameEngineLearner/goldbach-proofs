import Spherical157
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

attribute [local instance] SmoothModule.add SmoothModule.linear
variable {I : Type}

def SphericalTests (π : G →* End ℂ V) (T : I → BernsteinOperator G)
    (target : Set (I → ℂ)) : Prop :=
  letI : MeasurableSpace (ModCenter G) := borel _
  ∀ (μ : Measure (ModCenter G)) [μ.IsHaarMeasure] (x : V), x ≠ 0 →
  ∀ c : ModCenter G → ℝ, (∀ g : G, c ↑g = ‖diagonal π x g‖) → MemLp c 2 μ.inv →
  ∀ K : Subgroup G, IsOpen (K : Set G) → (∀ a ∈ K, π a x = x) →
  ∀ s : Finset I, ∃ (K' : Subgroup G) (hk : IsOpen (K' : Set G))
    (r : ℕ) (N : Type) (_ : Group N) (_ : TopologicalSpace N) (_ : IsTopologicalGroup N)
    (_ : MeasurableSpace N) (_ : BorelSpace N) (_ : LocallyCompactSpace N)
    (ν : Measure N) (_ : ν.IsHaarMeasure) (F : Horosphere r N)
    (J : Type) (t : Finset J) (U : J → End ℂ (CountingSpace F.Index))
    (d : J → ℂ) (good : Set (J → ℂ)) (η : ℝ),
    K' ≤ K ∧ 0 < η ∧ (∀ w, error t w d < η^2 → w ∈ good) ∧
    F.Laws ∧ Nonempty (F.SphericalSum ν t U d) ∧
    ∀ᶠ m in atTop, ∀ᶠ k in atTop,
    let z := (F.chart ν).packet (F.D.level k) (cube r m)

    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (R : Translation G E),
    L2Norm R μ.inv → ∀ (a : Finset G) (v : E), R.eval v = cut K' a (diagonal π x) →
    v ≠ 0 → Lifts s (fun i => convolve hk R (T i)) v t U z good target



theorem packets_of_spherical {π : G →* End ℂ V}
    {T : I → BernsteinOperator G} {target : Set (I → ℂ)}
    (hp : SphericalTests π T target) : PacketTests π T target := by
  let : MeasurableSpace (ModCenter G) := borel _
  intro μ hm x hx c he hi K ho hk s
  obtain ⟨K',ho',r,N,_,_,_,_,_,_,ν,_,F,J,t,U,d,S,η,le,ht,hs,hF,⟨D⟩,hp'⟩ := hp μ x hx c he hi K ho hk s
  exact ⟨K',ho',CountingSpace F.Index,_,_,J,t,U,d,S,η,le,ht,hs,
    r,N,F.Index,_,_,_,F.chart ν,F.exhaust ν,⟨F.expansion ν hF D⟩,hp'⟩

#print axioms packets_of_spherical
