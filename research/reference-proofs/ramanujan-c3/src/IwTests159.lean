import Formula159
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

attribute [local instance] SmoothModule.add SmoothModule.linear
variable {I : Type}

def IwTests (π : G →* End ℂ V) (T : I → BernsteinOperator G)
    (target : Set (I → ℂ)) : Prop :=
  letI : MeasurableSpace (ModCenter G) := borel _
  ∀ (μ : Measure (ModCenter G)) [μ.IsHaarMeasure] (x : V), x ≠ 0 →
  ∀ c : ModCenter G → ℝ, (∀ g : G, c ↑g = ‖diagonal π x g‖) → MemLp c 2 μ.inv →
  ∀ K : Subgroup G, IsOpen (K : Set G) → (∀ a ∈ K, π a x = x) →
  ∀ s : Finset I, ∃ (K' : Subgroup G) (hk : IsOpen (K' : Set G))
    (r : ℕ) (N : Type) (_ : Group N) (_ : TopologicalSpace N) (_ : IsTopologicalGroup N)
    (_ : MeasurableSpace N) (_ : BorelSpace N) (_ : LocallyCompactSpace N)
    (ν : Measure N) (_ : ν.IsHaarMeasure) (F : Horosphere r N)
    (B : Type) (_ : Group B) (_ : TopologicalSpace B) (_ : IsTopologicalGroup B)
    (A : Iw F B) (ho : IsOpen (A.K : Set B)) (hc : IsCompact (A.K : Set B))
    (J M : Type) (t : Finset J) (D : A.Kernel J M) (good : Set (J → ℂ)) (η : ℝ),
    let U := A.operator ho hc D
    let d := A.satake D ν
    K' ≤ K ∧ 0 < η ∧ (∀ w, error t w d < η^2 → w ∈ good) ∧
    realized F ∧
    ∀ᶠ m in atTop, ∀ᶠ k in atTop,
    let z := (F.chart ν).packet (F.D.level k) (cube r m)

    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (R : Translation G E),
    L2Norm R μ.inv → ∀ (a : Finset G) (v : E), R.eval v = cut K' a (diagonal π x) →
    v ≠ 0 → Lifts s (fun i => convolve hk R (T i)) v t U z good target



theorem roots_of_iw {π : G →* End ℂ V}
    {T : I → BernsteinOperator G} {target : Set (I → ℂ)}
    (hp : IwTests π T target) : RootTests π T target := by
  let : MeasurableSpace (ModCenter G) := borel _
  intro μ hm x hx c he hi K ho hk s
  obtain ⟨K',ho',r,N,gN,tN,iN,mN,bN,lN,ν,hν,F,B,_,_,_,A,h₁,h₂,J,M,t,D,S,η,le,ht,hs,hF,hp'⟩ := hp μ x hx c he hi K ho hk s
  exact ⟨K',ho',r,N,gN,tN,iN,mN,bN,lN,ν,hν,F,J,t,A.operator h₁ h₂ D,A.satake D ν,S,η,le,ht,hs,hF,
    ⟨A.spherical h₁ h₂ D ν t⟩,hp'⟩

#print axioms roots_of_iw
