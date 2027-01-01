import Realize161
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

attribute [local instance] SmoothModule.add SmoothModule.linear
variable {I : Type}

def CartanTests (π : G →* End ℂ V) (T : I → BernsteinOperator G)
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
    (W : Type) (_ : Group W) (_ : Fintype W) (P : WeylAction r W)
    (y : SatTorus r) (O : Set (SatTorus r)),
    K' ≤ K ∧ P.Regular y ∧ dualStar y = y ∧ O ∈ 𝓝 y ∧
    F.phase = monomial y ∧ P.MonomialAction ∧ A.CartanBound P ∧
    A.Symmetric ho hc ν P ∧ realized F ∧
    ∀ b : ↥(WeylAction.probes r W) → A.bi,
    let D := A.fromBatch b
    let U := A.operator ho hc D
    let σ := A.transform D ν
    ∀ᶠ m in atTop, ∀ᶠ k in atTop,
    let z := (F.chart ν).packet (F.D.level k) (cube r m)

    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (R : Translation G E),
    L2Norm R μ.inv → ∀ (a : Finset G) (v : E), R.eval v = cut K' a (diagonal π x) →
    v ≠ 0 → LabelLifts P s (fun i => convolve hk R (T i)) v Finset.univ U z σ O target



theorem labels_of_cartan {π : G →* End ℂ V}
    {T : I → BernsteinOperator G} {target : Set (I → ℂ)}
    (hp : CartanTests π T target) : LabelTests π T target := by
  let : MeasurableSpace (ModCenter G) := borel _
  intro μ hm x hx c he hi K ho hk s
  obtain ⟨K',ho',r,N,gN,tN,iN,mN,bN,lN,ν,hν,F,B,gB,tB,iB,A,h₁,h₂,
    W,gW,fW,P,y,O,le,hR,hU,hO,heq,hm',hC,hS,hF,hp'⟩ := hp μ x hx c he hi K ho hk s
  obtain ⟨b,hb⟩ := A.realize_tests h₁ h₂ ν P hm' hC hS y
  exact ⟨K',ho',r,N,gN,tN,iN,mN,bN,lN,ν,hν,F,B,gB,tB,iB,A,h₁,h₂,
    ↥(WeylAction.probes r W),B ⧸ A.K,Finset.univ,A.fromBatch b,
    W,gW,fW,P,y,O,le,hR,hU,hO,heq,hb,hF,hp' b⟩

#print axioms labels_of_cartan
