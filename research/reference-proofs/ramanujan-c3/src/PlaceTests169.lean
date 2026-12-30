import PlaceLifts169
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

attribute [local instance] SmoothModule.add SmoothModule.linear
variable {I : Type}

def PlaceTests (π : G →* End ℂ V) (T : I → BernsteinOperator G)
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
    (d : ℕ) (p : Lattice r →ₗ[ℤ] Lattice d) (ω : LinearMap.ker p →+ Additive Circle),
    K' ≤ K ∧ (∃ C : A.Chamber P, Nonempty C.Tests ∧ Nonempty (C.QuotientAction p) ∧
      Nonempty (A.Representatives P C)) ∧
    A.RankOneCharts ν P ∧ realized F ∧
    ∀ y : SatTorus r, P.Regular y → ∀ hu : dualStar y = y,
    (∀ a : LinearMap.ker p, monomial y a.val = ((ω a).toMul : ℂ)) →
    ∃ O ∈ 𝓝 y,
    let A' := A.retune y hu
    ∀ b : ↥(WeylAction.probes r W) → A'.bi,
    let D := A'.fromBatch b
    let U := A'.operator ho hc D
    ∀ᶠ m in atTop, ∀ᶠ k in atTop,
    let z := ((F.rephase y hu).chart ν).packet (F.D.level k) (cube r m)

    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (R : Translation G E),
    L2Norm R μ.inv → ∀ (a : Finset G) (v : E), R.eval v = cut K' a (diagonal π x) →
    v ≠ 0 → A'.PlaceLifts ν P K' T s (fun i => convolve hk R (T i)) v Finset.univ U z b O target



theorem unitary_of_place_tests {π : G →* End ℂ V}
    {T : I → BernsteinOperator G} {target : Set (I → ℂ)}
    (hp : PlaceTests π T target) : UnitaryTests π T target := by
  let : MeasurableSpace (ModCenter G) := borel _
  intro μ hm x hx c he hi K ho hk s
  obtain ⟨K',ho',r,N,gN,tN,iN,mN,bN,lN,ν,hν,F,B,gB,tB,iB,A,h₁,h₂,
    W,gW,fW,P,d,p,ω,le,hW,hS,hF,hp'⟩ := hp μ x hx c he hi K ho hk s
  obtain ⟨C,⟨M⟩,hQ,⟨D₀⟩⟩ := hW
  obtain ⟨hm',hC,hp₀⟩ := A.weight_data P (p := p) ⟨C,⟨M⟩,hQ⟩
  have hd := A.descent_of_reps h₁ h₂ ν P (realized_laws hF) hm' hS M D₀
  obtain ⟨y,hR,hU,hw⟩ := P.select_center p hp₀ ω
  obtain ⟨O,hO,hb⟩ := hp' y hR hU hw
  have hC' := A.retune_cartan y hU P hC
  have hS' := A.retune_symmetric h₁ h₂ ν P y hU (A.symmetric_of_rank_one ν h₁ h₂ P (realized_laws hF) hm' hS)
  refine ⟨K',ho',r,N,gN,tN,iN,mN,bN,lN,ν,hν,F.rephase y hU,B,gB,tB,iB,A.retune y hU,h₁,h₂,
    W,gW,fW,P,y,O,le,hR,hU,hO,rfl,hm',hC',hS',realize_phase hF y hU,?_⟩
  intro b D U
  filter_upwards [hb b] with m hm
  filter_upwards [hm] with k hk'
  intro z E _ _ R hn a v e hv
  exact (A.retune y hU).unitary_of_finite h₁ h₂ ν P hm' hC' hS'
    ((A.retune y hU).finite_of_central ν P (A.retune_descent ν P y hU hd) ((A.retune y hU).central_of_places ν P (hk' E R hn a v e hv)))

#print axioms unitary_of_place_tests
