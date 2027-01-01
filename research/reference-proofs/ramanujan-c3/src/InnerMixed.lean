import PeriodsInjective
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module WordComparison
noncomputable section
variable {F : Type} [Field F] {n m : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]


open scoped Classical
attribute [local instance] SmoothModule.add SmoothModule.linear




open GRPeriods


variable (hd : DiscreteTopology ↥((G.group.diagonal k).range ⊔ Λ.subgroup))
include hd

theorem inner_mixed (i : I.I) :
    DiscreteTopology ↥(innerRational (k := k) I J i ⊔ Λ.subgroup) := by
  obtain ⟨o,d,c,h⟩ := GRPeriods.covered G k
  exact mixed_discrete _ _ (degreeMap G.group k o c) (inner_discrete I J i)
    (degree_open G.group k o c) (inner_kernel I J i o c) Λ.central
    (periods_injective Λ hd o c h)

theorem inner_separated (i : I.I) :
    Λ.subgroup ⊓ innerRational (k := k) I J i = ⊥ := by
  obtain ⟨o,d,c,h⟩ := GRPeriods.covered G k
  apply bot_unique
  intro x hx
  exact periods_injective Λ hd o c h x hx.1 (inner_kernel I J i o c hx.2)

theorem inner_periodic_uniform (K : BundleLevel G.group.adelic) (C : I.I → Set G.group.adelic)
    (hc : ∀ i, IsCompact (C i)) :
    ∃ U : BundleLevel G.group.adelic, U.group ≤ K.group ∧
      ∀ i, ∀ x ∈ C i, ∀ g ∈ innerRational (k := k) I J i, ∀ z ∈ Λ.subgroup,
        x⁻¹*(g*z)*x ∈ U.group → g = 1 ∧ z = 1 := by
  let : Finite I.I := I.finite
  let := adelic_disconnected G.group
  obtain ⟨U,hu,h⟩ := uniform_free K _ (inner_mixed I J Λ hd) C hc
  refine ⟨U,hu,fun i x hx g hg z hz he => ?_⟩
  have e := h i x hx _ (Subgroup.mul_mem_sup hg hz) he
  have hz' : z ∈ innerRational (k := k) I J i := by
    rw [show z = g⁻¹ from eq_inv_of_mul_eq_one_right e]
    exact Subgroup.inv_mem _ hg
  have hb : z ∈ Λ.subgroup ⊓ innerRational (k := k) I J i := ⟨hz,hz'⟩
  rw [inner_separated I J Λ hd i] at hb
  have ez : z = 1 := hb
  exact ⟨(mul_one g).symm.trans ((congrArg (g * ·) ez.symm).trans e),ez⟩
