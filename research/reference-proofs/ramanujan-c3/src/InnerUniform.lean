import FreeTube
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




theorem inner_uniform (K : BundleLevel G.group.adelic) (C : I.I → Set G.group.adelic)
    (hc : ∀ i, IsCompact (C i)) :
    ∃ U : BundleLevel G.group.adelic, U.group ≤ K.group ∧
      ∀ i, ∀ x ∈ C i, ∀ g ∈ innerRational (k := k) I J i, x⁻¹*g*x ∈ U.group → g = 1 := by
  let : Finite I.I := I.finite
  let := adelic_disconnected G.group
  exact uniform_free K _ (inner_discrete I J) C hc

theorem separated_free {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] [TotallyDisconnectedSpace A] (Γ Ξ : Subgroup A)
    (hd : DiscreteTopology ↥(Γ ⊔ Ξ)) (hs : Ξ ⊓ Γ = ⊥)
    (K : BundleLevel A) (C : Set A) (hc : IsCompact C) :
    ∃ U : BundleLevel A, U.group ≤ K.group ∧
      ∀ x ∈ C, ∀ g ∈ Γ, ∀ z ∈ Ξ, x⁻¹*(g*z)*x ∈ U.group → g = 1 ∧ z = 1 := by
  obtain ⟨W,hw,h1,hf⟩ := free_tube _ hd C hc
  obtain ⟨U,hu,h⟩ := shrink_open K W hw h1
  refine ⟨U,hu,fun x hx g hg z hz he => ?_⟩
  have e := hf x hx _ (Subgroup.mul_mem_sup hg hz) (h he)
  have ez : z = 1 := by
    have hz' : z ∈ Γ := by
      rw [show z = g⁻¹ from eq_inv_of_mul_eq_one_right e]
      exact Subgroup.inv_mem _ hg
    have hbot : z ∈ Ξ ⊓ Γ := ⟨hz,hz'⟩
    rw [hs] at hbot
    exact hbot
  exact ⟨by simpa [ez] using e,ez⟩

theorem neutral_periodic_free
    (hd : DiscreteTopology ↥((G.group.diagonal k).range ⊔ Λ.subgroup))
    (K : BundleLevel G.group.adelic) (C : Set G.group.adelic) (hc : IsCompact C) :
    ∃ U : BundleLevel G.group.adelic, U.group ≤ K.group ∧
      ∀ x ∈ C, ∀ g ∈ (G.group.diagonal k).range, ∀ z ∈ Λ.subgroup,
        x⁻¹*(g*z)*x ∈ U.group → g = 1 ∧ z = 1 := by
  let := adelic_disconnected G.group
  exact separated_free _ _ hd Λ.separated K C hc
