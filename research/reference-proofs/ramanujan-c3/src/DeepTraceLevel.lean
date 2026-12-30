import TraceGlue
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



variable (v : Ramanujan.Place F) (K : BundleLevel G.group.adelic) (i : I.I)




omit [IsTopologicalGroup G.group.adelic] in
theorem weight_one (h : ∀ g ∈ innerRational (k := k) I J i, ∀ z ∈ Λ.subgroup,
    g*z ∈ K.group → g = 1 ∧ z = 1) : glueWeight I J Λ K i = 1 := by
  let Γ := innerRational (k := k) I J i
  have e := orbit_deep Γ Λ.subgroup Λ.central K h 1
  rw [fiber_formula _ _ _ Λ.central,delta_self,mul_one] at e
  exact e

theorem traceGlue_deep (h : ∀ g ∈ innerRational (k := k) I J i, ∀ z ∈ Λ.subgroup,
    g*z ∈ K.group → g = 1 ∧ z = 1) :
    traceGlue I J Λ v K i = localGlue I J Λ v K i := by
  unfold traceGlue
  rw [weight_one I J Λ K i h,one_smul]

theorem deep_trace_level (hd : DiscreteTopology ↥((G.group.diagonal k).range ⊔ Λ.subgroup))
    (C : I.I → Set G.group.adelic) (hc : ∀ j, IsCompact (C j)) :
    ∃ U : BundleLevel G.group.adelic, U.group ≤ K.group ∧
      (∀ j, ∀ x ∈ C j, ∀ g,
        (Nat.card (glueFiber (innerRational (k := k) I J j) Λ.subgroup U.group x g) : ℂ) =
          deltaCell (innerRational (k := k) I J j) Λ.subgroup U.group x g) ∧
      ∀ (w : Ramanujan.Place F) j, traceGlue I J Λ w U j = localGlue I J Λ w U j := by
  obtain ⟨U,hu,h⟩ := inner_periodic_uniform I J Λ hd K (fun j => insert 1 (C j))
    (fun j => (hc j).insert _)
  refine ⟨U,hu,fun j x hx g => glue_deep _ _ Λ.central U x g (h j x (Or.inr hx)),?_⟩
  intro w j
  apply traceGlue_deep
  intro a ha b hb e
  exact h j 1 (Or.inl rfl) a ha b hb (by simpa)
