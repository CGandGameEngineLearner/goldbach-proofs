import AmbientBundle
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module WordComparison
noncomputable section
attribute [local instance] SmoothModule.add SmoothModule.linear
variable {F : Type} [Field F] {n m : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]


def intoAmbient (K : BundleLevel G.group.adelic) :
    CuspidalBundle k I J Λ K.group →ₗ[ℂ] (ambientBundle I J Λ).V where
  toFun x := ⟨fun i => (x i).val,by
    have h : (fun i => (x i).val) ∈ bundleFunctions I J Λ :=
      ⟨K,fun i => function_level I J Λ K i _ (x i).property⟩
    exact Submodule.subset_span ⟨1,_,h,by rw [map_one,one_apply_eq_self]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ambient_injective (K : BundleLevel G.group.adelic) :
    Function.Injective (intoAmbient I J Λ K) := by
  intro x y h
  have e : (fun i => (x i).val) = (fun i => (y i).val) := congrArg Subtype.val h
  exact funext fun i => Subtype.ext (congrFun e i)

theorem ambient_refine (K M : BundleLevel G.group.adelic) (h : M.group ≤ K.group)
    (x : CuspidalBundle k I J Λ K.group) :
    intoAmbient I J Λ M (refineBundle k I J Λ h K.compact M.op x) = intoAmbient I J Λ K x := rfl

theorem eval_submodule_sum {A T : Type} (S : Submodule ℂ (T → A → ℂ))
    {d : ℕ} (x : S) (y : Fin d → S)
    (h : ∀ i g, x.val i g = ∑ a, (y a).val i g) : x = ∑ a, y a := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  funext i g
  rw [Finset.sum_apply,Finset.sum_apply]
  exact h i g

theorem ambient_sum (K : BundleLevel G.group.adelic) (d : ℕ)
    (t : Fin d → G.group.adelic) (hs : StableCosets t K.group)
    (x : CuspidalBundle k I J Λ K.group) :
    intoAmbient I J Λ K (bundleSum I J Λ K t hs x) =
      ∑ a, (ambientBundle I J Λ).π (t a) (intoAmbient I J Λ K x) := by
  exact eval_submodule_sum (shiftSpan (bundleFunctions I J Λ))
    (intoAmbient I J Λ K (bundleSum I J Λ K t hs x))
    (fun a => (ambientBundle I J Λ).π (t a) (intoAmbient I J Λ K x))
    (fun i g => rfl)
