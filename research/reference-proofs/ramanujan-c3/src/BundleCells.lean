import MoveLevel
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

def oneCell (K : BundleLevel G.group.adelic) (i : I.I) (t : G.group.adelic) :
    (ambientBundle I J Λ).V := by
  let f : I.I → G.group.adelic → ℂ := Pi.single i (deltaCell (innerRational (k := k) I J i) Λ.subgroup K.group t)
  have h : f ∈ bundleFunctions I J Λ := by
    refine ⟨K,?_⟩
    intro j
    by_cases hj : j = i
    · subst j
      simpa [f] using delta_periodic (innerRational (k := k) I J i) Λ.subgroup K.group Λ.central t
    · unfold f
      rw [Pi.single_eq_of_ne hj]
      exact (periodicSpace _ _ _).zero_mem
  exact ⟨f,Submodule.subset_span ⟨1,f,h,by rw [map_one];rfl⟩⟩

theorem ambient_generated (S : Submodule ℂ (ambientBundle I J Λ).V)
    (h : ∀ K i t, oneCell I J Λ K i t ∈ S) : S = ⊤ := by
  let U := shiftSpan (bundleFunctions I J Λ)
  let T := S.map U.subtype
  have e : U ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,f,⟨K,hf⟩,rfl⟩
    let : Finite I.I := I.finite
    exact family_generated (innerRational (k := k) I J) Λ.subgroup (moveLevel K a).group Λ.central T
      (fun i t => ⟨_,h (moveLevel K a) i t,rfl⟩) (rightMove a f)
      (fun i => move_periodic _ _ K a (f i) (hf i))
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := e (show (show U from x).val ∈ U from (show U from x).property)
  exact (show y = x from Subtype.ext he) ▸ hy
