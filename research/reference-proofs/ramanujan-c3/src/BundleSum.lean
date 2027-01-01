import CosetCusp
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module WordComparison
noncomputable section
variable {F : Type} [Field F] {n m : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  (K : BundleLevel G.group.adelic) {d : ℕ} (t : Fin d → G.group.adelic) (hs : StableCosets t K.group)

include hs in
theorem coset_component (i : I.I) (f : G.group.adelic → ℂ)
    (hf : f ∈ cuspidalComponents k I J Λ K.group i) :
    cosetSum t f ∈ cuspidalComponents k I J Λ K.group i := by
  classical
  unfold cuspidalComponents at *
  split at hf <;> rename_i h <;> simp only [h,↓reduceDIte] <;>
    exact coset_preserves k _ Λ K.group t hs K.compact K.op hf

def bundleSum (hs : StableCosets t K.group) : End ℂ (CuspidalBundle k I J Λ K.group) where
  toFun y i := ⟨cosetSum t (y i).val,coset_component I J Λ K t hs i _ (y i).property⟩
  map_add' y z := funext fun i => Subtype.ext (map_add (cosetSum t) (y i).val (z i).val)
  map_smul' a y := funext fun i => Subtype.ext (map_smul (cosetSum t) a (y i).val)

theorem bundleSum_eval (hs : StableCosets t K.group) (y : CuspidalBundle k I J Λ K.group)
    (i : I.I) (g : G.group.adelic) :
    (bundleSum I J Λ K t hs y i).val g = ∑ j, (y i).val (g*t j) := rfl
