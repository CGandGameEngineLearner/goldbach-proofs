import DeepTraceLevel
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




omit [IsTopologicalGroup G.group.adelic] in
theorem weight_index (K U : BundleLevel G.group.adelic) (i : I.I) (h : U.group ≤ K.group)
    {d : ℕ} (t : Fin d → G.group.adelic) (ht : ∀ j, t j ∈ K.group)
    (hi : ∀ j l, (t j)⁻¹*t l ∈ U.group → j = l)
    (he : ∀ u ∈ K.group, ∃ j, (t j)⁻¹*u ∈ U.group) :
    glueWeight I J Λ U i * (fiberCount (innerRational (k := k) I J i) Λ.subgroup U.group t : ℂ) =
      glueWeight I J Λ K i := by
  unfold glueWeight
  rw [fiber_index _ _ K.group _ t Λ.central h ht hi he,← Nat.cast_mul,stabilizer_card _ _ _ _ h]

theorem weighted_sum {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] {d : ℕ}
    (T : H →* End ℂ V) (x y : V) (t : Fin d → H) (a : H) (u w m : ℂ)
    (hw : u*m = w) (hs : ∑ j, T (t j) x = m • y) :
    ∑ j, T (a*t j) (u • x) = w • T a y := by
  simp_rw [map_mul,mul_apply_eq_comp,map_smul]
  rw [← Finset.smul_sum,← map_sum,hs,map_smul,smul_smul,hw]

theorem level_eq (K U : BundleLevel G.group.adelic) (h : U.group ≤ K.group)
    {d : ℕ} (t : Fin d → G.group.adelic) (ht : ∀ j, t j ∈ K.group)
    (hp : ∀ u ∈ K.group, ∃ p : Equiv.Perm (Fin d), ∀ j, (t (p j))⁻¹*(u*t j) ∈ U.group)
    (i : I.I) :
    (∑ j, (ambientBundle I J Λ).π (t j) (oneCell I J Λ U i 1)) =
      (fiberCount (innerRational (k := k) I J i) Λ.subgroup U.group t : ℂ) • oneCell I J Λ K i 1 := by
  refine shift_sum _ (bundle_locally_fixed I J Λ) (oneCell I J Λ U i 1) (oneCell I J Λ K i 1) t _ ?_
  exact trace_single (innerRational (k := k) I J i) Λ.subgroup K.group U.group t Λ.central h ht hp i

theorem weighted_levels (K U : BundleLevel G.group.adelic) (h : U.group ≤ K.group)
    {d : ℕ} (t : Fin d → G.group.adelic) (ht : ∀ j, t j ∈ K.group)
    (hi : ∀ j l, (t j)⁻¹*t l ∈ U.group → j = l)
    (he : ∀ u ∈ K.group, ∃ j, (t j)⁻¹*u ∈ U.group)
    (hp : ∀ u ∈ K.group, ∃ p : Equiv.Perm (Fin d), ∀ j, (t (p j))⁻¹*(u*t j) ∈ U.group)
    (i : I.I) (a : G.group.adelic) :
    ∑ j, (ambientBundle I J Λ).π (a*t j)
          (glueWeight I J Λ U i • oneCell I J Λ U i 1) =
        glueWeight I J Λ K i • (ambientBundle I J Λ).π a (oneCell I J Λ K i 1) := by
  exact weighted_sum (ambientBundle I J Λ).π (oneCell I J Λ U i 1) (oneCell I J Λ K i 1) t a
    _ _ _ (weight_index I J Λ K U i h t ht hi he) (level_eq I J Λ K U h t ht hp i)
