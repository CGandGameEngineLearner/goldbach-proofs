import PatchDerived
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

structure OrbitBlocks (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    [Algebra (RatFunc k) E] [FunctionField k E] (Q : QuasiSplitModel F n)
    (U : GroupModel F n) (below : Ramanujan.Place E → Ramanujan.Place F)
    extends BlockMap below U where
  parabolic : GroupModel F n
  proper : IsProperParabolic Q parabolic
  standard : Q.borel.geom ≤ parabolic.geom
  radical : GroupModel F n
  unipotent : IsUnipotentRadicalOf radical.geom parabolic.geom
  inside : radical.geom ≤ U.geom
  derived : GroupModel F n
  comm : AlgebraicDerived derived U
  addition : ∀ v x y, ∃ d, atV v (x+y) = atV v x * atV v y * localMap comm.1 v d
  diagonal : ∀ a : E, ∃ u : U.points F, ∀ v, ∃ d,
    atV v (fun w => embedLocal w.val a) = U.atLocal v u * localMap comm.1 v d
  spans : ∃ v, Finite (Fiber below v) ∧ ∀ r : radical.localPoints v, ∃ d,
    localMap inside v r * (localMap comm.1 v d)⁻¹ ∈ closure (Set.range (atV v))

theorem span_translate {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {S : Set G} {M : Subgroup G} (a x : G) (e : x * a⁻¹ ∈ closure S)
    (h : ∀ y ∈ S, y * a ∈ M) : x ∈ closure (M : Set G) := by
  have eq : (x * a⁻¹) * a = x := inv_mul_cancel_right _ _
  rw [← eq]
  exact map_mem_closure (f := fun y => y * a) (continuous_id.mul continuous_const) e (fun _ hy => h _ hy)

namespace OrbitBlocks
variable (A : OrbitBlocks k Q U below)

theorem zero_value (v : Ramanujan.Place F) : ∃ d, localMap A.comm.1 v d = A.atV v 0 := by
  obtain ⟨d,hd⟩ := A.addition v 0 0
  rw [zero_add,mul_assoc] at hd
  have h : A.atV v 0 * localMap A.comm.1 v d = 1 :=
    mul_left_cancel (hd.symm.trans (mul_one _).symm)
  exact ⟨d⁻¹,by rw [map_inv,← eq_inv_of_mul_eq_one_left h]⟩

theorem local_span : ∃ v, ∀ r : A.radical.localPoints v,
    localMap A.inside v r ∈ closure (Subgroup.closure
      (directions A.comm v A.toBlockMap.assemble) : Set (U.localPoints v)) := by
  obtain ⟨v,hf,hs⟩ := A.spans
  refine ⟨v,fun r => ?_⟩
  obtain ⟨d,e⟩ := hs r
  refine span_translate (localMap A.comm.1 v d) _ e ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,ho⟩ := extend_block hf x
  have h : Supported A.comm v (A.toBlockMap.assemble y) := by
    intro i hi
    change ∃ z, localMap _ i z = A.atV i (block below i y)
    rw [ho i hi]
    exact A.zero_value i
  apply Subgroup.mul_mem
  · exact Subgroup.subset_closure (Or.inr ⟨y,h,congrArg (A.atV v) hy.symm⟩)
  · exact Subgroup.subset_closure (Or.inl ⟨d,rfl⟩)
end OrbitBlocks
