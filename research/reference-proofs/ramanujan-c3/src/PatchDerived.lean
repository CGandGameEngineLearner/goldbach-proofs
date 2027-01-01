import OrbitContinuity
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

theorem patch_derived (hd : AlgebraicDerived D U) (x y : U.adelic)
    (he : ∀ v, ∃ d, x v = y v * localMap hd.1 v d) : ModDerived hd x y := by
  choose d h using he
  have eq (v) : localMap hd.1 v (d v) = (y⁻¹ * x) v := by
    change _ = (y v)⁻¹ * x v
    rw [h,inv_mul_cancel_left]
  have hi : ∀ᶠ v in cofinite, d v ∈ D.level v := by
    filter_upwards [(y⁻¹ * x).property] with v hv
    exact (show localMap hd.1 v (d v) ∈ U.level v from
      (eq v).symm ▸ (show (y⁻¹ * x) v ∈ U.level v from hv))
  refine ⟨⟨d,hi⟩,?_⟩
  apply RestrictedProduct.ext
  exact h

theorem extend_block {v : Ramanujan.Place F} (hf : Finite (Fiber below v)) (x : Block below v) :
    ∃ y : Adeles E, block below v y = x ∧ ∀ i, i ≠ v → block below i y = 0 := by
  let y (w : Ramanujan.Place E) := if h : below w = v then x ⟨w,h⟩ else (0 : LocalField w)
  have hfin : {w | below w = v}.Finite := Set.finite_coe_iff.mp hf
  have hi : ∀ᶠ w in cofinite, y w ∈ LocalIntegers w := by
    filter_upwards [hfin.compl_mem_cofinite] with w hw
    rw [show y w = 0 from dite_eq_right hw]
    exact zero_mem _
  refine ⟨⟨y,hi⟩,?_,?_⟩
  · funext w
    change y w.val = x w
    simp [y,w.property]
  intro i e
  funext w
  exact dite_eq_right (fun h => e (w.property.symm.trans h))
