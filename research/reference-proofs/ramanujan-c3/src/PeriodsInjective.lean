import PeriodPower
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

theorem periods_injective (hd : DiscreteTopology ↥((G.group.diagonal k).range ⊔ Λ.subgroup))
    (o : NormalizedOrders F) {d : ℕ} (c : Fin d → RationalCharacter G.group)
    (h : CompactKernel G.group k o c)
    (x : G.group.adelic) (hx : x ∈ Λ.subgroup) (he : degreeMap G.group k o c x = 1) : x = 1 := by
  obtain ⟨C,hc,h⟩ := h
  have hp (n : ℕ) : ∃ a ∈ (G.group.diagonal k).range, ∃ b ∈ C, x^n = a*b := by
    apply h _ (Λ.central (Λ.subgroup.pow_mem hx n))
    intro i
    have hi : degreeMap G.group k o c (x^n) = 1 := by rw [map_pow,he,one_pow]
    exact congrArg (fun y : Multiplicative (Fin d → ℤ) => y.toAdd i) hi
  obtain ⟨m,hm,e⟩ := period_power _ _ hd Λ.separated C hc x hx hp
  exact congrArg Subtype.val (Λ.torsionFree ⟨x,hx⟩ m hm (Subtype.ext e))

omit [IsTopologicalGroup G.group.adelic] in
theorem inner_kernel (i : I.I) (o : NormalizedOrders F) {d : ℕ}
    (c : Fin d → RationalCharacter G.group) :
    innerRational (k := k) I J i ≤ (degreeMap G.group k o c).ker := by
  have aux {a : InnerCocycle G.group} (P : InnerPresentation a) :
      P.rational k ≤ (degreeMap G.group k o c).ker := by
    intro x hx
    exact congrArg Multiplicative.ofAdd (funext fun j => inner_degree_zero P k x hx o (c j))
  unfold innerRational
  split <;> exact aux _
