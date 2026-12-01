import New.Derivatives.Vacuum.DualPeriodPairInt

/-!
# The period data of a dual period pair

A dual period pair at an embedding `σ` (`IsDualPeriodPairAt`: diagonal period matrices `diag t`,
`diag t'` of a member and its dual on uniformisations with Hodge dual period lattices) gives
period data in the sense of the Faltings height in charts: positive reals `κ`, `κ'` with
`κ κ' = 1`, `IsPeriodDatum A zA σ (diag t) κ` and `IsPeriodDatum A' zA' σ (diag t') κ'`
(`IsDualPeriodPairAt.exists_periodData`; `IsDualPeriodPairAtInt.exists_periodData` for group
objects that carry another action). These are, at one embedding, the period clauses of the
hypothesis `h_pair` of the averaged-height bridge (`YuanZhangHodgeBridge.lean`).
-/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety
open ERH.VacuumDescent.CubicalFibreModel

namespace New.Arakelov

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
  {σ₀ : K →+* ℂ}

omit [NumberField K] in
/-- **The period data of a dual period pair, with `κ κ' = 1`.** -/
theorem IsDualPeriodPairAt.exists_periodData [Nonempty ι] {A A' : Over (Spec (of (𝓞 K)))}
    [AddObj A] [AddObj A'] [ModuleObj ℤ A] [ModuleObj ℤ A'] {VA : A.left.Opens}
    {zA : ι → Γ(A.left, VA)} {VA' : A'.left.Opens} {zA' : ι → Γ(A'.left, VA')} {s : ℂ ≃+* ℂ}
    {A₀ A₀' : Over (Spec (of ℂ))} [AddObj A₀] [AddObj A₀'] [ModuleObj ℤ A₀] [ModuleObj ℤ A₀']
    {J : Type} {N : LineBundle A₀.left J} {rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ A}
    {rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ A'} {uA : Uniformisation A₀ (ι → ℂ)}
    {uA' : Uniformisation A₀' (ι → ℂ)} {σ : K →+* ℂ} {t t' : ι → ℂ}
    (h : IsDualPeriodPairAt zA zA' s N rA₀ rA₀' uA uA' σ t t') :
    ∃ κ κ' : ℝ, 0 < κ ∧ 0 < κ' ∧ κ * κ' = 1 ∧ IsPeriodDatum A zA σ (Matrix.diagonal t) κ ∧
      IsPeriodDatum A' zA' σ (Matrix.diagonal t') κ' := by
  obtain ⟨DA, DA', _, _, _, _, rA, rA', hrA, hrA', vA, wA', κ, κ', hκ, hκ', hper, hper', hlat,
    -⟩ := h
  refine ⟨κ, κ', hκ, hκ', ?_, (isPeriodDatum_iff_exists_on A zA).mpr ⟨_, _, hper⟩,
    (isPeriodDatum_iff_exists_on A' zA').mpr ⟨_, _, hper'⟩⟩
  rw [hlat] at hper'
  exact kappa_mul_kappa_eq_one hκ hκ' hper hper'

omit [NumberField K] in
/-- **The period data of a dual period pair**, for group objects that may carry another action. -/
theorem IsDualPeriodPairAtInt.exists_periodData [Nonempty ι] {A A' : Over (Spec (of (𝓞 K)))}
    [AddObj A] [AddObj A'] {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VA' : A'.left.Opens}
    {zA' : ι → Γ(A'.left, VA')} {s : ℂ ≃+* ℂ} {A₀ A₀' : Over (Spec (of ℂ))} [AddObj A₀]
    [AddObj A₀'] {J : Type} {N : LineBundle A₀.left J}
    {rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ A}
    {rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ A'} {uA : Uniformisation A₀ (ι → ℂ)}
    {uA' : Uniformisation A₀' (ι → ℂ)} {σ : K →+* ℂ} {t t' : ι → ℂ}
    (h : IsDualPeriodPairAtInt zA zA' s N rA₀ rA₀' uA uA' σ t t') :
    ∃ κ κ' : ℝ, 0 < κ ∧ 0 < κ' ∧ κ * κ' = 1 ∧ IsPeriodDatum A zA σ (Matrix.diagonal t) κ ∧
      IsPeriodDatum A' zA' σ (Matrix.diagonal t') κ' :=
  IsDualPeriodPairAt.exists_periodData h

end New.Arakelov
