import Lib.GroupScheme.Tate.MarkedDefectChart
import Lib.GroupScheme.Tate.DiagonalCommutant
import Lib.GroupScheme.Tate.FormalInverse
import Lib.GroupScheme.Tate.ScaledMulPi
import Lib.GroupScheme.Tate.RescaleSubst
import Lib.GroupScheme.Tate.DefectWeight
import Lib.GroupScheme.Tate.MarkedDefectCoupling
import Lib.GroupScheme.Tate.MarkedCharacterValuation
import Lib.GroupScheme.Tate.MarkedParameters
import Lib.GroupScheme.Tate.Evaluation
import Lib.GroupScheme.Tate.OccupiedRows
import Lib.GroupScheme.Tate.LeadingCoefficient
import Mathlib

/-!
# From the marked Lie variables of one factor to all Lie variables (node H1.G4)

This file proves the least-degree unit statement for the scaled logarithmic derivative in ALL
Lie variables of the chart, from the statement in the marked variables of the factor on which it
lives: monomials involving a variable of another factor have small coefficients by the adjoint
comparison, and on the factor the series is the marked one up to unit rescalings.

## Results

* `res`, `coeff_subst_res`: the restriction of a series in the variables `ι` to the variables
  `emb x`, and its coefficients.
* `exists_eq_mapDomain_or_exists_notMem_range`: an exponent is supported in the range of `emb`
  or involves a variable outside it.
* `subst_res_rescale`: restriction commutes with rescaling the variables.
* `subst_subst_eq_rescale`: an endomorphism which the exponential turns into a rescaling.
* `isLeastDegUnit_all_variables`: the main theorem.
-/

open MvPowerSeries

open Tate.FormalInverse Tate.MarkedParameters Tate.DiagonalCommutant Tate.LeadingCoefficient
  Tate.ScaledMulPi Tate.OccupiedRows Tate.RescaleSubst Tate.MarkedDefectChart

namespace Tate.LieVariableBridge

/-! ### Restriction to a subset of the variables -/

section Restriction

variable {R : Type*} [CommRing R] {σ ι : Type*}

open Classical in
/-- The restriction to the variables `emb x`: the variable `emb x` is sent to the variable `x`
and every variable outside the range of `emb` is sent to zero. -/
noncomputable def res (emb : σ → ι) (i : ι) : MvPowerSeries σ R :=
  if hi : ∃ x, emb x = i then X hi.choose else 0

/-- The restriction sends the variable `emb x` to the variable `x`. -/
theorem res_emb {emb : σ → ι} (hemb : Function.Injective emb) (x : σ) :
    res (R := R) emb (emb x) = X x := by
  have hx : ∃ x', emb x' = emb x := ⟨x, rfl⟩
  simp only [res, hx, ↓reduceDIte]
  rw [hemb hx.choose_spec]

/-- The restriction sends a variable outside the range of `emb` to zero. -/
theorem res_of_notMem_range {emb : σ → ι} {i : ι} (hi : i ∉ Set.range emb) :
    res (R := R) emb i = 0 := by
  simp only [res, show ¬∃ x, emb x = i from hi, ↓reduceDIte]

/-- The restriction has zero constant terms. -/
theorem constantCoeff_res (emb : σ → ι) (i : ι) : constantCoeff (res (R := R) emb i) = 0 := by
  unfold res
  split_ifs
  · exact constantCoeff_X _
  · exact map_zero _

/-- An exponent in the variables `ι` is the image of an exponent in the variables `σ`, or it
involves a variable outside the range of `emb`. -/
theorem exists_eq_mapDomain_or_exists_notMem_range {emb : σ → ι}
    (hemb : Function.Injective emb) (β : ι →₀ ℕ) :
    (∃ b : σ →₀ ℕ, β = b.mapDomain emb) ∨ ∃ i, i ∉ Set.range emb ∧ β i ≠ 0 := by
  by_cases hy : ∃ i, i ∉ Set.range emb ∧ β i ≠ 0
  · exact Or.inr hy
  · refine Or.inl ⟨β.comapDomain emb hemb.injOn, ?_⟩
    ext z
    by_cases hz : z ∈ Set.range emb
    · obtain ⟨x, rfl⟩ := hz
      rw [Finsupp.mapDomain_apply_of_injective hemb, Finsupp.comapDomain_apply]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hz]
      by_contra hc
      exact hy ⟨z, hz, hc⟩

variable [Finite ι]

/-- The coefficient of `X ^ b` in the restriction of `f` is the coefficient in `f` of the same
monomial in the variables `emb x`. -/
theorem coeff_subst_res {emb : σ → ι} (hemb : Function.Injective emb) (f : MvPowerSeries ι R)
    (b : σ →₀ ℕ) : coeff b (f.subst (res emb)) = coeff (b.mapDomain emb) f := by
  classical
  rw [coeff_subst (hasSubst_of_constantCoeff_zero (constantCoeff_res emb)),
    finsum_eq_single _ (b.mapDomain emb)]
  · rw [Finsupp.prod_mapDomain_index_inj hemb]
    simp only [res_emb hemb]
    rw [prod_X_pow, coeff_monomial_same, smul_eq_mul, mul_one]
  · intro α hα
    rcases exists_eq_mapDomain_or_exists_notMem_range hemb α with ⟨a, rfl⟩ | ⟨i, hi, hαi⟩
    · have hab : b ≠ a := fun h ↦ hα (by rw [h])
      rw [Finsupp.prod_mapDomain_index_inj hemb]
      simp only [res_emb hemb]
      rw [prod_X_pow, coeff_monomial_ne hab, smul_zero]
    · have h0 : (α.prod fun z k ↦ res (R := R) emb z ^ k) = 0 := by
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hαi) ?_
        show res (R := R) emb i ^ α i = 0
        rw [res_of_notMem_range hi, zero_pow hαi]
      rw [h0, map_zero, smul_zero]

/-- Restriction commutes with rescaling the variables. -/
theorem subst_res_rescale {emb : σ → ι} (hemb : Function.Injective emb) (w : ι → R)
    (f : MvPowerSeries ι R) :
    (rescale w f).subst (res emb) = rescale (fun x ↦ w (emb x)) (f.subst (res emb)) := by
  ext b
  rw [coeff_subst_res hemb, coeff_rescale, coeff_rescale, coeff_subst_res hemb,
    Finsupp.prod_mapDomain_index_inj hemb]

end Restriction

/-! ### Endomorphisms linearised by the exponential -/

section Exponential

variable {R : Type*} [CommRing R] {σ τ : Type*}

/-- If the family `E` (the exponential) turns the family `S` into the rescaling by `w`, that is
`S i ∘ E = E i (w · )`, then `(f ∘ S) ∘ E = (f ∘ E)(w · )` for every series `f`. -/
theorem subst_subst_eq_rescale {S : σ → MvPowerSeries σ R} {E : σ → MvPowerSeries τ R}
    (hS : HasSubst S) (hE : HasSubst E) {w : τ → R}
    (hSE : ∀ i, (S i).subst E = rescale w (E i)) (f : MvPowerSeries σ R) :
    (f.subst S).subst E = rescale w (f.subst E) := by
  rw [subst_comp_subst_apply hS hE, rescale_subst w hE]
  exact congrArg (fun a ↦ subst a f) (funext hSE)

/-- A rescaled series with zero constant term has zero constant term. -/
theorem constantCoeff_rescale_eq_zero (w : σ → R) {f : MvPowerSeries σ R}
    (hf : constantCoeff f = 0) : constantCoeff (rescale w f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply, hf,
    mul_zero]

end Exponential

/-! ### The main theorem -/

section Main

/-- The norm of a monomial in scalars depends only on the norms of the scalars. -/
theorem norm_prod_pow_congr {K : Type*} [NormedField K] {σ : Type*} {u v : σ → K}
    (huv : ∀ x, ‖u x‖ = ‖v x‖) (b : σ →₀ ℕ) :
    ‖b.prod fun x n ↦ u x ^ n‖ = ‖b.prod fun x n ↦ v x ^ n‖ := by
  rw [Finsupp.prod, Finsupp.prod, norm_prod, norm_prod]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [norm_pow, norm_pow, huv x]

/-- **From the marked Lie variables of one factor to all Lie variables** (node H1.G4). Let
`Φ`, `Ψ` be mutually inverse coordinates of a chart in which the limit endomorphism `Sεy` is
diagonal with the scalars `ζy ^ p ^ s` on the marked coordinates `(s, i)` and `0` on the
complement. Let `Xe` be the exponential of the chart: it turns `Sp` into the multiplication of
the Lie variables by `p` and `Sεy` into the rescaling by `ev`, where `ev` is `ζy ^ p ^ s` on the
Lie variable `emb (s, i)` of the factor and `0` on the Lie variables of the other factors. Let
the marked coordinate `x` have the linear part `m x` times the Lie variable `emb x` with
`‖m x‖ = 1`, let `tL` be scales with `‖tL (emb x)‖ = ‖lam x‖` for which the scaled exponential
is integral, and let `hy` be a series on the chart with `hy ∘ Sεy − ζy ^ p ^ c · hy` integral.
If the least-degree unit statement holds in the scaled marked variables for every exponential
`Eg` of `[p]` there (the conclusion of `Tate.MarkedDefectChart.isLeastDegUnit_of_chart`), then
it holds in all Lie variables: the series `N = c' · hy(Xe(tL · ))` is integral, its coefficient
at the power `p ^ dd` of the Lie variable `emb (s₀, 0)` has norm one, and every other
coefficient at an exponent of degree `≤ p ^ dd` has norm below one. -/
theorem isLeastDegUnit_all_variables {p h : ℕ} {dbar : ℕ → ℕ} {K : Type*}
    [NormedField K] [IsUltrametricDist K]
    {ι τ' : Type*} [Finite ι] [DecidableEq ι] [Finite τ']
    {t : ℕ → K} {π0 : K} (hlam : ∀ x : Coord h dbar, lam t π0 x ≠ 0)
    -- the chart
    {Sp Sεy : ι → MvPowerSeries ι K} (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hSεy0 : ∀ i, constantCoeff (Sεy i) = 0)
    {Φ : Coord h dbar ⊕ τ' → MvPowerSeries ι K} {Ψ : ι → MvPowerSeries (Coord h dbar ⊕ τ') K}
    (hΦ0 : ∀ z, constantCoeff (Φ z) = 0) (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0)
    (hΨΦ : ∀ j, (Ψ j).subst Φ = X j)
    {ζy : K} (hζn : ‖ζy‖ = 1)
    (hE : conj Φ Ψ Sεy =
      diag (Sum.elim (fun x : Coord h dbar ↦ ζy ^ p ^ (x.1 : ℕ)) fun _ ↦ 0))
    -- the exponential of the chart
    {Xe : ι → MvPowerSeries ι K} (hXe0 : ∀ i, constantCoeff (Xe i) = 0)
    (hXp : ∀ i, (Sp i).subst Xe = rescale (fun _ : ι ↦ (p : K)) (Xe i))
    {emb : Coord h dbar → ι} (hemb : Function.Injective emb) {ev : ι → K}
    (hev1 : ∀ x, ev (emb x) = ζy ^ p ^ (x.1 : ℕ))
    (hev0 : ∀ i, i ∉ Set.range emb → ev i = 0)
    (hXε : ∀ i, (Sεy i).subst Xe = rescale ev (Xe i))
    -- the linear parts of the marked coordinates
    {m : Coord h dbar → K} (hm : ∀ x, ‖m x‖ = 1)
    (hlinM : ∀ x i, coeff (Finsupp.single i 1) ((Φ (Sum.inl x)).subst Xe) =
      if i = emb x then m x else 0)
    -- the scales of the consumer
    {tL : ι → K} (htlam : ∀ x, ‖tL (emb x)‖ = ‖lam t π0 x‖)
    (hXt : ∀ i a, ‖coeff a (rescale tL (Xe i))‖ ≤ 1)
    -- the logarithmic derivative
    {hy : MvPowerSeries ι K} {s₀ : Occ h dbar} {dd : ℕ}
    (hg : ∀ a, ‖coeff a (hy.subst Sεy - C (ζy ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * hy)‖ ≤ 1)
    {cj c' : K} (hc' : ‖c'‖ = ‖cj * (p : K)‖) (hcjp : ‖cj * (p : K)‖ < 1)
    -- the statement in the marked variables
    (hconcl : ∀ Eg : Coord h dbar → MvPowerSeries (Coord h dbar) K,
      (∀ x, constantCoeff (Eg x) = 0) →
      (∀ x x', coeff (Finsupp.single x' 1) (Eg x) = if x' = x then 1 else 0) →
      (∀ x, (scaled t π0 (restr (conj Φ Ψ Sp)) x).subst Eg =
        (Eg x).subst (fun x' ↦ C (p : K) * X x')) →
      (∀ a, ‖coeff a (C (cj * (p : K)) * (rescale (lam t π0)
        ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h dbar) K)).subst Eg)‖ ≤ 1) ∧
      ‖coeff (Finsupp.single (top s₀) (p ^ dd)) (C (cj * (p : K)) * (rescale (lam t π0)
        ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h dbar) K)).subst Eg)‖ = 1 ∧
      ∀ β : Coord h dbar →₀ ℕ, β.degree ≤ (Finsupp.single (top s₀) (p ^ dd)).degree →
        β ≠ Finsupp.single (top s₀) (p ^ dd) →
        ‖coeff β (C (cj * (p : K)) * (rescale (lam t π0)
          ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h dbar) K)).subst Eg)‖ < 1) :
    (∀ a, ‖coeff a (C c' * rescale tL (hy.subst Xe))‖ ≤ 1) ∧
      ‖coeff (Finsupp.single (emb (top s₀)) (p ^ dd)) (C c' * rescale tL (hy.subst Xe))‖ = 1 ∧
      ∀ β : ι →₀ ℕ, β.degree ≤ (Finsupp.single (emb (top s₀)) (p ^ dd)).degree →
        β ≠ Finsupp.single (emb (top s₀)) (p ^ dd) →
        ‖coeff β (C c' * rescale tL (hy.subst Xe))‖ < 1 := by
  have hζ0 : ζy ≠ 0 := norm_ne_zero_iff.mp (by rw [hζn]; exact one_ne_zero)
  have hm0 : ∀ x, m x ≠ 0 := fun x ↦ norm_ne_zero_iff.mp (by rw [hm x]; exact one_ne_zero)
  have hXes := hasSubst_of_constantCoeff_zero hXe0
  have hΦs := hasSubst_of_constantCoeff_zero hΦ0
  have hΨs := hasSubst_of_constantCoeff_zero hΨ0
  have hSps := hasSubst_of_constantCoeff_zero hSp0
  have hSεs := hasSubst_of_constantCoeff_zero hSεy0
  have hρ0 := constantCoeff_res (R := K) emb
  have hρs := hasSubst_of_constantCoeff_zero hρ0
  have hss := hasSubst_of_constantCoeff_zero
    (constantCoeff_slice (R := K) (σ := Coord h dbar) (τ' := τ'))
  obtain ⟨ζc, hζc⟩ : ∃ ζc : K, ζc = ζy ^ p ^ (((s₀.1 : ℕ) + dd) % h) := ⟨_, rfl⟩
  rw [← hζc] at hg
  have hζcn : ‖ζc‖ = 1 := by rw [hζc, norm_pow, hζn, one_pow]
  obtain ⟨F, hF⟩ : ∃ F : MvPowerSeries ι K, F = hy.subst Xe := ⟨_, rfl⟩
  rw [← hF]
  -- Step 1: monomials outside the factor
  have hcoefN : ∀ β : ι →₀ ℕ, coeff β (C c' * rescale tL F) =
      c' * ((β.prod fun i n ↦ tL i ^ n) * coeff β F) := fun β ↦ by
    rw [coeff_C_mul, coeff_rescale]
  have hadj : rescale ev F - C ζc * F = (hy.subst Sεy - C ζc * hy).subst Xe := by
    rw [subst_sub_C_mul hXes, subst_subst_eq_rescale hSεs hXes hXε, hF]
  have hgint : ∀ β, ‖coeff β (rescale tL ((hy.subst Sεy - C ζc * hy).subst Xe))‖ ≤ 1 := by
    intro β
    rw [rescale_subst tL hXes]
    exact norm_coeff_subst_le' hg hXt (fun i ↦ constantCoeff_rescale_eq_zero tL (hXe0 i)) β
  have hout : ∀ (β : ι →₀ ℕ) (i : ι), i ∉ Set.range emb → β i ≠ 0 →
      ‖coeff β (C c' * rescale tL F)‖ < 1 := by
    intro β i hi hβi
    have hprod : (β.prod fun j n ↦ ev j ^ n) = 0 := by
      refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hβi) ?_
      show ev i ^ β i = 0
      rw [hev0 i hi, zero_pow hβi]
    have h1 : coeff β ((hy.subst Sεy - C ζc * hy).subst Xe) = -(ζc * coeff β F) := by
      rw [← hadj, map_sub, coeff_rescale, coeff_C_mul, hprod, zero_mul, zero_sub]
    have h2 := hgint β
    rw [coeff_rescale, h1, norm_mul, norm_neg, norm_mul, hζcn, one_mul, ← norm_mul] at h2
    rw [hcoefN, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h2) (hc'.trans_lt hcjp)
  -- Step 2: the restricted exponential
  obtain ⟨Mf, hMf⟩ : ∃ Mf : Coord h dbar ⊕ τ' → MvPowerSeries ι K,
      Mf = fun z ↦ (Φ z).subst Xe := ⟨_, rfl⟩
  have hMf0 : ∀ z, constantCoeff (Mf z) = 0 := fun z ↦ by
    rw [hMf]
    exact constantCoeff_subst_eq_zero hXes hXe0 (hΦ0 z)
  have hMfs := hasSubst_of_constantCoeff_zero hMf0
  have hΨMf : ∀ j, (Ψ j).subst Mf = Xe j := fun j ↦ by
    rw [hMf, ← subst_comp_subst_apply hΦs hXes, hΨΦ j, subst_X hXes]
  have hΨMf' : ∀ f : MvPowerSeries ι K, (f.subst Ψ).subst Mf = f.subst Xe := fun f ↦ by
    rw [subst_comp_subst_apply hΨs hMfs]
    exact congrArg (fun a ↦ subst a f) (funext hΨMf)
  have hconjp : ∀ z, (conj Φ Ψ Sp z).subst Mf = rescale (fun _ : ι ↦ (p : K)) (Mf z) :=
    fun z ↦ by
      show (((Φ z).subst Sp).subst Ψ).subst Mf = _
      rw [hΨMf', subst_subst_eq_rescale hSps hXes hXp, hMf]
  have hconjε : ∀ z, (conj Φ Ψ Sεy z).subst Mf = rescale ev (Mf z) := fun z ↦ by
    show (((Φ z).subst Sεy).subst Ψ).subst Mf = _
    rw [hΨMf', subst_subst_eq_rescale hSεs hXes hXε, hMf]
  have hinr : ∀ w : τ', (Mf (Sum.inr w)).subst (res emb) = (0 : MvPowerSeries (Coord h dbar) K) :=
    by
      intro w
      have h0 : rescale ev (Mf (Sum.inr w)) = 0 := by
        rw [← hconjε, hE]
        show (C (0 : K) * X (Sum.inr w) : MvPowerSeries (Coord h dbar ⊕ τ') K).subst Mf = _
        rw [map_zero, zero_mul, ← coe_substAlgHom hMfs, map_zero]
      ext b
      have h1 := congrArg (coeff (b.mapDomain emb)) h0
      rw [coeff_rescale, map_zero, Finsupp.prod_mapDomain_index_inj hemb] at h1
      rw [coeff_subst_res hemb, map_zero]
      refine (mul_eq_zero.mp h1).resolve_left ?_
      rw [Finsupp.prod]
      refine Finset.prod_ne_zero_iff.mpr fun x _ ↦ pow_ne_zero _ ?_
      rw [hev1]
      exact pow_ne_zero _ hζ0
  obtain ⟨M, hM⟩ : ∃ M : Coord h dbar → MvPowerSeries (Coord h dbar) K,
      M = fun x ↦ (Mf (Sum.inl x)).subst (res emb) := ⟨_, rfl⟩
  have hM0 : ∀ x, constantCoeff (M x) = 0 := fun x ↦ by
    rw [hM]
    exact constantCoeff_subst_eq_zero hρs hρ0 (hMf0 _)
  have hMs := hasSubst_of_constantCoeff_zero hM0
  have hslice : ∀ f' : MvPowerSeries (Coord h dbar ⊕ τ') K,
      (f'.subst Mf).subst (res emb) = (f'.subst slice : MvPowerSeries (Coord h dbar) K).subst M :=
    by
      intro f'
      rw [subst_comp_subst_apply hMfs hρs, subst_comp_subst_apply hss hMs]
      congr 1
      funext z
      cases z with
      | inl x =>
        refine Eq.trans ?_ (subst_X hMs x).symm
        rw [hM]
      | inr w =>
        change _ = subst M (0 : MvPowerSeries (Coord h dbar) K)
        rw [hinr w, ← coe_substAlgHom hMs, map_zero]
  have hG : ∀ x, (restr (conj Φ Ψ Sp) x).subst M = rescale (fun _ ↦ (p : K)) (M x) :=
    fun x ↦ by
      show ((conj Φ Ψ Sp (Sum.inl x)).subst slice : MvPowerSeries (Coord h dbar) K).subst M = _
      rw [← hslice, hconjp, subst_res_rescale hemb, hM]
  have hMlin : ∀ x x', coeff (Finsupp.single x' 1) (M x) = if x' = x then m x else 0 :=
    fun x x' ↦ by
      rw [hM, coeff_subst_res hemb, Finsupp.mapDomain_single, hMf, hlinM]
      simp only [hemb.eq_iff]
  -- Step 3: the exponential of `[p]` in the scaled marked variables
  obtain ⟨δ, hδ⟩ : ∃ δ : Coord h dbar → K, δ = fun x ↦ lam t π0 x / m x := ⟨_, rfl⟩
  have hδn : ∀ x, ‖tL (emb x)‖ = ‖δ x‖ := fun x ↦ by
    rw [hδ, norm_div, hm x, div_one, htlam x]
  obtain ⟨Eg, hEg⟩ : ∃ Eg : Coord h dbar → MvPowerSeries (Coord h dbar) K,
      Eg = fun x ↦ C (lam t π0 x)⁻¹ * rescale δ (M x) := ⟨_, rfl⟩
  have hEg0 : ∀ x, constantCoeff (Eg x) = 0 := fun x ↦ by
    rw [hEg, map_mul, constantCoeff_rescale_eq_zero δ (hM0 x), mul_zero]
  have hEgs := hasSubst_of_constantCoeff_zero hEg0
  have hEg1 : ∀ x x', coeff (Finsupp.single x' 1) (Eg x) = if x' = x then 1 else 0 :=
    fun x x' ↦ by
      rw [hEg, coeff_C_mul, coeff_rescale,
        Finsupp.prod_single_index (h := fun y n ↦ δ y ^ n) (pow_zero _), pow_one, hMlin]
      split_ifs with hx
      · rw [hx, hδ, div_mul_cancel₀ _ (hm0 x), inv_mul_cancel₀ (hlam x)]
      · rw [mul_zero, mul_zero]
  have hlamEg : (fun x ↦ lam t π0 x • Eg x) = fun x ↦ rescale δ (M x) := funext fun x ↦ by
    rw [hEg, smul_eq_C_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hlam x), map_one, one_mul]
  have hsubstEg : ∀ f : MvPowerSeries (Coord h dbar) K,
      (rescale (lam t π0) f).subst Eg = rescale δ (f.subst M) := fun f ↦ by
    rw [subst_rescale _ hEgs, rescale_subst δ hMs]
    exact congrArg (fun a ↦ subst a f) hlamEg
  have hEgfe : ∀ x, (scaled t π0 (restr (conj Φ Ψ Sp)) x).subst Eg =
      (Eg x).subst (fun x' ↦ C (p : K) * X x') := fun x ↦ by
    show (C (lam t π0 x)⁻¹ * rescale (lam t π0) (restr (conj Φ Ψ Sp) x)).subst Eg = _
    rw [Tate.MarkedDefectCoupling.subst_C_mul hEgs, hsubstEg, hG x,
      Tate.DefectWeight.subst_C_mul_X_fam, hEg]
    ext a
    simp only [coeff_C_mul, coeff_rescale]
    ring
  -- Step 4: comparison of the coefficients on the factor
  have hH : C (cj * (p : K)) * (rescale (lam t π0)
      ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h dbar) K)).subst Eg =
      C (cj * (p : K)) * rescale δ (F.subst (res emb)) := by
    rw [hsubstEg, ← hslice, hΨMf', hF]
  obtain ⟨h1, h2, h3⟩ := hconcl Eg hEg0 hEg1 hEgfe
  rw [hH] at h1 h2 h3
  have hnorm : ∀ b : Coord h dbar →₀ ℕ, ‖coeff (b.mapDomain emb) (C c' * rescale tL F)‖ =
      ‖coeff b (C (cj * (p : K)) * rescale δ (F.subst (res emb)))‖ := fun b ↦ by
    rw [hcoefN, coeff_C_mul, coeff_rescale, coeff_subst_res hemb,
      Finsupp.prod_mapDomain_index_inj hemb, norm_mul c', norm_mul (cj * (p : K)), hc',
      norm_mul (b.prod fun x n ↦ tL (emb x) ^ n), norm_mul (b.prod fun x n ↦ δ x ^ n),
      norm_prod_pow_congr hδn b]
  -- Step 5: conclusion
  refine ⟨fun β ↦ ?_, ?_, fun β hdeg hne ↦ ?_⟩
  · rcases exists_eq_mapDomain_or_exists_notMem_range hemb β with ⟨b, rfl⟩ | ⟨i, hi, hβi⟩
    · rw [hnorm]
      exact h1 b
    · exact (hout β i hi hβi).le
  · rw [← Finsupp.mapDomain_single, hnorm]
    exact h2
  · rcases exists_eq_mapDomain_or_exists_notMem_range hemb β with ⟨b, rfl⟩ | ⟨i, hi, hβi⟩
    · rw [hnorm]
      refine h3 b ?_ fun hb ↦ hne (by rw [hb, Finsupp.mapDomain_single])
      rw [Finsupp.degree_single] at hdeg ⊢
      rwa [Finsupp.degree_mapDomain] at hdeg
    · exact hout β i hi hβi

end Main

end Tate.LieVariableBridge
