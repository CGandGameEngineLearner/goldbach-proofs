import Lib.GroupScheme.Tate.LogDerivativeUnitOfCube
import Mathlib

/-!
# The pure powers of the logarithmic derivative of a cubical frame

`Tate.LogDerivativeUnitOfCube.isLeastDegUnit_logDerivative_of_cubicalFrame` gives the unit
coefficient of least degree of the series `Nj = c' · (Lg j − Lg j (0))(tL · Z)`. This file
exports, through the same chain of theorems and under the same hypotheses, the full picture of
the coefficients of norm one of `Nj`:

* (the chain) for every `k`, the coefficient of `Nj` at the pure power
  `Z_(emb (prev^k s₀, 0)) ^ p ^ (dd + gap s₀ + ⋯ + gap (prev^(k-1) s₀))` has norm one, where
  `prev = Tate.OccupiedRows.prevPerm` is the previous occupied row of the conjugate prime and
  `gap = Tate.OccupiedRows.gap` the distance to it;
* (the classification) every exponent at which the coefficient of `Nj` has norm one is one of
  these pure powers, with no restriction on the degree.

## Method

Each link of the chain is stated again with the conclusion needed here; the proofs of the links
are those of the original theorems, which are called where their conclusions suffice.

* `eq_single_of_norm_coeff_exp_eq_one`: the unit monomials of the exponential of a row are the
  pure powers of the chain (induction on the degree from the recursion of
  `Tate.ScaledExponential.norm_coeff_exp_eq_one_iff`).
* `eq_single_of_norm_coeff_eq_one_of_defect`: the classification in marked parameters (the link
  `Tate.MarkedDefectCoupling.isLeastDegUnit_of_defect`).
* `eq_single_of_norm_coeff_eq_one_of_chart`: the classification on a diagonalising chart (the
  link `Tate.MarkedDefectChart.isLeastDegUnit_of_chart`).
* `eq_single_of_norm_coeff_eq_one_of_poincare`: the classification for the Poincaré function
  (the link `Tate.UnitCouplingOfPoincare.isLeastDegUnit_of_poincare`).
* `norm_coeff_all_variables_eq`: the passage from the marked Lie variables to all Lie variables
  (the link `Tate.LieVariableBridge.isLeastDegUnit_all_variables`), in the form of two facts
  valid in every degree: a coefficient at an exponent supported on the marked variables has the
  norm of the marked coefficient, and a coefficient at an exponent involving another variable
  has norm below one.
* `isPurePower_logDerivative`: the chain and the classification for the logarithmic derivative
  of a frame (the link `Tate.LogDerivativeUnit.isLeastDegUnit_logDerivative`).
* `isPurePower_logDerivative_of_cubicalFrame`: the same for a cubical frame (the link
  `Tate.LogDerivativeUnitOfCube.isLeastDegUnit_logDerivative_of_cubicalFrame`).
-/

open MvPowerSeries

namespace Tate.LogDerivativeChain

/-! ### From the marked Lie variables to all Lie variables -/

section Bridge

open Tate.FormalInverse Tate.MarkedParameters Tate.DiagonalCommutant Tate.LeadingCoefficient
  Tate.ScaledMulPi Tate.OccupiedRows Tate.RescaleSubst Tate.MarkedDefectChart
  Tate.LieVariableBridge

/-- **From the marked Lie variables of one factor to all Lie variables, in every degree.** In
the situation of `Tate.LieVariableBridge.isLeastDegUnit_all_variables` (without its hypothesis
on the marked variables), there is an exponential `Eg` of `[p]` in the scaled marked variables
(`Eg x ≡ X x` modulo degree 2 and `[p] ∘ Eg = Eg ∘ (p · )`) such that, for the series
`N = c' · hy(Xe(tL · ))` and the marked series `H = cj · p · hs(lam · Eg(Z))`:

* the coefficient of `N` at an exponent `b` in the Lie variables `emb x` has the norm of the
  coefficient of `H` at `b`;
* every coefficient of `N` at an exponent involving a Lie variable outside the range of `emb`
  has norm below one (by the adjoint comparison `hg`).

Neither statement has a restriction on the degree. -/
theorem norm_coeff_all_variables_eq {p h : ℕ} {dbar : ℕ → ℕ} {K : Type*}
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
    {cj c' : K} (hc' : ‖c'‖ = ‖cj * (p : K)‖) (hcjp : ‖cj * (p : K)‖ < 1) :
    ∃ Eg : Coord h dbar → MvPowerSeries (Coord h dbar) K,
      (∀ x, constantCoeff (Eg x) = 0) ∧
      (∀ x x', coeff (Finsupp.single x' 1) (Eg x) = if x' = x then 1 else 0) ∧
      (∀ x, (scaled t π0 (restr (conj Φ Ψ Sp)) x).subst Eg =
        (Eg x).subst (fun x' ↦ C (p : K) * X x')) ∧
      (∀ b : Coord h dbar →₀ ℕ,
        ‖coeff (b.mapDomain emb) (C c' * rescale tL (hy.subst Xe))‖ =
          ‖coeff b (C (cj * (p : K)) * (rescale (lam t π0)
            ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h dbar) K)).subst Eg)‖) ∧
      ∀ (β : ι →₀ ℕ) (i : ι), i ∉ Set.range emb → β i ≠ 0 →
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
  have hnorm : ∀ b : Coord h dbar →₀ ℕ, ‖coeff (b.mapDomain emb) (C c' * rescale tL F)‖ =
      ‖coeff b (C (cj * (p : K)) * rescale δ (F.subst (res emb)))‖ := fun b ↦ by
    rw [hcoefN, coeff_C_mul, coeff_rescale, coeff_subst_res hemb,
      Finsupp.prod_mapDomain_index_inj hemb, norm_mul c', norm_mul (cj * (p : K)), hc',
      norm_mul (b.prod fun x n ↦ tL (emb x) ^ n), norm_mul (b.prod fun x n ↦ δ x ^ n),
      norm_prod_pow_congr hδn b]
  exact ⟨Eg, hEg0, hEg1, hEgfe, fun b ↦ by rw [hH]; exact hnorm b, hout⟩

end Bridge


/-! ### The unit monomials of the exponential of a row -/

section Pure

/-- **The unit monomials of the exponential of a row are the pure powers of the chain.** Let `E`
be a family with zero constant terms and `E x ≡ X x` modulo degree 2 such that, in degree at
least two, the coefficient of `E (top s)` at `a` has norm one exactly when `a = p ^ g s • m` with
the coefficient of `E (top (prev s))` at `m` of norm one (the conclusion of
`Tate.ScaledExponential.norm_coeff_exp_eq_one_iff`), with `p ≥ 2` and `g s ≥ 1`. Then every
exponent at which the coefficient of `E (top s)` has norm one is a pure power
`X (top (prev^[k] s)) ^ p ^ (g s + g (prev s) + ⋯ + g (prev^[k-1] s))`. -/
theorem eq_single_of_norm_coeff_exp_eq_one {K : Type*} [NormedField K] {σ S : Type*}
    [DecidableEq σ] {p : ℕ} (hp : 2 ≤ p) {top : S → σ} {prev : Equiv.Perm S} {g : S → ℕ}
    (hg : ∀ s, 1 ≤ g s) {E : σ → MvPowerSeries σ K} (hE0 : ∀ x, constantCoeff (E x) = 0)
    (hE1 : ∀ x y, coeff (Finsupp.single y 1) (E x) = if y = x then 1 else 0)
    (hiff : ∀ (s : S) (a : σ →₀ ℕ), 2 ≤ a.degree →
      (‖coeff a (E (top s))‖ = 1 ↔
        ∃ m : σ →₀ ℕ, a = p ^ g s • m ∧ ‖coeff m (E (top (prev s)))‖ = 1))
    (s : S) (a : σ →₀ ℕ) (ha : ‖coeff a (E (top s))‖ = 1) :
    ∃ k : ℕ, a = Finsupp.single (top (prev^[k] s))
      (p ^ ∑ j ∈ Finset.range k, g (prev^[j] s)) := by
  have key : ∀ (n : ℕ) (s : S) (a : σ →₀ ℕ), a.degree = n → ‖coeff a (E (top s))‖ = 1 →
      ∃ k : ℕ, a = Finsupp.single (top (prev^[k] s))
        (p ^ ∑ j ∈ Finset.range k, g (prev^[j] s)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s a hn ha
      rcases Nat.lt_or_ge a.degree 2 with h2 | h2
      · rcases Nat.lt_or_ge a.degree 1 with h1 | h1
        · have ha0 : a = 0 := (Finsupp.degree_eq_zero_iff a).mp (by omega)
          rw [ha0, coeff_zero_eq_constantCoeff_apply, hE0, norm_zero] at ha
          exact absurd ha zero_ne_one
        · obtain ⟨y, rfl⟩ := Tate.ScaledLogarithm.exists_eq_single_of_degree_eq_one
            (le_antisymm (by omega) h1)
          rw [hE1] at ha
          split_ifs at ha with hy
          · exact ⟨0, by
              rw [Finset.range_zero, Finset.sum_empty, pow_zero, Function.iterate_zero, id_eq,
                hy]⟩
          · rw [norm_zero] at ha
            exact absurd ha zero_ne_one
      · obtain ⟨m, rfl, hm⟩ := (hiff s a h2).mp ha
        have hpg : 2 ≤ p ^ g s := hp.trans (Nat.le_self_pow (by have := hg s; omega) p)
        have hdeg : (p ^ g s • m).degree = p ^ g s * m.degree := by
          rw [map_nsmul, smul_eq_mul]
        rw [hdeg] at h2 hn
        have hm1 : 1 ≤ m.degree := by
          by_contra hlt
          have h0 : m.degree = 0 := by omega
          rw [h0, mul_zero] at h2
          omega
        have hlt : m.degree < n := by
          rw [← hn]
          nlinarith
        obtain ⟨k, hk⟩ := ih m.degree hlt (prev s) m rfl hm
        have hsum : ∑ j ∈ Finset.range (k + 1), g (prev^[j] s) =
            ∑ j ∈ Finset.range k, g (prev^[j] (prev s)) + g s :=
          Finset.sum_range_succ' (fun j ↦ g (prev^[j] s)) k
        refine ⟨k + 1, ?_⟩
        rw [hk, Finsupp.smul_single, smul_eq_mul, hsum, pow_add, mul_comm,
          Function.iterate_succ_apply]
  exact key a.degree s a rfl ha

end Pure


/-! ### The classification in marked parameters -/

section Defect

open Finset

open Tate.CarryWeightMinimum Tate.LeadingCoefficient Tate.ScaledMulPi Tate.ScaledEndomorphisms
  Tate.OccupiedRows Tate.CharacterValuation Tate.ScaledExponential Tate.FormalInverse
  Tate.MarkedDefectCoupling

variable {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- **The unit monomials of the scaled logarithmic derivative, in marked parameters.** Under
the hypotheses of `Tate.MarkedDefectCoupling.isLeastDegUnit_of_defect`, every exponent at which
the coefficient of `H = cj · p · hs(lam · Eg(Z))` has norm one is a pure power
`Z_(prev^k s₀,0) ^ p ^ (dd + gap s₀ + ⋯ + gap (prev^(k-1) s₀))` of the chain of previous
occupied rows. There is no restriction on the degree. -/
theorem eq_single_of_norm_coeff_eq_one_of_defect [hp : Fact p.Prime] (hh : 0 < h) (hram : 0 < ram)
    {t : ℕ → K} {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hc0 : (p : K) ≠ 0) (hc : ‖(p : K)‖ ≤ ‖π0‖)
    {P G : Coord h d → MvPowerSeries (Coord h d) K}
    -- the endomorphism `[π]`
    (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1) (hPconst : ∀ x, constantCoeff (P x) = 0)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    -- the endomorphism `[p]`
    (hGint : ∀ x a, ‖coeff a (G x)‖ ≤ 1) (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hGchar : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then (p : K) else 0)
    (hcomm : ∀ x, (G x).subst P = (P x).subst G)
    (hlead : ∀ (s : Occ h d) (x : Coord h d), (x.1 : ℕ) = s.1 → (x.2 : ℕ) + 1 = d s.1 →
      ‖coeff (Finsupp.single (top (prevPerm s)) (p ^ gap s)) (P x)‖ = 1)
    (hpK : ‖(p : K)‖ < 1)
    -- the exponential of the formal group in the scaled coordinates
    {Eg : Coord h d → MvPowerSeries (Coord h d) K} (hEg0 : ∀ x, constantCoeff (Eg x) = 0)
    (hEg1 : ∀ x y, coeff (Finsupp.single y 1) (Eg x) = if y = x then 1 else 0)
    (hEgfe : ∀ x, (scaled t π0 G x).subst Eg = (Eg x).subst (fun y ↦ C (p : K) * X y))
    -- the root of unity and the rows
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    {s₀ : Occ h d} {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1) (hcjp : ‖cj * (p : K)‖ < 1)
    -- the logarithmic derivative in the marked parameters
    {hs : MvPowerSeries (Coord h d) K} (hs0 : constantCoeff hs = 0)
    (hD : ∀ a, ‖coeff a (C (p : K) * hs - hs.subst G)‖ ≤ 1)
    (hg : ∀ a, ‖coeff a (hs.subst (fun x : Coord h d ↦ C (ζ ^ p ^ (x.1 : ℕ)) * X x) -
      C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * hs)‖ ≤ 1)
    -- the unit
    (hunit : ‖coeff (Finsupp.single (top s₀) (p ^ dd))
      (C cj * rescale (lam t π0) (C (p : K) * hs - hs.subst G))‖ = 1) :
    ∀ β : Coord h d →₀ ℕ,
      ‖coeff β (C (cj * (p : K)) * (rescale (lam t π0) hs).subst Eg)‖ = 1 →
      ∃ k : ℕ, β = Finsupp.single (top ((prevPerm : Equiv.Perm (Occ h d))^[k] s₀))
        (p ^ (dd + ∑ i ∈ Finset.range k, gap ((prevPerm : Equiv.Perm (Occ h d))^[i] s₀))) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hl0 : ∀ x : Coord h d, lam t π0 x ≠ 0 := lam_ne_zero hp2 hπ ht
  have hDslt := (norm_coeff_defect_lt_one hh hram hπ ht hc0 hc hPint hPconst hPchar hshift hlast
    hlast0 hGint hGconst hGchar hGlin hcomm hpK hζ hdd hfree hcj hcjp hs0 hD hg).2
  have hHlin := norm_coeff_single_lt_one hram hπ ht hpK hEg0 hEg1 hζ hdd hfree hcjp hg
  have hrel := subst_scaled_defect hl0 hGconst hc0 hEg0 (fun x ↦ hEgfe x) hs cj
  have hH0 : constantCoeff (C (cj * (p : K)) * (rescale (lam t π0) hs).subst Eg) = 0 := by
    have hr0 : constantCoeff (rescale (lam t π0) hs) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
        hs0, mul_zero]
    rw [map_mul, constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hEg0) hEg0 hr0,
      mul_zero]
  obtain ⟨L, E, hL0, hL1, -, hfe, -, hE, hE0, hE1, -, hEL, -, -, hiff, -⟩ :=
    Tate.MarkedExponential.exists_marked_exponential hh hram hπ ht hc0 hc hPint hPconst hPchar
      hshift hlast hlast0 hGint hGconst hGchar hGlin hcomm hlead hpK
  have hW0 := constantCoeff_W t π0 (p : K) hGconst
  have hGW := scaled_eq_C_mul_W t π0 hc0 G
  have hcn : ∀ n : ℕ, 2 ≤ n → (p : K) ^ n ≠ (p : K) := fun n hn h1 ↦ by
    have h2 := pow_lt_self_of_lt_one₀ (norm_pos_iff.mpr hc0) hpK (n := n) (by omega)
    rw [← norm_pow, h1] at h2
    exact lt_irrefl _ h2
  -- the exponential of the consumer is the integral exponential
  have hEgE : Eg = E :=
    Tate.MarkedUnitCoupling.exponential_unique hcn hW0 hL0 hL1 hfe hEL hEg0 hEg1 fun x ↦ by
      rw [← hGW x]
      exact hEgfe x
  subst hEgE
  intro β hβ
  have h2 : 2 ≤ β.degree := by
    by_contra hlt
    rcases Nat.lt_or_ge β.degree 1 with h0 | h0
    · have hβ0 : β = 0 := (Finsupp.degree_eq_zero_iff β).mp (by omega)
      rw [hβ0, coeff_zero_eq_constantCoeff_apply, hH0, norm_zero] at hβ
      exact zero_ne_one hβ
    · obtain ⟨y, rfl⟩ := Tate.ScaledLogarithm.exists_eq_single_of_degree_eq_one
        (le_antisymm (by omega) h0)
      exact (hHlin y).ne hβ
  obtain ⟨m, rfl, hm⟩ :=
    (Tate.UnitCouplingReduction.norm_coeff_eq_one_iff hpK hE hE0 hunit hDslt hrel h2).mp hβ
  obtain ⟨k, rfl⟩ := eq_single_of_norm_coeff_exp_eq_one hp2 (fun s : Occ h d ↦ (gap_spec s).1)
    hE0 hE1 hiff s₀ m hm
  exact ⟨k, by rw [Finsupp.smul_single, smul_eq_mul, ← pow_add]⟩

end Defect


/-! ### The classification on a diagonalising chart -/

section Chart

open Tate.FormalInverse Tate.MarkedParameters Tate.DiagonalCommutant Tate.Evaluation
  Tate.LeadingCoefficient Tate.CarryWeightMinimum Tate.ScaledMulPi Tate.OccupiedRows
  Tate.MarkedCharacterValuation Tate.CharacterValuation Tate.MarkedDefectChart

/-- **The unit monomials of the scaled logarithmic derivative, on a diagonalising chart.** Under
the hypotheses of `Tate.MarkedDefectChart.isLeastDegUnit_of_chart`, every exponent at which the
coefficient of `H = cj · p · hs(lam · Eg(Z))`, with `hs` the restriction of `hy ∘ Ψ` to the
slice of the marked coordinates, has norm one is a pure power
`Z_(prev^k s₀,0) ^ p ^ (dd + gap s₀ + ⋯ + gap (prev^(k-1) s₀))` of the chain of previous
occupied rows. There is no restriction on the degree. -/
theorem eq_single_of_norm_coeff_eq_one_of_chart {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*}
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [hp : Fact p.Prime] (hh : 0 < h)
    (hram : 0 < ram) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    {ι τ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ'] [DecidableEq τ']
    -- the three endomorphisms
    {Sε Sπ Sp : ι → MvPowerSeries ι K} (hSε0 : ∀ i, constantCoeff (Sε i) = 0)
    (hSπ : ∀ i a, ‖coeff a (Sπ i)‖ ≤ 1) (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0)
    (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1) (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hπε : ∀ i, (Sπ i).subst Sε = (Sε i).subst Sπ)
    (hpε : ∀ i, (Sp i).subst Sε = (Sε i).subst Sp)
    (hpπ : ∀ i, (Sp i).subst Sπ = (Sπ i).subst Sp)
    (hSplin : ∀ i j, coeff (Finsupp.single j 1) (Sp i) = if j = i then (p : K) else 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    -- the coordinates
    {Φ : Coord h d ⊕ τ' → MvPowerSeries ι K} {Ψ : ι → MvPowerSeries (Coord h d ⊕ τ') K}
    (hΦ : ∀ z a, ‖coeff a (Φ z)‖ ≤ 1) (hΦ0 : ∀ z, constantCoeff (Φ z) = 0)
    (hΨ : ∀ j a, ‖coeff a (Ψ j)‖ ≤ 1) (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0)
    (hΦΨ : ∀ z, (Φ z).subst Ψ = X z) (hΨΦ : ∀ j, (Ψ j).subst Φ = X j)
    (hJ : jac Φ * jac Ψ = 1)
    (hE : conj Φ Ψ Sε = diag (Sum.elim (fun x : Coord h d ↦ ζ ^ p ^ (x.1 : ℕ)) fun _ ↦ 0))
    (hshiftΦ : ∀ x y : Coord h d, (y.1 : ℕ) = x.1 → (y.2 : ℕ) = (x.2 : ℕ) + 1 →
      conj Φ Ψ Sπ (Sum.inl x) = X (Sum.inl y))
    (hrow : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖(jac Φ * jac Sπ * jac Ψ) (Sum.inl x) (Sum.inl y)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hrow0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖(jac Φ * jac Sπ * jac Ψ) (Sum.inl x) (Sum.inl y)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    -- the point
    {ξ : ι → K} (hξ : ∀ z, ‖ξ z‖ < 1) (hξπ : ∀ i, eval ξ (Sπ i) = 0)
    (hinr : ∀ y, eval ξ (Φ (Sum.inr y)) = 0)
    (hξnorm : ∀ x : Coord h d, (x.2 : ℕ) = 0 → ‖eval ξ (Φ (Sum.inl x))‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) : ℚ) : ℝ)))
    (hξ0 : ∀ x : Coord h d, (x.2 : ℕ) ≠ 0 → eval ξ (Φ (Sum.inl x)) = 0)
    -- the scales
    {t : ℕ → K} (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    -- the target
    {s₀ : Occ h d} {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1) (hcjp : ‖cj * (p : K)‖ < 1)
    -- the logarithmic derivative on the chart
    {hy : MvPowerSeries ι K} (hy0 : constantCoeff hy = 0)
    (hD : ∀ a, ‖coeff a (C (p : K) * hy - hy.subst Sp)‖ ≤ 1)
    (hg : ∀ a, ‖coeff a (hy.subst Sε - C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * hy)‖ ≤ 1)
    (hunit : ‖cj * eval ξ (C (p : K) * hy - hy.subst Sp)‖ = 1)
    -- the exponential of the formal group in the scaled marked coordinates
    {Eg : Coord h d → MvPowerSeries (Coord h d) K} (hEg0 : ∀ x, constantCoeff (Eg x) = 0)
    (hEg1 : ∀ x y, coeff (Finsupp.single y 1) (Eg x) = if y = x then 1 else 0)
    (hEgfe : ∀ x, (scaled t π0 (restr (conj Φ Ψ Sp)) x).subst Eg =
      (Eg x).subst (fun y ↦ C (p : K) * X y)) :
    ∀ β : Coord h d →₀ ℕ,
      ‖coeff β (C (cj * (p : K)) * (rescale (lam t π0)
        ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K)).subst Eg)‖ = 1 →
      ∃ k : ℕ, β = Finsupp.single (top ((prevPerm : Equiv.Perm (Occ h d))^[k] s₀))
        (p ^ (dd + ∑ i ∈ Finset.range k, gap ((prevPerm : Equiv.Perm (Occ h d))^[i] s₀))) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hq2 : 2 ≤ p ^ h := hp2.trans (Nat.le_self_pow hh.ne' p)
  have hn0 : 0 < p ^ h - 1 := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0.ne'
  have hmod : ∀ u v : ℕ, ζ ^ u = ζ ^ v → u ≡ v [MOD p ^ h - 1] := modEq_of_pow_eq_pow hn0 hζ
  have hss := hasSubst_of_constantCoeff_zero
    (constantCoeff_slice (R := K) (σ := Coord h d) (τ' := τ'))
  have hΨs := hasSubst_of_constantCoeff_zero hΨ0
  -- the scalars
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hpK1 : ‖(p : K)‖ < 1 := by
    rw [hpK]
    exact inv_lt_one_of_one_lt₀ hp1
  have hc0 : (p : K) ≠ 0 := norm_ne_zero_iff.mp (by rw [hpK]; exact (inv_pos.mpr hp0).ne')
  have hc : ‖(p : K)‖ ≤ ‖π0‖ := by
    have hr : (1 : ℝ) ≤ (ram : ℝ) := by exact_mod_cast hram
    rw [hpK, hπ, ← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg ?_)
    rw [div_le_one (by linarith)]
    exact hr
  -- the two endomorphisms in the new coordinates
  have hQπ0 := constantCoeff_conj (Φ := Φ) (Ψ := Ψ) (S := Sπ) hΦ0 hΨ0 hSπ0
  have hQp0 := constantCoeff_conj (Φ := Φ) (Ψ := Ψ) (S := Sp) hΦ0 hΨ0 hSp0
  have hQπ1 : ∀ i a, ‖coeff a (conj Φ Ψ Sπ i)‖ ≤ 1 := norm_coeff_conj_le hΦ hΨ hΨ0 hSπ hSπ0
  have hQp1 : ∀ i a, ‖coeff a (conj Φ Ψ Sp i)‖ ≤ 1 := norm_coeff_conj_le hΦ hΨ hΨ0 hSp hSp0
  have hQπc : ∀ i, (conj Φ Ψ Sπ i).subst (conj Φ Ψ Sε) =
      (conj Φ Ψ Sε i).subst (conj Φ Ψ Sπ) := conj_comm hΦ0 hΨ0 hΨΦ hSπ0 hSε0 hπε
  have hQpc : ∀ i, (conj Φ Ψ Sp i).subst (conj Φ Ψ Sε) =
      (conj Φ Ψ Sε i).subst (conj Φ Ψ Sp) := conj_comm hΦ0 hΨ0 hΨΦ hSp0 hSε0 hpε
  rw [hE] at hQπc hQpc
  have hQπs : ∀ y, (conj Φ Ψ Sπ (Sum.inr y)).subst slice = (0 : MvPowerSeries (Coord h d) K) :=
    subst_slice_inr_eq_zero hζ0 hQπ0 hQπc
  have hQps : ∀ y, (conj Φ Ψ Sp (Sum.inr y)).subst slice = (0 : MvPowerSeries (Coord h d) K) :=
    subst_slice_inr_eq_zero hζ0 hQp0 hQpc
  have hQεs : ∀ y, (conj Φ Ψ Sε (Sum.inr y)).subst slice = (0 : MvPowerSeries (Coord h d) K) :=
    fun y ↦ by
      rw [hE]
      exact subst_slice_diag_inr _ y
  have hQε : restr (conj Φ Ψ Sε) = fun x : Coord h d ↦ C (ζ ^ p ^ (x.1 : ℕ)) * X x := by
    funext x
    rw [hE]
    exact restr_diag (fun x : Coord h d ↦ ζ ^ p ^ (x.1 : ℕ)) x
  -- the hypotheses on `[π]`
  have hPint : ∀ x a, ‖coeff a (restr (conj Φ Ψ Sπ) x)‖ ≤ 1 := fun x a ↦ by
    rw [coeff_restr]
    exact hQπ1 _ _
  have hPconst : ∀ x, constantCoeff (restr (conj Φ Ψ Sπ) x) = 0 := constantCoeff_restr hQπ0
  have hPchar : ∀ x a, coeff a (restr (conj Φ Ψ Sπ) x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ) := fun x a hc ↦
    dvd_of_modEq (by omega) a x (modEq_of_coeff_restr_ne_zero hmod hζ0 hQπ0 hQπc hc)
  have hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 →
      coeff (Finsupp.single y 1) (restr (conj Φ Ψ Sπ) x) =
        if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0 := by
    intro x y hx
    have hPx : restr (conj Φ Ψ Sπ) x = X (⟨x.1, ⟨(x.2 : ℕ) + 1, hx⟩⟩ : Coord h d) := by
      show (conj Φ Ψ Sπ (Sum.inl x)).subst slice = _
      rw [hshiftΦ x ⟨x.1, ⟨(x.2 : ℕ) + 1, hx⟩⟩ rfl rfl, subst_X hss]
      rfl
    have hiff : y = (⟨x.1, ⟨(x.2 : ℕ) + 1, hx⟩⟩ : Coord h d) ↔
        ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · obtain ⟨t, k⟩ := y
        rintro ⟨h1, h2⟩
        obtain rfl : t = x.1 := Fin.ext h1
        exact congrArg (Sigma.mk x.1) (Fin.ext h2)
    rw [hPx, coeff_index_single_X]
    simp only [hiff]
  have hjacπ : ∀ x y, coeff (Finsupp.single y 1) (restr (conj Φ Ψ Sπ) x) =
      (jac Φ * jac Sπ * jac Ψ) (Sum.inl x) (Sum.inl y) := fun x y ↦ by
    rw [coeff_single_restr, ← jac_conj hΦ0 hΨ0 hSπ0]
    rfl
  have hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (restr (conj Φ Ψ Sπ) x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)) :=
    fun x y hx hy ↦ by
      rw [hjacπ]
      exact hrow x y hx hy
  have hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (restr (conj Φ Ψ Sπ) x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)) :=
    fun x y hx hy hy0 ↦ by
      rw [hjacπ]
      exact hrow0 x y hx hy hy0
  -- the hypotheses on `[p]`
  have hGint : ∀ x a, ‖coeff a (restr (conj Φ Ψ Sp) x)‖ ≤ 1 := fun x a ↦ by
    rw [coeff_restr]
    exact hQp1 _ _
  have hGconst : ∀ x, constantCoeff (restr (conj Φ Ψ Sp) x) = 0 := constantCoeff_restr hQp0
  have hGchar : ∀ x a, coeff a (restr (conj Φ Ψ Sp) x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ) := fun x a hc ↦
    dvd_of_modEq (by omega) a x (modEq_of_coeff_restr_ne_zero hmod hζ0 hQp0 hQpc hc)
  have hjSp : jac Sp = (p : K) • (1 : Matrix ι ι K) := by
    ext i j
    rw [jac_apply, hSplin, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    simp only [eq_comm]
  have hGlin : ∀ x y, coeff (Finsupp.single y 1) (restr (conj Φ Ψ Sp) x) =
      if y = x then (p : K) else 0 := fun x y ↦ by
    have h1 : coeff (Finsupp.single y 1) (restr (conj Φ Ψ Sp) x) =
        (jac Φ * jac Sp * jac Ψ) (Sum.inl x) (Sum.inl y) := by
      rw [coeff_single_restr, ← jac_conj hΦ0 hΨ0 hSp0]
      rfl
    rw [h1, hjSp, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hJ, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [Sum.inl.injEq, eq_comm]
  have hcomm : ∀ x, (restr (conj Φ Ψ Sp) x).subst (restr (conj Φ Ψ Sπ)) =
      (restr (conj Φ Ψ Sπ) x).subst (restr (conj Φ Ψ Sp)) :=
    restr_comm hQp0 hQps hQπ0 hQπs (conj_comm hΦ0 hΨ0 hΨΦ hSp0 hSπ0 hpπ)
  -- the hypotheses on the point
  have hξ' : ∀ x : Coord h d, ‖eval ξ (Φ (Sum.inl x))‖ < 1 := fun x ↦
    norm_eval_family_lt_one hξ hΦ hΦ0 _
  have hPξ : ∀ x : Coord h d, (x.2 : ℕ) + 1 = d x.1 →
      HasSum (fun a : Coord h d →₀ ℕ ↦ coeff a (restr (conj Φ Ψ Sπ) x) *
        a.prod fun y n ↦ eval ξ (Φ (Sum.inl y)) ^ n) 0 := fun x _ ↦ by
    have h0 : eval (fun y ↦ eval ξ (Φ (Sum.inl y))) (restr (conj Φ Ψ Sπ) x) = 0 := by
      show eval _ ((conj Φ Ψ Sπ (Sum.inl x)).subst slice) = 0
      rw [eval_slice hΦ hΦ0 hξ hinr (hQπ1 _), ← conj_spec hΦ0 hΨ0 hΨΦ,
        eval_subst_eq_constantCoeff hSπ hSπ0 (hΦ _) hξ hξπ, hΦ0]
    have hs := hasSum_eval (hPint x) hξ'
    rw [h0] at hs
    exact hs
  have hlead := norm_coeff_lead hp2 hh hram hπ hPint hPconst hPchar hlast0
    (fun x : Coord h d ↦ eval ξ (Φ (Sum.inl x))) hξnorm hξ0 hPξ
  -- the transport of the logarithmic derivative
  have hs0 : constantCoeff ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K) = 0 := by
    rw [constantCoeff_subst_of_constantCoeff_eq_zero constantCoeff_slice,
      constantCoeff_subst_of_constantCoeff_eq_zero hΨ0, hy0]
  have hDΨ : ∀ a, ‖coeff a ((C (p : K) * hy - hy.subst Sp).subst Ψ)‖ ≤ 1 :=
    norm_coeff_subst_le' hD hΨ hΨ0
  have hDeq : (((C (p : K) * hy - hy.subst Sp).subst Ψ).subst slice :
      MvPowerSeries (Coord h d) K) =
      C (p : K) * ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K) -
        ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K).subst
          (restr (conj Φ Ψ Sp)) := by
    rw [subst_C_mul_sub hΨs, subst_C_mul_sub hss,
      subst_restr_conj hΦ0 hΨ0 hΦΨ hΨΦ hSp0 hQps hy]
  have hD' : ∀ a, ‖coeff a
      (C (p : K) * ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K) -
        ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K).subst
          (restr (conj Φ Ψ Sp)))‖ ≤ 1 := fun a ↦ by
    rw [← hDeq, coeff_subst_slice]
    exact hDΨ _
  have hgeq : (((hy.subst Sε - C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * hy).subst Ψ).subst slice :
      MvPowerSeries (Coord h d) K) =
      ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K).subst
          (fun x : Coord h d ↦ C (ζ ^ p ^ (x.1 : ℕ)) * X x) -
        C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) *
          ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K) := by
    rw [subst_sub_C_mul hΨs, subst_sub_C_mul hss,
      subst_restr_conj hΦ0 hΨ0 hΦΨ hΨΦ hSε0 hQεs hy, hQε]
  have hg' : ∀ a, ‖coeff a
      (((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K).subst
          (fun x : Coord h d ↦ C (ζ ^ p ^ (x.1 : ℕ)) * X x) -
        C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) *
          ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K))‖ ≤ 1 := fun a ↦ by
    rw [← hgeq, coeff_subst_slice]
    exact norm_coeff_subst_le' hg hΨ hΨ0 _
  -- the point in the marked coordinates
  have hξeq : ∀ x : Coord h d, (x.2 : ℕ) = 0 →
      ‖eval ξ (Φ (Sum.inl x))‖ = ‖lam t π0 x‖ := fun x hx ↦ by
    have hl : lam t π0 x = t (x.1 : ℕ) := by
      show t (x.1 : ℕ) * π0 ^ (x.2 : ℕ) = _
      rw [hx, pow_zero, mul_one]
    rw [hl, hξnorm x hx, ht _ x.1.isLt (Fin.pos x.2)]
  have hξle : ∀ x : Coord h d, ‖eval ξ (Φ (Sum.inl x))‖ ≤ ‖lam t π0 x‖ := fun x ↦ by
    by_cases hx : (x.2 : ℕ) = 0
    · exact (hξeq x hx).le
    · rw [hξ0 x hx, norm_zero]
      exact norm_nonneg _
  -- the unit
  have heval : eval (fun x : Coord h d ↦ eval ξ (Φ (Sum.inl x)))
      (C (p : K) * ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K) -
        ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K).subst
          (restr (conj Φ Ψ Sp))) = eval ξ (C (p : K) * hy - hy.subst Sp) := by
    rw [← hDeq, eval_slice hΦ hΦ0 hξ hinr hDΨ, subst_subst_cancel' hΦ0 hΨ0 hΨΦ]
  have hunit' := (Tate.MarkedDefectCoupling.norm_mul_eval_defect_eq_one_iff hh hram hπ ht hc0 hc
    hPint hPconst hPchar hshift hlast hlast0 hGint hGconst hGchar hGlin hcomm hpK1 hζ hdd hfree
    hcj hcjp hs0 hD' hg' hξle (hξeq (top s₀) rfl)).mp (by rw [heval]; exact hunit)
  exact eq_single_of_norm_coeff_eq_one_of_defect hh hram hπ ht hc0 hc hPint hPconst
    hPchar hshift hlast hlast0 hGint hGconst hGchar hGlin hcomm hlead hpK1 hEg0 hEg1 hEgfe hζ hdd
    hfree hcj hcjp hs0 hD' hg' hunit'

end Chart


/-! ### The classification for the Poincaré function -/

section Poincare

open Matrix

open Tate.FormalInverse Tate.MarkedParameters Tate.DiagonalCommutant Tate.Evaluation
  Tate.LeadingCoefficient Tate.CarryWeightMinimum Tate.ScaledMulPi Tate.OccupiedRows
  Tate.MarkedCharacterValuation Tate.ParamsJacobian Tate.PartialEvaluation
  Tate.UnitCouplingOfPoincare

open Tate.LimitEndomorphism (iter)

/-- **The unit monomials of the scaled logarithmic derivative of the Poincaré function.** Under
the hypotheses of `Tate.UnitCouplingOfPoincare.isLeastDegUnit_of_poincare`, every exponent at
which the coefficient of `H = cj · p · hs(lam · Eg(Z))`, with `hs` the restriction of
`hy P v ∘ Ψ` to the slice of the marked coordinates, has norm one is a pure power
`Z_(prev^n s₀,0) ^ p ^ (dd + gap s₀ + ⋯ + gap (prev^(n-1) s₀))` of the chain of previous
occupied rows. There is no restriction on the degree. -/
theorem eq_single_of_norm_coeff_eq_one_of_poincare {p h ram : ℕ} {d dbar : ℕ → ℕ} {K : Type*}
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [hp : Fact p.Prime]
    (hh : 0 < h) (hram : 0 < ram) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K))
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    {ι τ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ'] [DecidableEq τ']
    -- the multiplication by `p`, common to both primes
    {Sp : ι → MvPowerSeries ι K}
    (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1) (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hSplin : ∀ i j, coeff (Finsupp.single j 1) (Sp i) = if j = i then (p : K) else 0)
    -- (X) the endomorphisms of the first prime
    {Sεx Sπx : ι → MvPowerSeries ι K}
    (hSεx : ∀ i a, ‖coeff a (Sεx i)‖ ≤ 1) (hSεx0 : ∀ i, constantCoeff (Sεx i) = 0)
    (hSπx : ∀ i a, ‖coeff a (Sπx i)‖ ≤ 1) (hSπx0 : ∀ i, constantCoeff (Sπx i) = 0)
    (hεqx : iter Sεx (p ^ h) = Sεx)
    (hπεx : ∀ i, (Sπx i).subst Sεx = (Sεx i).subst Sπx)
    (hpεx : ∀ i, (Sp i).subst Sεx = (Sεx i).subst Sp)
    (hpπx : ∀ i, (Sp i).subst Sπx = (Sπx i).subst Sp)
    {ζx : K} (hζx : IsPrimitiveRoot ζx (p ^ h - 1))
    -- (X) the generators, homogeneous for the limit endomorphism
    {hgen : Fin h → MvPowerSeries ι K} (hgen1 : ∀ s a, ‖coeff a (hgen s)‖ ≤ 1)
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0)
    (hhom : ∀ s : Fin h, (hgen s).subst Sεx = C (ζx ^ p ^ (s : ℕ)) * hgen s)
    -- (X) the eigenbasis of the tangent space
    {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Matrix ι κ K} {W : Matrix κ ι K}
    (hVW : V * W = 1) (hWV : W * V = 1) {lab : κ → Option (Fin h)} {θ : κ → K}
    (hεV : jac Sεx * V =
      V * Matrix.diagonal (EigenbasisFacts.eig ζx (fun s : Fin h ↦ p ^ (s : ℕ)) lab))
    (hπV : jac Sπx * V = V * Matrix.diagonal θ)
    (hcard : ∀ s : Fin h, (Finset.univ.filter fun k ↦ lab k = some s).card = d s)
    (hθ : ∀ k, lab k ≠ none → ‖θ k‖ = ‖π0‖)
    -- (X) the cotangent presentation of the kernel
    {𝒩 : Set (Matrix ι ι K)}
    (hK1 : ∀ ℓ : ι → K, (∀ z, ‖ℓ z‖ ≤ 1) → ∃ c : Fin h → K, (∀ s, ‖c s‖ ≤ 1) ∧
      ∃ (m : ℕ) (n : Fin m → Matrix ι ι K) (ℓs : Fin m → ι → K), (∀ j, n j ∈ 𝒩) ∧
        (∀ j z, ‖ℓs j z‖ ≤ 1) ∧ ℓ = ∑ s, c s • grad (hgen s) + ∑ j, ℓs j ᵥ* n j)
    (hK2 : ∀ n ∈ 𝒩, ∀ s : Fin h, ∃ B : Matrix ι ι K, (∀ i j, ‖B i j‖ ≤ 1) ∧
      n * CyclicBasis.proj (jac Sεx) ζx (p ^ h) (p ^ (s : ℕ)) =
        B * CyclicBasis.proj (jac Sεx) ζx (p ^ h) (p ^ (s : ℕ)) * jac Sπx)
    -- (X) the kernel point of the first prime
    {ξx : ι → K} (hξx : ∀ z, ‖ξx z‖ < 1) (hξxπ : ∀ i, eval ξx (Sπx i) = 0)
    (hξxε : ∀ i, eval ξx (iter Sεx (p ^ h - 1) i) = ξx i)
    (hxs : ∀ s : Fin h, 0 < d s → ‖eval ξx (hgen s)‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ)))
    (hξxp : ∀ i, eval ξx (Sp i) = 0)
    -- (X) the column of the eigenbasis
    (k : κ) (s : Fin h) (hk : lab k = some s) (hVk : ∀ z, ‖V z k‖ ≤ 1)
    (hgk : ‖∑ z, coeff (Finsupp.single z 1) (hgen s) * V z k‖ = 1)
    -- (P) the Poincaré function and its two-variable unit
    {P Vu : MvPowerSeries (ι ⊕ ι) K} (hPsym : swap P = P)
    (hP0 : ∀ a : ι →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0)
    (hVP : Vu * P ^ p =
      P.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sp y)))
    (hVu : ∀ e, ‖coeff e Vu‖ ≤ 1)
    -- (T) the tower of points
    {y : ℕ → ι → K} (hy : ∀ m z, ‖y m z‖ < 1) (hy0 : y 0 = 0)
    (hyS : ∀ m i, eval (y (m + 1)) (Sp i) = y m i)
    -- (N) the pairing of the two kernel points is not trivial
    (hN : eval (Sum.elim ξx (y 1)) Vu ≠ eval (Sum.elim (y 1) ξx) Vu)
    -- (Y) the endomorphisms of the conjugate prime
    {Sεy Sπy : ι → MvPowerSeries ι K} (hSεy0 : ∀ i, constantCoeff (Sεy i) = 0)
    (hSπy : ∀ i a, ‖coeff a (Sπy i)‖ ≤ 1) (hSπy0 : ∀ i, constantCoeff (Sπy i) = 0)
    (hπεy : ∀ i, (Sπy i).subst Sεy = (Sεy i).subst Sπy)
    (hpεy : ∀ i, (Sp i).subst Sεy = (Sεy i).subst Sp)
    (hpπy : ∀ i, (Sp i).subst Sπy = (Sπy i).subst Sp)
    {ζy : K} (hζy : IsPrimitiveRoot ζy (p ^ h - 1))
    -- (Y) the coordinates
    {Φ : Coord h dbar ⊕ τ' → MvPowerSeries ι K}
    {Ψ : ι → MvPowerSeries (Coord h dbar ⊕ τ') K}
    (hΦ : ∀ z a, ‖coeff a (Φ z)‖ ≤ 1) (hΦ0 : ∀ z, constantCoeff (Φ z) = 0)
    (hΨ : ∀ j a, ‖coeff a (Ψ j)‖ ≤ 1) (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0)
    (hΦΨ : ∀ z, (Φ z).subst Ψ = X z) (hΨΦ : ∀ j, (Ψ j).subst Φ = X j)
    (hJ : jac Φ * jac Ψ = 1)
    (hE : conj Φ Ψ Sεy =
      diag (Sum.elim (fun x : Coord h dbar ↦ ζy ^ p ^ (x.1 : ℕ)) fun _ ↦ 0))
    (hshiftΦ : ∀ x x' : Coord h dbar, (x'.1 : ℕ) = x.1 → (x'.2 : ℕ) = (x.2 : ℕ) + 1 →
      conj Φ Ψ Sπy (Sum.inl x) = X (Sum.inl x'))
    (hjrow : ∀ x x' : Coord h dbar, (x.2 : ℕ) + 1 = dbar x.1 → (x'.1 : ℕ) = x.1 →
      ‖(jac Φ * jac Sπy * jac Ψ) (Sum.inl x) (Sum.inl x')‖ ≤ ‖π0‖ ^ (dbar x.1 - (x'.2 : ℕ)))
    (hjrow0 : ∀ x x' : Coord h dbar, (x.2 : ℕ) + 1 = dbar x.1 → (x'.1 : ℕ) = x.1 →
      (x'.2 : ℕ) = 0 →
      ‖(jac Φ * jac Sπy * jac Ψ) (Sum.inl x) (Sum.inl x')‖ = ‖π0‖ ^ (dbar x.1 - (x'.2 : ℕ)))
    -- (Y) the kernel point `y 1` of the conjugate prime
    (hyπ : ∀ i, eval (y 1) (Sπy i) = 0)
    (hinr : ∀ w, eval (y 1) (Φ (Sum.inr w)) = 0)
    (hynorm : ∀ x : Coord h dbar, (x.2 : ℕ) = 0 → ‖eval (y 1) (Φ (Sum.inl x))‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar ram) (x.1 : ℕ) : ℚ) : ℝ)))
    (hyzero : ∀ x : Coord h dbar, (x.2 : ℕ) ≠ 0 → eval (y 1) (Φ (Sum.inl x)) = 0)
    -- (Y) the scales
    {t : ℕ → K} (ht : ∀ s < h, 0 < dbar s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar ram) s : ℚ) : ℝ)))
    -- (Y) the target
    {s₀ : Occ h dbar} {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → dbar (((s₀.1 : ℕ) + n) % h) = 0)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1) (hcjp : ‖cj * (p : K)‖ < 1)
    -- (Y) the adjoint comparison
    (hg : ∀ a, ‖coeff a ((PoincareDefect.hy P fun z ↦ V z k).subst Sεy -
      C (ζy ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * PoincareDefect.hy P fun z ↦ V z k)‖ ≤ 1)
    -- (Y) the exponential of the formal group in the scaled marked coordinates
    {Eg : Coord h dbar → MvPowerSeries (Coord h dbar) K}
    (hEg0 : ∀ x, constantCoeff (Eg x) = 0)
    (hEg1 : ∀ x x', coeff (Finsupp.single x' 1) (Eg x) = if x' = x then 1 else 0)
    (hEgfe : ∀ x, (scaled t π0 (restr (conj Φ Ψ Sp)) x).subst Eg =
      (Eg x).subst (fun x' ↦ C (p : K) * X x'))
    -- (D) the duality of the marks and the row of the column
    (hdual : ∀ r < h, d r + dbar r = ram) (hrow : (s : ℕ) = ((s₀.1 : ℕ) + dd) % h) :
    ∀ β : Coord h dbar →₀ ℕ,
      ‖coeff β (C (cj * (p : K)) * (rescale (lam t π0)
        (((PoincareDefect.hy P fun z ↦ V z k).subst Ψ).subst slice :
          MvPowerSeries (Coord h dbar) K)).subst Eg)‖ = 1 →
      ∃ n : ℕ, β = Finsupp.single (top ((prevPerm : Equiv.Perm (Occ h dbar))^[n] s₀))
        (p ^ (dd + ∑ i ∈ Finset.range n, gap ((prevPerm : Equiv.Perm (Occ h dbar))^[i] s₀))) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  -- the two-variable unit and its tower
  obtain ⟨hVx, hVy, hb, -, hdef⟩ := PoincareDefect.unit_of_poincare hPsym hP0 p hSp0 hVP
  obtain ⟨hVt, hVt0, hTt, hTt0, hTtz, hrel, hval, hlin⟩ :=
    tower_of_unit p hSp hSp0 hVu hVx hVy hb hy hy0 hyS
  -- the side of the first prime: the valuation of the defect at the kernel point
  have hN' : eval ξx (pev (y 1) Vu) ≠ eval ξx (pev (y 1) (swap Vu)) := by
    rw [(hval 1 ξx hξx).1, (hval 1 ξx hξx).2]
    exact hN
  have hX : ‖∑ z, coeff (Finsupp.single z 1) (pev (y 1) Vu) * V z k‖ =
      (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
        ((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ))) :=
    TowerUnit.norm_dlog_tower hh hram hpK hϖ hπ hSεx hSεx0 hSπx hSπx0 hSp hSp0 hεqx hπεx hpεx
      hpπx hSplin hζx hgen1 hgen0 hhom hVW hWV hεV hπV hcard hθ hK1 hK2
      (Vt := fun m ↦ pev (y m) Vu) (Tt := fun m ↦ pev (y m) (swap Vu)) hVt hVt0 hTt hTt0 hTtz
      hrel hξx hξxπ hξxε hxs hξxp hN' k s hk hVk hgk
  -- the three derived hypotheses on the logarithmic derivative
  have hyP0 : constantCoeff (PoincareDefect.hy P fun z ↦ V z k) = 0 :=
    PoincareDefect.constantCoeff_hy hP0 _
  have hD : ∀ a, ‖coeff a (C (p : K) * (PoincareDefect.hy P fun z ↦ V z k) -
      (PoincareDefect.hy P fun z ↦ V z k).subst Sp)‖ ≤ 1 :=
    PoincareDefect.norm_coeff_defect_le hPsym hP0 hSp0 hVP hVu hVk
  have hdef' : C (p : K) * (PoincareDefect.hy P fun z ↦ V z k) -
      (PoincareDefect.hy P fun z ↦ V z k).subst Sp =
      C (-1 : K) * ∑ z, C (V z k) * sl (Finsupp.single z 1) Vu := by
    rw [map_neg, map_one, neg_one_mul]
    exact hdef _
  have hint : ∀ z a, ‖coeff a (C (V z k) * sl (Finsupp.single z 1) Vu)‖ ≤ 1 := fun z a ↦ by
    rw [coeff_C_mul, norm_mul]
    exact (mul_le_mul (hVk z) (norm_coeff_sl_le hVu _ a) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hev : eval (y 1) (C (p : K) * (PoincareDefect.hy P fun z ↦ V z k) -
      (PoincareDefect.hy P fun z ↦ V z k).subst Sp) =
      -∑ z, coeff (Finsupp.single z 1) (pev (y 1) Vu) * V z k := by
    rw [hdef', eval_C_mul, eval_finset_sum hint (hy 1), neg_one_mul]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun z _ ↦ ?_)
    rw [eval_C_mul, hlin 1 z, mul_comm]
  have hcjn := norm_cj_eq hp2 hh hram hπ ht hfree hcj hdual
  rw [← hrow] at hcjn
  have hunit : ‖cj * eval (y 1) (C (p : K) * (PoincareDefect.hy P fun z ↦ V z k) -
      (PoincareDefect.hy P fun z ↦ V z k).subst Sp)‖ = 1 := by
    rw [norm_mul, hev, norm_neg, hX, hcjn, Real.rpow_neg hp0.le]
    exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hp0 _).ne'
  -- the side of the conjugate prime
  exact eq_single_of_norm_coeff_eq_one_of_chart hh hram hpK hπ hSεy0 hSπy hSπy0 hSp hSp0 hπεy
    hpεy hpπy hSplin hζy hΦ hΦ0 hΨ hΨ0 hΦΨ hΨΦ hJ hE hshiftΦ hjrow hjrow0 (hy 1) hyπ hinr hynorm
    hyzero ht hdd hfree hcj hcjp hyP0 hD hg hunit hEg0 hEg1 hEgfe

end Poincare


/-! ### The logarithmic derivative of a frame -/

section Main

open Matrix

open Tate.FormalInverse Tate.MarkedParameters Tate.DiagonalCommutant Tate.Evaluation
  Tate.LeadingCoefficient Tate.CarryWeightMinimum Tate.ScaledMulPi Tate.OccupiedRows
  Tate.MarkedCharacterValuation Tate.ParamsJacobian Tate.PartialEvaluation

open Tate.LimitEndomorphism (iter)

open Tate.LogDerivativeUnitOfCube (IsPoincare)

/-- **The pure powers of the logarithmic derivative of the frame.** Under the hypotheses of
`Tate.LogDerivativeUnit.isLeastDegUnit_logDerivative`, the series
`Nj = c' · (Lg j − Lg j (0))(tL · Z)` has, for every `n`, a coefficient of norm one at the pure
power `Z_(emb (prev^n s₀, 0)) ^ p ^ (dd + gap s₀ + ⋯ + gap (prev^(n-1) s₀))`, where `prev` is
the previous occupied row of the conjugate prime, and every exponent at which the
coefficient of `Nj` has norm one is one of these pure powers (no restriction on the degree). -/
theorem isPurePower_logDerivative {p h ram : ℕ} {d dbar : ℕ → ℕ} {K : Type*}
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [hp : Fact p.Prime]
    (hh : 0 < h) (hram : 0 < ram) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K))
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    {ι τ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ'] [DecidableEq τ']
    -- the multiplication by `p`, common to both primes
    {Sp : ι → MvPowerSeries ι K}
    (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1) (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hSplin : ∀ i j, coeff (Finsupp.single j 1) (Sp i) = if j = i then (p : K) else 0)
    -- (X) the endomorphisms of the first prime
    {Sεx Sπx : ι → MvPowerSeries ι K}
    (hSεx : ∀ i a, ‖coeff a (Sεx i)‖ ≤ 1) (hSεx0 : ∀ i, constantCoeff (Sεx i) = 0)
    (hSπx : ∀ i a, ‖coeff a (Sπx i)‖ ≤ 1) (hSπx0 : ∀ i, constantCoeff (Sπx i) = 0)
    (hεqx : iter Sεx (p ^ h) = Sεx)
    (hπεx : ∀ i, (Sπx i).subst Sεx = (Sεx i).subst Sπx)
    (hpεx : ∀ i, (Sp i).subst Sεx = (Sεx i).subst Sp)
    (hpπx : ∀ i, (Sp i).subst Sπx = (Sπx i).subst Sp)
    {ζx : K} (hζx : IsPrimitiveRoot ζx (p ^ h - 1))
    -- (X) the generators, homogeneous for the limit endomorphism
    {hgen : Fin h → MvPowerSeries ι K} (hgen1 : ∀ s a, ‖coeff a (hgen s)‖ ≤ 1)
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0)
    (hhom : ∀ s : Fin h, (hgen s).subst Sεx = C (ζx ^ p ^ (s : ℕ)) * hgen s)
    -- (X) the eigenbasis of the tangent space
    {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Matrix ι κ K} {W : Matrix κ ι K}
    (hVW : V * W = 1) (hWV : W * V = 1) {lab : κ → Option (Fin h)} {θ : κ → K}
    (hεV : jac Sεx * V =
      V * Matrix.diagonal (EigenbasisFacts.eig ζx (fun s : Fin h ↦ p ^ (s : ℕ)) lab))
    (hπV : jac Sπx * V = V * Matrix.diagonal θ)
    (hcard : ∀ s : Fin h, (Finset.univ.filter fun k ↦ lab k = some s).card = d s)
    (hθ : ∀ k, lab k ≠ none → ‖θ k‖ = ‖π0‖)
    -- (X) the cotangent presentation of the kernel
    {𝒩 : Set (Matrix ι ι K)}
    (hK1 : ∀ ℓ : ι → K, (∀ z, ‖ℓ z‖ ≤ 1) → ∃ c : Fin h → K, (∀ s, ‖c s‖ ≤ 1) ∧
      ∃ (m : ℕ) (n : Fin m → Matrix ι ι K) (ℓs : Fin m → ι → K), (∀ j, n j ∈ 𝒩) ∧
        (∀ j z, ‖ℓs j z‖ ≤ 1) ∧ ℓ = ∑ s, c s • grad (hgen s) + ∑ j, ℓs j ᵥ* n j)
    (hK2 : ∀ n ∈ 𝒩, ∀ s : Fin h, ∃ B : Matrix ι ι K, (∀ i j, ‖B i j‖ ≤ 1) ∧
      n * CyclicBasis.proj (jac Sεx) ζx (p ^ h) (p ^ (s : ℕ)) =
        B * CyclicBasis.proj (jac Sεx) ζx (p ^ h) (p ^ (s : ℕ)) * jac Sπx)
    -- (X) the kernel point of the first prime
    {ξx : ι → K} (hξx : ∀ z, ‖ξx z‖ < 1) (hξxπ : ∀ i, eval ξx (Sπx i) = 0)
    (hξxε : ∀ i, eval ξx (iter Sεx (p ^ h - 1) i) = ξx i)
    (hxs : ∀ s : Fin h, 0 < d s → ‖eval ξx (hgen s)‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ)))
    (hξxp : ∀ i, eval ξx (Sp i) = 0)
    -- (X) the column of the eigenbasis
    (k : κ) (s : Fin h) (hk : lab k = some s) (hVk : ∀ z, ‖V z k‖ ≤ 1)
    (hgk : ‖∑ z, coeff (Finsupp.single z 1) (hgen s) * V z k‖ = 1)
    -- (P) the Poincaré function and its two-variable unit
    {P Vu : MvPowerSeries (ι ⊕ ι) K} (hPsym : swap P = P)
    (hP0 : ∀ a : ι →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0)
    (hVP : Vu * P ^ p =
      P.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sp y)))
    (hVu : ∀ e, ‖coeff e Vu‖ ≤ 1)
    -- (T) the tower of points
    {y : ℕ → ι → K} (hy : ∀ m z, ‖y m z‖ < 1) (hy0 : y 0 = 0)
    (hyS : ∀ m i, eval (y (m + 1)) (Sp i) = y m i)
    -- (N) the pairing of the two kernel points is not trivial
    (hN : eval (Sum.elim ξx (y 1)) Vu ≠ eval (Sum.elim (y 1) ξx) Vu)
    -- (Y) the endomorphisms of the conjugate prime
    {Sεy Sπy : ι → MvPowerSeries ι K} (hSεy0 : ∀ i, constantCoeff (Sεy i) = 0)
    (hSπy : ∀ i a, ‖coeff a (Sπy i)‖ ≤ 1) (hSπy0 : ∀ i, constantCoeff (Sπy i) = 0)
    (hπεy : ∀ i, (Sπy i).subst Sεy = (Sεy i).subst Sπy)
    (hpεy : ∀ i, (Sp i).subst Sεy = (Sεy i).subst Sp)
    (hpπy : ∀ i, (Sp i).subst Sπy = (Sπy i).subst Sp)
    {ζy : K} (hζy : IsPrimitiveRoot ζy (p ^ h - 1))
    -- (Y) the coordinates
    {Φ : Coord h dbar ⊕ τ' → MvPowerSeries ι K}
    {Ψ : ι → MvPowerSeries (Coord h dbar ⊕ τ') K}
    (hΦ : ∀ z a, ‖coeff a (Φ z)‖ ≤ 1) (hΦ0 : ∀ z, constantCoeff (Φ z) = 0)
    (hΨ : ∀ j a, ‖coeff a (Ψ j)‖ ≤ 1) (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0)
    (hΦΨ : ∀ z, (Φ z).subst Ψ = X z) (hΨΦ : ∀ j, (Ψ j).subst Φ = X j)
    (hJ : jac Φ * jac Ψ = 1)
    (hE : conj Φ Ψ Sεy =
      diag (Sum.elim (fun x : Coord h dbar ↦ ζy ^ p ^ (x.1 : ℕ)) fun _ ↦ 0))
    (hshiftΦ : ∀ x x' : Coord h dbar, (x'.1 : ℕ) = x.1 → (x'.2 : ℕ) = (x.2 : ℕ) + 1 →
      conj Φ Ψ Sπy (Sum.inl x) = X (Sum.inl x'))
    (hjrow : ∀ x x' : Coord h dbar, (x.2 : ℕ) + 1 = dbar x.1 → (x'.1 : ℕ) = x.1 →
      ‖(jac Φ * jac Sπy * jac Ψ) (Sum.inl x) (Sum.inl x')‖ ≤ ‖π0‖ ^ (dbar x.1 - (x'.2 : ℕ)))
    (hjrow0 : ∀ x x' : Coord h dbar, (x.2 : ℕ) + 1 = dbar x.1 → (x'.1 : ℕ) = x.1 →
      (x'.2 : ℕ) = 0 →
      ‖(jac Φ * jac Sπy * jac Ψ) (Sum.inl x) (Sum.inl x')‖ = ‖π0‖ ^ (dbar x.1 - (x'.2 : ℕ)))
    -- (Y) the kernel point `y 1` of the conjugate prime
    (hyπ : ∀ i, eval (y 1) (Sπy i) = 0)
    (hinr : ∀ w, eval (y 1) (Φ (Sum.inr w)) = 0)
    (hynorm : ∀ x : Coord h dbar, (x.2 : ℕ) = 0 → ‖eval (y 1) (Φ (Sum.inl x))‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar ram) (x.1 : ℕ) : ℚ) : ℝ)))
    (hyzero : ∀ x : Coord h dbar, (x.2 : ℕ) ≠ 0 → eval (y 1) (Φ (Sum.inl x)) = 0)
    -- (Y) the scales
    {t : ℕ → K} (ht : ∀ s < h, 0 < dbar s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar ram) s : ℚ) : ℝ)))
    -- (Y) the target
    {s₀ : Occ h dbar} {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → dbar (((s₀.1 : ℕ) + n) % h) = 0)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1) (hcjp : ‖cj * (p : K)‖ < 1)
    -- (Y) the adjoint comparison
    (hg : ∀ a, ‖coeff a ((PoincareDefect.hy P fun z ↦ V z k).subst Sεy -
      C (ζy ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * PoincareDefect.hy P fun z ↦ V z k)‖ ≤ 1)
    -- (D) the duality of the marks and the row of the column
    (hdual : ∀ r < h, d r + dbar r = ram) (hrow : (s : ℕ) = ((s₀.1 : ℕ) + dd) % h)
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
    -- the scales of the Lie variables
    {tL : ι → K} (htlam : ∀ x, ‖tL (emb x)‖ = ‖lam t π0 x‖)
    (hXt : ∀ i a, ‖coeff a (rescale tL (Xe i))‖ ≤ 1)
    {c' : K} (hc' : ‖c'‖ = ‖cj * (p : K)‖)
    -- the frame in the Lie variables
    {U : MvPowerSeries ι K} (hU : constantCoeff U ≠ 0) {Kp : MvPowerSeries (ι ⊕ ι) K}
    (hK : Kp * (rename Sum.inl U * rename Sum.inr U) =
      C (constantCoeff U) * U.subst fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ)))
    {Lg : ι → MvPowerSeries ι K} (hLg : ∀ j, Lg j * U = pderiv j U)
    (hPK : P.subst (Sum.elim (fun x ↦ rename Sum.inl (Xe x)) fun y ↦ rename Sum.inr (Xe y)) =
      Kp)
    -- the direction
    (j : ι) (hcol : ∀ i, V i k = jac Xe i j) :
    (∀ n : ℕ, ‖coeff (Finsupp.single (emb (top ((prevPerm : Equiv.Perm (Occ h dbar))^[n] s₀)))
        (p ^ (dd + ∑ i ∈ Finset.range n,
          gap ((prevPerm : Equiv.Perm (Occ h dbar))^[i] s₀))))
        (C c' * rescale tL (Lg j - C (constantCoeff (Lg j))))‖ = 1) ∧
      ∀ β : ι →₀ ℕ, ‖coeff β (C c' * rescale tL (Lg j - C (constantCoeff (Lg j))))‖ = 1 →
      ∃ n : ℕ, β = Finsupp.single (emb (top ((prevPerm : Equiv.Perm (Occ h dbar))^[n] s₀)))
        (p ^ (dd + ∑ i ∈ Finset.range n,
          gap ((prevPerm : Equiv.Perm (Occ h dbar))^[i] s₀))) := by
  have hV : (fun z ↦ V z k) = fun i ↦ jac Xe i j := funext hcol
  have hζn : ‖ζy‖ = 1 := DefectWeight.norm_eq_one_of_isPrimitiveRoot hζy
    (Nat.sub_pos_of_lt (Nat.one_lt_pow hh.ne' hp.out.one_lt)).ne'
  rw [LogDerivativeLink.scaled_logDerivative_eq hU hK hLg hXe0 hPK tL c' j, ← hV]
  obtain ⟨Eg, hEg0, hEg1, hEgfe, hnorm, hout⟩ := norm_coeff_all_variables_eq
    (lam_ne_zero hp.out.two_le hπ ht) hSp0 hSεy0 hΦ0 hΨ0 hΨΦ hζn hE hXe0 hXp hemb hev1 hev0 hXε
    hm hlinM htlam hXt hg hc' hcjp
  obtain ⟨-, -, -, hchain⟩ := UnitCouplingOfPoincare.isLeastDegUnit_of_poincare hh hram hpK
    hϖ hπ hSp hSp0 hSplin hSεx hSεx0 hSπx hSπx0 hεqx hπεx hpεx hpπx hζx hgen1 hgen0 hhom hVW
    hWV hεV hπV hcard hθ hK1 hK2 hξx hξxπ hξxε hxs hξxp k s hk hVk hgk hPsym hP0 hVP hVu hy
    hy0 hyS hN hSεy0 hSπy hSπy0 hπεy hpεy hpπy hζy hΦ hΦ0 hΨ hΨ0 hΦΨ hΨΦ hJ hE hshiftΦ hjrow
    hjrow0 hyπ hinr hynorm hyzero ht hdd hfree hcj hcjp hg hEg0 hEg1 hEgfe hdual hrow
  have hclass := eq_single_of_norm_coeff_eq_one_of_poincare hh hram hpK
    hϖ hπ hSp hSp0 hSplin hSεx hSεx0 hSπx hSπx0 hεqx hπεx hpεx hpπx hζx hgen1 hgen0 hhom hVW
    hWV hεV hπV hcard hθ hK1 hK2 hξx hξxπ hξxε hxs hξxp k s hk hVk hgk hPsym hP0 hVP hVu hy
    hy0 hyS hN hSεy0 hSπy hSπy0 hπεy hpεy hpπy hζy hΦ hΦ0 hΨ hΨ0 hΦΨ hΨΦ hJ hE hshiftΦ hjrow
    hjrow0 hyπ hinr hynorm hyzero ht hdd hfree hcj hcjp hg hEg0 hEg1 hEgfe hdual hrow
  refine ⟨fun n ↦ ?_, fun β hβ ↦ ?_⟩
  · rw [← Finsupp.mapDomain_single, hnorm]
    exact hchain n
  · rcases LieVariableBridge.exists_eq_mapDomain_or_exists_notMem_range hemb β with
      ⟨b, rfl⟩ | ⟨i, hi, hβi⟩
    · rw [hnorm] at hβ
      obtain ⟨n, rfl⟩ := hclass b hβ
      exact ⟨n, Finsupp.mapDomain_single⟩
    · exact absurd hβ (hout β i hi hβi).ne


/-- **The pure powers of the logarithmic derivative of a cubical frame.** Under the hypotheses
of `Tate.LogDerivativeUnitOfCube.isLeastDegUnit_logDerivative_of_cubicalFrame`, the series
`Nj = c' · (Lg j − Lg j (0))(tL · Z)` has, for every `n`, a coefficient of norm one at the pure
power `Z_(emb (prev^n s₀, 0)) ^ p ^ (dd + gap s₀ + ⋯ + gap (prev^(n-1) s₀))`, where `prev` is
the previous occupied row of the conjugate prime and `gap` the distance to it, and every
exponent at which the coefficient of `Nj` has norm one is one of these pure powers (no
restriction on the degree). -/
theorem isPurePower_logDerivative_of_cubicalFrame {p h ram : ℕ} {d dbar : ℕ → ℕ} {K : Type*}
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [hp : Fact p.Prime]
    (hh : 0 < h) (hram : 0 < ram) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K))
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    {ι τ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ'] [DecidableEq τ']
    -- the cubical frame over the unit ball
    {R : Subring K} (hR : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    {θ : MvPowerSeries ι K} {Xe : ι → MvPowerSeries ι K} (H : Cubical.CubicalFrame R θ Xe)
    -- the multiplication by `p`, common to both primes
    {Sp : ι → MvPowerSeries ι K}
    (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1) (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hSplin : ∀ i j, coeff (Finsupp.single j 1) (Sp i) = if j = i then (p : K) else 0)
    -- (X) the endomorphisms of the first prime
    {Sεx Sπx : ι → MvPowerSeries ι K}
    (hSεx : ∀ i a, ‖coeff a (Sεx i)‖ ≤ 1) (hSεx0 : ∀ i, constantCoeff (Sεx i) = 0)
    (hSπx : ∀ i a, ‖coeff a (Sπx i)‖ ≤ 1) (hSπx0 : ∀ i, constantCoeff (Sπx i) = 0)
    (hεqx : iter Sεx (p ^ h) = Sεx)
    (hπεx : ∀ i, (Sπx i).subst Sεx = (Sεx i).subst Sπx)
    (hpεx : ∀ i, (Sp i).subst Sεx = (Sεx i).subst Sp)
    (hpπx : ∀ i, (Sp i).subst Sπx = (Sπx i).subst Sp)
    {ζx : K} (hζx : IsPrimitiveRoot ζx (p ^ h - 1))
    -- (X) the generators, homogeneous for the limit endomorphism
    {hgen : Fin h → MvPowerSeries ι K} (hgen1 : ∀ s a, ‖coeff a (hgen s)‖ ≤ 1)
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0)
    (hhom : ∀ s : Fin h, (hgen s).subst Sεx = C (ζx ^ p ^ (s : ℕ)) * hgen s)
    -- (X) the eigenbasis of the tangent space
    {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Matrix ι κ K} {W : Matrix κ ι K}
    (hVW : V * W = 1) (hWV : W * V = 1) {lab : κ → Option (Fin h)} {ϑ : κ → K}
    (hεV : jac Sεx * V =
      V * Matrix.diagonal (EigenbasisFacts.eig ζx (fun s : Fin h ↦ p ^ (s : ℕ)) lab))
    (hπV : jac Sπx * V = V * Matrix.diagonal ϑ)
    (hcard : ∀ s : Fin h, (Finset.univ.filter fun k ↦ lab k = some s).card = d s)
    (hθ : ∀ k, lab k ≠ none → ‖ϑ k‖ = ‖π0‖)
    -- (X) the cotangent presentation of the kernel
    {𝒩 : Set (Matrix ι ι K)}
    (hK1 : ∀ ℓ : ι → K, (∀ z, ‖ℓ z‖ ≤ 1) → ∃ c : Fin h → K, (∀ s, ‖c s‖ ≤ 1) ∧
      ∃ (m : ℕ) (n : Fin m → Matrix ι ι K) (ℓs : Fin m → ι → K), (∀ j, n j ∈ 𝒩) ∧
        (∀ j z, ‖ℓs j z‖ ≤ 1) ∧ ℓ = ∑ s, c s • grad (hgen s) + ∑ j, ℓs j ᵥ* n j)
    (hK2 : ∀ n ∈ 𝒩, ∀ s : Fin h, ∃ B : Matrix ι ι K, (∀ i j, ‖B i j‖ ≤ 1) ∧
      n * CyclicBasis.proj (jac Sεx) ζx (p ^ h) (p ^ (s : ℕ)) =
        B * CyclicBasis.proj (jac Sεx) ζx (p ^ h) (p ^ (s : ℕ)) * jac Sπx)
    -- (X) the kernel point of the first prime
    {ξx : ι → K} (hξx : ∀ z, ‖ξx z‖ < 1) (hξxπ : ∀ i, eval ξx (Sπx i) = 0)
    (hξxε : ∀ i, eval ξx (iter Sεx (p ^ h - 1) i) = ξx i)
    (hxs : ∀ s : Fin h, 0 < d s → ‖eval ξx (hgen s)‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ)))
    (hξxp : ∀ i, eval ξx (Sp i) = 0)
    -- (X) the column of the eigenbasis
    (k : κ) (s : Fin h) (hk : lab k = some s) (hVk : ∀ z, ‖V z k‖ ≤ 1)
    (hgk : ‖∑ z, coeff (Finsupp.single z 1) (hgen s) * V z k‖ = 1)
    -- (T) the tower of points
    {y : ℕ → ι → K} (hy : ∀ m z, ‖y m z‖ < 1) (hy0 : y 0 = 0)
    (hyS : ∀ m i, eval (y (m + 1)) (Sp i) = y m i)
    -- (N) the pairing of the two kernel points is not trivial, for every Poincaré series
    (hN : ∀ P Vu : MvPowerSeries (ι ⊕ ι) K, IsPoincare p θ Xe Sp P Vu →
      eval (Sum.elim ξx (y 1)) Vu ≠ eval (Sum.elim (y 1) ξx) Vu)
    -- (Y) the endomorphisms of the conjugate prime
    {Sεy Sπy : ι → MvPowerSeries ι K} (hSεy0 : ∀ i, constantCoeff (Sεy i) = 0)
    (hSπy : ∀ i a, ‖coeff a (Sπy i)‖ ≤ 1) (hSπy0 : ∀ i, constantCoeff (Sπy i) = 0)
    (hπεy : ∀ i, (Sπy i).subst Sεy = (Sεy i).subst Sπy)
    (hpεy : ∀ i, (Sp i).subst Sεy = (Sεy i).subst Sp)
    (hpπy : ∀ i, (Sp i).subst Sπy = (Sπy i).subst Sp)
    {ζy : K} (hζy : IsPrimitiveRoot ζy (p ^ h - 1))
    -- (Y) the coordinates
    {Φ : Coord h dbar ⊕ τ' → MvPowerSeries ι K}
    {Ψ : ι → MvPowerSeries (Coord h dbar ⊕ τ') K}
    (hΦ : ∀ z a, ‖coeff a (Φ z)‖ ≤ 1) (hΦ0 : ∀ z, constantCoeff (Φ z) = 0)
    (hΨ : ∀ j a, ‖coeff a (Ψ j)‖ ≤ 1) (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0)
    (hΦΨ : ∀ z, (Φ z).subst Ψ = X z) (hΨΦ : ∀ j, (Ψ j).subst Φ = X j)
    (hJ : jac Φ * jac Ψ = 1)
    (hE : conj Φ Ψ Sεy =
      diag (Sum.elim (fun x : Coord h dbar ↦ ζy ^ p ^ (x.1 : ℕ)) fun _ ↦ 0))
    (hshiftΦ : ∀ x x' : Coord h dbar, (x'.1 : ℕ) = x.1 → (x'.2 : ℕ) = (x.2 : ℕ) + 1 →
      conj Φ Ψ Sπy (Sum.inl x) = X (Sum.inl x'))
    (hjrow : ∀ x x' : Coord h dbar, (x.2 : ℕ) + 1 = dbar x.1 → (x'.1 : ℕ) = x.1 →
      ‖(jac Φ * jac Sπy * jac Ψ) (Sum.inl x) (Sum.inl x')‖ ≤ ‖π0‖ ^ (dbar x.1 - (x'.2 : ℕ)))
    (hjrow0 : ∀ x x' : Coord h dbar, (x.2 : ℕ) + 1 = dbar x.1 → (x'.1 : ℕ) = x.1 →
      (x'.2 : ℕ) = 0 →
      ‖(jac Φ * jac Sπy * jac Ψ) (Sum.inl x) (Sum.inl x')‖ = ‖π0‖ ^ (dbar x.1 - (x'.2 : ℕ)))
    -- (Y) the kernel point `y 1` of the conjugate prime
    (hyπ : ∀ i, eval (y 1) (Sπy i) = 0)
    (hinr : ∀ w, eval (y 1) (Φ (Sum.inr w)) = 0)
    (hynorm : ∀ x : Coord h dbar, (x.2 : ℕ) = 0 → ‖eval (y 1) (Φ (Sum.inl x))‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar ram) (x.1 : ℕ) : ℚ) : ℝ)))
    (hyzero : ∀ x : Coord h dbar, (x.2 : ℕ) ≠ 0 → eval (y 1) (Φ (Sum.inl x)) = 0)
    -- (Y) the scales
    {t : ℕ → K} (ht : ∀ s < h, 0 < dbar s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar ram) s : ℚ) : ℝ)))
    -- (Y) the target
    {s₀ : Occ h dbar} {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → dbar (((s₀.1 : ℕ) + n) % h) = 0)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1) (hcjp : ‖cj * (p : K)‖ < 1)
    -- (Y) the adjoint comparison, for every Poincaré series
    (hg : ∀ P Vu : MvPowerSeries (ι ⊕ ι) K, IsPoincare p θ Xe Sp P Vu →
      ∀ a, ‖coeff a ((PoincareDefect.hy P fun z ↦ V z k).subst Sεy -
        C (ζy ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * PoincareDefect.hy P fun z ↦ V z k)‖ ≤ 1)
    -- (D) the duality of the marks and the row of the column
    (hdual : ∀ r < h, d r + dbar r = ram) (hrow : (s : ℕ) = ((s₀.1 : ℕ) + dd) % h)
    -- the exponential of the chart
    (hXp : ∀ i, (Sp i).subst Xe = rescale (fun _ : ι ↦ (p : K)) (Xe i))
    {emb : Coord h dbar → ι} (hemb : Function.Injective emb) {ev : ι → K}
    (hev1 : ∀ x, ev (emb x) = ζy ^ p ^ (x.1 : ℕ))
    (hev0 : ∀ i, i ∉ Set.range emb → ev i = 0)
    (hXε : ∀ i, (Sεy i).subst Xe = rescale ev (Xe i))
    -- the linear parts of the marked coordinates
    {m : Coord h dbar → K} (hm : ∀ x, ‖m x‖ = 1)
    (hlinM : ∀ x i, coeff (Finsupp.single i 1) ((Φ (Sum.inl x)).subst Xe) =
      if i = emb x then m x else 0)
    -- the scales of the Lie variables
    {tL : ι → K} (htlam : ∀ x, ‖tL (emb x)‖ = ‖lam t π0 x‖)
    (hXt : ∀ i a, ‖coeff a (rescale tL (Xe i))‖ ≤ 1)
    {c' : K} (hc' : ‖c'‖ = ‖cj * (p : K)‖)
    -- the logarithmic derivatives of the frame
    {Lg : ι → MvPowerSeries ι K} (hLg : ∀ j, Lg j * θ = pderiv j θ)
    -- the direction
    (j : ι) (hcol : ∀ i, V i k = jac Xe i j) :
    (∀ n : ℕ, ‖coeff (Finsupp.single (emb (top ((prevPerm : Equiv.Perm (Occ h dbar))^[n] s₀)))
        (p ^ (dd + ∑ i ∈ Finset.range n,
          gap ((prevPerm : Equiv.Perm (Occ h dbar))^[i] s₀))))
        (C c' * rescale tL (Lg j - C (constantCoeff (Lg j))))‖ = 1) ∧
      ∀ β : ι →₀ ℕ, ‖coeff β (C c' * rescale tL (Lg j - C (constantCoeff (Lg j))))‖ = 1 →
      ∃ n : ℕ, β = Finsupp.single (emb (top ((prevPerm : Equiv.Perm (Occ h dbar))^[n] s₀)))
        (p ^ (dd + ∑ i ∈ Finset.range n,
          gap ((prevPerm : Equiv.Perm (Occ h dbar))^[i] s₀))) := by
  have hSpX : ∀ τ, (Xe τ).subst (fun τ' ↦ (p : K) • (X τ' : MvPowerSeries ι K)) =
      (Sp τ).subst Xe := fun τ ↦ by
    rw [hXp τ, rescale_eq_subst]
    rfl
  obtain ⟨P, Vu, h1, h2, h3, h4, h5⟩ := H.exists_poincareSeries p Sp hSp0 hSpX
  have hVu : ∀ e, ‖coeff e Vu‖ ≤ 1 := fun e ↦ (hR _).1 (h5 e)
  have hPoin : IsPoincare p θ Xe Sp P Vu := ⟨h1, h2, h3, h4, hVu⟩
  have hPsym : swap P = P := by rw [swap_eq_rename, h2]
  have hU : constantCoeff θ ≠ 0 := by
    rw [H.theta_one]
    exact one_ne_zero
  have hK : P.subst (Sum.elim (fun x ↦ rename Sum.inl (Xe x)) fun y ↦ rename Sum.inr (Xe y)) *
      (rename Sum.inl θ * rename Sum.inr θ) =
      C (constantCoeff θ) * θ.subst fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ)) := by
    rw [H.theta_one, map_one, one_mul]
    exact h1
  exact isPurePower_logDerivative hh hram hpK hϖ hπ hSp hSp0 hSplin hSεx
    hSεx0 hSπx hSπx0 hεqx hπεx hpεx hpπx hζx hgen1 hgen0 hhom hVW hWV hεV hπV hcard hθ hK1 hK2
    hξx hξxπ hξxε hxs hξxp k s hk hVk hgk hPsym h3 h4 hVu hy hy0 hyS (hN P Vu hPoin) hSεy0 hSπy
    hSπy0 hπεy hpεy hpπy hζy hΦ hΦ0 hΨ hΨ0 hΦΨ hΨΦ hJ hE hshiftΦ hjrow hjrow0 hyπ hinr hynorm
    hyzero ht hdd hfree hcj hcjp (hg P Vu hPoin) hdual hrow H.x_zero hXp hemb hev1 hev0 hXε hm
    hlinM htlam hXt hc' hU hK hLg rfl j hcol

end Main

end Tate.LogDerivativeChain
