import New.Derivatives.Vacuum.EtaleMatchedPoint
import New.Derivatives.Vacuum.GeneralThetaModel
import New.Derivatives.Vacuum.MarkedCMSection
import New.Derivatives.Vacuum.MarkedComparisonGerms
import New.Derivatives.Vacuum.RankOneThetaUpper

/-!
# Stage-direct proof of `ERH.ThetaModel.upper` and `ERH.ThetaModel.level` upper inclusion for general `k`

Constructs the all-rank Field 2 (`ERH.ThetaModel.upper`) factorization AND the exact 12-copy (and
arbitrary-`t`-copy) Field 3 (`ERH.ThetaModel.level`) upper inclusion directly on the stage physical
CM abelian scheme `A / Spec (embValRing p)` for EVERY totally real field `k` — with **ZERO
`ERH.HostTheta P` (bypassing T5.j)** and **WITHOUT requiring `¬ p ∣ M`** (so it applies uniformly
both to good unramified primes in `upper` AND to split level primes `p ∈ {p₀, p₁}` dividing
`M = p₀ * p₁` in `level`, covering all `2 ^ [k : ℚ]` mixed Case A / Case B profiles simultaneously).

## Mathematical ingredients

1. **Formal inversion & square root over arbitrary commutative rings (`Section 1`):**
   * `New.StageThetaUpper.exists_formalInverse_of_isUnit_linearPart`: any tuple `G : X → R[[X]]`
     with `G(0) = 0` and invertible linear Jacobian over a commutative ring `R` has a two-sided
     formal inverse `F : X → R[[X]]`.
   * `New.StageThetaUpper.exists_sq_eq_of_constantCoeff_eq_one`: if `IsUnit (2 : R)` and
     `constantCoeff U = 1`, then `U` has a unique square root `V ∈ R[[X]]` with `constantCoeff V = 1`.
   * On any `MatchedFormalPoint M` with invertible linear Jacobian over `ℂ_[p]`:
     - formal multiplication `[k]_law` by any `k : ℕ` with `p.Coprime k` is formally invertible over
       `valRingCp p`, so rescaling by `(k : ℂ_[p])⁻¹` preserves `range (coordinatePullback M.param)`;
     - for any affine étale chart `(V, z)` at `0` (`EtaleMatchedPoint.chartParam`), every integral
       CM endomorphism `b : 𝓞 E` induces `endLaw b : X → (valRingCp p)[[X]]`, so rescaling by
       `ιₚ (Φ x.1 b)` preserves `range (coordinatePullback M.param)`.
2. **Norm-similitude frame pullback law (`Section 2`):**
   For any `δ : 𝓞 E` with `δ * star δ = (M : 𝓞 E)` (`M ≠ 0`), `p ≠ 2`, `p.Coprime q`,
   `L.picClass.ParallelogramLaw`, and Rosati adjointness `L.picClass.pairing x (star δ • y) =
   L.picClass.pairing (δ • x) y`, we prove `2 • (L.pull (star δ • 𝟙 A)).picClass = (2 * M) • L.picClass`
   over the local base `Spec (embValRing p)`, apply `MatchedFormalPoint.ratio_unitMem` to the
   squared pullback vs `(2 * M)`-th power, and take the unique square root in `(valRingCp p)[[X]]`
   to obtain `rescale (Φ (star δ)) f = f ^ M * (seriesToCp u_δ).subst M.param`.
3. **Stage-direct Field 2 (`upper`) & Field 3 (`level`) upper inclusion (`Section 3`):**
   * `New.StageThetaUpper.exists_stage_upper_rankOne` & `exists_stage_upper_allRank`: proves full
     all-rank `ERH.ThetaModel.upper` directly from the stage cleared theta chart (at any `q` with
     `p.Coprime q`, e.g. `q = 2` since `2 ∣ P.q₁ s` forces `p ≠ 2`), WITHOUT `¬ p ∣ M`.
   * `New.StageThetaUpper.span_jetTrunc_modDatum_le_of_stageClearedChart`: feeds the same
     `p ∣ M`-tolerant factorization at `δ = β`, `M = p₀ * p₁` into
     `New.Space.span_jetTrunc_modDatum_le_smul_jetFrameLattice`, proving the exact 12-copy (and
     arbitrary-`t`-copy) upper inclusion of `ERH.ThetaModel.level` in ALL mixed cases.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField ComplexConjugate MvPowerSeries
open New New.Space New.Variety New.MarkedFrame
open scoped MonoidalCategory

namespace New.StageThetaUpper

/-! ### Section 1: Formal inversion, formal square root, and formal group endomorphisms -/

section FormalInverse

variable {X R : Type*} [CommRing R] [Fintype X] [DecidableEq X]

private lemma coeff_finsuppProd_eq_of_lt {a b : X → MvPowerSeries X R}
    (ha0 : ∀ i, constantCoeff (a i) = 0) (hb0 : ∀ i, constantCoeff (b i) = 0)
    {d : ℕ} (hab : ∀ i (β : X →₀ ℕ), β.degree < d → coeff β (a i) = coeff β (b i)) :
    ∀ (e : X →₀ ℕ), 2 ≤ e.degree → ∀ (α : X →₀ ℕ), α.degree ≤ d →
      coeff α (e.prod fun i k ↦ (a i) ^ k) = coeff α (e.prod fun i k ↦ (b i) ^ k) := by
  have h_van (c : X → MvPowerSeries X R) (hc0 : ∀ i, constantCoeff (c i) = 0) :
      ∀ (e : X →₀ ℕ) (γ : X →₀ ℕ), γ.degree < e.degree →
        coeff γ (e.prod fun i k ↦ (c i) ^ k) = 0 := by
    intro e
    induction e using Finsupp.induction_linear with
    | zero => intro γ hγ; simp at hγ
    | single i k =>
      induction k with
      | zero => intro γ hγ; simp at hγ
      | succ k ih =>
        intro γ hγ
        rw [Finsupp.prod_single_index (by simp), pow_succ, coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hsum : x.1.degree + x.2.degree = γ.degree := by
          rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
        by_cases hx2 : x.2 = 0
        · rw [hx2, coeff_zero_eq_constantCoeff_apply, hc0 i, mul_zero]
        · have hx2_pos : 0 < x.2.degree := by
            obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 hx2
            have hle : x.2 t ≤ x.2.degree := by
              rw [Finsupp.degree_eq_sum]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
            have ht' : x.2 t ≠ 0 := by simpa using ht
            omega
          have hdeg_s : (Finsupp.single i (k + 1)).degree = k + 1 := Finsupp.degree_single i (k + 1)
          have hdeg_k : (Finsupp.single i k).degree = k := Finsupp.degree_single i k
          have h1 := ih x.1 (by omega)
          rw [Finsupp.prod_single_index (by simp)] at h1
          rw [h1, zero_mul]
    | add e₁ e₂ ih₁ ih₂ =>
      intro γ hγ
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum : x.1.degree + x.2.degree = γ.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      rw [map_add] at hγ
      by_cases h1 : x.1.degree < e₁.degree
      · rw [ih₁ x.1 h1, zero_mul]
      · rw [ih₂ x.2 (by omega), mul_zero]
  -- Now prove equality for `1 ≤ e.degree` by strong induction on `e.degree`, using `h_van`.
  suffices h_ge1 : ∀ (m : ℕ) (e : X →₀ ℕ), e.degree = m → 1 ≤ m →
      ∀ (α : X →₀ ℕ), (m = 1 → α.degree < d) → α.degree ≤ d →
        coeff α (e.prod fun i k ↦ (a i) ^ k) = coeff α (e.prod fun i k ↦ (b i) ^ k) by
    intro e he α hα
    exact h_ge1 e.degree e rfl (by omega) α (fun h1 ↦ by omega) hα
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro e hem hm1 α h1 hα
    obtain ⟨j, hj⟩ : ∃ j : X, 1 ≤ e j := by
      by_contra hall
      push Not at hall
      have he0 : e = 0 := by ext j; have := hall j; simp; omega
      rw [he0, map_zero] at hem
      omega
    let e' : X →₀ ℕ := e - Finsupp.single j 1
    have he_eq : e = e' + Finsupp.single j 1 := by
      ext t
      by_cases ht : t = j
      · subst ht; simp [e', Nat.sub_add_cancel hj]
      · simp [e', ht]
    have hmul (c : X → MvPowerSeries X R) :
        e.prod (fun i k ↦ (c i) ^ k) = e'.prod (fun i k ↦ (c i) ^ k) * c j := by
      rw [he_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      simp [Finsupp.prod_single_index]
    rw [hmul a, hmul b]
    by_cases he'0 : e' = 0
    · have hm_eq : m = 1 := by
        rw [← hem, he_eq, he'0, zero_add, Finsupp.degree_single]
      rw [he'0, Finsupp.prod_zero_index, Finsupp.prod_zero_index, one_mul, one_mul]
      exact hab j α (h1 hm_eq)
    · have he'_deg : e'.degree + 1 = m := by
        have := congrArg Finsupp.degree he_eq
        rw [map_add, Finsupp.degree_single] at this
        omega
      have he'_pos : 1 ≤ e'.degree := by
        obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 he'0
        have hle : e' t ≤ e'.degree := Finsupp.le_degree t e'
        have ht' : e' t ≠ 0 := by simpa using ht
        omega
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hsum : x.1.degree + x.2.degree = α.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      by_cases hx2 : x.2 = 0
      · rw [hx2, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
          ha0 j, hb0 j, mul_zero, mul_zero]
      · have hx2_pos : 0 < x.2.degree := by
          obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 hx2
          have hle : x.2 t ≤ x.2.degree := Finsupp.le_degree t x.2
          have ht' : x.2 t ≠ 0 := by simpa using ht
          omega
        by_cases hx1 : x.1.degree < e'.degree
        · rw [h_van a ha0 e' x.1 hx1, h_van b hb0 e' x.1 hx1, zero_mul, zero_mul]
        · rw [ih e'.degree (by omega) e' rfl he'_pos x.1 (fun _ ↦ by omega) (by omega),
            hab j x.2 (by omega)]

private lemma coeff_subst_eq_of_coeff_lt_eq {F : MvPowerSeries X R}
    (hF : ∀ α : X →₀ ℕ, α.degree ≤ 1 → coeff α F = 0)
    {a b : X → MvPowerSeries X R}
    (ha0 : ∀ i, constantCoeff (a i) = 0) (hb0 : ∀ i, constantCoeff (b i) = 0)
    {d : ℕ} (hab : ∀ i (β : X →₀ ℕ), β.degree < d → coeff β (a i) = coeff β (b i))
    {α : X →₀ ℕ} (hα : α.degree ≤ d) :
    coeff α (F.subst a) = coeff α (F.subst b) := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have hb : HasSubst b := hasSubst_of_constantCoeff_zero hb0
  rw [coeff_subst ha, coeff_subst hb]
  refine finsum_congr fun e ↦ ?_
  by_cases he : e.degree ≤ 1
  · rw [hF e he, zero_smul, zero_smul]
  · rw [coeff_finsuppProd_eq_of_lt ha0 hb0 hab e (by omega) α hα]

private def invApprox (H : X → MvPowerSeries X R) : ℕ → X → MvPowerSeries X R
  | 0, i => MvPowerSeries.X i
  | n + 1, i => MvPowerSeries.X i - (H i).subst (invApprox H n)

omit [DecidableEq X] in
private lemma constantCoeff_invApprox {H : X → MvPowerSeries X R}
    (hH : ∀ i (α : X →₀ ℕ), α.degree ≤ 1 → coeff α (H i) = 0) :
    ∀ n i, constantCoeff (invApprox H n i) = 0
  | 0, i => constantCoeff_X i
  | n + 1, i => by
    rw [invApprox, map_sub, constantCoeff_X, zero_sub, neg_eq_zero]
    have hih := constantCoeff_invApprox hH n
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hih) hih
      (by simpa [coeff_zero_eq_constantCoeff] using hH i 0 (by simp))

private lemma coeff_invApprox_succ {H : X → MvPowerSeries X R}
    (hH : ∀ i (α : X →₀ ℕ), α.degree ≤ 1 → coeff α (H i) = 0)
    (n : ℕ) (i : X) {α : X →₀ ℕ} (hα : α.degree ≤ n + 1) :
    coeff α (invApprox H (n + 1) i) = coeff α (invApprox H n i) := by
  induction n generalizing i α with
  | zero =>
    rw [invApprox, invApprox, map_sub]
    have h0 : coeff α ((H i).subst (invApprox H 0)) = 0 := by
      have heq : (H i).subst (invApprox H 0) = H i := congrFun MvPowerSeries.subst_self (H i)
      rw [heq]; exact hH i α hα
    rw [h0, sub_zero]
  | succ n ih =>
    rw [invApprox, invApprox, map_sub, map_sub]
    congr 1
    exact coeff_subst_eq_of_coeff_lt_eq (hH i)
      (constantCoeff_invApprox hH (n + 1)) (constantCoeff_invApprox hH n)
      (fun j β hβ ↦ ih j (by omega)) hα

private def invSeries (H : X → MvPowerSeries X R) (i : X) : MvPowerSeries X R :=
  fun α ↦ coeff α (invApprox H α.degree i)

private lemma coeff_invSeries_eq_approx {H : X → MvPowerSeries X R}
    (hH : ∀ i (α : X →₀ ℕ), α.degree ≤ 1 → coeff α (H i) = 0)
    {n : ℕ} {α : X →₀ ℕ} (hα : α.degree ≤ n + 1) (i : X) :
    coeff α (invSeries H i) = coeff α (invApprox H n i) := by
  have h_eq : ∀ m, α.degree ≤ m →
      coeff α (invApprox H m i) = coeff α (invApprox H α.degree i) := by
    intro m hm
    induction hm with
    | refl => rfl
    | @step k hk ih =>
      have hk' : α.degree ≤ k := hk
      rw [coeff_invApprox_succ hH k i (by omega), ih]
  change coeff α (invApprox H α.degree i) = coeff α (invApprox H n i)
  by_cases hle : α.degree ≤ n
  · exact (h_eq n hle).symm
  · have heq : α.degree = n + 1 := by omega
    rw [heq]
    exact coeff_invApprox_succ hH n i (by omega)

private lemma constantCoeff_invSeries {H : X → MvPowerSeries X R}
    (hH : ∀ i (α : X →₀ ℕ), α.degree ≤ 1 → coeff α (H i) = 0) (i : X) :
    constantCoeff (invSeries H i) = 0 := by
  change coeff 0 (invSeries H i) = 0
  rw [coeff_invSeries_eq_approx hH (n := 0) (by simp)]
  exact constantCoeff_invApprox hH 0 i

private lemma coeff_le_one_invSeries {H : X → MvPowerSeries X R}
    (hH : ∀ i (α : X →₀ ℕ), α.degree ≤ 1 → coeff α (H i) = 0)
    (i : X) {α : X →₀ ℕ} (hα : α.degree ≤ 1) :
    coeff α (invSeries H i) = coeff α (MvPowerSeries.X i) := by
  rw [coeff_invSeries_eq_approx hH (n := 0) hα]
  rfl

private lemma subst_invSeries {H : X → MvPowerSeries X R}
    (hH : ∀ i (α : X →₀ ℕ), α.degree ≤ 1 → coeff α (H i) = 0) (i : X) :
    (MvPowerSeries.X i + H i).subst (invSeries H) = MvPowerSeries.X i := by
  have hF0 := constantCoeff_invSeries hH
  have hF : HasSubst (invSeries H) := hasSubst_of_constantCoeff_zero hF0
  rw [subst_add hF, subst_X hF]
  ext α
  rw [map_add]
  have h1 := coeff_subst_eq_of_coeff_lt_eq (hH i) hF0
    (constantCoeff_invApprox hH α.degree)
    (fun j β hβ ↦ coeff_invSeries_eq_approx hH (n := α.degree) (by omega) j) (d := α.degree) le_rfl
  rw [h1]
  have h2 := coeff_invSeries_eq_approx hH (n := α.degree + 1) (α := α) (by omega) i
  rw [h2, invApprox, map_sub]
  ring

private lemma invSeries_subst {H : X → MvPowerSeries X R}
    (hH : ∀ i (α : X →₀ ℕ), α.degree ≤ 1 → coeff α (H i) = 0) (i : X) :
    (invSeries H i).subst (fun j ↦ MvPowerSeries.X j + H j) = MvPowerSeries.X i := by
  let H' : X → MvPowerSeries X R := fun j ↦ invSeries H j - MvPowerSeries.X j
  have hH' (j : X) (α : X →₀ ℕ) (hα : α.degree ≤ 1) : coeff α (H' j) = 0 := by
    simp [H', coeff_le_one_invSeries hH j hα]
  let F₂ := invSeries H'
  have hF₁0 := constantCoeff_invSeries hH
  have hF₂0 := constantCoeff_invSeries hH'
  have hG0 (j : X) : constantCoeff (MvPowerSeries.X j + H j) = 0 := by
    rw [map_add, constantCoeff_X, zero_add, ← coeff_zero_eq_constantCoeff]
    exact hH j 0 (by simp)
  have h_right2 (j : X) : (invSeries H j).subst F₂ = MvPowerSeries.X j := by
    have h1 := subst_invSeries hH' j
    simpa [H', add_sub_cancel] using h1
  have h_eq : F₂ = fun j ↦ MvPowerSeries.X j + H j := by
    funext j
    have h1 : ((MvPowerSeries.X j + H j).subst (invSeries H)).subst F₂ =
        (MvPowerSeries.X j + H j).subst (fun k ↦ (invSeries H k).subst F₂) :=
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hF₁0)
        (hasSubst_of_constantCoeff_zero hF₂0) _
    rw [subst_invSeries hH j, subst_X (hasSubst_of_constantCoeff_zero hF₂0)] at h1
    simp_rw [h_right2] at h1
    exact h1.trans (congrFun MvPowerSeries.subst_self _)
  rw [← h_eq]
  exact h_right2 i

/-- **Multivariate formal inverse function theorem over any commutative ring `R`:**
any centered tuple `G : X → R[[X]]` with invertible linear Jacobian determinant has a two-sided
formal inverse `F : X → R[[X]]` with `F(0) = 0`. -/
theorem exists_formalInverse_of_isUnit_linearPart (G : X → MvPowerSeries X R)
    (hG0 : ∀ i, constantCoeff (G i) = 0)
    (hJ : IsUnit (Matrix.of fun i j : X ↦ coeff (Finsupp.single j 1) (G i)).det) :
    ∃ F : X → MvPowerSeries X R,
      (∀ i, constantCoeff (F i) = 0) ∧
      (∀ i, (G i).subst F = MvPowerSeries.X i) ∧
      (∀ i, (F i).subst G = MvPowerSeries.X i) := by
  let J : Matrix X X R := Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (G i)
  let Jinv : Matrix X X R := J⁻¹
  have hmulL : Jinv * J = 1 := Matrix.nonsing_inv_mul J hJ
  have hmulR : J * Jinv = 1 := Matrix.mul_nonsing_inv J hJ
  let Lin (M : Matrix X X R) (i : X) : MvPowerSeries X R :=
    ∑ j : X, C (M i j) * MvPowerSeries.X j
  have hLin0 (M : Matrix X X R) (i : X) : constantCoeff (Lin M i) = 0 := by
    simp [Lin]
  have hLin_subst (M : Matrix X X R) {a : X → MvPowerSeries X R} (ha : HasSubst a) (i : X) :
      (Lin M i).subst a = ∑ j : X, C (M i j) * a j := by
    simp only [Lin, ← coe_substAlgHom ha, map_sum, map_mul, coe_substAlgHom, subst_C, subst_X ha]
  let G₁ : X → MvPowerSeries X R := fun i ↦ (Lin Jinv i).subst G
  have hG₁_eq (i : X) : G₁ i = ∑ j : X, C (Jinv i j) * G j :=
    hLin_subst Jinv (hasSubst_of_constantCoeff_zero hG0) i
  let H : X → MvPowerSeries X R := fun i ↦ G₁ i - MvPowerSeries.X i
  have hH (i : X) (α : X →₀ ℕ) (hα : α.degree ≤ 1) : coeff α (H i) = 0 := by
    rw [show H i = G₁ i - MvPowerSeries.X i from rfl, map_sub, hG₁_eq, map_sum]
    by_cases h0 : α = 0
    · subst h0
      simp [coeff_zero_eq_constantCoeff, hG0]
    · have hdeg1 : α.degree = 1 := by
        obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 h0
        have hle : α t ≤ α.degree := by
          rw [Finsupp.degree_eq_sum]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
        have ht' : α t ≠ 0 := by simpa using ht
        omega
      obtain ⟨k, rfl⟩ : ∃ k : X, α = Finsupp.single k 1 := by
        obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 h0
        refine ⟨k, ?_⟩
        ext t
        by_cases htk : t = k
        · subst htk
          have hle : α t ≤ α.degree := by
            rw [Finsupp.degree_eq_sum]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
          have hk' : α t ≠ 0 := by simpa using hk
          simp; omega
        · have hle : α k + α t ≤ α.degree := by
            rw [Finsupp.degree_eq_sum, ← Finset.sum_pair (Ne.symm htk)]
            exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
          have hk' : α k ≠ 0 := by simpa using hk
          simp [htk]; omega
      have h_entry : ∑ j : X, coeff (Finsupp.single k 1) (C (Jinv i j) * G j) =
          (Jinv * J) i k := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [coeff_C_mul]
        rfl
      rw [h_entry, hmulL, Matrix.one_apply, coeff_X]
      by_cases hik : i = k
      · subst hik; simp
      · have hne : Finsupp.single k 1 ≠ Finsupp.single i 1 := fun h ↦ by
          have := congrArg (fun f : X →₀ ℕ ↦ f i) h
          simp [hik] at this
        simp [hik, hne]
  let F₁ := invSeries H
  have hF₁0 := constantCoeff_invSeries hH
  have hG₁_sum (i : X) : G₁ i = MvPowerSeries.X i + H i := by simp [H]
  have hG₁_F₁ (i : X) : (G₁ i).subst F₁ = MvPowerSeries.X i := by
    rw [hG₁_sum]; exact subst_invSeries hH i
  have hF₁_G₁ (i : X) : (F₁ i).subst G₁ = MvPowerSeries.X i := by
    have : G₁ = fun j ↦ MvPowerSeries.X j + H j := funext hG₁_sum
    rw [this]; exact invSeries_subst hH i
  let F : X → MvPowerSeries X R := fun i ↦ (F₁ i).subst (Lin Jinv)
  have hF0 (i : X) : constantCoeff (F i) = 0 :=
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero (hLin0 Jinv)) (hLin0 Jinv) (hF₁0 i)
  refine ⟨F, hF0, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hG_eq : G i = (Lin J i).subst G₁ := by
      rw [hLin_subst J (hasSubst_of_constantCoeff_zero fun j ↦ by
        rw [hG₁_eq, map_sum]; exact Finset.sum_eq_zero fun l _ ↦ by simp [hG0])]
      simp_rw [hG₁_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h_inner (l : X) : ∑ j : X, C (J i j) * (C (Jinv j l) * G l) =
          C ((J * Jinv) i l) * G l := by
        rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]
      simp_rw [h_inner, hmulR, Matrix.one_apply]
      simp
    rw [hG_eq, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun j ↦ by
        rw [hG₁_eq, map_sum]; exact Finset.sum_eq_zero fun l _ ↦ by simp [hG0])
      (hasSubst_of_constantCoeff_zero hF0)]
    have h_inner (j : X) : (G₁ j).subst F = Lin Jinv j := by
      change (G₁ j).subst (fun k ↦ (F₁ k).subst (Lin Jinv)) = Lin Jinv j
      rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hF₁0)
        (hasSubst_of_constantCoeff_zero (hLin0 Jinv)), hG₁_F₁,
        subst_X (hasSubst_of_constantCoeff_zero (hLin0 Jinv))]
    simp_rw [h_inner]
    rw [hLin_subst J (hasSubst_of_constantCoeff_zero (hLin0 Jinv))]
    simp_rw [Lin, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h_sum (l : X) : ∑ j : X, C (J i j) * (C (Jinv j l) * MvPowerSeries.X l) =
        C ((J * Jinv) i l) * MvPowerSeries.X l := by
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]
    simp_rw [h_sum, hmulR, Matrix.one_apply]
    simp
  · change ((F₁ i).subst (Lin Jinv)).subst G = MvPowerSeries.X i
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (hLin0 Jinv))
      (hasSubst_of_constantCoeff_zero hG0)]
    exact hF₁_G₁ i

end FormalInverse

section FormalSqrt

variable {X R : Type*} [CommRing R]

private def sqrtCoeffAux [DecidableEq X] (U : MvPowerSeries X R) (half : R) :
    ℕ → (X →₀ ℕ) → R
  | 0, _ => 1
  | n + 1, α =>
    if α = 0 then 1
    else half * (coeff α U -
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal α).filter (fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0),
        sqrtCoeffAux U half n p.1 * sqrtCoeffAux U half n p.2)

private lemma sqrtCoeffAux_eq_of_le [DecidableEq X] (U : MvPowerSeries X R) (half : R) :
    ∀ (m n : ℕ) (α : X →₀ ℕ), α.degree ≤ m → m ≤ n →
      sqrtCoeffAux U half n α = sqrtCoeffAux U half m α
  | 0, n, α, hα, _ => by
    have h0 : α = 0 := by
      ext x
      have hle : α x ≤ α.degree := Finsupp.le_degree x α
      simp; omega
    subst h0
    cases n <;> simp [sqrtCoeffAux]
  | m + 1, n, α, hα, hmn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have h_step : ∀ j, m + 1 ≤ j →
        sqrtCoeffAux U half (j + 1) α = sqrtCoeffAux U half j α := by
      intro j hj
      by_cases h0 : α = 0
      · subst h0
        cases j <;> simp [sqrtCoeffAux]
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        rw [sqrtCoeffAux, sqrtCoeffAux, ite_eq_right h0, ite_eq_right h0]
        congr 2
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        obtain ⟨hsum_eq, hp1, hp2⟩ := Finset.mem_filter.1 hp
        have hsum : p.1.degree + p.2.degree = α.degree := by
          rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hsum_eq]
        have hpos1 : 0 < p.1.degree := by
          obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 hp1
          have hle : p.1 t ≤ p.1.degree := Finsupp.le_degree t p.1
          have ht' : p.1 t ≠ 0 := by simpa using ht
          omega
        have hpos2 : 0 < p.2.degree := by
          obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 hp2
          have hle : p.2 t ≤ p.2.degree := Finsupp.le_degree t p.2
          have ht' : p.2 t ≠ 0 := by simpa using ht
          omega
        have ih1 := sqrtCoeffAux_eq_of_le U half m j' p.1 (by omega) (by omega)
        have ih1' := sqrtCoeffAux_eq_of_le U half m (j' + 1) p.1 (by omega) (by omega)
        have ih2 := sqrtCoeffAux_eq_of_le U half m j' p.2 (by omega) (by omega)
        have ih2' := sqrtCoeffAux_eq_of_le U half m (j' + 1) p.2 (by omega) (by omega)
        rw [ih1', ih1, ih2', ih2]
    clear hmn
    induction k with
    | zero => rfl
    | succ k ihk =>
      rw [← add_assoc, h_step (m + 1 + k) (by omega), ihk]

/-- **Formal square root in `R[[X]]`:** if `IsUnit (2 : R)` and `constantCoeff U = 1`, then `U`
has a square root `V ∈ R[[X]]` with `constantCoeff V = 1`. -/
theorem exists_sq_eq_of_constantCoeff_eq_one (h2 : IsUnit (2 : R))
    (U : MvPowerSeries X R) (hU : constantCoeff U = 1) :
    ∃ V : MvPowerSeries X R, constantCoeff V = 1 ∧ V ^ 2 = U := by
  classical
  obtain ⟨u2, hu2⟩ := h2
  let half : R := ↑u2⁻¹
  have h2half : (2 : R) * half = 1 := by
    change (2 : R) * (↑u2⁻¹ : R) = 1
    rw [← hu2]
    exact Units.mul_inv u2
  let V : MvPowerSeries X R := fun α ↦ sqrtCoeffAux U half α.degree α
  have hV0 : coeff 0 V = 1 := by
    change sqrtCoeffAux U half (0 : X →₀ ℕ).degree 0 = 1
    simp [sqrtCoeffAux]
  refine ⟨V, by rwa [← coeff_zero_eq_constantCoeff_apply], ?_⟩
  ext α
  rw [sq, coeff_mul]
  by_cases h0 : α = 0
  · subst h0
    simp only [Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton, hV0, mul_one]
    rw [coeff_zero_eq_constantCoeff_apply, hU]
  · have h_split :
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, coeff p.1 V * coeff p.2 V =
          coeff 0 V * coeff α V + coeff α V * coeff 0 V +
            ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal α).filter (fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0),
              coeff p.1 V * coeff p.2 V := by
      have h_ne : ((0 : X →₀ ℕ), α) ≠ (α, (0 : X →₀ ℕ)) := fun h ↦
        h0 (Prod.mk.inj h).1.symm
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal α)
        (fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0)]
      have h_compl : (Finset.HasAntidiagonal.antidiagonal α).filter (fun p ↦ ¬ (p.1 ≠ 0 ∧ p.2 ≠ 0)) =
          {((0 : X →₀ ℕ), α), (α, (0 : X →₀ ℕ))} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, not_and_or, not_not,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hab, rfl | rfl⟩
          · left; exact ⟨rfl, by simpa using hab⟩
          · right; exact ⟨by simpa using hab, rfl⟩
        · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
          · rw [ha, hb]; exact ⟨zero_add α, Or.inl rfl⟩
          · rw [ha, hb]; exact ⟨add_zero α, Or.inr rfl⟩
      rw [h_compl, Finset.sum_pair h_ne, add_comm]
    rw [h_split, hV0, one_mul, mul_one, ← two_mul]
    have hdeg_pos : 0 < α.degree := by
      obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 h0
      have hle : α t ≤ α.degree := Finsupp.le_degree t α
      have ht' : α t ≠ 0 := by simpa using ht
      omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hdeg_pos.ne'
    have hVα : coeff α V = half * (coeff α U -
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal α).filter (fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0),
          coeff p.1 V * coeff p.2 V) := by
      change sqrtCoeffAux U half α.degree α = _
      rw [hd, sqrtCoeffAux, ite_eq_right h0]
      congr 2
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨hsum_eq, hp1, hp2⟩ := Finset.mem_filter.1 hp
      have hsum : p.1.degree + p.2.degree = α.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hsum_eq]
      have hpos1 : 0 < p.1.degree := by
        obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 hp1
        have hle : p.1 t ≤ p.1.degree := Finsupp.le_degree t p.1
        have ht' : p.1 t ≠ 0 := by simpa using ht
        omega
      have hpos2 : 0 < p.2.degree := by
        obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 hp2
        have hle : p.2 t ≤ p.2.degree := Finsupp.le_degree t p.2
        have ht' : p.2 t ≠ 0 := by simpa using ht
        omega
      change sqrtCoeffAux U half d p.1 * sqrtCoeffAux U half d p.2 =
        sqrtCoeffAux U half p.1.degree p.1 * sqrtCoeffAux U half p.2.degree p.2
      rw [sqrtCoeffAux_eq_of_le U half p.1.degree d p.1 le_rfl (by omega),
        sqrtCoeffAux_eq_of_le U half p.2.degree d p.2 le_rfl (by omega)]
    rw [hVα, ← mul_assoc, h2half, one_mul, sub_add_cancel]

/-- Over a domain of characteristic `≠ 2`, two series with constant term `1` and equal squares are
equal. -/
theorem eq_of_sq_eq_of_constantCoeff_eq_one [IsDomain R] (h2 : (2 : R) ≠ 0)
    {V₁ V₂ : MvPowerSeries X R} (h₁ : constantCoeff V₁ = 1) (h₂ : constantCoeff V₂ = 1)
    (hsq : V₁ ^ 2 = V₂ ^ 2) : V₁ = V₂ := by
  have hmul : (V₁ - V₂) * (V₁ + V₂) = 0 := by linear_combination hsq
  have hne : V₁ + V₂ ≠ 0 := fun h0 ↦ by
    have hc := congrArg constantCoeff h0
    rw [map_add, h₁, h₂, map_zero, one_add_one_eq_two] at hc
    exact h2 hc
  exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right hne)

end FormalSqrt

/-! ### Formal group multiplication and CM endomorphism laws on `MatchedFormalPoint` -/

section FormalGroupLaws

variable {p : ℕ} [hp : Fact p.Prime] {X : Type} [Fintype X] [DecidableEq X]

/-- Formal `k`-fold addition `[k]_law` of a formal group law `law : X → (valRingCp p)[[Fin 2 × X]]`. -/
def formalNatMul (law : X → MvPowerSeries (Fin 2 × X) (valRingCp p)) :
    ℕ → X → MvPowerSeries X (valRingCp p)
  | 0, _ => 0
  | k + 1, y => (law y).subst fun v : Fin 2 × X ↦
      if v.1 = 0 then MvPowerSeries.X v.2 else formalNatMul law k v.2

omit [DecidableEq X] in
private lemma constantCoeff_law_of_addition
    {T : X → MvPowerSeries X ℂ_[p]} (hT : ∀ y, constantCoeff (T y) = 0)
    {law : X → MvPowerSeries (Fin 2 × X) (valRingCp p)}
    (hadd : ∀ y, pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ_[p])) (T y) =
      (seriesToCp (law y)).subst (block T))
    (y : X) : constantCoeff (law y) = 0 := by
  apply Subtype.ext
  have h := congrArg constantCoeff (hadd y)
  have hblock0 (v : Fin 2 × X) : constantCoeff (block T v) = 0 := by
    rw [block, origin_pull, hT]
  rw [origin_pull, hT, constantCoeff_subst_centered hblock0] at h
  change ((constantCoeff (law y) : valRingCp p) : ℂ_[p]) = 0
  simpa [seriesToCp, constantCoeff_map] using h.symm

private lemma coeff_single_subst_of_constantCoeff_zero {Y Z R : Type} [CommRing R]
    [Fintype Y] [DecidableEq Y] [DecidableEq Z]
    (F : MvPowerSeries Y R) {a : Y → MvPowerSeries Z R} (ha0 : ∀ y, constantCoeff (a y) = 0)
    (z : Z) :
    coeff (Finsupp.single z 1) (F.subst a) =
      ∑ y : Y, coeff (Finsupp.single y 1) F * coeff (Finsupp.single z 1) (a y) := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have h1 {W : Type} [DecidableEq W] (w : W) (G : MvPowerSeries W R) :
      coeff (Finsupp.single w 1) G = constantCoeff (pderiv w G) := by
    rw [← coeff_zero_eq_constantCoeff, coeff_pderiv, zero_add]
    simp
  rw [h1 z (F.subst a), New.pderiv_subst ha, map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_mul, constantCoeff_subst_centered ha0, ← h1 y F, ← h1 z (a y)]

omit [DecidableEq X] in
private lemma coeff_single_block {R : Type} [CommRing R] (T : X → MvPowerSeries X R)
    (v : Fin 2 × X) (b : Fin 2) (j : X) :
    coeff (Finsupp.single (b, j) 1) (block T v) =
      if b = v.1 then coeff (Finsupp.single j 1) (T v.2) else 0 := by
  have h1 : coeff (Finsupp.single (b, j) 1) (block T v) =
      constantCoeff (pderiv (b, j) (block T v)) := by
    rw [← coeff_zero_eq_constantCoeff, coeff_pderiv, zero_add]; simp
  rw [h1, block, pderiv_pull, smul_eq_C_mul, map_mul, constantCoeff_C, origin_pull]
  have h2 : constantCoeff (pderiv j (T v.2)) = coeff (Finsupp.single j 1) (T v.2) := by
    rw [← coeff_zero_eq_constantCoeff, coeff_pderiv, zero_add]; simp
  rw [h2]
  split_ifs <;> simp

omit [DecidableEq X] in
private lemma coeff_single_pull_one {R : Type} [CommRing R] (F : MvPowerSeries X R)
    (b : Fin 2) (j : X) :
    coeff (Finsupp.single (b, j) 1) (pull (fun (_ : Fin 2) (_ : X) ↦ (1 : R)) F) =
      coeff (Finsupp.single j 1) F := by
  have h1 : coeff (Finsupp.single (b, j) 1) (pull (fun (_ : Fin 2) (_ : X) ↦ (1 : R)) F) =
      constantCoeff (pderiv (b, j) (pull (fun (_ : Fin 2) (_ : X) ↦ (1 : R)) F)) := by
    rw [← coeff_zero_eq_constantCoeff, coeff_pderiv, zero_add]; simp
  rw [h1, pderiv_pull, one_smul, origin_pull, ← coeff_zero_eq_constantCoeff, coeff_pderiv, zero_add]
  simp

private lemma coeff_single_law_of_addition
    {T : X → MvPowerSeries X ℂ_[p]} (hT : ∀ y, constantCoeff (T y) = 0)
    (hJ : (Matrix.of fun i j : X ↦ coeff (Finsupp.single j 1) (T i)).det ≠ 0)
    {law : X → MvPowerSeries (Fin 2 × X) (valRingCp p)}
    (hadd : ∀ y, pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ_[p])) (T y) =
      (seriesToCp (law y)).subst (block T))
    (b : Fin 2) (y y' : X) :
    coeff (Finsupp.single (b, y') 1) (law y) = if y = y' then 1 else 0 := by
  let J : Matrix X X ℂ_[p] := Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (T i)
  let A : Matrix X X ℂ_[p] := Matrix.of fun i k ↦
    ((coeff (Finsupp.single (b, k) 1) (law i) : valRingCp p) : ℂ_[p])
  have hblock0 (v : Fin 2 × X) : constantCoeff (block T v) = 0 := by
    rw [block, origin_pull, hT]
  have hAJ : A * J = J := by
    ext i j
    rw [Matrix.mul_apply]
    have h := congrArg (coeff (Finsupp.single (b, j) 1)) (hadd i)
    rw [coeff_single_pull_one, coeff_single_subst_of_constantCoeff_zero _ hblock0] at h
    rw [Fintype.sum_prod_type] at h
    simp only [coeff_single_block, mul_ite, mul_zero] at h
    rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [Ne.symm hb']) (by simp)] at h
    simpa [A, J, seriesToCp, coeff_map] using h.symm
  have hA1 : A = 1 := by
    have hmul := congrArg (· * J⁻¹) hAJ
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.2 hJ), Matrix.mul_one] at hmul
    exact hmul
  have hent := congrArg (fun M : Matrix X X ℂ_[p] ↦ M y y') hA1
  apply Subtype.ext
  simpa [A, Matrix.one_apply, apply_ite] using hent

omit [DecidableEq X] in
private lemma constantCoeff_formalNatMul
    {law : X → MvPowerSeries (Fin 2 × X) (valRingCp p)} (hlaw0 : ∀ y, constantCoeff (law y) = 0) :
    ∀ k y, constantCoeff (formalNatMul law k y) = 0
  | 0, _ => by simp [formalNatMul]
  | k + 1, y => by
    have hih := constantCoeff_formalNatMul hlaw0 k
    have hs0 : ∀ v : Fin 2 × X,
        constantCoeff (if v.1 = 0 then MvPowerSeries.X v.2 else formalNatMul law k v.2) = 0 := by
      intro v; split_ifs <;> simp [hih]
    rw [formalNatMul, constantCoeff_subst_centered hs0, hlaw0]

private lemma coeff_single_formalNatMul
    {law : X → MvPowerSeries (Fin 2 × X) (valRingCp p)}
    (hlaw0 : ∀ y, constantCoeff (law y) = 0)
    (hlaw1 : ∀ (b : Fin 2) (y y' : X),
      coeff (Finsupp.single (b, y') 1) (law y) = if y = y' then 1 else 0) :
    ∀ k y y', coeff (Finsupp.single y' 1) (formalNatMul law k y) =
      if y = y' then (k : valRingCp p) else 0
  | 0, y, y' => by simp [formalNatMul]
  | k + 1, y, y' => by
    have hih := coeff_single_formalNatMul hlaw0 hlaw1 k
    have hs0 : ∀ v : Fin 2 × X,
        constantCoeff (if v.1 = 0 then MvPowerSeries.X v.2 else formalNatMul law k v.2) = 0 := by
      intro v; split_ifs <;> simp [constantCoeff_formalNatMul hlaw0 k]
    rw [formalNatMul, coeff_single_subst_of_constantCoeff_zero _ hs0, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, hlaw1, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, coeff_X, hih]
    by_cases hy : y = y'
    · subst hy; simp [Nat.cast_add, add_comm]
    · have hne : Finsupp.single y' 1 ≠ Finsupp.single y 1 := fun h ↦
        hy ((Finsupp.single_left_inj (by norm_num : (1 : ℕ) ≠ 0)).1 h).symm
      simp [hy, hne]

private lemma rescale_nat_eq_subst_formalNatMul
    {T : X → MvPowerSeries X ℂ_[p]} (hT : ∀ y, constantCoeff (T y) = 0)
    {law : X → MvPowerSeries (Fin 2 × X) (valRingCp p)} (hlaw0 : ∀ y, constantCoeff (law y) = 0)
    (hadd : ∀ y, pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ_[p])) (T y) =
      (seriesToCp (law y)).subst (block T)) :
    ∀ (k : ℕ) (y : X), rescale (fun _ : X ↦ (k : ℂ_[p])) (T y) =
      (seriesToCp (formalNatMul law k y)).subst T
  | 0, y => by
    have h0 : rescale (fun _ : X ↦ (0 : ℂ_[p])) (T y) = C (constantCoeff (T y)) := by
      ext α
      rw [coeff_rescale, coeff_C]
      split_ifs with hα
      · subst hα; simp [coeff_zero_eq_constantCoeff]
      · obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 hα
        rw [Finsupp.prod]
        have hzero : ∏ i ∈ α.support, (0 : ℂ_[p]) ^ α i = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (by simpa using ht))
            (zero_pow (by simpa using ht))
        rw [hzero, zero_mul]
    rw [Nat.cast_zero, h0, hT, map_zero, formalNatMul, seriesToCp, map_zero,
      ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hT), map_zero]
  | k + 1, y => by
    have hih := rescale_nat_eq_subst_formalNatMul hT hlaw0 hadd k
    let s : Fin 2 × X → MvPowerSeries X ℂ_[p] := fun v ↦
      if v.1 = 0 then MvPowerSeries.X v.2 else (k : ℂ_[p]) • MvPowerSeries.X v.2
    have hs0 (v : Fin 2 × X) : constantCoeff (s v) = 0 := by
      dsimp only [s]; split_ifs <;> simp
    have hs : HasSubst s := hasSubst_of_constantCoeff_zero hs0
    have hblock0 (v : Fin 2 × X) : constantCoeff (block T v) = 0 := by
      rw [block, origin_pull, hT]
    have h := congrArg (MvPowerSeries.subst s) (hadd y)
    have hlhs : (pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ_[p])) (T y)).subst s =
        rescale (fun _ : X ↦ ((k + 1 : ℕ) : ℂ_[p])) (T y) := by
      rw [pull, substAlgHom_apply, subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero (by simp)) hs, rescale_eq_subst]
      congr 1
      funext i
      rw [← coe_substAlgHom hs, map_sum, Fin.sum_univ_two]
      simp only [Fin.isValue, one_smul, substAlgHom_apply, subst_X hs, s, ↓reduceIte,
        Fin.one_eq_zero_iff, Nat.reduceEqDiff, Nat.cast_add, Nat.cast_one]
      change (MvPowerSeries.X i : MvPowerSeries X ℂ_[p]) + (k : ℂ_[p]) • MvPowerSeries.X i =
        ((k : ℂ_[p]) + 1) • MvPowerSeries.X i
      rw [add_smul, one_smul, add_comm]
    have hblock_s (v : Fin 2 × X) : (block T v).subst s =
        if v.1 = 0 then T v.2 else rescale (fun _ : X ↦ (k : ℂ_[p])) (T v.2) := by
      rcases v with ⟨v1, v2⟩
      rw [block, pull, substAlgHom_apply, subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero (by simp)) hs]
      have harg (i : X) :
          (∑ t : Fin 2, (if t = v1 then (1 : ℂ_[p]) else 0) •
              (MvPowerSeries.X (t, i) : MvPowerSeries (Fin 2 × X) ℂ_[p])).subst s =
            if v1 = 0 then MvPowerSeries.X i else (k : ℂ_[p]) • MvPowerSeries.X i := by
        rw [← coe_substAlgHom hs, map_sum, Fin.sum_univ_two]
        fin_cases v1
        · simp only [Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
            one_smul, zero_smul, map_zero, add_zero, substAlgHom_apply, subst_X hs, s]
        · simp only [Fin.isValue, Fin.mk_one, show ((0 : Fin 2) = 1) = False from by decide,
            ↓reduceIte, zero_smul, one_smul, map_zero, zero_add, substAlgHom_apply, subst_X hs, s,
            Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      simp_rw [harg]
      split_ifs
      · exact congrFun MvPowerSeries.subst_self (T v2)
      · rw [rescale_eq_subst]; rfl
    have hrhs : ((seriesToCp (law y)).subst (block T)).subst s =
        (seriesToCp (formalNatMul law (k + 1) y)).subst T := by
      rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hblock0) hs]
      simp_rw [hblock_s, hih]
      have harg0 : ∀ v : Fin 2 × X,
          constantCoeff (if v.1 = 0 then MvPowerSeries.X v.2 else formalNatMul law k v.2) = 0 := by
        intro v; split_ifs <;> simp [constantCoeff_formalNatMul hlaw0 k]
      rw [formalNatMul, seriesToCp, map_subst (hasSubst_of_constantCoeff_zero harg0),
        subst_comp_subst_apply ((hasSubst_of_constantCoeff_zero harg0).map _)
          (hasSubst_of_constantCoeff_zero hT)]
      congr 1
      funext v
      split_ifs
      · simp [subst_X (hasSubst_of_constantCoeff_zero hT)]
      · rfl
    rw [hlhs, hrhs] at h
    exact h

/-- **Prime-to-`p` formal group division:** on a centered formal coordinate tuple `T` with integral
formal group law `law` and invertible Jacobian over `ℂ_[p]`, rescaling by `(k : ℂ_[p])⁻¹` for any
`k` coprime to `p` preserves the ring of integral power series in `T`. -/
theorem exists_rescale_inv_nat_subst
    {T : X → MvPowerSeries X ℂ_[p]} (hT : ∀ y, constantCoeff (T y) = 0)
    (hJ : (Matrix.of fun i j : X ↦ coeff (Finsupp.single j 1) (T i)).det ≠ 0)
    {law : X → MvPowerSeries (Fin 2 × X) (valRingCp p)}
    (hadd : ∀ y, pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ_[p])) (T y) =
      (seriesToCp (law y)).subst (block T))
    {k : ℕ} (hk : p.Coprime k) (H : MvPowerSeries X (valRingCp p)) :
    ∃ H' : MvPowerSeries X (valRingCp p),
      rescale (fun _ : X ↦ (k : ℂ_[p])⁻¹) ((seriesToCp H).subst T) = (seriesToCp H').subst T := by
  have hlaw0 := constantCoeff_law_of_addition hT hadd
  have hlaw1 := coeff_single_law_of_addition hT hJ hadd
  have hk_unit : IsUnit (k : valRingCp p) :=
    isUnit_integer_iff_norm_eq_one.2 (by simpa using hk.norm_natCast_eq_one ℂ_[p])
  have hJk_unit : IsUnit (Matrix.of fun i j : X ↦
      coeff (Finsupp.single j 1) (formalNatMul law k i)).det := by
    have hmat : (Matrix.of fun i j : X ↦ coeff (Finsupp.single j 1) (formalNatMul law k i)) =
        (k : valRingCp p) • (1 : Matrix X X (valRingCp p)) := by
      ext i j
      simp [coeff_single_formalNatMul hlaw0 hlaw1 k i j, Matrix.one_apply]
    rw [hmat, Matrix.det_smul, Matrix.det_one, mul_one]
    exact hk_unit.pow _
  obtain ⟨invK, hinv0, -, hinvL⟩ := exists_formalInverse_of_isUnit_linearPart
    (formalNatMul law k) (constantCoeff_formalNatMul hlaw0 k) hJk_unit
  have hk_ne : (k : ℂ_[p]) ≠ 0 :=
    norm_ne_zero_iff.1 ((hk.norm_natCast_eq_one ℂ_[p]).trans_ne one_ne_zero)
  have hT_inv (y : X) :
      rescale (fun _ : X ↦ (k : ℂ_[p])⁻¹) (T y) = (seriesToCp (invK y)).subst T := by
    have hmul : rescale (fun _ : X ↦ (k : ℂ_[p])) ((seriesToCp (invK y)).subst T) = T y := by
      rw [rescale_eq_subst, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT) (.smul_X _)]
      have h_inner (j : X) : (T j).subst ((fun _ : X ↦ (k : ℂ_[p])) • MvPowerSeries.X) =
          (seriesToCp (formalNatMul law k j)).subst T := by
        rw [← rescale_eq_subst]
        exact rescale_nat_eq_subst_formalNatMul hT hlaw0 hadd k j
      simp_rw [h_inner]
      rw [← subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero fun j ↦ by
          rw [seriesToCp, constantCoeff_map, constantCoeff_formalNatMul hlaw0 k j, map_zero])
        (hasSubst_of_constantCoeff_zero hT)]
      have hmap : (seriesToCp (invK y)).subst (fun j ↦ seriesToCp (formalNatMul law k j)) =
          seriesToCp ((invK y).subst (formalNatMul law k)) :=
        (MvPowerSeries.map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_formalNatMul hlaw0 k))
          (invK y)).symm
      rw [hmap, hinvL y, seriesToCp, map_X, subst_X (hasSubst_of_constantCoeff_zero hT)]
    have hback := congrArg (rescale (fun _ : X ↦ (k : ℂ_[p])⁻¹)) hmul
    rw [rescale_rescale] at hback
    have h1 : (fun _ : X ↦ (k : ℂ_[p])) * (fun _ : X ↦ (k : ℂ_[p])⁻¹) = 1 := by
      funext _; exact mul_inv_cancel₀ hk_ne
    rw [h1, rescale_one, RingHom.id_apply] at hback
    exact hback.symm
  refine ⟨H.subst invK, ?_⟩
  rw [rescale_eq_subst, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT) (.smul_X _)]
  have h_inner (y : X) : (T y).subst ((fun _ : X ↦ (k : ℂ_[p])⁻¹) • MvPowerSeries.X) =
      (seriesToCp (invK y)).subst T := by
    rw [← rescale_eq_subst]; exact hT_inv y
  simp_rw [h_inner]
  rw [← subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero fun y ↦ by rw [seriesToCp, constantCoeff_map, hinv0 y, map_zero])
    (hasSubst_of_constantCoeff_zero hT),
    ← MvPowerSeries.map_subst (hasSubst_of_constantCoeff_zero hinv0)]

/-- **Formal CM endomorphism law from an affine étale chart at `0`:**
if a `MatchedFormalPoint M` has `M.param = chartParam z β M.complexPoint` for regular coordinates
`z : Y → Γ(A.left, V)` around the origin of an abelian scheme `A` with `[ModuleObj (𝓞 E) A]`, then
every integral CM endomorphism `b : 𝓞 E` pulls back `(valRingCp p)[[M.param]]` into itself. -/
theorem exists_formalEndLaw_of_etaleChart [PadicPlace p] {E O Y : Type} [Field E] [CMType E]
    [CommRing O] [ValuativeArc O] [Fintype Y]
    {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {U : Uniformisation A (InfinitePlace E × Unit → ℂ)}
    (he : ∀ (b : 𝓞 E) z, U.expMap (cmActionFock E Unit b z) = b • U.expMap z)
    {t : InfinitePlace E → ℂ} {V : A.left.Opens} (z : Y → Γ(A.left, V))
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left V)
    (β : O →+* valRingCp p)
    (M : MatchedFormalPoint (atGeneric U.expMap) (fun x ↦ t x.1) p Y)
    (hc : CenteredAtIdentity M.complexPoint) (hi : CenteredAtIdentity M.integralPoint)
    (hC_V : LandsIn M.complexPoint V) (hI_V : LandsIn M.integralPoint V)
    (hparam : M.param = chartParam z β M.complexPoint) (b : 𝓞 E) :
    ∃ E_b : Y → MvPowerSeries Y (valRingCp p),
      (∀ y, constantCoeff (E_b y) = 0) ∧
      (∀ y, rescale (fun x : InfinitePlace E × Unit ↦ ιₚ (Φ x.1 (b : E))) (M.param y) =
        (seriesToCp (E_b y)).subst M.param) ∧
      (∀ H : MvPowerSeries Y (valRingCp p),
        rescale (fun x : InfinitePlace E × Unit ↦ ιₚ (Φ x.1 (b : E))) ((seriesToCp H).subst M.param) =
          (seriesToCp (H.subst E_b)).subst M.param) := by
  let u : A ⟶ A := b • 𝟙 A
  let z₀ (y : Y) : valRingCp p := PointFn.ofSection (z y) _ (integralZero (A := A) β)
  let E_b (y : Y) : MvPowerSeries Y (valRingCp p) :=
    PointFn.ofSection (z y) _ (M.integralPoint ≫ u.left) - C (z₀ y)
  have hC_u : LandsIn M.complexPoint (u.left ⁻¹ᵁ V) := hc.landsIn_endomorphism hC_V u
  have hI_u : LandsIn M.integralPoint (u.left ⁻¹ᵁ V) := hi.landsIn_endomorphism hI_V u
  have h0_V_cx : LandsIn (atGeneric U.expMap 0) V := by
    rw [atGeneric_expMap_zero]; exact h₀.comp _
  have hQ (w : InfinitePlace E × Unit → ℂ) :
      atGeneric U.expMap (cmActionFock E Unit b w) = atGeneric U.expMap w ≫ u.left := by
    change ValuativeArc.genericPt ≫ (U.expMap (cmActionFock E Unit b w)).left =
      (ValuativeArc.genericPt ≫ (U.expMap w).left) ≫ u.left
    rw [he, Category.assoc, ← Over.comp_left,
      show U.expMap w ≫ u = b • U.expMap w by
        dsimp only [u]; rw [ModuleObj.comp_smul, Category.comp_id]]
  have h0_u_cx : LandsIn (atGeneric U.expMap 0) (u.left ⁻¹ᵁ V) := by
    apply landsIn_preimage.2
    have hzero : atGeneric U.expMap 0 ≫ u.left = atGeneric U.expMap 0 := by
      rw [← hQ 0, (cmActionFock E Unit b).map_zero]
    rw [hzero]
    exact h0_V_cx
  have h_res (y : Y) :
      rescale (fun x : InfinitePlace E × Unit ↦ Φ x.1 (b : E))
          (PointFn.ofSection (z y) (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ))
            M.complexPoint) =
        PointFn.ofSection (z y) (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ))
          (M.complexPoint ≫ u.left) := by
    apply mvPowerSeries_eq_of_forall_line
    intro v
    change alongLine v _ = alongLine v _
    let bv : InfinitePlace E × Unit → ℂ := fun x ↦ Φ x.1 (b : E) * v x
    have hline_l : alongLine v (rescale (fun x ↦ Φ x.1 (b : E))
        (PointFn.ofSection (z y) (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ))
          M.complexPoint)) =
        alongLine bv (PointFn.ofSection (z y)
          (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) M.complexPoint) := by
      simp [alongLine, bv, rescale_rescale, Pi.mul_def]
    rw [hline_l, M.reads _ (PointFn.isRegularOn_ofSection (z y)) h0_V_cx hC_V bv]
    have hreg_u : ((PointFn.ofSection (z y)).pull u.left).IsRegularOn (u.left ⁻¹ᵁ V) :=
      (PointFn.isRegularOn_ofSection (z y)).pull u.left
    have h_r := M.reads _ hreg_u h0_u_cx hC_u v
    simp only [PointFn.pull] at h_r
    rw [h_r]
    congr 1
    funext c
    have h_pt : atGeneric U.expMap (c • ((fun x ↦ t x.1) * v)) ≫ u.left =
        atGeneric U.expMap (c • ((fun x ↦ t x.1) * bv)) := by
      rw [← hQ]
      congr 1
      ext x
      change Φ x.1 (b : E) * (c * (t x.1 * v x)) = c * (t x.1 * (Φ x.1 (b : E) * v x))
      ring
    rw [h_pt]
  have h_eq_y (y : Y) :
      rescale (fun x : InfinitePlace E × Unit ↦ ιₚ (Φ x.1 (b : E))) (M.param y) =
        (seriesToCp (E_b y)).subst M.param := by
    have hreg_u : ((PointFn.ofSection (z y)).pull u.left).IsRegularOn (u.left ⁻¹ᵁ V) :=
      (PointFn.isRegularOn_ofSection (z y)).pull u.left
    have hcmp := hreg_u (CommRingCat.ofHom (MvPowerSeries.map (σ := InfinitePlace E × Unit) ιₚ))
      M.complexPoint hC_u
    have hcmp2 := hreg_u (CommRingCat.ofHom (coordinatePullback M.param M.centered))
      M.integralPoint hI_u
    have hpt_eq : PointFn.ofSection (z y) _ ((specMap (MvPowerSeries.map ιₚ) ≫ M.complexPoint) ≫ u.left) =
        PointFn.ofSection (z y) _ ((specMap (coordinatePullback M.param M.centered) ≫ M.integralPoint) ≫ u.left) := by
      rw [M.compare]
    have hcmp' : PointFn.ofSection (z y) _ ((specMap (MvPowerSeries.map ιₚ) ≫ M.complexPoint) ≫ u.left) =
        MvPowerSeries.map ιₚ (PointFn.ofSection (z y) _ (M.complexPoint ≫ u.left)) := hcmp
    have hcmp2' : PointFn.ofSection (z y) _ ((specMap (coordinatePullback M.param M.centered) ≫ M.integralPoint) ≫ u.left) =
        coordinatePullback M.param M.centered (PointFn.ofSection (z y) _ (M.integralPoint ≫ u.left)) := hcmp2
    have h_sub_eq : (seriesToCp (PointFn.ofSection (z y) _ (M.integralPoint ≫ u.left))).subst M.param =
        MvPowerSeries.map ιₚ (PointFn.ofSection (z y) _ (M.complexPoint ≫ u.left)) := by
      simpa only [coordinatePullback, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        substAlgHom_apply] using hcmp2'.symm.trans (hpt_eq.symm.trans hcmp')
    have h_lhs_eq :
        rescale (fun x : InfinitePlace E × Unit ↦ ιₚ (Φ x.1 (b : E))) (M.param y) =
          (seriesToCp (PointFn.ofSection (z y) _ (M.integralPoint ≫ u.left))).subst M.param -
            C ((z₀ y : valRingCp p) : ℂ_[p]) := by
      conv_lhs => rw [hparam]
      rw [chartParam, map_sub,
        show rescale (fun x : InfinitePlace E × Unit ↦ ιₚ (Φ x.1 (b : E)))
            (MvPowerSeries.map ιₚ (PointFn.ofSection (z y) _ M.complexPoint)) =
            MvPowerSeries.map ιₚ (rescale (fun x : InfinitePlace E × Unit ↦ Φ x.1 (b : E))
              (PointFn.ofSection (z y) _ M.complexPoint)) from (map_rescale ..).symm,
        h_res y, ← h_sub_eq]
      have hC_res : rescale (fun x : InfinitePlace E × Unit ↦ ιₚ (Φ x.1 (b : E)))
          (C ((z₀ y : valRingCp p) : ℂ_[p])) = C ((z₀ y : valRingCp p) : ℂ_[p]) := by
        rw [rescale_eq_subst, subst_C]
      rw [hC_res]
    rw [h_lhs_eq]
    dsimp only [E_b]
    rw [seriesToCp, map_sub, subst_sub (hasSubst_of_constantCoeff_zero M.centered), map_C, subst_C]
    rfl
  have hEb0 (y : Y) : constantCoeff (E_b y) = 0 := by
    apply Subtype.ext
    have hc0 := congrArg constantCoeff (h_eq_y y)
    rw [origin_rescale, M.centered y, constantCoeff_subst_centered M.centered] at hc0
    change ((constantCoeff (E_b y) : valRingCp p) : ℂ_[p]) = 0
    simpa [seriesToCp, constantCoeff_map] using hc0.symm
  refine ⟨E_b, hEb0, h_eq_y, fun H ↦ ?_⟩
  rw [rescale_eq_subst, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero M.centered) (.smul_X _)]
  have h_inner (y : Y) :
      (M.param y).subst ((fun i : InfinitePlace E × Unit ↦ ιₚ (Φ i.1 (b : E))) • MvPowerSeries.X) =
        (seriesToCp (E_b y)).subst M.param := by
    rw [← rescale_eq_subst]; exact h_eq_y y
  simp_rw [h_inner]
  rw [← subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero fun y ↦ by rw [seriesToCp, constantCoeff_map, hEb0 y, map_zero])
    (hasSubst_of_constantCoeff_zero M.centered),
    ← MvPowerSeries.map_subst (hasSubst_of_constantCoeff_zero hEb0)]

end FormalGroupLaws

/-! ### Section 2: Norm-similitude frame pullback law `[star δ]^* L^{⊗ 2} ≅ L^{⊗ 2M}` -/

section FramePullbackLaw

variable {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {E O κ ι Y : Type} [Field E] [CMType E] [WeilData E]
  [CommRing O] [ValuativeArc O] [Fintype Y]
  {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
  {U : Uniformisation A (InfinitePlace E × Unit → ℂ)} {L : LineBundle A.left κ}

omit [WeilData E] in
/-- Over a local base, if `c : Pic A.left` satisfies `ParallelogramLaw` and Rosati adjointness
for `δ : 𝓞 E` with `δ * star δ = (M : 𝓞 E)`, then `2 • ([star δ]^* c) = (2 * M) • c`. -/
theorem two_smul_pull_star_eq_of_norm_similitude {c : Pic A.left}
    (hpar : c.ParallelogramLaw) {δ : 𝓞 E} {M : ℕ} (hδM : δ * star δ = (M : 𝓞 E))
    (hadj : ∀ x y : A ⟶ A, c.pairing x (star δ • y) = c.pairing (δ • x) y) :
    2 • Pic.pull (star δ • 𝟙 A).left c = (2 * M) • c := by
  have h2x (x : A ⟶ A) : c.pairing x x = 2 • c.atPoint x := by
    have h1 := hpar x x
    simp only [sub_self, Variety.atPoint_zero, add_zero, smul_zero] at h1
    simp only [Pic.pairing, Variety.atPoint_zero, add_zero]
    linear_combination (norm := module) h1
  have h_id : c.atPoint (𝟙 A) = c := by simp [Pic.atPoint]
  have hmul : δ • (star δ • 𝟙 A) = M • 𝟙 A := by
    rw [← mul_smul, hδM, Nat.cast_smul_eq_nsmul]
  change 2 • c.atPoint (star δ • 𝟙 A) = (2 * M) • c
  rw [← h2x (star δ • 𝟙 A), hadj, hmul, hpar.pairing_nsmul_left, h2x (𝟙 A), h_id, ← mul_smul,
    mul_comm]

private lemma readsNormalizedCoord_pow {X : Type} [Fintype X] {g : (X → ℂ) → ℂ} {a : X → ℂ}
    {F : (MvPowerSeries X ℂ)ˣ} (hF : ReadsNormalizedCoord g a F) (hg : Differentiable ℂ g)
    (m : ℕ) :
    ReadsNormalizedCoord (fun z ↦ g z ^ m) a (F ^ m) := by
  induction m with
  | zero =>
    intro v
    simp only [pow_zero, Units.val_one, map_one, div_self one_ne_zero, taylorAtZero_const]
  | succ m ih =>
    intro v
    have hm : Differentiable ℂ (fun z ↦ g z ^ m) := hg.pow m
    have h1 : alongLine v (((F ^ (m + 1) : (MvPowerSeries X ℂ)ˣ) : MvPowerSeries X ℂ)) =
        alongLine v (F : MvPowerSeries X ℂ) * alongLine v ((F ^ m : (MvPowerSeries X ℂ)ˣ) : MvPowerSeries X ℂ) := by
      rw [pow_succ', Units.val_mul, map_mul]
    rw [h1, hF v, ih v]
    let path (c : ℂ) : X → ℂ := c • (a * v)
    have hp : Differentiable ℂ path := by dsimp [path]; fun_prop
    have hg1 : AnalyticAt ℂ (fun c ↦ g (path c) / g 0) 0 := ((hg.comp hp).analyticAt 0).div_const
    have hgm : AnalyticAt ℂ (fun c ↦ g (path c) ^ m / g 0 ^ m) 0 :=
      ((hm.comp hp).analyticAt 0).div_const
    rw [← taylorAtZero_mul hg1 hgm]
    congr 1
    funext c
    simp only [path, pow_succ', mul_div_mul_comm]

/-- **Norm-similitude frame pullback law:** for `p ≠ 2`, `p.Coprime q`, `δ * star δ = (M : 𝓞 E)`,
and a cleared theta chart `C` whose coordinate series `C.point.param` has formal `q`-division and
formal `star δ`-endomorphism over `valRingCp p`, the normalized frame `f` satisfies
`rescale (Φ (star δ)) f = f ^ M * (seriesToCp u_δ).subst C.point.param` (even when `p ∣ M`!). -/
theorem exists_rescale_star_frame_eq_pow_mul {q M : ℕ} {t : InfinitePlace E → ℂ}
    {f : (MvPowerSeries (InfinitePlace E × Unit) ℂ_[p])ˣ}
    {W : Space E Unit 1} {φ : 𝒮 W}
    (C : ClearedThetaChart W φ U L q t f ι Y)
    (hc : CenteredAtIdentity C.point.complexPoint) (hi : CenteredAtIdentity C.point.integralPoint)
    (hΛ : U.lattice = realLattice E Unit) (hpar : L.picClass.ParallelogramLaw)
    (he : ∀ (b : 𝓞 E) z, U.expMap (cmActionFock E Unit b z) = b • U.expMap z)
    (hp2 : p ≠ 2) (hq : p.Coprime q)
    {δ : 𝓞 E} (hδM : δ * star δ = (M : 𝓞 E))
    (hadj : ∀ x y : A ⟶ A, L.picClass.pairing x (star δ • y) = L.picClass.pairing (δ • x) y)
    (h_inv_q : ∀ H : MvPowerSeries Y (valRingCp p),
      ∃ H' : MvPowerSeries Y (valRingCp p),
        rescale (fun _ : InfinitePlace E × Unit ↦ (q : ℂ_[p])⁻¹)
            ((seriesToCp H).subst C.point.param) =
          (seriesToCp H').subst C.point.param)
    (h_end_star : ∀ H : MvPowerSeries Y (valRingCp p),
      ∃ H' : MvPowerSeries Y (valRingCp p),
        rescale (fun x : InfinitePlace E × Unit ↦ ιₚ (Φ x.1 ((star δ : 𝓞 E) : E)))
            ((seriesToCp H).subst C.point.param) =
          (seriesToCp H').subst C.point.param)
    (hf0 : constantCoeff (f : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) = 1) :
    ∃ u_δ : MvPowerSeries Y (valRingCp p),
      rescale (fun x : InfinitePlace E × Unit ↦ ιₚ (Φ x.1 ((star δ : 𝓞 E) : E)))
          (f : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) =
        (f : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) ^ M *
          (seriesToCp u_δ).subst C.point.param := by
  let r : A ⟶ A := star δ • 𝟙 A
  let Q : (InfinitePlace E × Unit → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ) := cmActionFock E Unit (star δ)
  let b : InfinitePlace E × Unit → ℂ := fun x ↦ Φ x.1 ((star δ : 𝓞 E) : E)
  have hQ (z : InfinitePlace E × Unit → ℂ) : Q z = b * z := rfl
  have hs (z : InfinitePlace E × Unit → ℂ) : atGeneric U.expMap (Q z) = atGeneric U.expMap z ≫ r.left := by
    change ValuativeArc.genericPt ≫ (U.expMap (cmActionFock E Unit (star δ) z)).left =
      (ValuativeArc.genericPt ≫ (U.expMap z).left) ≫ r.left
    rw [he, Category.assoc, ← Over.comp_left,
      show U.expMap z ≫ r = star δ • U.expMap z by
        dsimp only [r]; rw [ModuleObj.comp_smul, Category.comp_id]]
  have hl (l : InfinitePlace E × Unit → ℂ) (hl' : l ∈ U.lattice) : Q l ∈ U.lattice := by
    rw [hΛ] at hl' ⊢
    exact (isHermitianAction_realLattice E Unit).map_mem (star δ) l hl'
  have hB : pullForm Q (pullForm (q • ContinuousLinearMap.id ℂ (InfinitePlace E × Unit → ℂ))
        (fockForm (InfinitePlace E × Unit))) =
      M • pullForm (q • ContinuousLinearMap.id ℂ (InfinitePlace E × Unit → ℂ))
        (fockForm (InfinitePlace E × Unit)) := by
    ext z w
    simp only [RealComplexForm.pullForm_apply_apply, _root_.smul_apply, fockForm_apply, dotProduct,
      Pi.star_apply]
    rw [nsmul_eq_mul M, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hstar_mul : star (Φ x.1 ((star δ : 𝓞 E) : E)) * Φ x.1 ((star δ : 𝓞 E) : E) = (M : ℂ) := by
      rw [← map_star_complex, ← map_mul]
      have h1 := congrArg (algebraMap (𝓞 E) E) hδM
      have h2 : star ((star δ : 𝓞 E) : E) * ((star δ : 𝓞 E) : E) = (M : E) := by
        rw [coe_star_ringOfIntegers, star_star]
        simpa [map_mul, map_natCast] using h1
      rw [h2, map_natCast]
    have hq_app (v : InfinitePlace E × Unit → ℂ) :
        (q • (ContinuousLinearMap.id ℂ (InfinitePlace E × Unit → ℂ)) v) x = (q : ℂ) * v x := by
      simp [nsmul_eq_mul]
    have hQ_app (v : InfinitePlace E × Unit → ℂ) :
        (Q v) x = Φ x.1 ((star δ : 𝓞 E) : E) * v x := rfl
    rw [hq_app (Q z), hq_app (Q w), hq_app z, hq_app w, hQ_app z, hQ_app w]
    change star ((q : ℂ) * (Φ x.1 ((star δ : 𝓞 E) : E) * z x)) *
        ((q : ℂ) * (Φ x.1 ((star δ : 𝓞 E) : E) * w x)) =
      (M : ℂ) * (star ((q : ℂ) * z x) * ((q : ℂ) * w x))
    simp only [star_mul']
    linear_combination (star (q : ℂ) * star (z x) * ((q : ℂ) * w x)) * hstar_mul
  -- Line-bundle class identity `((C.line.pull r.left).pow 2).picClass = (C.line.pow (2 * M)).picClass`.
  have hcls : (C.line.pow (2 * M)).picClass = ((C.line.pull r.left).pow 2).picClass := by
    rw [LineBundle.picClass_pow, LineBundle.picClass_pow, ← Pic.pull_picClass, C.pulled,
      ← Pic.pull_picClass, ← Pic.pull_comp, ← Over.comp_left,
      show r ≫ (q • 𝟙 A) = (q • 𝟙 A) ≫ r by
        dsimp only [r]; rw [comp_nsmul, Category.comp_id, nsmul_comp, Category.id_comp],
      Over.comp_left, Pic.pull_comp,
      ← map_nsmul (Pic.pull (q • 𝟙 A).left) (2 * M),
      ← map_nsmul (Pic.pull (q • 𝟙 A).left) 2,
      two_smul_pull_star_eq_of_norm_similitude hpar hδM hadj]
  -- Build normalized `θ`-series `F` with `ReadsNormalizedCoord (C.theta · C.index) t F`.
  let d0 : ℂ := C.theta 0 C.index
  have hd0 : d0 ≠ 0 := C.nonzero
  have hS0 : constantCoeff C.series = d0 := by
    have h := congrArg PowerSeries.constantCoeff (C.readsFrame 0)
    simp [alongLine] at h
    exact (constantCoeff_C _).symm.trans h
  let G_ser : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ :=
    (isUnit_iff_constantCoeff.mpr (hS0 ▸ hd0.isUnit)).unit
  let c_ser : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ :=
    Units.map (MvPowerSeries.C (σ := InfinitePlace E × Unit)).toMonoidHom (Units.mk0 d0 hd0)
  let F : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ := G_ser / c_ser
  have hF : ReadsNormalizedCoord (fun z ↦ C.theta z C.index) (fun x ↦ t x.1) F :=
    readsNormalizedCoord_div_const (differentiable_of_mem_thetaSpace (C.coords.mem_thetaSpace C.index))
      hd0 G_ser C.readsFrame
  have hF0 : constantCoeff (F : MvPowerSeries (InfinitePlace E × Unit) ℂ) = 1 := by
    have h := congrArg PowerSeries.constantCoeff (hF 0)
    simp [alongLine, div_self C.nonzero] at h
    exact (PowerSeries.constantCoeff_C _).symm.trans h
  -- Apply `MatchedFormalPoint.ratio_unitMem` to `H_lhs = C.coords.pow (2 * M)` and
  -- `H_rhs = (C.coords.pull Q hs hl).pow 2`.
  have hB2 : (2 : ℕ) • (pullForm Q (pullForm (q • ContinuousLinearMap.id ℂ (InfinitePlace E × Unit → ℂ))
        (fockForm (InfinitePlace E × Unit)))) =
      (2 * M) • pullForm (q • ContinuousLinearMap.id ℂ (InfinitePlace E × Unit → ℂ))
        (fockForm (InfinitePlace E × Unit)) := by
    rw [hB, ← mul_smul]
  let H_lhs := C.coords.pow (2 * M)
  let H_rhs_raw := (C.coords.pull Q hs hl).pow 2
  let H_rhs : HasThetaCoords U.lattice (atGeneric U.expMap) ((C.line.pull r.left).pow 2)
      ((2 * M) • pullForm (q • ContinuousLinearMap.id ℂ (InfinitePlace E × Unit → ℂ))
        (fockForm (InfinitePlace E × Unit)))
      ((C.char ∘ Q) ^ 2) (fun z i ↦ ∏ a : Fin 2, (C.theta ∘ Q) z (i a)) :=
    hB2 ▸ H_rhs_raw
  let iL : Fin (2 * M) → ι := fun _ ↦ C.index
  let iR : Fin 2 → ι := fun _ ↦ C.index
  have hiL : (∏ a : Fin (2 * M), C.theta 0 (iL a)) ≠ 0 := by
    simp only [iL, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_ne_zero _ hd0
  have hiR : (∏ a : Fin 2, (C.theta ∘ Q) 0 (iR a)) ≠ 0 := by
    simp only [Function.comp_apply, Q.map_zero, iR, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact pow_ne_zero 2 hd0
  have hF_lhs : ReadsNormalizedCoord (fun z ↦ ∏ a : Fin (2 * M), C.theta z (iL a))
      (fun x ↦ t x.1) (F ^ (2 * M)) := by
    simpa [iL] using readsNormalizedCoord_pow hF
      (differentiable_of_mem_thetaSpace (C.coords.mem_thetaSpace C.index)) (2 * M)
  have hF_rhs : ReadsNormalizedCoord (fun z ↦ ∏ a : Fin 2, (C.theta ∘ Q) z (iR a))
      (fun x ↦ t x.1) (dilate b F ^ 2) := by
    have hFd : ReadsNormalizedCoord (fun z ↦ (C.theta ∘ Q) z C.index) (fun x ↦ t x.1) (dilate b F) := by
      simpa only [Function.comp_apply, hQ] using hF.dilate b
    simpa [iR] using readsNormalizedCoord_pow hFd
      ((differentiable_of_mem_thetaSpace (C.coords.mem_thetaSpace C.index)).comp Q.differentiable) 2
  have hc_open : LandsIn C.point.complexPoint
      (((C.line.pow (2 * M)).mul ((C.line.pull r.left).pow 2).inv).opens (iL, iR)) := by
    refine landsIn_inf.2 ⟨(landsIn_iInf _).2 fun _ ↦ C.complexOpen,
      (landsIn_iInf _).2 fun _ ↦ hc.landsIn_endomorphism C.complexOpen r⟩
  have hi_open : LandsIn C.point.integralPoint
      (((C.line.pow (2 * M)).mul ((C.line.pull r.left).pow 2).inv).opens (iL, iR)) := by
    refine landsIn_inf.2 ⟨(landsIn_iInf _).2 fun _ ↦ C.integralOpen,
      (landsIn_iInf _).2 fun _ ↦ hi.landsIn_endomorphism C.integralOpen r⟩
  have hratio := C.point.ratio_unitMem H_lhs H_rhs U.holomorphicAt U.atGeneric_add_of_mem
    hcls iL iR hiL hiR hc_open hi_open (F ^ (2 * M)) (dilate b F ^ 2) hF_lhs hF_rhs
  -- Extract `U₂ : MvPowerSeries Y (valRingCp p)` representing `(dilate b F_p / F_p^M)^2`.
  obtain ⟨U₂, hU₂⟩ := hratio.1
  let Fp : (MvPowerSeries (InfinitePlace E × Unit) ℂ_[p])ˣ :=
    Units.map (MvPowerSeries.map (σ := InfinitePlace E × Unit) ιₚ).toMonoidHom F
  have hFp0 : constantCoeff (Fp : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) = 1 := by
    change constantCoeff ((F : MvPowerSeries (InfinitePlace E × Unit) ℂ).map ιₚ) = 1
    rw [constantCoeff_map, hF0, map_one]
  have hU₂_eq : (seriesToCp U₂).subst C.point.param =
      (dilate (ιₚ ∘ b) Fp / Fp ^ M : (MvPowerSeries (InfinitePlace E × Unit) ℂ_[p])ˣ) ^ 2 := by
    have h1 : (seriesToCp U₂).subst C.point.param =
        ((Units.map (MvPowerSeries.map (σ := InfinitePlace E × Unit) ιₚ)
          (dilate b F ^ 2 / F ^ (2 * M)) : (MvPowerSeries (InfinitePlace E × Unit) ℂ_[p])ˣ) :
            MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) := by
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        substAlgHom_apply] using hU₂
    rw [h1]
    have hdil : Units.map (MvPowerSeries.map (σ := InfinitePlace E × Unit) ιₚ) (dilate b F) =
        dilate (ιₚ ∘ b) Fp := by
      apply Units.ext; exact map_rescale ..
    have hpow : Units.map (MvPowerSeries.map (σ := InfinitePlace E × Unit) ιₚ)
          (dilate b F ^ 2 / F ^ (2 * M)) =
        (dilate (ιₚ ∘ b) Fp / Fp ^ M) ^ 2 := by
      rw [map_div, map_pow, map_pow, hdil, div_pow, ← pow_mul, mul_comm M 2]
      rfl
    rw [hpow, Units.val_pow_eq_pow_val]
  have hU₂_const : constantCoeff U₂ = 1 := by
    apply Subtype.ext
    have h := congrArg constantCoeff hU₂_eq
    rw [constantCoeff_subst_centered C.point.centered] at h
    have hrhs0 : constantCoeff ((dilate (ιₚ ∘ b) Fp / Fp ^ M :
        (MvPowerSeries (InfinitePlace E × Unit) ℂ_[p])ˣ) : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) = 1 := by
      have hmul := congrArg constantCoeff (show ((dilate (ιₚ ∘ b) Fp / Fp ^ M :
          (MvPowerSeries (InfinitePlace E × Unit) ℂ_[p])ˣ) : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) *
          (Fp : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) ^ M =
          rescale (ιₚ ∘ b) (Fp : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, div_mul_cancel]; rfl)
      rw [map_mul, map_pow, hFp0, one_pow, mul_one, origin_rescale, hFp0] at hmul
      exact hmul
    rw [map_pow, hrhs0, one_pow] at h
    simpa [seriesToCp, constantCoeff_map] using h
  -- Since `p ≠ 2`, take the unique square root `V₂` of `U₂` in `(valRingCp p)[[Y]]`.
  have h2_unit : IsUnit (2 : valRingCp p) := isUnit_integer_iff_norm_eq_one.2 <| by
    change ‖(2 : ℂ_[p])‖ = 1
    simpa using (hp.out.coprime_iff_not_dvd.2 fun h ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)).norm_natCast_eq_one ℂ_[p]
  obtain ⟨V₂, hV₂0, hV₂_sq⟩ := exists_sq_eq_of_constantCoeff_eq_one h2_unit U₂ hU₂_const
  have hV₂_eq : (seriesToCp V₂).subst C.point.param =
      ((dilate (ιₚ ∘ b) Fp / Fp ^ M : (MvPowerSeries (InfinitePlace E × Unit) ℂ_[p])ˣ) :
        MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) := by
    refine eq_of_sq_eq_of_constantCoeff_eq_one (by norm_num : (2 : ℂ_[p]) ≠ 0) ?_ ?_ ?_
    · rw [constantCoeff_subst_centered C.point.centered, seriesToCp, constantCoeff_map, hV₂0, map_one]
    · have hmul := congrArg constantCoeff (show ((dilate (ιₚ ∘ b) Fp / Fp ^ M :
          (MvPowerSeries (InfinitePlace E × Unit) ℂ_[p])ˣ) : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) *
          (Fp : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) ^ M =
          rescale (ιₚ ∘ b) (Fp : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, div_mul_cancel]; rfl)
      rw [map_mul, map_pow, hFp0, one_pow, mul_one, origin_rescale, hFp0] at hmul
      exact hmul
    · rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero C.point.centered), ← map_pow,
        coe_substAlgHom, show seriesToCp V₂ ^ 2 = seriesToCp (V₂ ^ 2) from (map_pow seriesToCp V₂ 2).symm,
        hV₂_sq, hU₂_eq]
  have hFp_law : rescale (ιₚ ∘ b) (Fp : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) =
      (Fp : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) ^ M * (seriesToCp V₂).subst C.point.param := by
    rw [hV₂_eq, mul_comm, ← Units.val_pow_eq_pow_val, ← Units.val_mul, div_mul_cancel]
    rfl
  -- Now transfer from `Fp` to `f` via `C.frame_eq : C.series.map ιₚ = rescale q f * C.frameUnit(param)`.
  have hG_eq : (G_ser : MvPowerSeries (InfinitePlace E × Unit) ℂ).map ιₚ =
      rescale (fun _ : InfinitePlace E × Unit ↦ (q : ℂ_[p]))
        (f : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) *
        (seriesToCp (C.frameUnit : MvPowerSeries Y (valRingCp p))).subst C.point.param := by
    change C.series.map ιₚ = _
    simpa only [coordinatePullback, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, substAlgHom_apply] using C.frame_eq
  have hd0_eq : ιₚ d0 = ((constantCoeff (C.frameUnit : MvPowerSeries Y (valRingCp p)) : valRingCp p) : ℂ_[p]) := by
    have h := congrArg constantCoeff hG_eq
    rw [constantCoeff_map, show constantCoeff (G_ser : MvPowerSeries (InfinitePlace E × Unit) ℂ) = d0 from hS0,
      map_mul, origin_rescale, hf0, one_mul, constantCoeff_subst_centered C.point.centered] at h
    simpa [seriesToCp, constantCoeff_map] using h
  have hcu : IsUnit (constantCoeff (C.frameUnit : MvPowerSeries Y (valRingCp p))) :=
    C.frameUnit.isUnit.map constantCoeff
  let u_norm : (MvPowerSeries Y (valRingCp p))ˣ :=
    Units.map (MvPowerSeries.C (σ := Y)).toMonoidHom hcu.unit⁻¹ * C.frameUnit
  have h_frame_rel : (Fp : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) =
      rescale (fun _ : InfinitePlace E × Unit ↦ (q : ℂ_[p]))
        (f : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) *
        (seriesToCp (u_norm : MvPowerSeries Y (valRingCp p))).subst C.point.param := by
    have hF_mul : (F : MvPowerSeries (InfinitePlace E × Unit) ℂ) * MvPowerSeries.C d0 =
        (G_ser : MvPowerSeries (InfinitePlace E × Unit) ℂ) := by
      change ((G_ser / c_ser : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ) :
        MvPowerSeries (InfinitePlace E × Unit) ℂ) *
        (c_ser : MvPowerSeries (InfinitePlace E × Unit) ℂ) = _
      rw [← Units.val_mul, div_mul_cancel]
    have hFp_mul := congrArg (MvPowerSeries.map ιₚ) hF_mul
    rw [map_mul, map_C, hG_eq] at hFp_mul
    change (Fp : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) * MvPowerSeries.C (ιₚ d0) = _ at hFp_mul
    have hinv_c : MvPowerSeries.C (σ := InfinitePlace E × Unit)
        (((hcu.unit⁻¹ : (valRingCp p)ˣ) : valRingCp p) : ℂ_[p]) *
        MvPowerSeries.C (σ := InfinitePlace E × Unit) (ιₚ d0) = 1 := by
      rw [← map_mul, hd0_eq, ← Subring.coe_mul,
        show (↑hcu.unit⁻¹ : valRingCp p) * constantCoeff (C.frameUnit : MvPowerSeries Y (valRingCp p)) = 1 from
          hcu.unit.inv_mul,
        Subring.coe_one, map_one]
    have h_res := congrArg (· * MvPowerSeries.C (σ := InfinitePlace E × Unit)
        (((hcu.unit⁻¹ : (valRingCp p)ˣ) : valRingCp p) : ℂ_[p])) hFp_mul
    rw [mul_assoc, mul_comm (MvPowerSeries.C (σ := InfinitePlace E × Unit) (ιₚ d0)),
      hinv_c, mul_one] at h_res
    rw [h_res, mul_assoc]
    congr 1
    change (seriesToCp (C.frameUnit : MvPowerSeries Y (valRingCp p))).subst C.point.param * _ =
      (seriesToCp (MvPowerSeries.C (↑hcu.unit⁻¹ : valRingCp p) *
        (C.frameUnit : MvPowerSeries Y (valRingCp p)))).subst C.point.param
    rw [seriesToCp, map_mul, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero C.point.centered),
      map_mul, coe_substAlgHom, map_C, subst_C, mul_comm]
    rfl
  -- Invert `u_norm` on the LHS of `hFp_law` using `h_end_star` to get
  -- `rescale (q * (ιₚ ∘ b)) f = (rescale q f) ^ M * (seriesToCp W_mid).subst C.point.param`.
  obtain ⟨u_star_inv, hu_star_inv⟩ := h_end_star (↑u_norm⁻¹ : MvPowerSeries Y (valRingCp p))
  have h_u_star_mul :
      rescale (ιₚ ∘ b) ((seriesToCp (u_norm : MvPowerSeries Y (valRingCp p))).subst C.point.param) *
        ((seriesToCp u_star_inv).subst C.point.param) = 1 := by
    have hb_eq : (fun x : InfinitePlace E × Unit ↦ ιₚ (Φ x.1 ((star δ : 𝓞 E) : E))) = (ιₚ ∘ b) := rfl
    rw [hb_eq] at hu_star_inv
    rw [← hu_star_inv, ← map_mul, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero C.point.centered),
      ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, map_one]
  let W_mid : MvPowerSeries Y (valRingCp p) :=
    (u_norm : MvPowerSeries Y (valRingCp p)) ^ M * V₂ * u_star_inv
  have h_mid :
      rescale (fun x : InfinitePlace E × Unit ↦ (q : ℂ_[p]) * (ιₚ ∘ b) x)
        (f : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p]) =
        (rescale (fun _ : InfinitePlace E × Unit ↦ (q : ℂ_[p]))
          (f : MvPowerSeries (InfinitePlace E × Unit) ℂ_[p])) ^ M *
          (seriesToCp W_mid).subst C.point.param := by
    have h1 := hFp_law
    rw [h_frame_rel, map_mul, rescale_rescale, mul_pow] at h1
    have h2 := congrArg (· * (seriesToCp u_star_inv).subst C.point.param) h1
    rw [mul_assoc, h_u_star_mul, mul_one] at h2
    have hscale_eq : (fun _ : InfinitePlace E × Unit ↦ (q : ℂ_[p])) * (ιₚ ∘ b) =
        fun x : InfinitePlace E × Unit ↦ (q : ℂ_[p]) * (ιₚ ∘ b) x := rfl
    rw [hscale_eq] at h2
    rw [h2]
    have hW_sub : (seriesToCp W_mid).subst C.point.param =
        ((seriesToCp (u_norm : MvPowerSeries Y (valRingCp p))).subst C.point.param) ^ M *
          (seriesToCp V₂).subst C.point.param * (seriesToCp u_star_inv).subst C.point.param := by
      dsimp only [W_mid]
      rw [seriesToCp, map_mul, map_mul, map_pow,
        ← coe_substAlgHom (hasSubst_of_constantCoeff_zero C.point.centered),
        map_mul, map_mul, map_pow]
    rw [hW_sub]
    ring
  -- Finally apply `rescale (q⁻¹)` and `h_inv_q` to remove `q`.
  obtain ⟨u_δ, hu_δ⟩ := h_inv_q W_mid
  refine ⟨u_δ, ?_⟩
  have hq_ne : (q : ℂ_[p]) ≠ 0 :=
    norm_ne_zero_iff.1 ((hq.norm_natCast_eq_one ℂ_[p]).trans_ne one_ne_zero)
  have h_back := congrArg (rescale (fun _ : InfinitePlace E × Unit ↦ (q : ℂ_[p])⁻¹)) h_mid
  rw [rescale_rescale, map_mul, map_pow, rescale_rescale, hu_δ] at h_back
  have hq1 : (fun x : InfinitePlace E × Unit ↦ (q : ℂ_[p]) * (ιₚ ∘ b) x) *
        (fun _ : InfinitePlace E × Unit ↦ (q : ℂ_[p])⁻¹) =
      fun x : InfinitePlace E × Unit ↦ ιₚ (Φ x.1 ((star δ : 𝓞 E) : E)) := by
    funext x
    change ((q : ℂ_[p]) * ιₚ (Φ x.1 ((star δ : 𝓞 E) : E))) * (q : ℂ_[p])⁻¹ = _
    rw [mul_comm, inv_mul_cancel_left₀ hq_ne]
  have hq2 : (fun _ : InfinitePlace E × Unit ↦ (q : ℂ_[p])) *
        (fun _ : InfinitePlace E × Unit ↦ (q : ℂ_[p])⁻¹) = 1 := by
    funext _; exact mul_inv_cancel₀ hq_ne
  rw [hq1, hq2, rescale_one, RingHom.id_apply] at h_back
  exact h_back

end FramePullbackLaw

/-! ### Section 3: Stage-direct `ERH.ThetaModel.upper` (all ranks) & `ERH.ThetaModel.level` upper inclusion -/

section StageUpperAndLevelUpper

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}
  {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {O κ ι : Type} [CommRing O] [ValuativeArc O]
  {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [ModuleObj (𝓞 (P.E s)) A]
  {U : Uniformisation A (P.Φ s × Unit → ℂ)} {L : LineBundle A.left κ}

/-- **Stage-direct rank-one factorization at ANY nonzero norm-similitude `δ : 𝓞 P.F` (`δ * star δ = M`,
EVEN WHEN `p ∣ M`!):**
given a cleared theta chart `C` at any prime-to-`p` level `q` (for `p ≠ 2`) with coordinate series
`C.point.param` over `P.Φ s × Unit` having invertible Jacobian and formal CM endomorphisms, every
rational translate `γ` cleared by `m * δ` (`p.Coprime m`) factors as `f ^ M * (seriesToCp H).subst param`. -/
theorem exists_stage_upper_rational_rankOne {q M : ℕ} {a : ℂ} {t : P.Φ s → ℂ}
    {f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ}
    (C : ClearedThetaChart (stdSpace (P.E s) Unit) (a • (stdSpace (P.E s) Unit).vacElem)
      U L q t f ι (P.Φ s × Unit))
    (hc : CenteredAtIdentity C.point.complexPoint) (hi : CenteredAtIdentity C.point.integralPoint)
    (hΛ : U.lattice = realLattice (P.E s) Unit) (hpar : L.picClass.ParallelogramLaw)
    (he : ∀ (b : 𝓞 (P.E s)) z, U.expMap (cmActionFock (P.E s) Unit b z) = b • U.expMap z)
    (hp2 : p ≠ 2) (hq : p.Coprime q)
    (hJ : (Matrix.of fun i j : P.Φ s × Unit ↦ coeff (Finsupp.single j 1) (C.point.param i)).det ≠ 0)
    (h_end : ∀ (b : 𝓞 (P.E s)) (H : MvPowerSeries (P.Φ s × Unit) (valRingCp p)),
      ∃ H' : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
        rescale (fun x : P.Φ s × Unit ↦ ιₚ (Φ x.1 (b : P.E s))) ((seriesToCp H).subst C.point.param) =
          (seriesToCp H').subst C.point.param)
    (hf0 : constantCoeff (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) = 1)
    {δ : 𝓞 P.F} (hM : M ≠ 0) (hδM : δ * star δ = (M : 𝓞 P.F))
    (hadj : ∀ x y : A ⟶ A,
      L.picClass.pairing x (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) • y) =
        L.picClass.pairing (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ • x) y)
    {m : ℕ} (hm : p.Coprime m) {γ : Unit → P.E s}
    (hclear : (m : P.E s) • ((algebraMap P.F (P.E s) (δ : P.F)) • γ) ∈ idealLattice (P.E s) Unit) :
    ∃ H : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
      ((a • (stdSpace (P.E s) Unit).jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * t τ)
          ((stdSpace (P.E s) Unit).finHeisenbergOp (finiteImage γ)
            (stdSpace (P.E s) Unit).vacElem)).map ιₚ) =
        (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) ^ M * (seriesToCp H).subst C.point.param := by
  let W := stdSpace (P.E s) Unit
  let φ : 𝒮 W := a • W.vacElem
  have hφ_fin : φ ∈ W.finitePart := W.finitePart.smul_mem a W.vacElem_mem_finitePart
  let δE : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ
  have hstar_δE : star δE = algebraMap (𝓞 P.F) (𝓞 (P.E s)) (star δ) := by
    apply RingOfIntegers.ext
    change (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ)).val =
      algebraMap P.F (P.E s) (star δ).val
    rw [New.coe_star_ringOfIntegers, New.coe_star_ringOfIntegers]
    exact (New.map_star_CM (algebraMap P.F (P.E s)) (δ : P.F)).symm
  have hδE_M : δE * star δE = (M : 𝓞 (P.E s)) := by
    rw [hstar_δE, ← map_mul, hδM, map_natCast]
  have hδE_ne : δE ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hδE_M
    exact hM (Nat.cast_eq_zero.1 hδE_M.symm)
  have hqm : p.Coprime (q * m) := hq.mul_right hm
  have hqm0 : q * m ≠ 0 := fun h0 ↦ hp.out.ne_one (by simpa [h0] using hqm)
  let b : 𝓞 (P.E s) := (m : 𝓞 (P.E s)) * star δE
  let c_end : 𝓞 (P.E s) := (q : 𝓞 (P.E s)) * b
  have hc_eq : c_end = ((q * m : ℕ) : 𝓞 (P.E s)) * star δE := by
    simp [c_end, b, Nat.cast_mul, mul_assoc]
  have hstar_c : star c_end = ((q * m : ℕ) : 𝓞 (P.E s)) * δE := by
    rw [hc_eq, star_mul', star_natCast, star_star, mul_comm]
  have hc_ne : c_end ≠ 0 := by
    rw [hc_eq]
    exact mul_ne_zero (Nat.cast_ne_zero.2 hqm0) (by simpa using hδE_ne)
  have hclear_c : ((star c_end : 𝓞 (P.E s)) : P.E s) • γ ∈ idealLattice (P.E s) Unit := by
    rw [hstar_c]
    have h1 : ((q : ℕ) • ((m : P.E s) • (algebraMap P.F (P.E s) (δ : P.F) • γ))) ∈
        idealLattice (P.E s) Unit := (idealLattice (P.E s) Unit).nsmul_mem hclear q
    simpa [Nat.cast_mul, mul_smul, ← Nat.cast_smul_eq_nsmul (P.E s), δE] using h1
  have hadj_c (x y : A ⟶ A) : L.picClass.pairing x (c_end • y) =
      L.picClass.pairing (star c_end • x) y := by
    rw [hstar_c, hc_eq, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
      Variety.pairing_comm x, hpar.pairing_nsmul_left, Variety.pairing_comm _ x, hadj,
      hpar.pairing_nsmul_left]
  -- Pull `C.coords` back along `u := b • 𝟙 A` to get an integral section `s'` directly in `(valRingCp p)[[param]]`.
  let Q := cmActionFock (P.E s) Unit b
  let u : A ⟶ A := b • 𝟙 A
  let d_scale (τ : P.Φ s) : ℂ := (q : ℂ) * Φ τ (b : P.E s)
  have hQ (z) : atGeneric U.expMap (Q z) = atGeneric U.expMap z ≫ u.left := by
    change ValuativeArc.genericPt ≫ (U.expMap (cmActionFock (P.E s) Unit b z)).left =
      (ValuativeArc.genericPt ≫ (U.expMap z).left) ≫ u.left
    rw [he, Category.assoc, ← Over.comp_left,
      show U.expMap z ≫ u = b • U.expMap z by
        dsimp only [u]; rw [ModuleObj.comp_smul, Category.comp_id]]
  have hlat (l) (hl : l ∈ U.lattice) : Q l ∈ U.lattice := by
    rw [hΛ] at hl ⊢
    exact (isHermitianAction_realLattice (P.E s) Unit).map_mem b l hl
  have hqa (z) : q • Q z = cmActionFock (P.E s) Unit c_end z := by
    ext x; simp [Q, c_end, nsmul_eq_mul, Pi.smul_apply]
  have hform : pullForm Q (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm (P.Φ s × Unit))) =
      pullForm (cmActionFock (P.E s) Unit c_end) (fockForm _) := by
    ext z w
    change fockForm _ (q • Q z) (q • Q w) = _
    rw [hqa, hqa]; rfl
  let H_cm : HasThetaCoords U.lattice (atGeneric U.expMap) (C.line.pull u.left)
      (pullForm (cmActionFock (P.E s) Unit c_end) (fockForm _)) (C.char ∘ Q) (C.theta ∘ Q) :=
    hform ▸ C.coords.pull Q hQ hlat
  have hclass_cm : (C.line.pull u.left).picClass = (L.pull (c_end • 𝟙 A).left).picClass := by
    rw [← Pic.pull_picClass, C.pulled, ← Pic.pull_picClass, ← Pic.pull_comp, ← Over.comp_left]
    simp [u, c_end, comp_nsmul, mul_smul, Nat.cast_smul_eq_nsmul, Pic.pull_picClass]
  obtain ⟨s_base, hs_base⟩ := C.baseSection
  have hbase_cm : Space.entireTheta φ ∘ cmActionFock (P.E s) Unit c_end ∈
      LinearMap.range (thetaEval H_cm) := by
    refine ⟨pullSections (f := u.left) (RingHom.id O) (by simp) rfl s_base,
      (thetaEval_eq_iff H_cm _ _).2 fun i z h ↦ ?_⟩
    change s_base.val i _ (atGeneric U.expMap z ≫ u.left) =
      Space.entireTheta φ (cmActionFock (P.E s) Unit c_end z) / _
    rw [← hQ, ← hqa]
    exact (thetaEval_eq_iff C.coords _ _).1 hs_base i (Q z) h
  obtain ⟨s', hs'⟩ := exists_section_finHeisenbergOp_of_cm_model W c_end hc_ne hΛ he hadj_c
    hclass_cm H_cm (fun l hl ↦ C.periodChar _ (hlat l hl)) hbase_cm γ hclear_c
  let F_ser := rescale (fun x : P.Φ s × Unit ↦ Φ x.1 (b : P.E s)) C.series
  have hF_ser (v) : alongLine v F_ser = taylorAtZero
      (fun c : ℂ ↦ (C.theta ∘ Q) (c • ((fun x ↦ t x.1) * v)) C.index) := by
    let v' (x : P.Φ s × Unit) := Φ x.1 (b : P.E s) * v x
    rw [show alongLine v F_ser = alongLine v' C.series by
        simp [alongLine, F_ser, v', rescale_rescale, Pi.mul_def], C.readsFrame]
    congr 1; funext c
    apply congrArg (fun z ↦ C.theta z C.index)
    ext x
    change c * (t x.1 * (Φ x.1 (b : P.E s) * v x)) = Φ x.1 (b : P.E s) * (c * (t x.1 * v x))
    ring
  have hco := hc.landsIn_endomorphism C.complexOpen u
  have hio := hi.landsIn_endomorphism C.integralOpen u
  have haxis (z) : cmActionFock (P.E s) Unit c_end z = fun x ↦ d_scale x.1 * z x := by
    ext x; simp [c_end, d_scale, mul_assoc]
  have hj := jetSeriesPi_eq_frame_mul_section_diagonal U W (W.finHeisenbergOp_mem_finitePart _ hφ_fin)
    d_scale t H_cm s' C.index (by simpa using C.nonzero) C.point.complexPoint hco C.point.reads
    F_ser hF_ser (fun z hz ↦ by rw [← haxis]; exact hs' C.index z hz)
  -- `s'` evaluated at `C.point.complexPoint` lies directly in `range (coordinatePullback C.point.param)`!
  obtain ⟨H_sec, hH_sec⟩ := C.point.regular_mem (s'.prop.1.1 C.index) hco hio
  -- `rescale b C.frameUnit(param)` also lies in `range (coordinatePullback C.point.param)` via `h_end b`!
  obtain ⟨H_fu, hH_fu⟩ := h_end b (C.frameUnit : MvPowerSeries (P.Φ s × Unit) (valRingCp p))
  -- Combine into `(W.jetSeriesPi ((q*m) * Φ(star δ) * t) ...).map ιₚ = rescale ((q*m) * Φ(star δ)) f * (H_fu * H_sec)(param)`.
  have h_raw :
      ((a • W.jetSeriesPi (fun τ ↦ ((q * m : ℕ) : ℂ) *
          (Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * t τ))
        (W.finHeisenbergOp (finiteImage γ) W.vacElem)).map ιₚ) =
        rescale (fun x : P.Φ s × Unit ↦ ((q * m : ℕ) : ℂ_[p]) *
          ιₚ (Φ x.1 ((star δE : 𝓞 (P.E s)) : P.E s))) (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) *
        (seriesToCp (H_fu * H_sec)).subst C.point.param := by
    have h_op : a • W.jetSeriesPi (fun τ ↦ d_scale τ * t τ) (W.finHeisenbergOp (finiteImage γ) W.vacElem) =
        W.jetSeriesPi (fun τ ↦ d_scale τ * t τ) (W.finHeisenbergOp (finiteImage γ) φ) := by
      simp only [φ, map_smul]
    have h_d_eq : (fun τ : P.Φ s ↦ d_scale τ * t τ) =
        fun τ ↦ ((q * m : ℕ) : ℂ) * (Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * t τ) := by
      funext τ
      have h_coe : ((star δE : 𝓞 (P.E s)) : P.E s) = algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F) := by
        rw [hstar_δE]; rfl
      simp only [d_scale, b, Nat.cast_mul, map_mul, map_natCast, h_coe]
      ring
    rw [← h_d_eq, h_op, hj, map_mul]
    dsimp only [F_ser]
    rw [map_rescale, C.frame_eq, map_mul, rescale_rescale, ← hH_sec]
    simp only [coordinatePullback, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      substAlgHom_apply, Function.comp_def]
    rw [hH_fu, mul_assoc, seriesToCp, map_mul,
      ← coe_substAlgHom (hasSubst_of_constantCoeff_zero C.point.centered), map_mul]
    congr 3
    funext x
    change (q : ℂ_[p]) * ιₚ (Φ x.1 (b : P.E s)) =
      ((q * m : ℕ) : ℂ_[p]) * ιₚ (Φ x.1 ((star δE : 𝓞 (P.E s)) : P.E s))
    have hb_coe : (b : P.E s) = (m : P.E s) * ((star δE : 𝓞 (P.E s)) : P.E s) := by
      simp [b]
    rw [hb_coe, map_mul, map_natCast, map_mul, map_natCast, Nat.cast_mul]
    ring
  -- Remove `q * m` via `exists_rescale_inv_nat_subst` (`p.Coprime (q * m)`).
  obtain ⟨H_div, hH_div⟩ := exists_rescale_inv_nat_subst C.point.centered hJ C.point.addition hqm
    (H_fu * H_sec)
  have hqm_ne : ((q * m : ℕ) : ℂ_[p]) ≠ 0 :=
    norm_ne_zero_iff.1 ((hqm.norm_natCast_eq_one ℂ_[p]).trans_ne one_ne_zero)
  have h_unscaled :
      ((a • W.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * t τ)
          (W.finHeisenbergOp (finiteImage γ) W.vacElem)).map ιₚ) =
        rescale (fun x : P.Φ s × Unit ↦ ιₚ (Φ x.1 ((star δE : 𝓞 (P.E s)) : P.E s)))
          (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) *
        (seriesToCp H_div).subst C.point.param := by
    have h1 := congrArg (rescale (fun _ : P.Φ s × Unit ↦ ((q * m : ℕ) : ℂ_[p])⁻¹)) h_raw
    rw [W.jetSeriesPi_mul_eq_rescale (fun _ ↦ ((q * m : ℕ) : ℂ)), smul_eq_C_mul, map_mul, map_C,
      map_rescale, map_mul, rescale_rescale, map_mul, rescale_rescale, hH_div] at h1
    have hC_res : rescale (fun _ : P.Φ s × Unit ↦ ((q * m : ℕ) : ℂ_[p])⁻¹)
        (MvPowerSeries.C (ιₚ a)) = MvPowerSeries.C (ιₚ a) := by
      rw [rescale_eq_subst, subst_C]
    have hinv1 : (ιₚ ∘ fun _ : P.Φ s × Unit ↦ ((q * m : ℕ) : ℂ)) *
        (fun _ : P.Φ s × Unit ↦ ((q * m : ℕ) : ℂ_[p])⁻¹) = 1 := by
      funext _
      change ιₚ ((q * m : ℕ) : ℂ) * ((q * m : ℕ) : ℂ_[p])⁻¹ = 1
      rw [map_natCast, mul_inv_cancel₀ hqm_ne]
    have hinv2 : (fun x : P.Φ s × Unit ↦ ((q * m : ℕ) : ℂ_[p]) *
          ιₚ (Φ x.1 ((star δE : 𝓞 (P.E s)) : P.E s))) *
        (fun _ : P.Φ s × Unit ↦ ((q * m : ℕ) : ℂ_[p])⁻¹) =
        fun x : P.Φ s × Unit ↦ ιₚ (Φ x.1 ((star δE : 𝓞 (P.E s)) : P.E s)) := by
      funext x
      change (((q * m : ℕ) : ℂ_[p]) * ιₚ (Φ x.1 ((star δE : 𝓞 (P.E s)) : P.E s))) *
        ((q * m : ℕ) : ℂ_[p])⁻¹ = _
      rw [mul_comm, inv_mul_cancel_left₀ hqm_ne]
    rw [hC_res, hinv1, rescale_one, RingHom.id_apply, hinv2] at h1
    rw [smul_eq_C_mul, map_mul, map_C]
    exact h1
  -- Finally apply the Section 2 norm-similitude frame pullback law (`exists_rescale_star_frame_eq_pow_mul`)!
  obtain ⟨u_δ, hu_δ⟩ := exists_rescale_star_frame_eq_pow_mul C hc hi hΛ hpar he hp2 hq hδE_M hadj
    (exists_rescale_inv_nat_subst C.point.centered hJ C.point.addition hq) (h_end (star δE)) hf0
  refine ⟨u_δ * H_div, ?_⟩
  rw [h_unscaled, hu_δ, mul_assoc, seriesToCp, map_mul,
    ← coe_substAlgHom (hasSubst_of_constantCoeff_zero C.point.centered), map_mul]

/-- **Stage-direct ALL-RANK `ERH.ThetaModel.upper` (Field 2) from a single cleared stage chart
(ZERO `ERH.HostTheta P`, WORKS EVEN WHEN `p ∣ M`!):**
given `U, X` over `K` with `C.point.param = rename X` and `f = rename U` at `p`, proves the exact
Field 2 factorization for EVERY rank `n` and EVERY standard space `V : Space (P.E s) n ε`. -/
theorem exists_stage_upper_allRank {q M : ℕ} {K : IntermediateField ℚ ℂ} {a : ℂ} {t : P.Φ s → ℂ}
    {U_K : MvPowerSeries (P.Φ s) K} {X_K : P.Φ s → MvPowerSeries (P.Φ s) K}
    (hU₀ : constantCoeff (U_K.map (ιₚ.comp K.val.toRingHom)) = 1)
    (hX₀ : ∀ τ : P.Φ s, constantCoeff (X_K τ) = 0)
    (hX_lin : (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X_K τ)).det ≠ 0)
    (f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ)
    (hf_eq : (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) =
      rename (fun τ : P.Φ s ↦ (τ, ())) (U_K.map (ιₚ.comp K.val.toRingHom)))
    (C : ClearedThetaChart (stdSpace (P.E s) Unit) (a • (stdSpace (P.E s) Unit).vacElem)
      U L q t f ι (P.Φ s × Unit))
    (hparam_eq : C.point.param = fun y : P.Φ s × Unit ↦
      rename (fun τ' : P.Φ s ↦ (τ', y.2)) ((X_K y.1).map (ιₚ.comp K.val.toRingHom)))
    (hc : CenteredAtIdentity C.point.complexPoint) (hi : CenteredAtIdentity C.point.integralPoint)
    (hΛ : U.lattice = realLattice (P.E s) Unit) (hpar : L.picClass.ParallelogramLaw)
    (he : ∀ (b : 𝓞 (P.E s)) z, U.expMap (cmActionFock (P.E s) Unit b z) = b • U.expMap z)
    (hp2 : p ≠ 2) (hq : p.Coprime q)
    (h_end : ∀ (b : 𝓞 (P.E s)) (H : MvPowerSeries (P.Φ s × Unit) (valRingCp p)),
      ∃ H' : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
        rescale (fun x : P.Φ s × Unit ↦ ιₚ (Φ x.1 (b : P.E s))) ((seriesToCp H).subst C.point.param) =
          (seriesToCp H').subst C.point.param)
    {δ : 𝓞 P.F} (hM : M ≠ 0) (hδM : δ * star δ = (M : 𝓞 P.F))
    (hadj : ∀ x y : A ⟶ A,
      L.picClass.pairing x (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) • y) =
        L.picClass.pairing (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ • x) y)
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd]
    {x : n → 𝔸f (P.E s)}
    (hx : ∀ (i : n) (w : FinPlace (P.E s)), ↑p ∈ w.asIdeal →
      Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s))
        (algebraMap P.F (P.E s) (δ : P.F)) * x i)) ≤ 1) :
    ∃ H : MvPowerSeries (P.Φ s × n) (valRingCp p),
      ((a ^ Fintype.card n • V.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * t τ)
          (V.finHeisenbergOp x V.vacElem)).map ιₚ) =
        (∏ i : n, (rename (fun τ ↦ (τ, i)) (U_K.map (ιₚ.comp K.val.toRingHom))) ^ M) *
        (H.map (valRingCp p).subtype).subst
          (fun y : P.Φ s × n ↦ rename (fun τ' ↦ (τ', y.2))
            ((X_K y.1).map (ιₚ.comp K.val.toRingHom))) := by
  have hf0 : constantCoeff (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) = 1 := by
    rw [hf_eq, constantCoeff_rename, hU₀]
  have hJ : (Matrix.of fun i j : P.Φ s × Unit ↦ coeff (Finsupp.single j 1) (C.point.param i)).det ≠ 0 := by
    let e : P.Φ s ≃ P.Φ s × Unit := (Equiv.prodPUnit (P.Φ s)).symm
    have hmat : (Matrix.of fun i j : P.Φ s × Unit ↦ coeff (Finsupp.single j 1) (C.point.param i)) =
        Matrix.reindex e e ((Matrix.of fun τ τ' : P.Φ s ↦
          coeff (Finsupp.single τ' 1) (X_K τ)).map (ιₚ.comp K.val.toRingHom)) := by
      ext ⟨τ, ⟨⟩⟩ ⟨τ', ⟨⟩⟩
      simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
        e, Equiv.symm_symm, Equiv.prodPUnit_apply, hparam_eq]
      let emb : P.Φ s ↪ P.Φ s × Unit := ⟨fun σ ↦ (σ, ()), fun _ _ h ↦ (Prod.mk.inj h).1⟩
      have hsingle : Finsupp.single (τ', ()) 1 = (Finsupp.single τ' 1).embDomain emb :=
        (Finsupp.embDomain_single emb τ' 1).symm
      change coeff (Finsupp.single (τ', ()) 1)
          (rename emb ((X_K τ).map (ιₚ.comp K.val.toRingHom))) = _
      rw [hsingle, coeff_embDomain_rename, coeff_map]
    rw [hmat, Matrix.det_reindex_self, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero (ιₚ.comp K.val.toRingHom)).2 hX_lin
  refine New.exists_upper_factorization_of_rankOne V a
    (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * t τ)
    (U_K.map (ιₚ.comp K.val.toRingHom))
    (fun τ ↦ (X_K τ).map (ιₚ.comp K.val.toRingHom))
    (fun τ ↦ by rw [constantCoeff_map, hX₀ τ, map_zero]) M x fun i ↦ ?_
  -- Reduce the rank-1 adelic translate `fun _ ↦ x i` to a rational translate `γ` cleared by `m * δ`!
  let W₁ := stdSpace (P.E s) Unit
  let x₁ : Unit → 𝔸f (P.E s) := fun _ ↦ x i
  have hx₁ : x₁ ∈ Parameters.integralAfter (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ)
      (fun w ↦ (p : 𝓞 (P.E s)) ∈ w.asIdeal) := fun _ w hw ↦ hx i w hw
  obtain ⟨γ, m, hγ_eq, hm, hclear⟩ :=
    Parameters.exists_rho_finiteImage_eq_and_coprime_mul_mem W₁.vacElem_mem_finitePart hx₁
  have hclear' : (m : P.E s) • ((algebraMap P.F (P.E s) (δ : P.F)) • γ) ∈
      idealLattice (P.E s) Unit := mem_idealLattice.2 hclear
  obtain ⟨H₁, hH₁⟩ := exists_stage_upper_rational_rankOne C hc hi hΛ hpar he hp2 hq hJ h_end
    hf0 hM hδM hadj hm hclear'
  let c_phase : ℂ := stdLattice.semichar x₁ / stdLattice.semichar (finiteImage γ)
  have hphase_op : W₁.finHeisenbergOp x₁ W₁.vacElem =
      c_phase • W₁.finHeisenbergOp (finiteImage γ) W₁.vacElem := by
    simp only [Space.finHeisenbergOp, _root_.smul_apply, smul_smul, hγ_eq, c_phase]
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.1
      ((stdLattice.isOfFinOrder_semichar _).norm_eq_one.trans_ne one_ne_zero))]
  have hc_norm : ‖ιₚ c_phase‖ = 1 := by
    have hnorm (v : Unit → 𝔸f (P.E s)) : ‖ιₚ (stdLattice.semichar v)‖ = 1 :=
      ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder (stdLattice.isOfFinOrder_semichar v)).norm_eq_one
    simp only [c_phase, map_div₀, norm_div, hnorm, div_one]
  let c_int : valRingCp p := ⟨ιₚ c_phase, hc_norm.le⟩
  refine ⟨MvPowerSeries.C c_int * H₁, ?_⟩
  rw [Fintype.card_unique, pow_one, Fintype.prod_unique, hphase_op, (W₁.jetSeriesPi _).map_smul,
    smul_comm a c_phase, smul_eq_C_mul, map_mul, map_C, hH₁, hf_eq, hparam_eq]
  change MvPowerSeries.C (ιₚ c_phase) * (_ * (seriesToCp H₁).subst _) =
    _ * (seriesToCp (MvPowerSeries.C c_int * H₁)).subst _
  rw [seriesToCp, map_mul, map_C,
    ← coe_substAlgHom (hasSubst_of_constantCoeff_zero fun y ↦ by
      rw [constantCoeff_rename, constantCoeff_map, hX₀, map_zero]),
    map_mul, coe_substAlgHom, subst_C]
  change MvPowerSeries.C (ιₚ c_phase) * (_ * _) = _ * (MvPowerSeries.C (ιₚ c_phase) * _)
  ring

/-- **Stage-direct Field 3 (`ERH.ThetaModel.level`) UPPER INCLUSION for EVERY totally real `k`,
EVERY copy count `t` (in particular `t = 12`), and ALL `2 ^ [k : ℚ]` mixed Case A / Case B profiles:**
combines `exists_stage_upper_allRank` (which works EVEN WHEN `p ∣ p₀ * p₁`!) with
`New.Space.span_jetTrunc_modDatum_le_smul_jetFrameLattice` (`IntegralVacuum.lean:3547`). -/
theorem span_jetTrunc_modDatum_le_of_stageClearedChart {q : ℕ} {K : IntermediateField ℚ ℂ}
    {a : ℂ} {t : P.Φ s → ℂ} {U_K : MvPowerSeries (P.Φ s) K} {X_K : P.Φ s → MvPowerSeries (P.Φ s) K}
    (hU₀ : constantCoeff (U_K.map (ιₚ.comp K.val.toRingHom)) = 1)
    (hX₀ : ∀ τ : P.Φ s, constantCoeff (X_K τ) = 0)
    (hX_lin : (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X_K τ)).det ≠ 0)
    (f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ)
    (hf_eq : (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) =
      rename (fun τ : P.Φ s ↦ (τ, ())) (U_K.map (ιₚ.comp K.val.toRingHom)))
    (C : ClearedThetaChart (stdSpace (P.E s) Unit) (a • (stdSpace (P.E s) Unit).vacElem)
      U L q t f ι (P.Φ s × Unit))
    (hparam_eq : C.point.param = fun y : P.Φ s × Unit ↦
      rename (fun τ' : P.Φ s ↦ (τ', y.2)) ((X_K y.1).map (ιₚ.comp K.val.toRingHom)))
    (hc : CenteredAtIdentity C.point.complexPoint) (hi : CenteredAtIdentity C.point.integralPoint)
    (hΛ : U.lattice = realLattice (P.E s) Unit) (hpar : L.picClass.ParallelogramLaw)
    (he : ∀ (b : 𝓞 (P.E s)) z, U.expMap (cmActionFock (P.E s) Unit b z) = b • U.expMap z)
    (hq : p.Coprime q)
    (h_end : ∀ (b : 𝓞 (P.E s)) (H : MvPowerSeries (P.Φ s × Unit) (valRingCp p)),
      ∃ H' : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
        rescale (fun x : P.Φ s × Unit ↦ ιₚ (Φ x.1 (b : P.E s))) ((seriesToCp H).subst C.point.param) =
          (seriesToCp H').subst C.point.param)
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (hadj : ∀ x y : A ⟶ A,
      L.picClass.pairing x (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) β) • y) =
        L.picClass.pairing (algebraMap (𝓞 P.F) (𝓞 (P.E s)) β • x) y)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))))
    (n' : Type) [Fintype n'] [DecidableEq n']
    (D : ℕ) {c_v : ℂ_[p]} (hc_v : 1 ≤ ‖c_v‖) :
    let W := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) n')
    let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
    let c_ratio : ℂ_[p] := c_v / ιₚ D_β
    let f_pow : MvPowerSeries (P.Φ s × n' × Unit) ℂ_[p] :=
      ∏ b : n', rename (fun τ ↦ (τ, b, ())) ((U_K.map (ιₚ.comp K.val.toRingHom)) ^ (p₀ * p₁))
    let X_n' : P.Φ s × n' × Unit → MvPowerSeries (P.Φ s × n' × Unit) ℂ_[p] :=
      fun y ↦ rename (fun τ' ↦ (τ', y.2.1, ())) ((X_K y.1).map (ιₚ.comp K.val.toRingHom))
    Submodule.span (valRingCp p)
      (Set.range fun y₀ : Matrix n' Unit 𝔪.ResidueRing ↦
        JetModuleCriterion.jetTrunc D
          (((a ^ Fintype.card n' • W.jetSeriesPi
              (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * t τ)
              (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) n') 𝔪
                (Pi.single y₀ 1) Fock.vacVector)).map ιₚ))) ≤
    Submodule.map
      ((LinearMap.lsmul ℂ_[p] (JetModuleCriterion.JetSpace (P.Φ s × n' × Unit) D ℂ_[p])
        (c_ratio ^ Fintype.card n')).restrictScalars (valRingCp p))
      (JetModuleCriterion.jetFrameLattice (R := valRingCp p) D f_pow (T := X_n')
        (fun y ↦ by rw [constantCoeff_rename, constantCoeff_map, hX₀, map_zero])) := by
  have hspl : SplitsCompletely (P.E s) p := hp_lvl.elim (fun h ↦ h ▸ hspl₀) (fun h ↦ h ▸ hspl₁)
  have hp2 : p ≠ 2 := ERH.VacuumDescent.ne_two_of_splitsCompletely P s hspl
  have hM : p₀ * p₁ ≠ 0 := mul_ne_zero hp₀.ne_zero hp₁.ne_zero
  let ι_FE : 𝓞 P.F →+* 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s))
  let βE : 𝓞 (P.E s) := ι_FE β
  have hstar_ι (x : 𝓞 P.F) : star (ι_FE x) = ι_FE (star x) := by
    apply RingOfIntegers.ext
    change (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) x)).val = algebraMap P.F (P.E s) (star x).val
    rw [New.coe_star_ringOfIntegers, New.coe_star_ringOfIntegers]
    exact (New.map_star_CM (algebraMap P.F (P.E s)) (x : P.F)).symm
  have hβE_M : βE * star βE = ((p₀ * p₁ : ℕ) : 𝓞 (P.E s)) := by
    rw [hstar_ι, ← map_mul, hβ_norm, map_natCast]
  have hβE_ne0 : βE ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hβE_M; exact hM (Nat.cast_eq_zero.1 hβE_M.symm)
  have : NeZero βE := ⟨hβE_ne0⟩
  have hβ_cop' : IsCoprime β (star β) := by
    rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]; exact hβ_cop
  have hβE_cop : IsCoprime βE (star βE) := by rw [hstar_ι]; exact hβ_cop'.map ι_FE
  have hβE_ne_star : βE ≠ star βE := fun heq ↦ by
    have htop : Ideal.span ({βE} : Set (𝓞 (P.E s))) = ⊤ := by
      have h1 : Ideal.span ({βE} : Set (𝓞 (P.E s))) ⊔ Ideal.span ({star βE} : Set (𝓞 (P.E s))) = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_span_singleton_iff βE (star βE)).2 hβE_cop)
      rwa [← heq, sup_idem] at h1
    have hunit : IsUnit βE := Ideal.span_singleton_eq_top.1 htop
    have hunit_M : IsUnit ((p₀ * p₁ : ℕ) : 𝓞 (P.E s)) := by
      rw [← hβE_M]; exact hunit.mul (heq ▸ hunit)
    have h_abs := Ideal.absNorm_span_singleton ((p₀ * p₁ : ℕ) : 𝓞 (P.E s))
    rw [Ideal.span_singleton_eq_top.2 hunit_M, Ideal.absNorm_top, Algebra.norm_natCast,
      RingOfIntegers.rank] at h_abs
    have hgt : 1 < (p₀ * p₁) ^ Module.finrank ℚ (P.E s) :=
      one_lt_pow₀ (by nlinarith [hp₀.two_le, hp₁.two_le]) Module.finrank_pos.ne'
    have h_nat : (p₀ * p₁) ^ Module.finrank ℚ (P.E s) = 1 := by
      have h1 : (((p₀ * p₁ : ℕ) : ℤ) ^ Module.finrank ℚ (P.E s)).natAbs = 1 := by
        simpa [Nat.cast_mul] using h_abs.symm
      rw [Int.natAbs_pow, Int.natAbs_natCast] at h1; exact h1
    omega
  have h_spec := New.Space.span_jetTrunc_modDatum_le_smul_jetFrameLattice
    (E := P.E s) (n := Unit) (n' := n') (p := p) (β := βE) hβE_ne_star hβE_cop hM hβE_M h𝔪 D a t
    (∏ b : n', rename (fun τ ↦ (τ, b, ())) ((U_K.map (ιₚ.comp K.val.toRingHom)) ^ (p₀ * p₁)))
    (X := fun y : P.Φ s × n' × Unit ↦ rename (fun τ' ↦ (τ', y.2.1, ()))
      ((X_K y.1).map (ιₚ.comp K.val.toRingHom)))
    (fun y ↦ by rw [constantCoeff_rename, constantCoeff_map, hX₀, map_zero]) hc_v
    (fun v₀ hv₀ ↦ by
      have h_all := exists_stage_upper_allRank hU₀ hX₀ hX_lin f hf_eq C hparam_eq hc hi hΛ hpar he
        hp2 hq h_end hM hβ_norm hadj ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) n'))
        (x := finiteImage (-v₀)) (fun i w _ ↦ by
          have hmem : finiteImage ((βE : P.E s) • v₀) i ∈ Ô (P.E s) := mem_idealLattice.1 hv₀ i
          have hneg : finiteImage ((βE : P.E s) • (-v₀)) i ∈ Ô (P.E s) := by
            rw [smul_neg, map_neg]; exact neg_mem hmem
          have heq : algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) (β : P.F)) *
              finiteImage (-v₀) i = finiteImage ((βE : P.E s) • (-v₀)) i := by
            have hβ_coe : (βE : P.E s) = algebraMap P.F (P.E s) (β : P.F) := rfl
            change algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) (β : P.F)) *
                ((WeilData.α (E := P.E s))⁻¹.val * algebraMap (P.E s) (𝔸f (P.E s)) (-v₀ i)) =
              (WeilData.α (E := P.E s))⁻¹.val *
                algebraMap (P.E s) (𝔸f (P.E s)) ((βE : P.E s) * (-v₀ i))
            rw [hβ_coe, map_mul]
            ring
          rw [heq]
          exact mem_Ô.1 hneg w)
      obtain ⟨H, hH⟩ := h_all
      refine ⟨H, ?_⟩
      have hcard : Fintype.card (n' × Unit) = Fintype.card n' * Fintype.card Unit := Fintype.card_prod _ _
      have hstar_coe : star (βE : P.E s) = algebraMap P.F (P.E s) ((star β : 𝓞 P.F) : P.F) := by
        rw [← New.coe_star_ringOfIntegers, hstar_ι]; rfl
      have hf_prod : (∏ i : n' × Unit, (rename (fun τ ↦ (τ, i))
          (U_K.map (ιₚ.comp K.val.toRingHom))) ^ (p₀ * p₁)) =
          ∏ b : n', rename (fun τ ↦ (τ, b, ())) ((U_K.map (ιₚ.comp K.val.toRingHom)) ^ (p₀ * p₁)) := by
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        rw [Fintype.prod_unique, map_pow]
      rw [hcard] at hH
      rw [hstar_coe, hH, hf_prod])
  have hβ_coe : (βE : P.E s) = algebraMap P.F (P.E s) (β : P.F) := rfl
  simpa only [Fintype.card_unique, mul_one, hβ_coe] using h_spec

end StageUpperAndLevelUpper

/-! ### Section 4: Unified Stage-Direct General-`k` `ERH.ThetaModel` Constructor

Assembles ALL FIVE FIELDS (`frame`, `upper`, `level`, `split_unit`, `torsion_readings`), `TM.v = 1`,
and `chart.sectionFunction D.section = TM.F_vac` (`hvac`) for EVERY totally real field `k` and
EVERY stage `s` directly from the chosen physical CM stage model `D : PrincipalThetaModel K₀` —
with:
* **ZERO `ERH.HostTheta P`** (bypassing T5.j completely via Section 3's stage-direct `upper`!),
* **ZERO universal `TheoremOfTheCube (Spec (𝓞 K₀))`** (single-line complex-fibre `cube_fib` via
  `CubeDedekindUniqueness.ParallelogramLaw.of_pull_fibre_cubeLaw`),
* **ZERO `ReducedThetaStructure` / `PrincipalWeilComparison` / `hpair`** (zero-pairing
  `PrincipalThetaModel.principalScalar_spec_and_torsion_readings`),
* **ZERO `frame_one` / `frame_two` / `B_K` / `x_K` / `hread`** (`exists_frame_one_of_signedCharts_etaleChart_of_normalizedBasis`
  + `ThetaModelFrame.exists_of_torsion_readings`),
* **ZERO `level` upper inclusion** (`span_jetTrunc_modDatum_le_of_stageClearedChart`, covering ALL
  `2 ^ [k : ℚ]` mixed cases simultaneously even when `p ∣ p₀ * p₁`!).

The ONLY residual model obligations exposed are:
1. The physical CM stage model `D : PrincipalThetaModel K₀` with `[ModuleObj (𝓞 (P.E s)) D.group]`,
   complex-fibre `cube_fib`, marked uniformisation `u` (`lat`, `he`), `HasSignedThetaDivisor`, and
   base-changed local cleared stage charts at good unramified primes (`erh-19`/`erh-5`/`carbon-27`/`erh-6`/`erh-32`);
2. The global `K₀`-rational étale chart `(V, z)` & marked coordinate/basis series `(s_upper, U₀, X₀)`
   with `split_unit` at completely split primes (`carbon-8`/`erh-32`);
3. 1-copy lower monomial surjectivity at split level primes (`carbon-14`). -/

section StageDirectThetaModel

open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

/-- **Unified stage-direct general-`k` `ERH.ThetaModel P s` constructor on the physical CM family:**
constructs `TM : ERH.ThetaModel P s` with `TM.v = 1`, `K₀ ≤ TM.K`, and
`chart.sectionFunction D.section = TM.F_vac` directly from `D : PrincipalThetaModel K₀`,
single-line complex-fibre `cube_fib`, global étale coordinates `(V, z, U₀, X₀)`, cleared stage
charts at good/split primes, `split_unit` at completely split primes, and 1-copy lower monomial
surjectivity at split level primes (ZERO `ERH.HostTheta P`, ZERO universal `TheoremOfTheCube`,
ZERO `ReducedThetaStructure` / `hpair`, ZERO `frame_one`, ZERO `frame_two`, ZERO `h_upper`, ZERO
`level` upper inclusion!). -/
theorem _root_.ERH.ThetaModel.exists_of_principalModel_and_stageCharts {s : ℕ}
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    (D : PrincipalThetaModel K₀)
    (cube_fib : Pic.CubeLaw (A := (Over.pullback (complexBase K₀.val.toRingHom)).obj D.group)
      (D.line.picClass.pull
        ((Over.mapPullbackAdj (complexBase K₀.val.toRingHom)).counit.app D.group).left))
    (u : Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (divisor :
      let par := D.parallelogramLaw_of_complexCube cube_fib;
      ERH.VacuumDescent.CubicalFibreModel.HasSignedThetaDivisor (P := P) (n := s)
        (M := D.model par)
        (ERH.VacuumDescent.CubicalFibreModel.markedExpMap (σ := K₀.val.toRingHom)
          (M := D.model par) u) D.section)
    (s_upper : P.Φ s → ℂ) (hs_upper : ∀ τ : P.Φ s, s_upper τ ≠ 0)
    (i₀ : D.chart) (V : D.group.left.Opens) (hV : IsAffineOpen V) (hV_le : V ≤ D.line.opens i₀)
    (z : P.Φ s → Γ(D.group.left, V)) (hz : IsEtaleChart D.group.hom V z)
    (h0_V : LandsIn (specMap (algebraMap (𝓞 K₀) K₀) ≫ (0 : Over.mk (𝟙 _) ⟶ D.group).left) V)
    (U₀ : MvPowerSeries (P.Φ s) K₀) (hU₀_one : constantCoeff U₀ = 1)
    (hU₀_reads :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := ERH.VacuumDescent.CubicalFibreModel.signedChartsOfMarkedUniformisation
        (P := P) (n := s) (σ := K₀.val.toRingHom) (M := D.model par) u lat D.isSection divisor
      ∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v (U₀.map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i₀ / chart.basis 0 i₀))
    (X₀ : P.Φ s → MvPowerSeries (P.Φ s) K₀) (hX₀ : ∀ τ : P.Φ s, constantCoeff (X₀ τ) = 0)
    (hX_lin : IsUnit (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det)
    (hX₀_reads :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := ERH.VacuumDescent.CubicalFibreModel.signedChartsOfMarkedUniformisation
        (P := P) (n := s) (σ := K₀.val.toRingHom) (M := D.model par) u lat D.isSection divisor
      ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
        rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀ j).map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z j) _ (chart.point (fun y ↦ s_upper y.1 * (c * v y.1))) -
              PointFn.ofSection (z j) _ (chart.point 0)))
    (h_split : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ERH.SplitUnitAt (ιₚ.comp K₀.val.toRingHom) U₀ X₀)
    (h_stage_chart :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := ERH.VacuumDescent.CubicalFibreModel.signedChartsOfMarkedUniformisation
        (P := P) (n := s) (σ := K₀.val.toRingHom) (M := D.model par) u lat D.isSection divisor
      let a := D.principalScalar (P := P) par u chart rfl
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ((¬ p ∣ P.q₁ s ∧ p ≠ P.d ∧ ¬ (p : ℤ) ∣ NumberField.discr k) ∨
          SplitsCompletely (P.E s) p) →
        ∃ (O κ ι : Type) (_ : CommRing O) (_ : ValuativeArc O)
          (A : Over (Spec ⟨O⟩)) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 (P.E s)) A)
          (Up : Uniformisation A (P.Φ s × Unit → ℂ)) (Lp : LineBundle A.left κ)
          (q : ℕ) (f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ)
          (C : ClearedThetaChart (stdSpace (P.E s) Unit) (a • (stdSpace (P.E s) Unit).vacElem)
            Up Lp q s_upper f ι (P.Φ s × Unit)),
          (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) =
            rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map (ιₚ.comp K₀.val.toRingHom)) ∧
          C.point.param = (fun y : P.Φ s × Unit ↦
            rename (fun τ' : P.Φ s ↦ (τ', y.2)) ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom))) ∧
          CenteredAtIdentity C.point.complexPoint ∧
          CenteredAtIdentity C.point.integralPoint ∧
          Up.lattice = realLattice (P.E s) Unit ∧
          Lp.picClass.ParallelogramLaw ∧
          (∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
            Up.expMap (cmActionFock (P.E s) Unit b w) = b • Up.expMap w) ∧
          p.Coprime q ∧
          (∀ (b : 𝓞 (P.E s)) (H : MvPowerSeries (P.Φ s × Unit) (valRingCp p)),
            ∃ H' : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
              rescale (fun x : P.Φ s × Unit ↦ ιₚ (Φ x.1 (b : P.E s)))
                  ((seriesToCp H).subst C.point.param) =
                (seriesToCp H').subst C.point.param) ∧
          (∀ (δ : 𝓞 P.F) (x y : A ⟶ A),
            Lp.picClass.pairing x (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) • y) =
              Lp.picClass.pairing (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ • x) y))
    (h_oneCopy_lower :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := ERH.VacuumDescent.CubicalFibreModel.signedChartsOfMarkedUniformisation
        (P := P) (n := s) (σ := K₀.val.toRingHom) (M := D.model par) u lat D.isSection divisor
      let a := D.principalScalar (P := P) par u chart rfl
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
        {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
        SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
        β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
        Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
        ∀ 𝔪 : Modulus (P.E s),
          𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
        ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
        ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
          let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
          let marks : P.Φ s → ℂ :=
            fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ
          let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
          ∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
            (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
              Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
                JetModuleCriterion.jetTrunc d (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                  ((a • W₁.jetSeriesPi marks
                      (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                        (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)))) :
    let par := D.parallelogramLaw_of_complexCube cube_fib
    let chart := ERH.VacuumDescent.CubicalFibreModel.signedChartsOfMarkedUniformisation
      (P := P) (n := s) (σ := K₀.val.toRingHom) (M := D.model par) u lat D.isSection divisor
    ∃ TM : ERH.ThetaModel P s,
      TM.a = D.principalScalar (P := P) par u chart rfl ∧
      TM.s_upper = s_upper ∧
      TM.v = 1 ∧
      K₀ ≤ TM.K ∧
      chart.sectionFunction D.section = TM.F_vac ∧
      TM.U.map TM.K.val.toRingHom = U₀.map K₀.val.toRingHom ∧
      (∀ τ : P.Φ s, (TM.X τ).map TM.K.val.toRingHom = (X₀ τ).map K₀.val.toRingHom) := by
  let par := D.parallelogramLaw_of_complexCube cube_fib
  let chart := ERH.VacuumDescent.CubicalFibreModel.signedChartsOfMarkedUniformisation
    (P := P) (n := s) (σ := K₀.val.toRingHom) (M := D.model par) u lat D.isSection divisor
  let a : ℂ := D.principalScalar (P := P) par u chart rfl
  obtain ⟨ha_ne, hF_eq, h_tor, -⟩ :=
    D.principalScalar_spec_and_torsion_readings (P := P) par u chart rfl
  have hU₀_ne : constantCoeff U₀ ≠ 0 := by rw [hU₀_one]; exact one_ne_zero
  have hX_det_ne : (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det ≠ 0 :=
    isUnit_iff_ne_zero.1 hX_lin
  have h_frame₁ : ∃ F₁ : MvPowerSeries (P.Φ s × Unit) K₀, F₁.map K₀.val.toRingHom =
      a • (stdSpace (P.E s) Unit).jetSeriesPi s_upper (stdSpace (P.E s) Unit).vacElem :=
    ERH.VacuumDescent.CubicalFibreModel.exists_frame_one_of_signedCharts_etaleChart_of_normalizedBasis
      (M := D.model par) D.isSection chart hF_eq s_upper i₀ V hV hV_le z hz h0_V
      X₀ hX₀_reads U₀ hU₀_reads
  have h_upper :
      ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V' : Space (P.E s) n ε) [V'.IsStd]
        {p : ℕ} [Fact p.Prime] [PadicPlace p] {δ : 𝓞 P.F} {M : ℕ},
        M ≠ 0 → δ * star δ = (M : 𝓞 P.F) →
        ¬ p ∣ M → ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k →
        ∀ {x : n → 𝔸f (P.E s)},
          (∀ (i : n) (w : FinPlace (P.E s)), ↑p ∈ w.asIdeal →
            Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s))
              (algebraMap P.F (P.E s) (δ : P.F)) * x i)) ≤ 1) →
          ∃ H : MvPowerSeries (P.Φ s × n) (valRingCp p),
            ((a ^ Fintype.card n • V'.jetSeriesPi
                (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * s_upper τ)
                (V'.finHeisenbergOp x V'.vacElem)).map ιₚ) =
              (∏ i : n, (rename (fun τ ↦ (τ, i)) (U₀.map (ιₚ.comp K₀.val.toRingHom))) ^ M) *
              (H.map (valRingCp p).subtype).subst
                (fun y : P.Φ s × n ↦ rename (fun τ' ↦ (τ', y.2))
                  ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom))) := by
    intro n _ _ ε V' _ p _ _ δ M hM hδM _ hpq₁ hpd hpdisc x hx
    have hp2 : p ≠ 2 := fun h2 ↦ hpq₁ (h2 ▸ P.two_dvd_q₀.trans (dvd_mul_right _ _))
    obtain ⟨O, κ, ι, _, _, A, _, _, Up, Lp, q, f, C, hf_eq, hparam_eq, hc, hi, hΛ, hpar_p, he, hq,
        h_end, hadj⟩ := h_stage_chart p (Or.inl ⟨hpq₁, hpd, hpdisc⟩)
    have hU₀_p : constantCoeff (U₀.map (ιₚ.comp K₀.val.toRingHom)) = 1 := by
      rw [constantCoeff_map, hU₀_one, map_one]
    exact exists_stage_upper_allRank hU₀_p hX₀ hX_det_ne f hf_eq C hparam_eq hc hi hΛ hpar_p he
      hp2 hq h_end hM hδM (hadj δ) V' hx
  have h_level :
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ},
        p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
        SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
        β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
        Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
        ∀ 𝔪 : Modulus (P.E s),
          𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
        ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
        ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
          let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
          let c_ratio : ℂ_[p] := c_v / ιₚ D_β
          let f_pow : MvPowerSeries (P.Φ s × Fin 12 × Unit) ℂ_[p] :=
            ∏ b : Fin 12, rename (fun τ ↦ (τ, b, ())) ((U₀.map (ιₚ.comp K₀.val.toRingHom)) ^ (p₀ * p₁))
          let X_12 : P.Φ s × Fin 12 × Unit → MvPowerSeries (P.Φ s × Fin 12 × Unit) ℂ_[p] :=
            fun y ↦ rename (fun τ' ↦ (τ', y.2.1, ())) ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom))
          Submodule.span (valRingCp p)
            (Set.range fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
              JetModuleCriterion.jetTrunc d
                (((a ^ 12 • ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
                    (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
                    (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12))
                      𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ))) =
          Submodule.map
            ((LinearMap.lsmul ℂ_[p] (JetModuleCriterion.JetSpace (P.Φ s × Fin 12 × Unit) d ℂ_[p])
              (c_ratio ^ 12)).restrictScalars (valRingCp p))
            (JetModuleCriterion.jetFrameLattice (R := valRingCp p) d f_pow (T := X_12)
              (fun y ↦ by rw [constantCoeff_rename, constantCoeff_map, hX₀, map_zero])) := by
    intro p _ _ β p₀ p₁ hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 d hd c_v hc_v
    have hspl : SplitsCompletely (P.E s) p := hp_lvl.elim (fun h ↦ h ▸ hspl₀) (fun h ↦ h ▸ hspl₁)
    have hdp : d < p := by
      obtain ⟨h₀, h₁⟩ := le_min_iff.1 hd
      rcases hp_lvl with rfl | rfl <;> omega
    obtain ⟨O, κ, ι, _, _, A, _, _, Up, Lp, q, f, C, hf_eq, hparam_eq, hc, hi, hΛ, hpar_p, he, hq,
        h_end, hadj⟩ := h_stage_chart p (Or.inr hspl)
    have hU₀_p : constantCoeff (U₀.map (ιₚ.comp K₀.val.toRingHom)) = 1 := by
      rw [constantCoeff_map, hU₀_one, map_one]
    apply le_antisymm
    · simpa only [Fintype.card_fin] using
        span_jetTrunc_modDatum_le_of_stageClearedChart hU₀_p hX₀ hX_det_ne f hf_eq C hparam_eq
          hc hi hΛ hpar_p he hq h_end hp₀ hp₁ hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop (hadj β) 𝔪 h𝔪
          (Fin 12) d hc_v.ge
    · exact ERH.SplitUnitAt.span_jetTrunc_modDatum_ge_of_oneCopy_surj 𝔪 12 (p₀ * p₁) d hdp a
        (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
        (c_v / ιₚ (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))))
        hX₀ (h_split hspl)
        (h_oneCopy_lower hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 d hd c_v hc_v)
  obtain ⟨TM, hMa, hMs, hMv, hK₀_le, hTM_U, hTM_X⟩ :=
    ERH.ThetaModel.exists_of_torsion_readings P s K₀ a ha_ne s_upper hs_upper U₀ hU₀_ne X₀ hX₀
      hX_lin h_frame₁ h_upper h_level h_split (P.exists_gt_prime_splitsCompletely_E s) h_tor
  exact ⟨TM, hMa, hMs, hMv, hK₀_le, by rw [hF_eq, ERH.ThetaModel.F_vac, hMa], hTM_U, hTM_X⟩

/-- **Zero-`h_end` étale-chart specialization of `ERH.ThetaModel.exists_of_principalModel_and_stageCharts`:**
eliminates the formal CM endomorphism hypothesis `h_end` automatically via
`exists_formalEndLaw_of_etaleChart` whenever the local cleared stage chart's `MatchedFormalPoint`
comes from an affine étale chart `(Vp, zp)` around the identity section (`C.point.param =
chartParam zp β C.point.complexPoint`, as produced by `EtaleMatchedPoint.exists_matchedFormalPoint`). -/
theorem _root_.ERH.ThetaModel.exists_of_principalModel_and_etaleStageCharts {s : ℕ}
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    (D : PrincipalThetaModel K₀)
    (cube_fib : Pic.CubeLaw (A := (Over.pullback (complexBase K₀.val.toRingHom)).obj D.group)
      (D.line.picClass.pull
        ((Over.mapPullbackAdj (complexBase K₀.val.toRingHom)).counit.app D.group).left))
    (u : Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (divisor :
      let par := D.parallelogramLaw_of_complexCube cube_fib;
      ERH.VacuumDescent.CubicalFibreModel.HasSignedThetaDivisor (P := P) (n := s)
        (M := D.model par)
        (ERH.VacuumDescent.CubicalFibreModel.markedExpMap (σ := K₀.val.toRingHom)
          (M := D.model par) u) D.section)
    (s_upper : P.Φ s → ℂ) (hs_upper : ∀ τ : P.Φ s, s_upper τ ≠ 0)
    (i₀ : D.chart) (V : D.group.left.Opens) (hV : IsAffineOpen V) (hV_le : V ≤ D.line.opens i₀)
    (z : P.Φ s → Γ(D.group.left, V)) (hz : IsEtaleChart D.group.hom V z)
    (h0_V : LandsIn (specMap (algebraMap (𝓞 K₀) K₀) ≫ (0 : Over.mk (𝟙 _) ⟶ D.group).left) V)
    (U₀ : MvPowerSeries (P.Φ s) K₀) (hU₀_one : constantCoeff U₀ = 1)
    (hU₀_reads :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := ERH.VacuumDescent.CubicalFibreModel.signedChartsOfMarkedUniformisation
        (P := P) (n := s) (σ := K₀.val.toRingHom) (M := D.model par) u lat D.isSection divisor
      ∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v (U₀.map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i₀ / chart.basis 0 i₀))
    (X₀ : P.Φ s → MvPowerSeries (P.Φ s) K₀) (hX₀ : ∀ τ : P.Φ s, constantCoeff (X₀ τ) = 0)
    (hX_lin : IsUnit (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det)
    (hX₀_reads :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := ERH.VacuumDescent.CubicalFibreModel.signedChartsOfMarkedUniformisation
        (P := P) (n := s) (σ := K₀.val.toRingHom) (M := D.model par) u lat D.isSection divisor
      ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
        rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀ j).map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z j) _ (chart.point (fun y ↦ s_upper y.1 * (c * v y.1))) -
              PointFn.ofSection (z j) _ (chart.point 0)))
    (h_split : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ERH.SplitUnitAt (ιₚ.comp K₀.val.toRingHom) U₀ X₀)
    (h_etale_stage_chart :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := ERH.VacuumDescent.CubicalFibreModel.signedChartsOfMarkedUniformisation
        (P := P) (n := s) (σ := K₀.val.toRingHom) (M := D.model par) u lat D.isSection divisor
      let a := D.principalScalar (P := P) par u chart rfl
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ((¬ p ∣ P.q₁ s ∧ p ≠ P.d ∧ ¬ (p : ℤ) ∣ NumberField.discr k) ∨
          SplitsCompletely (P.E s) p) →
        ∃ (O κ ι : Type) (_ : CommRing O) (_ : ValuativeArc O)
          (A : Over (Spec ⟨O⟩)) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 (P.E s)) A)
          (Up : Uniformisation A (P.Φ s × Unit → ℂ)) (Lp : LineBundle A.left κ)
          (q : ℕ) (f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ)
          (C : ClearedThetaChart (stdSpace (P.E s) Unit) (a • (stdSpace (P.E s) Unit).vacElem)
            Up Lp q s_upper f ι (P.Φ s × Unit))
          (Vp : A.left.Opens) (zp : P.Φ s × Unit → Γ(A.left, Vp)) (β : O →+* valRingCp p),
          (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) =
            rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map (ιₚ.comp K₀.val.toRingHom)) ∧
          C.point.param = (fun y : P.Φ s × Unit ↦
            rename (fun τ' : P.Φ s ↦ (τ', y.2)) ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom))) ∧
          C.point.param = chartParam zp β C.point.complexPoint ∧
          LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left Vp ∧
          LandsIn C.point.complexPoint Vp ∧
          LandsIn C.point.integralPoint Vp ∧
          CenteredAtIdentity C.point.complexPoint ∧
          CenteredAtIdentity C.point.integralPoint ∧
          Up.lattice = realLattice (P.E s) Unit ∧
          Lp.picClass.ParallelogramLaw ∧
          (∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
            Up.expMap (cmActionFock (P.E s) Unit b w) = b • Up.expMap w) ∧
          p.Coprime q ∧
          (∀ (δ : 𝓞 P.F) (x y : A ⟶ A),
            Lp.picClass.pairing x (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) • y) =
              Lp.picClass.pairing (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ • x) y))
    (h_oneCopy_lower :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := ERH.VacuumDescent.CubicalFibreModel.signedChartsOfMarkedUniformisation
        (P := P) (n := s) (σ := K₀.val.toRingHom) (M := D.model par) u lat D.isSection divisor
      let a := D.principalScalar (P := P) par u chart rfl
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
        {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
        SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
        β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
        Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
        ∀ 𝔪 : Modulus (P.E s),
          𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
        ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
        ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
          let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
          let marks : P.Φ s → ℂ :=
            fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ
          let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
          ∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
            (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
              Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
                JetModuleCriterion.jetTrunc d (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                  ((a • W₁.jetSeriesPi marks
                      (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                        (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)))) :
    let par := D.parallelogramLaw_of_complexCube cube_fib
    let chart := ERH.VacuumDescent.CubicalFibreModel.signedChartsOfMarkedUniformisation
      (P := P) (n := s) (σ := K₀.val.toRingHom) (M := D.model par) u lat D.isSection divisor
    ∃ TM : ERH.ThetaModel P s,
      TM.a = D.principalScalar (P := P) par u chart rfl ∧
      TM.s_upper = s_upper ∧
      TM.v = 1 ∧
      K₀ ≤ TM.K ∧
      chart.sectionFunction D.section = TM.F_vac ∧
      TM.U.map TM.K.val.toRingHom = U₀.map K₀.val.toRingHom ∧
      (∀ τ : P.Φ s, (TM.X τ).map TM.K.val.toRingHom = (X₀ τ).map K₀.val.toRingHom) :=
  ERH.ThetaModel.exists_of_principalModel_and_stageCharts K₀ D cube_fib u lat divisor s_upper
    hs_upper i₀ V hV hV_le z hz h0_V U₀ hU₀_one hU₀_reads X₀ hX₀ hX_lin hX₀_reads h_split
    (fun p _ _ hp_good ↦ by
      obtain ⟨O, κ, ι, _, _, A, _, _, Up, Lp, q, f, C, Vp, zp, β, hf_eq, hparam_eq, hchart,
          h0_Vp, hC_Vp, hI_Vp, hc, hi, hΛ, hpar_p, he, hq, hadj⟩ := h_etale_stage_chart p hp_good
      refine ⟨O, κ, ι, inferInstance, inferInstance, A, inferInstance, inferInstance, Up, Lp, q, f,
        C, hf_eq, hparam_eq, hc, hi, hΛ, hpar_p, he, hq, fun b H ↦ ?_, hadj⟩
      obtain ⟨E_b, -, -, hE_b⟩ :=
        exists_formalEndLaw_of_etaleChart he zp h0_Vp β C.point hc hi hC_Vp hI_Vp hchart b
      exact ⟨H.subst E_b, hE_b H⟩)
    h_oneCopy_lower

end StageDirectThetaModel

end New.StageThetaUpper
