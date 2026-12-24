import Mathlib
import Conjectures.CenterManuscripts.LaurentOrbitSearch.Places

/-!
# Bounded-height monoid generation and coset-representative bounds for
`L-center-manuscripts-laurent-orbit-search`.
-/

namespace LaurentOrbit

open FieldSysCommon NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped NumberField nonZeroDivisors Classical

noncomputable section

section MainBound

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 4000000 in
/-- Unified reduction theorem: given `ClearAll a l s F d_s d_F`, let `B = heightBound l.length (majorant l) d_s d_F`.
1. Every `x` in `targetMonoid a s σ useNorm twoSided` is a finite product of elements of
   `targetMonoid a s σ useNorm twoSided` with `Height.logHeight₁ ≤ B`.
2. In Case 3A (`twoSided = true`, `hasPos ∧ hasNeg`) or Case 3B (`useNorm = true`, `hasPos`),
   every `x ∈ Y` factors as `x = y * m` with `m ∈ targetMonoid`, `y ≠ 0`,
   `(useNorm → y * σ y = 1)`, `v (d_s * d_F) = 1 → v y = 1`, and `Height.logHeight₁ y ≤ B`. -/
theorem monoid_and_reps_bound {a : K} {l : A} (hv : AffineParameter.valid a l)
    {s : B} {F : List P} {d_s d_F : ℕ} (hclear : ClearAll a l s F d_s d_F)
    (σ : K ≃ₐ[ℚ] K) (hσ2 : ∀ z : K, σ (σ z) = z) (useNorm twoSided : Bool)
    (hmode : useNorm = true ∨ twoSided = true) :
    let B : ℕ := heightBound l.length (UnitClassRegulatorMajorantAux.majorant l) d_s d_F
    let M := targetMonoid a s σ useNorm twoSided
    (∀ x ∈ M, x ∈ Submonoid.closure {g : K | g ∈ M ∧ Height.logHeight₁ g ≤ (B : ℝ)}) ∧
    (((twoSided = true ∧ hasPos l F = true ∧ hasNeg l F = true) ∨
      (twoSided = false ∧ useNorm = true ∧ hasPos l F = true)) →
      ∀ x : K, x ≠ 0 → (useNorm = true → x * σ x = 1) →
        (∀ p ∈ F, evL a (x, x⁻¹) p ∈ Osub a s) →
        ∃ y m : K, x = y * m ∧ m ∈ M ∧ y ≠ 0 ∧ (useNorm = true → y * σ y = 1) ∧
          (∀ v : FinitePlace K, v ((d_s * d_F : ℕ) : K) = 1 → v y = 1) ∧
          Height.logHeight₁ y ≤ (B : ℝ)) := by
  intro B M
  set R := UnitClassRegulatorMajorantAux.majorant l
  set n := Module.finrank ℚ K
  obtain ⟨hcls_le, hn_le, u, hu_max, hu_bd⟩ := exists_bounded_unit_family (K := K) hv
  have hβ_pos : 0 < d_s * d_F := Nat.mul_pos hclear.1 hclear.2.1
  obtain ⟨Tβ, hTβ, hTβ_card, hTβ_log⟩ := support_bounds (K := K) hβ_pos
  have hR_nn : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hrk_le : rank K ≤ n := by
    have hcard : Fintype.card (InfinitePlace K) ≤ n := by
      calc Fintype.card (InfinitePlace K) = ∑ _w : InfinitePlace K, 1 := by simp
        _ ≤ ∑ w : InfinitePlace K, w.mult := Finset.sum_le_sum fun w _ => by
            rw [InfinitePlace.mult]; split_ifs <;> omega
        _ = n := InfinitePlace.sum_mult_eq
    exact (Nat.sub_le _ _).trans hcard
  -- For each `v ∈ Tβ`, pick `π v` generating `v^h` and reduce it at infinite places by `u`
  have hπ_ex : ∀ v : FinitePlace K, ∃ π : K, π ≠ 0 ∧
      valExp v π = -(NumberField.classNumber K : ℤ) ∧
      (∀ w : FinitePlace K, w ≠ v → w π = 1) ∧
      Height.logHeight₁ π ≤
        2 * (rank K : ℝ) * ((rank K : ℝ) * (R : ℝ)) +
        2 * ((NumberField.classNumber K : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
    intro v
    obtain ⟨π0, hπ0_ne, _, hπ0_v, hπ0_other⟩ := exists_prime_power_gen v
    obtain ⟨au, hau⟩ := reduce_infinite_places u hu_max hR_nn hu_bd hπ0_ne
    let π := π0 * ∏ i : Fin (rank K), ((u i : 𝓞 K) : K) ^ (au i)
    have hunit_ne : (∏ i : Fin (rank K), ((u i : 𝓞 K) : K) ^ (au i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (fun h0 => (u i).ne_zero (Subtype.ext h0))
    have hunit_val : ∀ w : FinitePlace K,
        w (∏ i : Fin (rank K), ((u i : 𝓞 K) : K) ^ (au i)) = 1 := by
      intro w
      rw [map_prod]
      apply Finset.prod_eq_one
      intro i _
      rw [map_zpow₀]
      have h1 : w ((u i : 𝓞 K) : K) ≤ 1 := (ClearByPowers.integral_iff _).mp (u i : 𝓞 K).2 w
      have h2 : w ((((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ≤ 1 := (ClearByPowers.integral_iff _).mp (((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K).2 w
      have hmul : (((u i : 𝓞 K) : K) * ((((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K)) = 1 := by
        norm_cast; simp
      have hinv : w ((((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = (w ((u i : 𝓞 K) : K))⁻¹ :=
        eq_inv_of_mul_eq_one_right (by rw [← map_mul, hmul, map_one])
      rw [hinv] at h2
      have hpos : 0 < w ((u i : 𝓞 K) : K) := FinitePlace.pos_iff.mpr (fun h0 => (u i).ne_zero (Subtype.ext h0))
      have heq1 : w ((u i : 𝓞 K) : K) = 1 := le_antisymm h1 ((inv_le_one₀ hpos).mp h2)
      rw [heq1, one_zpow]
    have hπ_ne : π ≠ 0 := mul_ne_zero hπ0_ne hunit_ne
    have hπ_other : ∀ w : FinitePlace K, w ≠ v → w π = 1 := fun w hw => by
      simp only [π, map_mul, hπ0_other w hw, hunit_val w, mul_one]
    have hπ_v : valExp v π = -(NumberField.classNumber K : ℤ) := by
      rw [valExp_mul v hπ0_ne hunit_ne, hπ0_v, (valExp_eq_zero_iff v hunit_ne).mpr (hunit_val v), add_zero]
    have hfin : ∑ w ∈ ({v} : Finset (FinitePlace K)), |Real.log (w π)| ≤
        (NumberField.classNumber K : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      simp only [Finset.sum_singleton, log_finitePlace v hπ_ne, hπ_v, Int.cast_neg, Int.cast_natCast,
        neg_mul, abs_neg]
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (absNorm_gt_one v).le))]
    have hH := logHeight₁_of_reduced {v} hπ_ne (fun w hw => hπ_other w (by simpa using hw))
      (mul_nonneg (Nat.cast_nonneg _) hR_nn) hau hfin
    exact ⟨π, hπ_ne, hπ_v, hπ_other, hH⟩
  choose π hπ_ne hπ_v hπ_other hπ_H using hπ_ex
  -- Numeric inequalities relating `B0` and `B`
  set βN := d_s * d_F + 1
  set logβN := l.length * βN + 1
  set B0 : ℕ := (2 * R + 4 * l.length * d_F + 2) * logβN + 2 * l.length * l.length * R + l.length + 2
  have hlog_Tβ_le : ∑ v ∈ Tβ, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ (logβN : ℝ) := by
    have h1 : (n : ℝ) * ((d_s * d_F : ℕ) : ℝ) ≤ (logβN : ℝ) := by
      have : n * (d_s * d_F) ≤ logβN := by
        dsimp only [logβN, βN]
        exact (Nat.mul_le_mul hn_le (Nat.le_succ (d_s * d_F))).trans (Nat.le_succ _)
      exact_mod_cast this
    exact hTβ_log.trans h1
  have hcard_Tβ_le : (Tβ.card : ℝ) ≤ (l.length * βN : ℕ) := by
    have : n * (d_s * d_F) ≤ l.length * βN := Nat.mul_le_mul hn_le (Nat.le_succ _)
    exact hTβ_card.trans (by exact_mod_cast this)
  have hB0_u : ∀ i : Fin (rank K), Height.logHeight₁ (((u i : 𝓞 K) : K)) ≤ (B0 : ℝ) := by
    intro i
    have hui_ne : ((u i : 𝓞 K) : K) ≠ 0 := fun h0 => (u i).ne_zero (Subtype.ext h0)
    have hT0 : ∀ w : FinitePlace K, w ∉ (∅ : Finset (FinitePlace K)) → w ((u i : 𝓞 K) : K) = 1 := by
      intro w _
      have h1 : w ((u i : 𝓞 K) : K) ≤ 1 := (ClearByPowers.integral_iff _).mp (u i : 𝓞 K).2 w
      have h2 : w ((((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ≤ 1 := (ClearByPowers.integral_iff _).mp (((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K).2 w
      have hmul : (((u i : 𝓞 K) : K) * ((((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K)) = 1 := by norm_cast; simp
      have hinv : w ((((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = (w ((u i : 𝓞 K) : K))⁻¹ :=
        eq_inv_of_mul_eq_one_right (by rw [← map_mul, hmul, map_one])
      rw [hinv] at h2
      exact le_antisymm h1 ((inv_le_one₀ (FinitePlace.pos_iff.mpr hui_ne)).mp h2)
    have hH := logHeight₁_of_reduced ∅ hui_ne hT0 hR_nn
      (fun w => by have h := hu_bd i w; rw [logEmbedding_component] at h; exact h) (M_fin := 0) (by simp)
    have h1 : 2 * (rank K : ℝ) * (R : ℝ) ≤ (B0 : ℝ) := by
      have : 2 * rank K * R ≤ B0 := by
        dsimp only [B0]
        have h1' : rank K ≤ l.length := hrk_le.trans hn_le
        have h2' : 1 ≤ l.length := (Nat.succ_le_of_lt (Module.finrank_pos (R := ℚ) (M := K))).trans hn_le
        have h3' : 2 * rank K * R ≤ 2 * l.length * l.length * R := by
          calc 2 * rank K * R ≤ 2 * l.length * R := Nat.mul_le_mul_right R (Nat.mul_le_mul_left 2 h1')
            _ ≤ 2 * l.length * l.length * R := by
                have := Nat.mul_le_mul_right R (Nat.mul_le_mul_left (2 * l.length) h2')
                simpa [mul_assoc] using this
        omega
      exact_mod_cast this
    linarith
  have hB0_π : ∀ v ∈ Tβ, Height.logHeight₁ (π v) ≤ (B0 : ℝ) := by
    intro v hvT
    have hlogv : Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ (logβN : ℝ) := by
      have hle : Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
          ∑ w ∈ Tβ, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
        Finset.single_le_sum (fun w _ => Real.log_nonneg (absNorm_gt_one w).le) hvT
      exact hle.trans hlog_Tβ_le
    have h1 : 2 * (rank K : ℝ) * ((rank K : ℝ) * (R : ℝ)) ≤ (2 * l.length * l.length * R : ℕ) := by
      have hr : rank K ≤ l.length := hrk_le.trans hn_le
      have : 2 * rank K * (rank K * R) ≤ 2 * l.length * l.length * R := by
        calc 2 * rank K * (rank K * R) = 2 * (rank K * rank K) * R := by ring
          _ ≤ 2 * (l.length * l.length) * R := Nat.mul_le_mul_right R (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hr hr))
          _ = 2 * l.length * l.length * R := by ring
      push_cast; exact_mod_cast this
    have h2 : 2 * ((NumberField.classNumber K : ℝ) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ (2 * R * logβN : ℕ) := by
      have hc : (NumberField.classNumber K : ℝ) ≤ R := by exact_mod_cast hcls_le
      have h1' := mul_le_mul hc hlogv (Real.log_nonneg (absNorm_gt_one v).le) hR_nn
      push_cast; linarith
    have h3 : ((2 * R * logβN : ℕ) : ℝ) + ((2 * l.length * l.length * R : ℕ) : ℝ) ≤ (B0 : ℝ) := by
      have : 2 * R * logβN + 2 * l.length * l.length * R ≤ B0 := by
        dsimp only [B0]
        have hle := Nat.mul_le_mul_right logβN (show 2 * R ≤ 2 * R + 4 * l.length * d_F + 2 by omega)
        omega
      exact_mod_cast this
    linarith [hπ_H v]
  -- Define `S_set := {v ∈ Tβ | ∃ u ∈ s, 1 < v (val a u)}` (exact set of places inverted in `O a s`)
  let S_set : Finset (FinitePlace K) := Tβ.filter (fun v => ∃ u ∈ s, 1 < v (val a u))
  have hS_iff : ∀ v : FinitePlace K, v ∈ S_set ↔ ∃ u ∈ s, 1 < v (val a u) := by
    intro v
    simp only [S_set, Finset.mem_filter, hTβ]
    constructor
    · exact fun h => h.2
    · rintro ⟨u, hu, hgt⟩
      refine ⟨?_, u, hu, hgt⟩
      intro heq1
      have hds_le : v (d_s : K) = 1 := by
        have h1 : v (d_s : K) ≤ 1 := (ClearByPowers.integral_iff _).mp (isIntegral_natCast d_s) v
        have h2 : v (d_F : K) ≤ 1 := (ClearByPowers.integral_iff _).mp (isIntegral_natCast d_F) v
        have hprod : v (d_s : K) * v (d_F : K) = 1 := by simpa [Nat.cast_mul, map_mul] using heq1
        nlinarith [(FinitePlace.pos_iff (w := v)).mpr (Nat.cast_ne_zero.mpr hclear.1.ne' : (d_s : K) ≠ 0),
          (FinitePlace.pos_iff (w := v)).mpr (Nat.cast_ne_zero.mpr hclear.2.1.ne' : (d_F : K) ≠ 0)]
      have hint : v ((d_s : K) * val a u) ≤ 1 :=
        (ClearByPowers.integral_iff _).mp (hclear.2.2.2.1 u hu) v
      rw [map_mul, hds_le, one_mul] at hint
      linarith
  have hOsub_iff : ∀ z : K, z ∈ Osub a s ↔ ∀ v : FinitePlace K, v ∉ S_set → v z ≤ 1 := by
    intro z
    constructor
    · intro hz v hv
      apply val_le_one_of_mem_Osub hz v
      intro u hu
      by_contra hgt
      push_neg at hgt
      exact hv ((hS_iff v).mpr ⟨u, hu, hgt⟩)
    · intro h
      apply mem_Osub_of_val_le_one
      intro v hv
      apply h v
      intro hvS
      obtain ⟨u, hu, hgt⟩ := (hS_iff v).mp hvS
      linarith [hv u hu]
  have hTβ_sigma : ∀ v : FinitePlace K, v ∈ Tβ ↔ sigmaFinitePlace σ v ∈ Tβ := by
    intro v
    rw [hTβ, hTβ, sigmaFinitePlace_apply, show σ ((d_s * d_F : ℕ) : K) = ((d_s * d_F : ℕ) : K) from map_natCast σ (d_s * d_F)]
  -- Define `S_sym := {v ∈ S_set | sigmaFinitePlace σ v ∈ S_set}`
  let S_sym : Finset (FinitePlace K) := S_set.filter (fun v => sigmaFinitePlace σ v ∈ S_set)
  let S_pos : Finset (FinitePlace K) := Tβ.filter (fun v => v ∉ S_set ∧ sigmaFinitePlace σ v ∈ S_set)
  have hσ_inv : ∀ v : FinitePlace K, sigmaFinitePlace σ (sigmaFinitePlace σ v) = v := by
    intro v
    apply FinitePlace.maximalIdeal_injective
    apply IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
    simp only [sigmaFinitePlace, Equiv.coe_fn_mk, FinitePlace.maximalIdeal_mk, sigmaSpectrum]
    ext z
    change sigmaRingEquiv σ (sigmaRingEquiv σ z) ∈ v.maximalIdeal.asIdeal ↔ z ∈ v.maximalIdeal.asIdeal
    rw [show sigmaRingEquiv σ (sigmaRingEquiv σ z) = z from Subtype.ext (hσ2 z.1)]
  -- Core reduction helper for any `z ∈ K^\times` supported on `Tβ`
  have hB_def : B = (l.length * βN + l.length + 4) * B0 + l.length + 2 := rfl
  have hB0_le_B : (B0 : ℝ) ≤ (B : ℝ) := by
    have : B0 ≤ B := by
      rw [hB_def]
      have : 1 ≤ l.length * βN + l.length + 4 := by omega
      nlinarith
    exact_mod_cast this
  have h2B0_le_B : 2 * (B0 : ℝ) ≤ (B : ℝ) := by
    have : 2 * B0 ≤ B := by
      rw [hB_def]
      have : 2 ≤ l.length * βN + l.length + 4 := by omega
      nlinarith
    exact_mod_cast this
  have hgen_bound : (Tβ.card + rank K + 1 : ℝ) * (B0 : ℝ) ≤ (B : ℝ) := by
    have h1 : (Tβ.card : ℝ) + (rank K : ℝ) + 1 ≤ ((l.length * βN + l.length + 4 : ℕ) : ℝ) := by
      have hr : (rank K : ℝ) ≤ l.length := by exact_mod_cast hrk_le.trans hn_le
      have hc' : (Tβ.card : ℝ) ≤ (l.length : ℝ) * (βN : ℝ) := by
        simpa [Nat.cast_mul] using hcard_Tβ_le
      push_cast; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg B0)
    have h3 : ((l.length * βN + l.length + 4 : ℕ) : ℝ) * (B0 : ℝ) ≤ (B : ℝ) := by
      have : (l.length * βN + l.length + 4) * B0 ≤ B := by
        rw [hB_def]; omega
      exact_mod_cast this
    exact h2.trans h3
  -- Core reduction lemma: reduce any `x` with support ⊆ Tβ and controlled valuations outside a reducible set
  -- First prove Part 1 (monoid generation) and Part 2 (coset representatives) via one shared reduction!
  have hreduce : ∀ (x : K) (hx0 : x ≠ 0) (hxn : useNorm = true → x * σ x = 1)
      (hsupp : ∀ v : FinitePlace K, v ∉ Tβ → v x = 1)
      (hbd_out : ∀ v ∈ Tβ,
        (useNorm = false → twoSided = true → v ∉ S_set → |valExp v x| ≤ 2 * (n : ℤ) * (d_F : ℤ)) ∧
        (useNorm = true → twoSided = true → v ∉ S_sym → |valExp v x| ≤ 2 * (n : ℤ) * (d_F : ℤ)) ∧
        (useNorm = true → twoSided = false → v ∉ S_sym →
          (v ∉ S_set ∧ sigmaFinitePlace σ v ∉ S_set → |valExp v x| ≤ 2 * (n : ℤ) * (d_F : ℤ)) ∧
          (v ∉ S_set ∧ sigmaFinitePlace σ v ∈ S_set → valExp v x ≤ 2 * (n : ℤ) * (d_F : ℤ)))),
      ∃ y m : K, x = y * m ∧ m ∈ Submonoid.closure {g : K | g ∈ M ∧ Height.logHeight₁ g ≤ (B : ℝ)} ∧
        y ≠ 0 ∧ (useNorm = true → y * σ y = 1) ∧ (∀ v, v ∉ Tβ → v y = 1) ∧
        (x ∈ M → y ∈ M) ∧ Height.logHeight₁ y ≤ (B : ℝ) := by
    intro x hx0 hxn hsupp hbd_out
    have h_pos : 0 < NumberField.classNumber K := by
      unfold NumberField.classNumber
      exact Fintype.card_pos
    have hZ_pos : (0 : ℤ) < (NumberField.classNumber K : ℤ) := by exact_mod_cast h_pos
    -- Split by `useNorm`
    cases hUN : useNorm
    · -- Case `useNorm = false` (only `twoSided = true` is used here, or `twoSided = false` for Part 1)
      cases hTS : twoSided
      · exfalso
        simp [hUN, hTS] at hmode
      · -- `useNorm = false, twoSided = true`: `M = (O a s)^\times`!
        -- For each `v ∈ S_set`, divide `valExp v x` by `h = classNumber K` and factor out `(π v)^(-q_v)`!
        let q : FinitePlace K → ℤ := fun v => valExp v x / (NumberField.classNumber K : ℤ)
        let x1 := x * ∏ v ∈ S_set, (π v) ^ (q v)
        have hπ_M : ∀ v ∈ S_set, π v ∈ M ∧ (π v)⁻¹ ∈ M := by
          intro v hvS
          have hmem : π v ∈ Osub a s := (hOsub_iff _).mpr fun w hw => by
            by_cases hwe : w = v
            · exact absurd (hwe ▸ hvS) hw
            · rw [hπ_other v w hwe]
          have hinv : (π v)⁻¹ ∈ Osub a s := (hOsub_iff _).mpr fun w hw => by
            rw [map_inv₀]
            by_cases hwe : w = v
            · exact absurd (hwe ▸ hvS) hw
            · rw [hπ_other v w hwe, inv_one]
          exact ⟨⟨hπ_ne v, by simp [hUN], hmem, fun _ => hinv⟩,
            ⟨inv_ne_zero (hπ_ne v), by simp [hUN], hinv, fun _ => by rwa [inv_inv]⟩⟩
        have hx1_ne : x1 ≠ 0 := mul_ne_zero hx0 (Finset.prod_ne_zero_iff.mpr fun v _ => zpow_ne_zero _ (hπ_ne v))
        obtain ⟨au, hau⟩ := reduce_infinite_places u hu_max hR_nn hu_bd hx1_ne
        let y := x1 * ∏ i : Fin (rank K), ((u i : 𝓞 K) : K) ^ (au i)
        let m := (∏ v ∈ S_set, (π v) ^ (-q v)) * (∏ i : Fin (rank K), ((u i : 𝓞 K) : K) ^ (-au i))
        have hxy : x = y * m := by
          simp only [y, m, x1]
          have h1 : (∏ v ∈ S_set, (π v) ^ (q v)) * (∏ v ∈ S_set, (π v) ^ (-q v)) = 1 := by
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_eq_one
            intro v _; rw [← zpow_add₀ (hπ_ne v), add_neg_cancel, zpow_zero]
          have h2 : (∏ i : Fin (rank K), ((u i : 𝓞 K) : K) ^ (au i)) *
              (∏ i : Fin (rank K), ((u i : 𝓞 K) : K) ^ (-au i)) = 1 := by
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_eq_one
            intro i _
            have hne : ((u i : 𝓞 K) : K) ≠ 0 := fun h0 => (u i).ne_zero (Subtype.ext h0)
            rw [← zpow_add₀ hne, add_neg_cancel, zpow_zero]
          calc x = x * 1 * 1 := by ring
            _ = x * ((∏ v ∈ S_set, (π v) ^ (q v)) * (∏ v ∈ S_set, (π v) ^ (-q v))) *
                ((∏ i : Fin (rank K), ((u i : 𝓞 K) : K) ^ (au i)) *
                 (∏ i : Fin (rank K), ((u i : 𝓞 K) : K) ^ (-au i))) := by rw [h1, h2]
            _ = _ := by ring
        have hm_cl : m ∈ Submonoid.closure {g : K | g ∈ M ∧ Height.logHeight₁ g ≤ (B : ℝ)} := by
          have hzpow_cl : ∀ (g : K), g ∈ M → g⁻¹ ∈ M → Height.logHeight₁ g ≤ (B : ℝ) →
              ∀ k : ℤ, g ^ k ∈ Submonoid.closure {z : K | z ∈ M ∧ Height.logHeight₁ z ≤ (B : ℝ)} := by
            intro g hg hgi hH k
            cases k with
            | ofNat m =>
              change g ^ (m : ℤ) ∈ _
              rw [zpow_natCast]
              have hmem : g ∈ Submonoid.closure {z : K | z ∈ M ∧ Height.logHeight₁ z ≤ (B : ℝ)} :=
                Submonoid.subset_closure ⟨hg, hH⟩
              exact Submonoid.pow_mem _ hmem m
            | negSucc m =>
              rw [zpow_negSucc, ← inv_pow]
              have hmem : g⁻¹ ∈ Submonoid.closure {z : K | z ∈ M ∧ Height.logHeight₁ z ≤ (B : ℝ)} :=
                Submonoid.subset_closure ⟨hgi, by rwa [Height.logHeight₁_inv]⟩
              exact Submonoid.pow_mem _ hmem _
          apply Submonoid.mul_mem
          · apply Submonoid.prod_mem
            intro v hvS
            exact hzpow_cl (π v) (hπ_M v hvS).1 (hπ_M v hvS).2
              ((hB0_π v (Finset.mem_filter.mp hvS).1).trans hB0_le_B) (-q v)
          · apply Submonoid.prod_mem
            intro i _
            have hui_ne : ((u i : 𝓞 K) : K) ≠ 0 := fun h0 => (u i).ne_zero (Subtype.ext h0)
            have hui_O : ((u i : 𝓞 K) : K) ∈ Osub a s :=
              Algebra.subset_adjoin (Set.mem_union_right _ (u i : 𝓞 K).2)
            have hui_inv_O : (((u i : 𝓞 K) : K))⁻¹ ∈ Osub a s := by
              have heq : (((u i : 𝓞 K) : K))⁻¹ = ((((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) :=
                (eq_inv_of_mul_eq_one_right (by norm_cast; simp)).symm
              rw [heq]; exact Algebra.subset_adjoin (Set.mem_union_right _ (((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K).2)
            exact hzpow_cl _ ⟨hui_ne, by simp [hUN], hui_O, fun _ => hui_inv_O⟩
              ⟨inv_ne_zero hui_ne, by simp [hUN], hui_inv_O, fun _ => by rwa [inv_inv]⟩
              ((hB0_u i).trans hB0_le_B) (-au i)
        -- Check `y` finite valuations and height bound
        have hy_ne : y ≠ 0 := mul_ne_zero hx1_ne (Finset.prod_ne_zero_iff.mpr fun i _ =>
          zpow_ne_zero _ (fun h0 => (u i).ne_zero (Subtype.ext h0)))
        have hu_val1 : ∀ w : FinitePlace K, w (∏ i : Fin (rank K), ((u i : 𝓞 K) : K) ^ (au i)) = 1 := by
          intro w; rw [map_prod]; apply Finset.prod_eq_one; intro i _; rw [map_zpow₀]
          have h1 : w ((u i : 𝓞 K) : K) ≤ 1 := (ClearByPowers.integral_iff _).mp (u i : 𝓞 K).2 w
          have h2 : w ((((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ≤ 1 := (ClearByPowers.integral_iff _).mp (((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K).2 w
          have hinv : w ((((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = (w ((u i : 𝓞 K) : K))⁻¹ :=
            eq_inv_of_mul_eq_one_right (by rw [← map_mul]; norm_cast; simp)
          rw [hinv] at h2
          have hpos := (FinitePlace.pos_iff (w := w)).mpr (show ((u i : 𝓞 K) : K) ≠ 0 from fun h0 => (u i).ne_zero (Subtype.ext h0))
          rw [le_antisymm h1 ((inv_le_one₀ hpos).mp h2), one_zpow]
        have hy_supp : ∀ w : FinitePlace K, w ∉ Tβ → w y = 1 := by
          intro w hw
          simp only [y, x1, map_mul, hsupp w hw, hu_val1 w, one_mul, mul_one, map_prod]
          apply Finset.prod_eq_one
          intro v hvS
          rw [map_zpow₀, hπ_other v w (fun h => hw (h ▸ (Finset.mem_filter.mp hvS).1)), one_zpow]
        have hy_exp : ∀ w ∈ Tβ, |valExp w y| ≤ (R : ℤ) + 2 * (n : ℤ) * (d_F : ℤ) := by
          intro w hwT
          have hval_y : valExp w y = valExp w x + ∑ v ∈ S_set, q v * valExp w (π v) := by
            have hprod_ne : (∏ v ∈ S_set, (π v) ^ (q v)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun v _ => zpow_ne_zero _ (hπ_ne v)
            have hu_ne : (∏ i : Fin (rank K), ((u i : 𝓞 K) : K) ^ (au i)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (fun h0 => (u i).ne_zero (Subtype.ext h0))
            rw [show y = x1 * _ from rfl, valExp_mul w hx1_ne hu_ne,
              (valExp_eq_zero_iff w hu_ne).mpr (hu_val1 w), add_zero,
              show x1 = x * _ from rfl, valExp_mul w hx0 hprod_ne]
            congr 1
            induction S_set using Finset.induction_on with
            | empty => simp [valExp_one]
            | @insert v S' hv ih =>
              rw [Finset.prod_insert hv, Finset.sum_insert hv,
                valExp_mul w (zpow_ne_zero _ (hπ_ne v))
                  (Finset.prod_ne_zero_iff.mpr fun v' _ => zpow_ne_zero _ (hπ_ne v')),
                ih]
              congr 1
              have hz : ∀ k : ℤ, valExp w ((π v) ^ k) = k * valExp w (π v) := by
                intro k
                have h := finitePlace_eq_absNorm_zpow w (zpow_ne_zero k (hπ_ne v))
                rw [map_zpow₀, finitePlace_eq_absNorm_zpow w (hπ_ne v), ← zpow_mul, mul_comm] at h
                exact ((zpow_right_strictMono₀ (absNorm_gt_one w)).injective h).symm
              exact hz (q v)
          by_cases hwS : w ∈ S_set
          · have hsum_s : ∑ v ∈ S_set, q v * valExp w (π v) = q w * valExp w (π w) := by
              rw [Finset.sum_eq_single_of_mem w hwS]
              intro v _ hvw
              rw [(valExp_eq_zero_iff w (hπ_ne v)).mpr (hπ_other v w hvw.symm), mul_zero]
            rw [hval_y, hsum_s, hπ_v w]
            have hrem : valExp w x + q w * -(NumberField.classNumber K : ℤ) =
                valExp w x % (NumberField.classNumber K : ℤ) := by
              dsimp only [q]
              have hm := Int.mul_ediv_add_emod (valExp w x) (NumberField.classNumber K : ℤ)
              rw [mul_comm] at hm
              linarith
            rw [hrem]
            have h0 := Int.emod_nonneg (valExp w x) hZ_pos.ne'
            have hlt := Int.emod_lt_of_pos (valExp w x) hZ_pos
            have hR_le : (NumberField.classNumber K : ℤ) ≤ (R : ℤ) := by exact_mod_cast hcls_le
            rw [abs_of_nonneg h0]
            have hnd_nn : (0 : ℤ) ≤ 2 * (n : ℤ) * (d_F : ℤ) := by positivity
            linarith
          · have hsum_0 : ∑ v ∈ S_set, q v * valExp w (π v) = 0 := by
              apply Finset.sum_eq_zero
              intro v hvS
              rw [(valExp_eq_zero_iff w (hπ_ne v)).mpr (hπ_other v w (fun h => hwS (h ▸ hvS))), mul_zero]
            rw [hval_y, hsum_0, add_zero]
            have hb := (hbd_out w hwT).1 hUN hTS hwS
            linarith [show (0 : ℤ) ≤ (R : ℤ) from Nat.cast_nonneg R]
        have hfin_y : ∑ w ∈ Tβ, |Real.log (w y)| ≤
            ((R : ℝ) + 2 * (n : ℝ) * (d_F : ℝ)) * (logβN : ℝ) := by
          calc ∑ w ∈ Tβ, |Real.log (w y)|
            _ = ∑ w ∈ Tβ, |(valExp w y : ℝ)| * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
                apply Finset.sum_congr rfl
                intro w _
                rw [log_finitePlace w hy_ne, abs_mul,
                  abs_of_nonneg (Real.log_nonneg (absNorm_gt_one w).le)]
            _ ≤ ∑ w ∈ Tβ, ((R : ℝ) + 2 * (n : ℝ) * (d_F : ℝ)) *
                Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
                apply Finset.sum_le_sum
                intro w hwT
                apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (absNorm_gt_one w).le)
                have := hy_exp w hwT
                exact_mod_cast this
            _ = ((R : ℝ) + 2 * (n : ℝ) * (d_F : ℝ)) *
                ∑ w ∈ Tβ, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
                rw [← Finset.mul_sum]
            _ ≤ ((R : ℝ) + 2 * (n : ℝ) * (d_F : ℝ)) * (logβN : ℝ) :=
                mul_le_mul_of_nonneg_left hlog_Tβ_le (by positivity)
        have hHy : Height.logHeight₁ y ≤ (B0 : ℝ) := by
          have h1 := logHeight₁_of_reduced Tβ hy_ne hy_supp
            (mul_nonneg (Nat.cast_nonneg _) hR_nn) hau hfin_y
          have h2 : 2 * (rank K : ℝ) * ((rank K : ℝ) * (R : ℝ)) +
              2 * (((R : ℝ) + 2 * (n : ℝ) * (d_F : ℝ)) * (logβN : ℝ)) ≤ (B0 : ℝ) := by
            have hr : (rank K : ℝ) ≤ l.length := by exact_mod_cast hrk_le.trans hn_le
            have hn' : (n : ℝ) ≤ l.length := by exact_mod_cast hn_le
            have hB0r : (B0 : ℝ) = (2 * (R : ℝ) + 4 * (l.length : ℝ) * (d_F : ℝ) + 2) * (logβN : ℝ) +
                2 * (l.length : ℝ) * (l.length : ℝ) * (R : ℝ) + (l.length : ℝ) + 2 := by
              dsimp only [B0]; push_cast; ring
            rw [hB0r]
            have h1' : 2 * (rank K : ℝ) * ((rank K : ℝ) * (R : ℝ)) ≤
                2 * (l.length : ℝ) * (l.length : ℝ) * (R : ℝ) := by
              have hsq : (rank K : ℝ) * (rank K : ℝ) ≤ (l.length : ℝ) * (l.length : ℝ) := mul_le_mul hr hr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              nlinarith
            have h2' : 2 * ((R : ℝ) + 2 * (n : ℝ) * (d_F : ℝ)) * (logβN : ℝ) ≤
                (2 * (R : ℝ) + 4 * (l.length : ℝ) * (d_F : ℝ) + 2) * (logβN : ℝ) := by
              have : 2 * ((R : ℝ) + 2 * (n : ℝ) * (d_F : ℝ)) ≤
                  2 * (R : ℝ) + 4 * (l.length : ℝ) * (d_F : ℝ) + 2 := by
                nlinarith [Nat.cast_nonneg (α := ℝ) d_F]
              exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
            linarith [Nat.cast_nonneg (α := ℝ) l.length]
          linarith
        have hyM : x ∈ M → y ∈ M := by
          intro hxM
          have hmM : m ∈ M := by
            have hcl_le : Submonoid.closure {g : K | g ∈ M ∧ Height.logHeight₁ g ≤ (B : ℝ)} ≤ M :=
              Submonoid.closure_le.mpr (fun g hg => hg.1)
            exact hcl_le hm_cl
          have hmi : m⁻¹ ∈ M := by
            obtain ⟨hm0, hmn, hmO, hmiO⟩ := hmM
            exact ⟨inv_ne_zero hm0, by simp [hUN], hmiO hTS, fun _ => by rwa [inv_inv]⟩
          have hy_eq : y = x * m⁻¹ := by rw [hxy, mul_inv_cancel_right₀ hmM.1]
          rw [hy_eq]
          exact M.mul_mem hxM hmi
        exact ⟨y, m, hxy, hm_cl, hy_ne, by simp [hUN], hy_supp, hyM, hHy.trans hB0_le_B⟩
    · -- Case `useNorm = true` (`x * σ x = 1`) — works for BOTH `twoSided = true` AND `twoSided = false`!!
      let ψ : K → K := fun z => z / σ z
      have hψ_mul : ∀ z₁ z₂ : K, ψ (z₁ * z₂) = ψ z₁ * ψ z₂ := fun z₁ z₂ => by
        simp only [ψ, map_mul]; ring
      have hψ_zpow : ∀ (z : K) (k : ℤ), ψ (z ^ k) = (ψ z) ^ k := fun z k => by
        simp only [ψ, map_zpow₀, div_zpow]
      have hψ_norm : ∀ {z : K}, z ≠ 0 → ψ z ≠ 0 ∧ ψ z * σ (ψ z) = 1 := by
        intro z hz
        have hsz : σ z ≠ 0 := fun h => hz (σ.injective (by simpa using h))
        refine ⟨div_ne_zero hz hsz, ?_⟩
        simp only [ψ, map_div₀, hσ2]
        field_simp
      have hψ_x : ψ x = x ^ 2 := by
        have hxσ := hxn hUN
        have hsz : σ x = x⁻¹ := eq_inv_of_mul_eq_one_right hxσ
        simp only [ψ, hsz, div_inv_eq_mul, sq]
      -- Step A: If `twoSided = false`, factor out `ψ (π v)^{q_pos v}` for `v ∈ S_pos` with `valExp v x < 0`!
      -- Wait: `valExp v (π v) = -h < 0`, and `valExp v (σ (π v)) = valExp (σ v) (π v) = 0` (since `σ v ≠ v` as `v ∉ S_set, σ v ∈ S_set`)!
      -- So `valExp v (ψ (π v)) = -h < 0` and `valExp (σ v) (ψ (π v)) = +h > 0`!
      -- Thus `ψ (π v) ∈ M` (`valExp v ≤ 0`, only pole at `σ v ∈ S_set`, and norm 1!)
      let S_pos_eff : Finset (FinitePlace K) := if twoSided = true then ∅ else S_pos
      let qpos : FinitePlace K → ℕ := fun v =>
        if valExp v x < 0 then ((-valExp v x) / (NumberField.classNumber K : ℤ)).toNat else 0
      -- For `v ∈ S_pos`, `ψ (π v) ∈ M` and `Height.logHeight₁ (ψ (π v)) ≤ 2 * B0 ≤ B`!
      have hψπ_pos_M : ∀ v ∈ S_pos_eff, ψ (π v) ∈ M ∧ Height.logHeight₁ (ψ (π v)) ≤ (B : ℝ) := by
        intro v hv
        have hts : twoSided = false := by
          cases h : twoSided
          · rfl
          · simp [S_pos_eff, h] at hv
        simp only [S_pos_eff, hts, Bool.false_eq_true, ↓reduceIte, S_pos, Finset.mem_filter] at hv
        obtain ⟨hvT, hv_notS, hσv_S⟩ := hv
        have hne_σ : sigmaFinitePlace σ v ≠ v := fun h => hv_notS (h ▸ hσv_S)
        have hO : ψ (π v) ∈ Osub a s := (hOsub_iff _).mpr fun w hw => by
          simp only [ψ, map_div₀]
          have hnum : w (π v) ≤ 1 := by
            by_cases hwv : w = v
            · rw [hwv, ← valExp_le_zero_iff v (hπ_ne v), hπ_v v]
              omega
            · rw [hπ_other v w hwv]
          have hden : w (σ (π v)) = 1 := by
            rw [← sigmaFinitePlace_apply σ w (π v)]
            apply hπ_other v (sigmaFinitePlace σ w)
            intro heq
            have h1 : w = sigmaFinitePlace σ v := by rw [← hσ_inv w, heq]
            exact hw (h1 ▸ hσv_S)
          rw [hden, div_one]
          exact hnum
        refine ⟨⟨(hψ_norm (hπ_ne v)).1, fun _ => (hψ_norm (hπ_ne v)).2, hO, by simp [hts]⟩,
          (logHeight₁_div_sigma σ (π v)).trans ((mul_le_mul_of_nonneg_left (hB0_π v hvT) zero_le_two).trans h2B0_le_B)⟩
      -- Remove `∏_{v ∈ S_pos_eff} (ψ (π v))^(qpos v)` from `x` to get `x0`:
      let m_pos := ∏ v ∈ S_pos_eff, (ψ (π v)) ^ (qpos v)
      have hm_pos_ne : m_pos ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v hv =>
        pow_ne_zero _ (hψ_norm (hπ_ne v)).1
      have hm_pos_norm : m_pos * σ m_pos = 1 := by
        simp only [m_pos, map_prod, map_pow, ← Finset.prod_mul_distrib]
        apply Finset.prod_eq_one
        intro v _
        rw [← mul_pow, (hψ_norm (hπ_ne v)).2, one_pow]
      let x0 := x * m_pos⁻¹
      have hx0_ne : x0 ≠ 0 := mul_ne_zero hx0 (inv_ne_zero hm_pos_ne)
      have hx0_norm : x0 * σ x0 = 1 := by
        simp only [x0, map_mul, map_inv₀]
        have h1 : m_pos⁻¹ * (σ m_pos)⁻¹ = 1 := by
          rw [← mul_inv, hm_pos_norm, inv_one]
        calc x * m_pos⁻¹ * (σ x * (σ m_pos)⁻¹) = (x * σ x) * (m_pos⁻¹ * (σ m_pos)⁻¹) := by ring
          _ = 1 * 1 := by rw [hxn hUN, h1]
          _ = 1 := one_mul 1
      have hx0_supp : ∀ w : FinitePlace K, w ∉ Tβ → w x0 = 1 := by
        intro w hw
        simp only [x0, map_mul, map_inv₀, hsupp w hw, one_mul, m_pos, map_prod, map_pow]
        have h1 : ∏ v ∈ S_pos_eff, (w (ψ (π v))) ^ qpos v = 1 := by
          apply Finset.prod_eq_one
          intro v hv
          have hvT : v ∈ Tβ := by
            cases hts : twoSided <;> simp [S_pos_eff, hts, S_pos] at hv
            exact hv.1
          simp only [ψ, map_div₀, ← sigmaFinitePlace_apply σ w (π v)]
          rw [hπ_other v w (fun h => hw (h ▸ hvT)),
            hπ_other v (sigmaFinitePlace σ w) (fun h => hw ((hTβ_sigma w).mpr (h ▸ hvT))),
            div_one, one_pow]
        rw [h1, inv_one]
      -- Step B: Now `x0` has `|valExp w x0| ≤ R + 2*n*d_F` at EVERY `w ∈ Tβ \ S_sym`!
      have hx0_out : ∀ w ∈ Tβ, w ∉ S_sym → |valExp w x0| ≤ (R : ℤ) + 2 * (n : ℤ) * (d_F : ℤ) := by
        intro w hwT hw_notSym
        -- Compute `valExp w m_pos`
        have hm_pos_val : ∀ z : FinitePlace K,
            valExp z m_pos = ∑ v ∈ S_pos_eff, (qpos v : ℤ) * (valExp z (π v) - valExp (sigmaFinitePlace σ z) (π v)) := by
          intro z
          dsimp only [m_pos]
          induction S_pos_eff using Finset.induction_on with
          | empty => simp [valExp_one]
          | @insert v S' hv ih =>
            rw [Finset.prod_insert hv, Finset.sum_insert hv,
              valExp_mul z (pow_ne_zero _ (hψ_norm (hπ_ne v)).1)
                (Finset.prod_ne_zero_iff.mpr fun v' _ => pow_ne_zero _ (hψ_norm (hπ_ne v')).1),
              ih]
            congr 1
            have hp : valExp z ((ψ (π v)) ^ qpos v) = (qpos v : ℤ) * valExp z (ψ (π v)) := by
              have h := finitePlace_eq_absNorm_zpow z (pow_ne_zero (qpos v) (hψ_norm (hπ_ne v)).1)
              rw [map_pow, finitePlace_eq_absNorm_zpow z (hψ_norm (hπ_ne v)).1,
                ← zpow_natCast, ← zpow_mul, mul_comm] at h
              exact ((zpow_right_strictMono₀ (absNorm_gt_one z)).injective h).symm
            rw [hp]
            congr 1
            have hσne : σ (π v) ≠ 0 := fun h => hπ_ne v (σ.injective (by simpa using h))
            rw [show ψ (π v) = π v * (σ (π v))⁻¹ by simp [ψ, div_eq_mul_inv],
              valExp_mul z (hπ_ne v) (inv_ne_zero hσne), valExp_inv z hσne, sub_eq_add_neg]
            congr 2
            have h1 := finitePlace_eq_absNorm_zpow (sigmaFinitePlace σ z) (hπ_ne v)
            rw [sigmaFinitePlace_apply, finitePlace_eq_absNorm_zpow z hσne] at h1
            have hnorm_eq : (Ideal.absNorm (sigmaFinitePlace σ z).maximalIdeal.asIdeal : ℝ) =
                (Ideal.absNorm z.maximalIdeal.asIdeal : ℝ) := by
              simp only [sigmaFinitePlace, Equiv.coe_fn_mk, FinitePlace.maximalIdeal_mk]
              exact_mod_cast sigmaSpectrum_absNorm σ z.maximalIdeal
            rw [hnorm_eq] at h1
            exact (zpow_right_strictMono₀ (absNorm_gt_one z)).injective h1
        have hval_x0 : valExp w x0 = valExp w x - valExp w m_pos := by
          rw [show x0 = x * m_pos⁻¹ from rfl, valExp_mul w hx0 (inv_ne_zero hm_pos_ne),
            valExp_inv w hm_pos_ne, sub_eq_add_neg]
        cases hTS : twoSided
        · -- `twoSided = false`: `S_pos_eff = S_pos`
          have hS_pos_eq : S_pos_eff = S_pos := by simp [S_pos_eff, hTS]
          have hσw_T : sigmaFinitePlace σ w ∈ Tβ := (hTβ_sigma w).mp hwT
          -- Notice `w ∉ S_sym` means `¬(w ∈ S_set ∧ σ w ∈ S_set)`
          by_cases hwS : w ∈ S_set
          · -- `w ∈ S_set`, so `σ w ∉ S_set`, hence `σ w ∈ S_pos`!
            have hσw_notS : sigmaFinitePlace σ w ∉ S_set := fun h =>
              hw_notSym (Finset.mem_filter.mpr ⟨hwS, h⟩)
            have hσw_pos : sigmaFinitePlace σ w ∈ S_pos :=
              Finset.mem_filter.mpr ⟨hσw_T, hσw_notS, by rwa [hσ_inv]⟩
            -- `valExp w x0 = - valExp (σ w) x0` since `x0 * σ x0 = 1`!
            have hneg_eq : valExp w x0 = -valExp (sigmaFinitePlace σ w) x0 := by
              have h1 := valExp_mul w hx0_ne (show σ x0 ≠ 0 from fun h => hx0_ne (σ.injective (by simpa using h)))
              rw [hx0_norm, valExp_one] at h1
              have h2 : valExp w (σ x0) = valExp (sigmaFinitePlace σ w) x0 := by
                have ha := finitePlace_eq_absNorm_zpow (sigmaFinitePlace σ w) hx0_ne
                rw [sigmaFinitePlace_apply, finitePlace_eq_absNorm_zpow w (fun h => hx0_ne (σ.injective (by simpa using h)))] at ha
                have hn_eq : (Ideal.absNorm (sigmaFinitePlace σ w).maximalIdeal.asIdeal : ℝ) =
                    (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
                  simp only [sigmaFinitePlace, Equiv.coe_fn_mk, FinitePlace.maximalIdeal_mk]
                  exact_mod_cast sigmaSpectrum_absNorm σ w.maximalIdeal
                rw [hn_eq] at ha
                exact (zpow_right_strictMono₀ (absNorm_gt_one w)).injective ha
              omega
            -- Compute `valExp (σ w) x0` directly
            rw [hneg_eq, abs_neg]
            have hσ_val : valExp (sigmaFinitePlace σ w) x0 =
                valExp (sigmaFinitePlace σ w) x + (qpos (sigmaFinitePlace σ w) : ℤ) * (NumberField.classNumber K : ℤ) := by
              rw [show x0 = x * m_pos⁻¹ from rfl, valExp_mul _ hx0 (inv_ne_zero hm_pos_ne),
                valExp_inv _ hm_pos_ne, hm_pos_val, hS_pos_eq]
              have hsum : ∑ v ∈ S_pos, (qpos v : ℤ) *
                  (valExp (sigmaFinitePlace σ w) (π v) - valExp (sigmaFinitePlace σ (sigmaFinitePlace σ w)) (π v)) =
                  (qpos (sigmaFinitePlace σ w) : ℤ) * (-(NumberField.classNumber K : ℤ)) := by
                rw [Finset.sum_eq_single_of_mem (sigmaFinitePlace σ w) hσw_pos]
                · rw [hσ_inv, hπ_v, (valExp_eq_zero_iff w (hπ_ne _)).mpr (hπ_other _ w (fun h => by rw [← h] at hσw_notS; exact hσw_notS hwS)), sub_zero]
                · intro v hvS hne
                  have hne2 : w ≠ v := fun h => (Finset.mem_filter.mp hvS).2.1 (h ▸ hwS)
                  rw [hσ_inv, (valExp_eq_zero_iff _ (hπ_ne v)).mpr (hπ_other v _ hne.symm),
                    (valExp_eq_zero_iff _ (hπ_ne v)).mpr (hπ_other v w hne2), sub_self, mul_zero]
              rw [hsum]; ring
            rw [hσ_val]
            have hub := ((hbd_out (sigmaFinitePlace σ w) hσw_T).2.2 hUN hTS (fun h => hσw_notS (Finset.mem_filter.mp h).1)).2
              ⟨hσw_notS, by rwa [hσ_inv]⟩
            by_cases hlt0 : valExp (sigmaFinitePlace σ w) x < 0
            · have hqp : (qpos (sigmaFinitePlace σ w) : ℤ) =
                  (-valExp (sigmaFinitePlace σ w) x) / (NumberField.classNumber K : ℤ) := by
                simp only [qpos, if_pos hlt0]
                exact Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hZ_pos.le)
              rw [hqp]
              have hmod : valExp (sigmaFinitePlace σ w) x +
                  (-valExp (sigmaFinitePlace σ w) x) / (NumberField.classNumber K : ℤ) * (NumberField.classNumber K : ℤ) =
                  -((-valExp (sigmaFinitePlace σ w) x) % (NumberField.classNumber K : ℤ)) := by
                have hm := Int.mul_ediv_add_emod (-valExp (sigmaFinitePlace σ w) x) (NumberField.classNumber K : ℤ)
                rw [mul_comm] at hm
                linarith
              rw [hmod, abs_neg, abs_of_nonneg (Int.emod_nonneg _ hZ_pos.ne')]
              have hlt := Int.emod_lt_of_pos (-valExp (sigmaFinitePlace σ w) x) hZ_pos
              have hR_le : (NumberField.classNumber K : ℤ) ≤ (R : ℤ) := by exact_mod_cast hcls_le
              have hnd_nn : (0 : ℤ) ≤ 2 * (n : ℤ) * (d_F : ℤ) := by positivity
              linarith
            · simp only [qpos, if_neg hlt0, Nat.cast_zero, zero_mul, add_zero]
              push_neg at hlt0
              rw [abs_of_nonneg hlt0]
              linarith [show (0 : ℤ) ≤ (R : ℤ) from Nat.cast_nonneg R]
          · -- `w ∉ S_set`
            by_cases hσw_S : sigmaFinitePlace σ w ∈ S_set
            · -- `w ∈ S_pos`
              have hw_pos : w ∈ S_pos := Finset.mem_filter.mpr ⟨hwT, hwS, hσw_S⟩
              have hsum : valExp w m_pos = (qpos w : ℤ) * (-(NumberField.classNumber K : ℤ)) := by
                rw [hm_pos_val, hS_pos_eq, Finset.sum_eq_single_of_mem w hw_pos]
                · rw [hπ_v, (valExp_eq_zero_iff _ (hπ_ne w)).mpr (hπ_other w _ (fun h => hwS (h ▸ hσw_S))), sub_zero]
                · intro v hvS hne
                  have hne2 : sigmaFinitePlace σ w ≠ v := fun h => (Finset.mem_filter.mp hvS).2.1 (h ▸ hσw_S)
                  rw [(valExp_eq_zero_iff _ (hπ_ne v)).mpr (hπ_other v w hne.symm),
                    (valExp_eq_zero_iff _ (hπ_ne v)).mpr (hπ_other v _ hne2), sub_self, mul_zero]
              rw [hval_x0, hsum]
              have hub := ((hbd_out w hwT).2.2 hUN hTS hw_notSym).2 ⟨hwS, hσw_S⟩
              by_cases hlt0 : valExp w x < 0
              · have hqp : (qpos w : ℤ) = (-valExp w x) / (NumberField.classNumber K : ℤ) := by
                  simp only [qpos, if_pos hlt0]
                  exact Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hZ_pos.le)
                rw [hqp]
                have hmod : valExp w x -
                    (-valExp w x) / (NumberField.classNumber K : ℤ) * -(NumberField.classNumber K : ℤ) =
                    -((-valExp w x) % (NumberField.classNumber K : ℤ)) := by
                  have hm := Int.mul_ediv_add_emod (-valExp w x) (NumberField.classNumber K : ℤ)
                  rw [mul_comm] at hm
                  linarith
                rw [hmod, abs_neg, abs_of_nonneg (Int.emod_nonneg _ hZ_pos.ne')]
                have hlt := Int.emod_lt_of_pos (-valExp w x) hZ_pos
                have hR_le : (NumberField.classNumber K : ℤ) ≤ (R : ℤ) := by exact_mod_cast hcls_le
                have hnd_nn : (0 : ℤ) ≤ 2 * (n : ℤ) * (d_F : ℤ) := by positivity
                linarith
              · simp only [qpos, if_neg hlt0, Nat.cast_zero, zero_mul, sub_zero]
                push_neg at hlt0
                rw [abs_of_nonneg hlt0]
                linarith [show (0 : ℤ) ≤ (R : ℤ) from Nat.cast_nonneg R]
            · -- `w ∉ S_set ∧ σ w ∉ S_set`
              have hsum : valExp w m_pos = 0 := by
                rw [hm_pos_val, hS_pos_eq]
                apply Finset.sum_eq_zero
                intro v hvS
                have hvS' := Finset.mem_filter.mp hvS
                have hne1 : w ≠ v := fun h => hσw_S (h ▸ hvS'.2.2)
                have hne2 : sigmaFinitePlace σ w ≠ v := fun h => by
                  have := congrArg (sigmaFinitePlace σ) h
                  rw [hσ_inv] at this
                  exact hwS (this ▸ hvS'.2.2)
                rw [(valExp_eq_zero_iff _ (hπ_ne v)).mpr (hπ_other v w hne1),
                  (valExp_eq_zero_iff _ (hπ_ne v)).mpr (hπ_other v _ hne2), sub_self, mul_zero]
              rw [hval_x0, hsum, sub_zero]
              have hb := ((hbd_out w hwT).2.2 hUN hTS hw_notSym).1 ⟨hwS, hσw_S⟩
              linarith [show (0 : ℤ) ≤ (R : ℤ) from Nat.cast_nonneg R]
        · -- `twoSided = true`: `S_pos_eff = ∅`, so `m_pos = 1`, `x0 = x`
          have hm1 : m_pos = 1 := by simp [m_pos, S_pos_eff, hTS]
          have h0 : valExp w m_pos = 0 := by rw [hm1, valExp_one]
          rw [hval_x0, h0, sub_zero]
          have hb := (hbd_out w hwT).2.1 hUN hTS hw_notSym
          linarith [show (0 : ℤ) ≤ (R : ℤ) from Nat.cast_nonneg R]
      -- Step C: Now reduce `x0` on `S_sym` and infinite places via `ψ (π v)` and `ψ (u i)` (dividing exponents by 2!)
      let q : FinitePlace K → ℤ := fun v => valExp v x0 / (NumberField.classNumber K : ℤ)
      let x1 := x0 * ∏ v ∈ S_sym, (π v) ^ (q v)
      have hx1_ne : x1 ≠ 0 := mul_ne_zero hx0_ne
        (Finset.prod_ne_zero_iff.mpr fun v _ => zpow_ne_zero _ (hπ_ne v))
      obtain ⟨au, hau⟩ := reduce_infinite_places u hu_max hR_nn hu_bd hx1_ne
      let x2 := x1 * ∏ i : Fin (rank K), ((u i : 𝓞 K) : K) ^ (au i)
      -- Bound `Height.logHeight₁ x2 ≤ B0` (exact same calculation as `useNorm = false`)
      have hx2_ne : x2 ≠ 0 := mul_ne_zero hx1_ne (Finset.prod_ne_zero_iff.mpr fun i _ =>
        zpow_ne_zero _ (fun h0 => (u i).ne_zero (Subtype.ext h0)))
      have hu_val1 : ∀ w : FinitePlace K, w (∏ i : Fin (rank K), ((u i : 𝓞 K) : K) ^ (au i)) = 1 := by
        intro w; rw [map_prod]; apply Finset.prod_eq_one; intro i _; rw [map_zpow₀]
        have h1 : w ((u i : 𝓞 K) : K) ≤ 1 := (ClearByPowers.integral_iff _).mp (u i : 𝓞 K).2 w
        have h2 : w ((((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ≤ 1 := (ClearByPowers.integral_iff _).mp (((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K).2 w
        have hinv : w ((((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = (w ((u i : 𝓞 K) : K))⁻¹ :=
          eq_inv_of_mul_eq_one_right (by rw [← map_mul]; norm_cast; simp)
        rw [hinv] at h2
        have hpos := (FinitePlace.pos_iff (w := w)).mpr (show ((u i : 𝓞 K) : K) ≠ 0 from fun h0 => (u i).ne_zero (Subtype.ext h0))
        rw [le_antisymm h1 ((inv_le_one₀ hpos).mp h2), one_zpow]
      have hx2_supp : ∀ w : FinitePlace K, w ∉ Tβ → w x2 = 1 := by
        intro w hw
        simp only [x2, x1, map_mul, hx0_supp w hw, hu_val1 w, one_mul, mul_one, map_prod]
        apply Finset.prod_eq_one
        intro v hvS
        rw [map_zpow₀, hπ_other v w (fun h => hw (h ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hvS).1).1)), one_zpow]
      have hx2_exp : ∀ w ∈ Tβ, |valExp w x2| ≤ (R : ℤ) + 2 * (n : ℤ) * (d_F : ℤ) := by
        intro w hwT
        have hval_x2 : valExp w x2 = valExp w x0 + ∑ v ∈ S_sym, q v * valExp w (π v) := by
          have hprod_ne : (∏ v ∈ S_sym, (π v) ^ (q v)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun v _ => zpow_ne_zero _ (hπ_ne v)
          have hu_ne : (∏ i : Fin (rank K), ((u i : 𝓞 K) : K) ^ (au i)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (fun h0 => (u i).ne_zero (Subtype.ext h0))
          rw [show x2 = x1 * _ from rfl, valExp_mul w hx1_ne hu_ne,
            (valExp_eq_zero_iff w hu_ne).mpr (hu_val1 w), add_zero,
            show x1 = x0 * _ from rfl, valExp_mul w hx0_ne hprod_ne]
          congr 1
          induction S_sym using Finset.induction_on with
          | empty => simp [valExp_one]
          | @insert v S' hv ih =>
            rw [Finset.prod_insert hv, Finset.sum_insert hv,
              valExp_mul w (zpow_ne_zero _ (hπ_ne v))
                (Finset.prod_ne_zero_iff.mpr fun v' _ => zpow_ne_zero _ (hπ_ne v')), ih]
            congr 1
            have h := finitePlace_eq_absNorm_zpow w (zpow_ne_zero (q v) (hπ_ne v))
            rw [map_zpow₀, finitePlace_eq_absNorm_zpow w (hπ_ne v), ← zpow_mul, mul_comm] at h
            exact ((zpow_right_strictMono₀ (absNorm_gt_one w)).injective h).symm
        by_cases hwS : w ∈ S_sym
        · have hsum_s : ∑ v ∈ S_sym, q v * valExp w (π v) = q w * valExp w (π w) := by
            rw [Finset.sum_eq_single_of_mem w hwS]
            intro v _ hvw
            rw [(valExp_eq_zero_iff w (hπ_ne v)).mpr (hπ_other v w hvw.symm), mul_zero]
          rw [hval_x2, hsum_s, hπ_v w]
          have hrem : valExp w x0 + q w * -(NumberField.classNumber K : ℤ) =
              valExp w x0 % (NumberField.classNumber K : ℤ) := by
            dsimp only [q]
            have hm := Int.mul_ediv_add_emod (valExp w x0) (NumberField.classNumber K : ℤ)
            rw [mul_comm] at hm
            linarith
          rw [hrem, abs_of_nonneg (Int.emod_nonneg _ hZ_pos.ne')]
          have hlt := Int.emod_lt_of_pos (valExp w x0) hZ_pos
          have hR_le : (NumberField.classNumber K : ℤ) ≤ (R : ℤ) := by exact_mod_cast hcls_le
          have hnd_nn : (0 : ℤ) ≤ 2 * (n : ℤ) * (d_F : ℤ) := by positivity
          linarith
        · have hsum_0 : ∑ v ∈ S_sym, q v * valExp w (π v) = 0 := by
            apply Finset.sum_eq_zero
            intro v hvS
            rw [(valExp_eq_zero_iff w (hπ_ne v)).mpr (hπ_other v w (fun h => hwS (h ▸ hvS))), mul_zero]
          rw [hval_x2, hsum_0, add_zero]
          exact hx0_out w hwT hwS
      have hHx2 : Height.logHeight₁ x2 ≤ (B0 : ℝ) := by
        have hfin_x2 : ∑ w ∈ Tβ, |Real.log (w x2)| ≤
            ((R : ℝ) + 2 * (n : ℝ) * (d_F : ℝ)) * (logβN : ℝ) := by
          calc ∑ w ∈ Tβ, |Real.log (w x2)|
            _ = ∑ w ∈ Tβ, |(valExp w x2 : ℝ)| * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
                apply Finset.sum_congr rfl; intro w _
                rw [log_finitePlace w hx2_ne, abs_mul, abs_of_nonneg (Real.log_nonneg (absNorm_gt_one w).le)]
            _ ≤ ∑ w ∈ Tβ, ((R : ℝ) + 2 * (n : ℝ) * (d_F : ℝ)) *
                Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
                apply Finset.sum_le_sum; intro w hwT
                apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (absNorm_gt_one w).le)
                exact_mod_cast hx2_exp w hwT
            _ = ((R : ℝ) + 2 * (n : ℝ) * (d_F : ℝ)) *
                ∑ w ∈ Tβ, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by rw [← Finset.mul_sum]
            _ ≤ ((R : ℝ) + 2 * (n : ℝ) * (d_F : ℝ)) * (logβN : ℝ) :=
                mul_le_mul_of_nonneg_left hlog_Tβ_le (by positivity)
        have h1 := logHeight₁_of_reduced Tβ hx2_ne hx2_supp
          (mul_nonneg (Nat.cast_nonneg _) hR_nn) hau hfin_x2
        have h2 : 2 * (rank K : ℝ) * ((rank K : ℝ) * (R : ℝ)) +
            2 * (((R : ℝ) + 2 * (n : ℝ) * (d_F : ℝ)) * (logβN : ℝ)) ≤ (B0 : ℝ) := by
          have hr : (rank K : ℝ) ≤ l.length := by exact_mod_cast hrk_le.trans hn_le
          have hn' : (n : ℝ) ≤ l.length := by exact_mod_cast hn_le
          have hB0r : (B0 : ℝ) = (2 * (R : ℝ) + 4 * (l.length : ℝ) * (d_F : ℝ) + 2) * (logβN : ℝ) +
              2 * (l.length : ℝ) * (l.length : ℝ) * (R : ℝ) + (l.length : ℝ) + 2 := by
            dsimp only [B0]; push_cast; ring
          rw [hB0r]
          have h1' : 2 * (rank K : ℝ) * ((rank K : ℝ) * (R : ℝ)) ≤
              2 * (l.length : ℝ) * (l.length : ℝ) * (R : ℝ) := by
            have hsq : (rank K : ℝ) * (rank K : ℝ) ≤ (l.length : ℝ) * (l.length : ℝ) := mul_le_mul hr hr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            nlinarith
          have h2' : 2 * ((R : ℝ) + 2 * (n : ℝ) * (d_F : ℝ)) * (logβN : ℝ) ≤
              (2 * (R : ℝ) + 4 * (l.length : ℝ) * (d_F : ℝ) + 2) * (logβN : ℝ) := by
            have : 2 * ((R : ℝ) + 2 * (n : ℝ) * (d_F : ℝ)) ≤
                2 * (R : ℝ) + 4 * (l.length : ℝ) * (d_F : ℝ) + 2 := by
              nlinarith [Nat.cast_nonneg (α := ℝ) d_F]
            exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
          linarith [Nat.cast_nonneg (α := ℝ) l.length]
        linarith
      -- Now divide `q v` and `au i` by 2: `q v = 2 * q' v + δ v`, `au i = 2 * a' i + ε i`!
      let q' : FinitePlace K → ℤ := fun v => (-q v) / 2
      let δ : FinitePlace K → ℤ := fun v => (-q v) % 2
      let a' : Fin (rank K) → ℤ := fun i => (-au i) / 2
      let ε : Fin (rank K) → ℤ := fun i => (-au i) % 2
      let m_sym := (∏ v ∈ S_sym, (ψ (π v)) ^ (q' v)) *
        (∏ i : Fin (rank K), (ψ ((u i : 𝓞 K) : K)) ^ (a' i))
      let m := m_sym * m_pos
      let y := x0 * m_sym⁻¹
      have hψπ_sym_M : ∀ v ∈ S_sym, ψ (π v) ∈ M ∧ (ψ (π v))⁻¹ ∈ M ∧ Height.logHeight₁ (ψ (π v)) ≤ 2 * (B0 : ℝ) := by
        intro v hv
        have hvS : v ∈ S_set := (Finset.mem_filter.mp hv).1
        have hσvS : sigmaFinitePlace σ v ∈ S_set := (Finset.mem_filter.mp hv).2
        have hvT : v ∈ Tβ := (Finset.mem_filter.mp hvS).1
        have hO : ∀ w : FinitePlace K, w ∉ S_set → w (ψ (π v)) = 1 := by
          intro w hw
          simp only [ψ, map_div₀, ← sigmaFinitePlace_apply σ w (π v)]
          have hne1 : w ≠ v := fun h => hw (h ▸ hvS)
          have hne2 : sigmaFinitePlace σ w ≠ v := fun h => by
            have := congrArg (sigmaFinitePlace σ) h
            rw [hσ_inv] at this
            exact hw (this ▸ hσvS)
          rw [hπ_other v w hne1, hπ_other v _ hne2, div_one]
        have hmem : ψ (π v) ∈ Osub a s := (hOsub_iff _).mpr fun w hw => (hO w hw).le
        have hinv : (ψ (π v))⁻¹ ∈ Osub a s := (hOsub_iff _).mpr fun w hw => by rw [map_inv₀, hO w hw, inv_one]
        have hn := hψ_norm (hπ_ne v)
        have hni : (ψ (π v))⁻¹ * σ ((ψ (π v))⁻¹) = 1 := by
          rw [map_inv₀, ← mul_inv, hn.2, inv_one]
        exact ⟨⟨hn.1, fun _ => hn.2, hmem, fun _ => hinv⟩,
          ⟨inv_ne_zero hn.1, fun _ => hni, hinv, fun _ => by rwa [inv_inv]⟩,
          (logHeight₁_div_sigma σ (π v)).trans (mul_le_mul_of_nonneg_left (hB0_π v hvT) zero_le_two)⟩
      have hψu_M : ∀ i : Fin (rank K), ψ ((u i : 𝓞 K) : K) ∈ M ∧ (ψ ((u i : 𝓞 K) : K))⁻¹ ∈ M ∧
          Height.logHeight₁ (ψ ((u i : 𝓞 K) : K)) ≤ 2 * (B0 : ℝ) := by
        intro i
        have hui_ne : ((u i : 𝓞 K) : K) ≠ 0 := fun h0 => (u i).ne_zero (Subtype.ext h0)
        have hn := hψ_norm hui_ne
        have hO : ∀ z : (𝓞 K)ˣ, ((z : 𝓞 K) : K) ∈ Osub a s :=
          fun z => Algebra.subset_adjoin (Set.mem_union_right _ (z : 𝓞 K).2)
        have hσu_inv : (σ ((u i : 𝓞 K) : K))⁻¹ ∈ Osub a s := by
          have heq : (σ ((u i : 𝓞 K) : K))⁻¹ = σ ((((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) :=
            (eq_inv_of_mul_eq_one_right (by rw [← map_mul]; norm_cast; simp)).symm
          rw [heq]
          exact Algebra.subset_adjoin (Set.mem_union_right _ ((((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K).2.map σ.toAlgHom))
        have hmem : ψ ((u i : 𝓞 K) : K) ∈ Osub a s := by
          rw [show ψ ((u i : 𝓞 K) : K) = ((u i : 𝓞 K) : K) * (σ ((u i : 𝓞 K) : K))⁻¹ by simp [ψ, div_eq_mul_inv]]
          exact (Osub a s).mul_mem (hO (u i)) hσu_inv
        have hinv : (ψ ((u i : 𝓞 K) : K))⁻¹ ∈ Osub a s := by
          have heq : (ψ ((u i : 𝓞 K) : K))⁻¹ = σ ((u i : 𝓞 K) : K) * ((((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) := by
            simp only [ψ, inv_div]
            have : (((u i : 𝓞 K) : K))⁻¹ = ((((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) :=
              (eq_inv_of_mul_eq_one_right (by norm_cast; simp)).symm
            rw [div_eq_mul_inv, this]
          rw [heq]
          exact (Osub a s).mul_mem
            (Algebra.subset_adjoin (Set.mem_union_right _ ((u i : 𝓞 K).2.map σ.toAlgHom)))
            (hO (u i)⁻¹)
        have hni : (ψ ((u i : 𝓞 K) : K))⁻¹ * σ ((ψ ((u i : 𝓞 K) : K))⁻¹) = 1 := by
          rw [map_inv₀, ← mul_inv, hn.2, inv_one]
        exact ⟨⟨hn.1, fun _ => hn.2, hmem, fun _ => hinv⟩,
          ⟨inv_ne_zero hn.1, fun _ => hni, hinv, fun _ => by rwa [inv_inv]⟩,
          (logHeight₁_div_sigma σ _).trans (mul_le_mul_of_nonneg_left (hB0_u i) zero_le_two)⟩
      have hm_sym_ne : m_sym ≠ 0 := mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun v _ => zpow_ne_zero _ (hψ_norm (hπ_ne v)).1)
        (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _
          (hψ_norm (show ((u i : 𝓞 K) : K) ≠ 0 from fun h0 => (u i).ne_zero (Subtype.ext h0))).1)
      have hm_sym_norm : m_sym * σ m_sym = 1 := by
        simp only [m_sym, map_mul, map_prod, map_zpow₀]
        have h1 : (∏ v ∈ S_sym, ψ (π v) ^ q' v) * (∏ v ∈ S_sym, σ (ψ (π v)) ^ q' v) = 1 := by
          rw [← Finset.prod_mul_distrib]; apply Finset.prod_eq_one; intro v _
          rw [← mul_zpow, (hψ_norm (hπ_ne v)).2, one_zpow]
        have h2 : (∏ i : Fin (rank K), ψ ((u i : 𝓞 K) : K) ^ a' i) *
            (∏ i : Fin (rank K), σ (ψ ((u i : 𝓞 K) : K)) ^ a' i) = 1 := by
          rw [← Finset.prod_mul_distrib]; apply Finset.prod_eq_one; intro i _
          rw [← mul_zpow, (hψ_norm (show ((u i : 𝓞 K) : K) ≠ 0 from fun h0 => (u i).ne_zero (Subtype.ext h0))).2, one_zpow]
        calc _ = ((∏ v ∈ S_sym, ψ (π v) ^ q' v) * (∏ v ∈ S_sym, σ (ψ (π v)) ^ q' v)) *
            ((∏ i : Fin (rank K), ψ ((u i : 𝓞 K) : K) ^ a' i) *
             (∏ i : Fin (rank K), σ (ψ ((u i : 𝓞 K) : K)) ^ a' i)) := by ring
          _ = 1 * 1 := by rw [h1, h2]
          _ = 1 := one_mul 1
      have hxy : x = y * m := by
        simp only [y, m, x0]
        field_simp [hm_sym_ne, hm_pos_ne]
      have hy_ne : y ≠ 0 := mul_ne_zero hx0_ne (inv_ne_zero hm_sym_ne)
      have hy_norm : y * σ y = 1 := by
        simp only [y, map_mul, map_inv₀]
        have h1 : m_sym⁻¹ * (σ m_sym)⁻¹ = 1 := by rw [← mul_inv, hm_sym_norm, inv_one]
        calc x0 * m_sym⁻¹ * (σ x0 * (σ m_sym)⁻¹) = (x0 * σ x0) * (m_sym⁻¹ * (σ m_sym)⁻¹) := by ring
          _ = 1 * 1 := by rw [hx0_norm, h1]
          _ = 1 := one_mul 1
      -- Check `y^2 = ψ x2 * ∏_{v ∈ S_sym} (ψ (π v))^{δ v} * ∏_i (ψ (u i))^{ε i}`!
      have hy_sq : y ^ 2 = ψ x2 * (∏ v ∈ S_sym, (ψ (π v)) ^ (δ v)) *
          (∏ i : Fin (rank K), (ψ ((u i : 𝓞 K) : K)) ^ (ε i)) := by
        have hψ_x0 : ψ x0 = x0 ^ 2 := by
          have hsz : σ x0 = x0⁻¹ := eq_inv_of_mul_eq_one_right hx0_norm
          simp only [ψ, hsz, div_inv_eq_mul, sq]
        have hψ_x2 : ψ x2 = x0 ^ 2 * (∏ v ∈ S_sym, (ψ (π v)) ^ (q v)) *
            (∏ i : Fin (rank K), (ψ ((u i : 𝓞 K) : K)) ^ (au i)) := by
          have hprod1 : ψ (∏ v ∈ S_sym, (π v) ^ (q v)) = ∏ v ∈ S_sym, (ψ (π v)) ^ (q v) := by
            induction S_sym using Finset.induction_on with
            | empty => simp [ψ]
            | @insert v S' hv ih =>
              rw [Finset.prod_insert hv, Finset.prod_insert hv, hψ_mul, hψ_zpow, ih]
          have hprod2 : ψ (∏ i : Fin (rank K), ((u i : 𝓞 K) : K) ^ (au i)) =
              ∏ i : Fin (rank K), (ψ ((u i : 𝓞 K) : K)) ^ (au i) := by
            have : ∀ s' : Finset (Fin (rank K)),
                ψ (∏ i ∈ s', ((u i : 𝓞 K) : K) ^ (au i)) =
                ∏ i ∈ s', (ψ ((u i : 𝓞 K) : K)) ^ (au i) := by
              intro s'
              induction s' using Finset.induction_on with
              | empty => simp [ψ]
              | @insert i S' hi ih =>
                rw [Finset.prod_insert hi, Finset.prod_insert hi, hψ_mul, hψ_zpow, ih]
            exact this Finset.univ
          simp only [x2, x1, hψ_mul, hψ_x0, hprod1, hprod2]
        have h1 : (∏ v ∈ S_sym, (ψ (π v)) ^ (q v)) * (∏ v ∈ S_sym, (ψ (π v)) ^ (δ v)) =
            (∏ v ∈ S_sym, (ψ (π v)) ^ (q' v))⁻¹ ^ 2 := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_pow]
          apply Finset.prod_congr rfl
          intro v _
          have hne := (hψ_norm (hπ_ne v)).1
          rw [← zpow_add₀ hne, ← zpow_neg, ← zpow_natCast, ← zpow_mul]
          congr 1
          dsimp only [q', δ]
          have hm := Int.mul_ediv_add_emod (-q v) 2
          simp only [Nat.cast_ofNat]
          linarith
        have h2 : (∏ i : Fin (rank K), (ψ ((u i : 𝓞 K) : K)) ^ (au i)) *
            (∏ i : Fin (rank K), (ψ ((u i : 𝓞 K) : K)) ^ (ε i)) =
            (∏ i : Fin (rank K), (ψ ((u i : 𝓞 K) : K)) ^ (a' i))⁻¹ ^ 2 := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_pow]
          apply Finset.prod_congr rfl
          intro i _
          have hne := (hψ_norm (show ((u i : 𝓞 K) : K) ≠ 0 from fun h0 => (u i).ne_zero (Subtype.ext h0))).1
          rw [← zpow_add₀ hne, ← zpow_neg, ← zpow_natCast, ← zpow_mul]
          congr 1
          dsimp only [a', ε]
          have hm := Int.mul_ediv_add_emod (-au i) 2
          simp only [Nat.cast_ofNat]
          linarith
        rw [hψ_x2]
        calc y ^ 2 = x0 ^ 2 * (m_sym⁻¹ ^ 2) := by simp only [y, mul_pow]
          _ = x0 ^ 2 * ((∏ v ∈ S_sym, (ψ (π v)) ^ (q' v))⁻¹ ^ 2 *
                (∏ i : Fin (rank K), (ψ ((u i : 𝓞 K) : K)) ^ (a' i))⁻¹ ^ 2) := by
              simp only [m_sym, mul_inv, mul_pow]
          _ = _ := by rw [← h1, ← h2]; ring
      -- Take `logHeight₁` of `hy_sq`!
      have hHy : Height.logHeight₁ y ≤ (B : ℝ) := by
        have hprod_le : ∀ {ι : Type} (s' : Finset ι) (f : ι → K),
            Height.logHeight₁ (∏ i ∈ s', f i) ≤ ∑ i ∈ s', Height.logHeight₁ (f i) := by
          intro ι s' f
          induction s' using Finset.induction_on with
          | empty => simp
          | @insert i S' hi ih =>
            rw [Finset.prod_insert hi, Finset.sum_insert hi]
            have hmul := logHeight₁_mul_le (f i) (∏ j ∈ S', f j)
            linarith
        have h2y : 2 * Height.logHeight₁ y ≤
            2 * (B0 : ℝ) + (S_sym.card : ℝ) * (2 * (B0 : ℝ)) + (rank K : ℝ) * (2 * (B0 : ℝ)) := by
          rw [← logHeight₁_sq y, hy_sq]
          have hA1 := logHeight₁_mul_le (ψ x2 * ∏ v ∈ S_sym, ψ (π v) ^ δ v)
            (∏ i : Fin (rank K), ψ ((u i : 𝓞 K) : K) ^ ε i)
          have hA2 := logHeight₁_mul_le (ψ x2) (∏ v ∈ S_sym, ψ (π v) ^ δ v)
          have h1 : Height.logHeight₁ (ψ x2) ≤ 2 * (B0 : ℝ) :=
            (logHeight₁_div_sigma σ x2).trans (mul_le_mul_of_nonneg_left hHx2 zero_le_two)
          have h2 : Height.logHeight₁ (∏ v ∈ S_sym, (ψ (π v)) ^ (δ v)) ≤
              (S_sym.card : ℝ) * (2 * (B0 : ℝ)) := by
            refine (hprod_le S_sym _).trans ?_
            calc ∑ v ∈ S_sym, Height.logHeight₁ ((ψ (π v)) ^ (δ v))
              _ ≤ ∑ _v ∈ S_sym, (2 * (B0 : ℝ)) := by
                  apply Finset.sum_le_sum
                  intro v hv
                  have h0 := Int.emod_nonneg (-q v) (by norm_num : (2 : ℤ) ≠ 0)
                  have hlt := Int.emod_lt_of_pos (-q v) (by norm_num : (0 : ℤ) < 2)
                  have hcases : δ v = 0 ∨ δ v = 1 := by dsimp only [δ]; omega
                  rcases hcases with h | h
                  · rw [h, zpow_zero]; simp
                  · rw [h, zpow_one]; exact (hψπ_sym_M v hv).2.2
              _ = (S_sym.card : ℝ) * (2 * (B0 : ℝ)) := by simp
          have h3 : Height.logHeight₁ (∏ i : Fin (rank K), (ψ ((u i : 𝓞 K) : K)) ^ (ε i)) ≤
              (rank K : ℝ) * (2 * (B0 : ℝ)) := by
            refine (hprod_le Finset.univ _).trans ?_
            calc ∑ i : Fin (rank K), Height.logHeight₁ ((ψ ((u i : 𝓞 K) : K)) ^ (ε i))
              _ ≤ ∑ _i : Fin (rank K), (2 * (B0 : ℝ)) := by
                  apply Finset.sum_le_sum
                  intro i _
                  have h0 := Int.emod_nonneg (-au i) (by norm_num : (2 : ℤ) ≠ 0)
                  have hlt := Int.emod_lt_of_pos (-au i) (by norm_num : (0 : ℤ) < 2)
                  have hcases : ε i = 0 ∨ ε i = 1 := by dsimp only [ε]; omega
                  rcases hcases with h | h
                  · rw [h, zpow_zero]; simp
                  · rw [h, zpow_one]; exact (hψu_M i).2.2
              _ = (rank K : ℝ) * (2 * (B0 : ℝ)) := by simp
          linarith
        have hS_le : (S_sym.card : ℝ) ≤ (Tβ.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _))
        have hB_ge : (S_sym.card + rank K + 1 : ℝ) * (B0 : ℝ) ≤ (B : ℝ) := by
          have := mul_le_mul_of_nonneg_right (by linarith : (S_sym.card : ℝ) + rank K + 1 ≤ Tβ.card + rank K + 1)
            (Nat.cast_nonneg B0)
          exact this.trans hgen_bound
        linarith
      -- Check `m ∈ closure`
      have hm_cl : m ∈ Submonoid.closure {g : K | g ∈ M ∧ Height.logHeight₁ g ≤ (B : ℝ)} := by
        have hzpow_cl : ∀ (g : K), g ∈ M → g⁻¹ ∈ M → Height.logHeight₁ g ≤ (B : ℝ) →
            ∀ k : ℤ, g ^ k ∈ Submonoid.closure {z : K | z ∈ M ∧ Height.logHeight₁ z ≤ (B : ℝ)} := by
          intro g hg hgi hH k
          cases k with
          | ofNat m =>
            change g ^ (m : ℤ) ∈ _
            rw [zpow_natCast]
            have hmem : g ∈ Submonoid.closure {z : K | z ∈ M ∧ Height.logHeight₁ z ≤ (B : ℝ)} :=
              Submonoid.subset_closure ⟨hg, hH⟩
            exact Submonoid.pow_mem _ hmem m
          | negSucc m =>
            rw [zpow_negSucc, ← inv_pow]
            have hmem : g⁻¹ ∈ Submonoid.closure {z : K | z ∈ M ∧ Height.logHeight₁ z ≤ (B : ℝ)} :=
              Submonoid.subset_closure ⟨hgi, by rwa [Height.logHeight₁_inv]⟩
            exact Submonoid.pow_mem _ hmem _
        apply Submonoid.mul_mem
        · apply Submonoid.mul_mem
          · apply Submonoid.prod_mem
            intro v hv
            exact hzpow_cl (ψ (π v)) (hψπ_sym_M v hv).1 (hψπ_sym_M v hv).2.1
              ((hψπ_sym_M v hv).2.2.trans h2B0_le_B) (q' v)
          · apply Submonoid.prod_mem
            intro i _
            exact hzpow_cl (ψ ((u i : 𝓞 K) : K)) (hψu_M i).1 (hψu_M i).2.1
              ((hψu_M i).2.2.trans h2B0_le_B) (a' i)
        · apply Submonoid.prod_mem
          intro v hv
          exact Submonoid.pow_mem _ (Submonoid.subset_closure (hψπ_pos_M v hv)) (qpos v)
      -- Check `y` support and `x ∈ M → y ∈ M`
      have hy_supp : ∀ w : FinitePlace K, w ∉ Tβ → w y = 1 := by
        intro w hw
        have hms1 : w m_sym = 1 := by
          simp only [m_sym, map_mul, map_prod, map_zpow₀]
          have h1 : ∏ v ∈ S_sym, w (ψ (π v)) ^ q' v = 1 := by
            apply Finset.prod_eq_one; intro v hv
            have hvT : v ∈ Tβ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
            simp only [ψ, map_div₀, ← sigmaFinitePlace_apply σ w (π v)]
            rw [hπ_other v w (fun h => hw (h ▸ hvT)),
              hπ_other v (sigmaFinitePlace σ w) (fun h => hw ((hTβ_sigma w).mpr (h ▸ hvT))), div_one, one_zpow]
          have h2 : ∏ i : Fin (rank K), w (ψ ((u i : 𝓞 K) : K)) ^ a' i = 1 := by
            apply Finset.prod_eq_one; intro i _
            have hunit1 : ∀ z : FinitePlace K, z ((u i : 𝓞 K) : K) = 1 := by
              intro z
              have h1' : z ((u i : 𝓞 K) : K) ≤ 1 := (ClearByPowers.integral_iff _).mp (u i : 𝓞 K).2 z
              have h2' : z ((((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ≤ 1 := (ClearByPowers.integral_iff _).mp (((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K).2 z
              have hinv : z ((((u i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = (z ((u i : 𝓞 K) : K))⁻¹ :=
                eq_inv_of_mul_eq_one_right (by rw [← map_mul]; norm_cast; simp)
              rw [hinv] at h2'
              exact le_antisymm h1' ((inv_le_one₀ (FinitePlace.pos_iff.mpr
                (fun h0 => (u i).ne_zero (Subtype.ext h0)))).mp h2')
            simp only [ψ, map_div₀, ← sigmaFinitePlace_apply σ w, hunit1, div_one, one_zpow]
          rw [h1, h2, mul_one]
        simp only [y, map_mul, map_inv₀, hx0_supp w hw, hms1, inv_one, mul_one]
      have hyM : x ∈ M → y ∈ M := by
        intro hxM
        -- First `m_sym⁻¹ ∈ M`
        have hm_sym_inv_M : m_sym⁻¹ ∈ M := by
          have hzpow_M : ∀ (g : K), g ∈ M → g⁻¹ ∈ M → ∀ k : ℤ, g ^ k ∈ M := by
            intro g hg hgi k
            cases k with
            | ofNat m => change g ^ (m : ℤ) ∈ M; rw [zpow_natCast]; exact M.pow_mem hg m
            | negSucc m => rw [zpow_negSucc, ← inv_pow]; exact M.pow_mem hgi _
          have h1 : m_sym⁻¹ = (∏ v ∈ S_sym, (ψ (π v)) ^ (-q' v)) *
              (∏ i : Fin (rank K), (ψ ((u i : 𝓞 K) : K)) ^ (-a' i)) := by
            simp only [m_sym, mul_inv, ← Finset.prod_inv_distrib]
            congr 1
            · apply Finset.prod_congr rfl; intro v _; rw [zpow_neg]
            · apply Finset.prod_congr rfl; intro i _; rw [zpow_neg]
          rw [h1]
          exact M.mul_mem
            (M.prod_mem fun v hv => hzpow_M _ (hψπ_sym_M v hv).1 (hψπ_sym_M v hv).2.1 _)
            (M.prod_mem fun i _ => hzpow_M _ (hψu_M i).1 (hψu_M i).2.1 _)
        -- Next show `x0 ∈ M` (for `twoSided = true`, `m_pos = 1`, `x0 = x`; for `twoSided = false`, `valExp w x0 ≤ 0` for all `w ∉ S_set`!)
        have hx0_M : x0 ∈ M := by
          cases hTS : twoSided
          · refine ⟨hx0_ne, fun _ => hx0_norm, (hOsub_iff _).mpr fun w hw => ?_, by simp [hTS]⟩
            by_cases hwT : w ∈ Tβ
            · -- Check `valExp w x0 ≤ 0`!
              rw [← valExp_le_zero_iff w hx0_ne]
              by_cases hσw_S : sigmaFinitePlace σ w ∈ S_set
              · have hw_pos : w ∈ S_pos := Finset.mem_filter.mpr ⟨hwT, hw, hσw_S⟩
                have hwx_le : valExp w x ≤ 0 := (valExp_le_zero_iff w hx0).mpr ((hOsub_iff _).mp hxM.2.2.1 w hw)
                -- Wait: `valExp w x0 = valExp w x + qpos w * h = -((-valExp w x) % h) ≤ 0`!
                have hS_pos_eq : S_pos_eff = S_pos := by simp [S_pos_eff, hTS]
                have hsum : valExp w m_pos = (qpos w : ℤ) * (-(NumberField.classNumber K : ℤ)) := by
                  have hm_pos_val : valExp w m_pos = ∑ v ∈ S_pos,
                      (qpos v : ℤ) * (valExp w (π v) - valExp (sigmaFinitePlace σ w) (π v)) := by
                    dsimp only [m_pos]; rw [hS_pos_eq]
                    induction S_pos using Finset.induction_on with
                    | empty => simp [valExp_one]
                    | @insert v S' hv ih =>
                      rw [Finset.prod_insert hv, Finset.sum_insert hv,
                        valExp_mul w (pow_ne_zero _ (hψ_norm (hπ_ne v)).1)
                          (Finset.prod_ne_zero_iff.mpr fun v' _ => pow_ne_zero _ (hψ_norm (hπ_ne v')).1), ih]
                      congr 1
                      have hp : valExp w ((ψ (π v)) ^ qpos v) = (qpos v : ℤ) * valExp w (ψ (π v)) := by
                        have h := finitePlace_eq_absNorm_zpow w (pow_ne_zero (qpos v) (hψ_norm (hπ_ne v)).1)
                        rw [map_pow, finitePlace_eq_absNorm_zpow w (hψ_norm (hπ_ne v)).1,
                          ← zpow_natCast, ← zpow_mul, mul_comm] at h
                        exact ((zpow_right_strictMono₀ (absNorm_gt_one w)).injective h).symm
                      rw [hp]; congr 1
                      have hσne : σ (π v) ≠ 0 := fun h => hπ_ne v (σ.injective (by simpa using h))
                      rw [show ψ (π v) = π v * (σ (π v))⁻¹ by simp [ψ, div_eq_mul_inv],
                        valExp_mul w (hπ_ne v) (inv_ne_zero hσne), valExp_inv w hσne, sub_eq_add_neg]
                      congr 2
                      have h1 := finitePlace_eq_absNorm_zpow (sigmaFinitePlace σ w) (hπ_ne v)
                      rw [sigmaFinitePlace_apply, finitePlace_eq_absNorm_zpow w hσne] at h1
                      have hn_eq : (Ideal.absNorm (sigmaFinitePlace σ w).maximalIdeal.asIdeal : ℝ) =
                          (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
                        simp only [sigmaFinitePlace, Equiv.coe_fn_mk, FinitePlace.maximalIdeal_mk]
                        exact_mod_cast sigmaSpectrum_absNorm σ w.maximalIdeal
                      rw [hn_eq] at h1
                      exact (zpow_right_strictMono₀ (absNorm_gt_one w)).injective h1
                  rw [hm_pos_val, Finset.sum_eq_single_of_mem w hw_pos]
                  · rw [hπ_v, (valExp_eq_zero_iff _ (hπ_ne w)).mpr (hπ_other w _ (fun h => hw (h ▸ hσw_S))), sub_zero]
                  · intro v hvS hne
                    have hne2 : sigmaFinitePlace σ w ≠ v := fun h => (Finset.mem_filter.mp hvS).2.1 (h ▸ hσw_S)
                    rw [(valExp_eq_zero_iff _ (hπ_ne v)).mpr (hπ_other v w hne.symm),
                      (valExp_eq_zero_iff _ (hπ_ne v)).mpr (hπ_other v _ hne2), sub_self, mul_zero]
                rw [show x0 = x * m_pos⁻¹ from rfl, valExp_mul w hx0 (inv_ne_zero hm_pos_ne),
                  valExp_inv w hm_pos_ne, hsum]
                by_cases hlt0 : valExp w x < 0
                · have hqp : (qpos w : ℤ) = (-valExp w x) / (NumberField.classNumber K : ℤ) := by
                    simp only [qpos, if_pos hlt0]
                    exact Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hZ_pos.le)
                  rw [hqp]
                  have h0 := Int.emod_nonneg (-valExp w x) hZ_pos.ne'
                  have hm := Int.mul_ediv_add_emod (-valExp w x) (NumberField.classNumber K : ℤ)
                  rw [mul_comm] at hm
                  linarith
                · simp only [qpos, if_neg hlt0, Nat.cast_zero, zero_mul, neg_zero, add_zero]
                  exact hwx_le
              · -- `w ∉ S_set ∧ σ w ∉ S_set`: `w m_pos = 1`, so `valExp w x0 = valExp w x ≤ 0`
                have hm1 : w m_pos = 1 := by
                  simp only [m_pos, S_pos_eff, hTS, Bool.false_eq_true, ↓reduceIte, map_prod, map_pow]
                  apply Finset.prod_eq_one; intro v hv
                  have hv' := Finset.mem_filter.mp hv
                  simp only [ψ, map_div₀, ← sigmaFinitePlace_apply σ w]
                  rw [hπ_other v w (fun h => hσw_S (h ▸ hv'.2.2)),
                    hπ_other v _ (fun h => hw (by have := congrArg (sigmaFinitePlace σ) h; rw [hσ_inv] at this; exact this ▸ hv'.2.2)),
                    div_one, one_pow]
                rw [show x0 = x * m_pos⁻¹ from rfl, valExp_mul w hx0 (inv_ne_zero hm_pos_ne),
                  valExp_inv w hm_pos_ne, (valExp_eq_zero_iff w hm_pos_ne).mpr hm1, neg_zero, add_zero]
                exact (valExp_le_zero_iff w hx0).mpr ((hOsub_iff _).mp hxM.2.2.1 w hw)
            · rw [hx0_supp w hwT]
          · have hm1 : m_pos = 1 := by simp [m_pos, S_pos_eff, hTS]
            simpa [x0, hm1] using hxM
        exact M.mul_mem hx0_M hm_sym_inv_M
      exact ⟨y, m, hxy, hm_cl, hy_ne, fun _ => hy_norm, hy_supp, hyM, hHy⟩
  -- Helper: `valExp w (σ x) = valExp (sigmaFinitePlace σ w) x`
  have hvalExp_sigma : ∀ (w : FinitePlace K) {z : K}, z ≠ 0 →
      valExp w (σ z) = valExp (sigmaFinitePlace σ w) z := by
    intro w z hz
    have hsz : σ z ≠ 0 := fun h => hz (σ.injective (by simpa using h))
    have ha := finitePlace_eq_absNorm_zpow (sigmaFinitePlace σ w) hz
    rw [sigmaFinitePlace_apply, finitePlace_eq_absNorm_zpow w hsz] at ha
    have hn_eq : (Ideal.absNorm (sigmaFinitePlace σ w).maximalIdeal.asIdeal : ℝ) =
        (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      simp only [sigmaFinitePlace, Equiv.coe_fn_mk, FinitePlace.maximalIdeal_mk]
      exact_mod_cast sigmaSpectrum_absNorm σ w.maximalIdeal
    rw [hn_eq] at ha
    exact (zpow_right_strictMono₀ (absNorm_gt_one w)).injective ha
  constructor
  · -- Part 1: Every `x ∈ M` lies in `Submonoid.closure {g ∈ M | logHeight₁ g ≤ B}`
    intro x hxM
    obtain ⟨hx0, hxn, hxO, hxiO⟩ := hxM
    have hsupp : ∀ v : FinitePlace K, v ∉ Tβ → v x = 1 := by
      intro v hvT
      have hv_notS : v ∉ S_set := fun h => hvT (Finset.mem_filter.mp h).1
      have hle1 : v x ≤ 1 := (hOsub_iff x).mp hxO v hv_notS
      have hge1 : 1 ≤ v x := by
        rcases hmode with hUN | hTS
        · have hσv_notT : sigmaFinitePlace σ v ∉ Tβ := fun h => hvT ((hTβ_sigma v).mpr h)
          have hσv_notS : sigmaFinitePlace σ v ∉ S_set := fun h => hσv_notT (Finset.mem_filter.mp h).1
          have hleσ : v (σ x) ≤ 1 := by
            rw [← sigmaFinitePlace_apply]; exact (hOsub_iff x).mp hxO _ hσv_notS
          have h1 : v x * v (σ x) = 1 := by rw [← map_mul, hxn hUN, map_one]
          nlinarith [(FinitePlace.pos_iff (w := v)).mpr hx0]
        · have hinv : v x⁻¹ ≤ 1 := (hOsub_iff x⁻¹).mp (hxiO hTS) v hv_notS
          rw [map_inv₀] at hinv
          exact (inv_le_one₀ (FinitePlace.pos_iff.mpr hx0)).mp hinv
      exact le_antisymm hle1 hge1
    have hbd_out : ∀ v ∈ Tβ,
        (useNorm = false → twoSided = true → v ∉ S_set → |valExp v x| ≤ 2 * (n : ℤ) * (d_F : ℤ)) ∧
        (useNorm = true → twoSided = true → v ∉ S_sym → |valExp v x| ≤ 2 * (n : ℤ) * (d_F : ℤ)) ∧
        (useNorm = true → twoSided = false → v ∉ S_sym →
          (v ∉ S_set ∧ sigmaFinitePlace σ v ∉ S_set → |valExp v x| ≤ 2 * (n : ℤ) * (d_F : ℤ)) ∧
          (v ∉ S_set ∧ sigmaFinitePlace σ v ∈ S_set → valExp v x ≤ 2 * (n : ℤ) * (d_F : ℤ))) := by
      intro v _
      have hnn : (0 : ℤ) ≤ 2 * (n : ℤ) * (d_F : ℤ) := by positivity
      refine ⟨fun _ hTS hv => ?_, fun hUN hTS hv => ?_, fun hUN _ _ => ⟨fun ⟨hv1, hv2⟩ => ?_, fun ⟨hv1, _⟩ => ?_⟩⟩
      · have h1 := (valExp_le_zero_iff v hx0).mpr ((hOsub_iff x).mp hxO v hv)
        have h2 := (valExp_le_zero_iff v (inv_ne_zero hx0)).mpr ((hOsub_iff x⁻¹).mp (hxiO hTS) v hv)
        rw [valExp_inv v hx0] at h2
        have h0 : valExp v x = 0 := by omega
        rw [h0, abs_zero]; exact hnn
      · have h0 : valExp v x = 0 := by
          by_cases hvS : v ∈ S_set
          · have hσv_notS : sigmaFinitePlace σ v ∉ S_set := fun h => hv (Finset.mem_filter.mpr ⟨hvS, h⟩)
            have h1 := (valExp_le_zero_iff (sigmaFinitePlace σ v) hx0).mpr ((hOsub_iff x).mp hxO _ hσv_notS)
            have h2 := (valExp_le_zero_iff (sigmaFinitePlace σ v) (inv_ne_zero hx0)).mpr ((hOsub_iff x⁻¹).mp (hxiO hTS) _ hσv_notS)
            rw [valExp_inv _ hx0] at h2
            have hσ0 : valExp (sigmaFinitePlace σ v) x = 0 := by omega
            have hm := valExp_mul v hx0 (show σ x ≠ 0 from fun h => hx0 (σ.injective (by simpa using h)))
            rw [hxn hUN, valExp_one, hvalExp_sigma v hx0, hσ0] at hm
            omega
          · have h1 := (valExp_le_zero_iff v hx0).mpr ((hOsub_iff x).mp hxO v hvS)
            have h2 := (valExp_le_zero_iff v (inv_ne_zero hx0)).mpr ((hOsub_iff x⁻¹).mp (hxiO hTS) v hvS)
            rw [valExp_inv v hx0] at h2
            omega
        rw [h0, abs_zero]; exact hnn
      · have h1 := (valExp_le_zero_iff v hx0).mpr ((hOsub_iff x).mp hxO v hv1)
        have h2 := (valExp_le_zero_iff (sigmaFinitePlace σ v) hx0).mpr ((hOsub_iff x).mp hxO _ hv2)
        have hm := valExp_mul v hx0 (show σ x ≠ 0 from fun h => hx0 (σ.injective (by simpa using h)))
        rw [hxn hUN, valExp_one, hvalExp_sigma v hx0] at hm
        have h0 : valExp v x = 0 := by omega
        rw [h0, abs_zero]; exact hnn
      · exact ((valExp_le_zero_iff v hx0).mpr ((hOsub_iff x).mp hxO v hv1)).trans hnn
    obtain ⟨y, m, hxy, hm_cl, _, _, _, hyM, hHy⟩ := hreduce x hx0 hxn hsupp hbd_out
    rw [hxy]
    exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨hyM ⟨hx0, hxn, hxO, hxiO⟩, hHy⟩) hm_cl
  · -- Part 2: Every `x ∈ Y` factors as `x = y * m` with `m ∈ M`, `y` supported on `Tβ`, `logHeight₁ y ≤ B`
    intro hbranch x hx0 hxn hF
    -- Derive `v ∉ S_set → valExp v x ≤ 2 * n * d_F` (from `hasPos l F = true`)
    have hpos_bound : ∀ v : FinitePlace K, v ∉ S_set →
        v ((d_F : K) ^ 2 * x) ≤ 1 ∧ valExp v x ≤ 2 * (n : ℤ) * (d_F : ℤ) := by
      have hhasPos : hasPos l F = true := by rcases hbranch with ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> exact h
      simp only [hasPos, List.any_eq_true, hasPosP, decide_eq_true_eq] at hhasPos
      obtain ⟨p, hpF, t, ht, htpos⟩ := hhasPos
      intro v hv_notS
      have hvp : v (evL a (x, x⁻¹) p) ≤ 1 := (hOsub_iff _).mp (hF p hpF) v hv_notS
      have hdom := laurent_dominance_pos hv.1 hclear.2.1 (hclear.2.2.2.2 p hpF) ⟨t, ht, htpos⟩ hx0 v hvp
      refine ⟨hdom, ?_⟩
      have hd2_ne : (d_F : K) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hclear.2.1.ne')
      have hle0 := (valExp_le_zero_iff v (mul_ne_zero hd2_ne hx0)).mpr hdom
      rw [valExp_mul v hd2_ne hx0] at hle0
      have hlb := valExp_nat_bound v hclear.2.1
      dsimp only [n] at *; omega
    -- Derive `v ∉ S_set → valExp v x ≥ -2 * n * d_F` when `twoSided = true` (from `hasNeg l F = true`)
    have hneg_bound : twoSided = true → ∀ v : FinitePlace K, v ∉ S_set →
        v ((d_F : K) ^ 2 * x⁻¹) ≤ 1 ∧ -(2 * (n : ℤ) * (d_F : ℤ)) ≤ valExp v x := by
      intro hTS
      have hhasNeg : hasNeg l F = true := by
        rcases hbranch with ⟨_, _, h⟩ | ⟨h0, _, _⟩
        · exact h
        · simp [hTS] at h0
      simp only [hasNeg, List.any_eq_true, hasNegP, decide_eq_true_eq] at hhasNeg
      obtain ⟨p, hpF, t, ht, htneg⟩ := hhasNeg
      intro v hv_notS
      have hvp : v (evL a (x, x⁻¹) p) ≤ 1 := (hOsub_iff _).mp (hF p hpF) v hv_notS
      have hdom := laurent_dominance_neg hv.1 hclear.2.1 (hclear.2.2.2.2 p hpF) ⟨t, ht, htneg⟩ hx0 v hvp
      refine ⟨hdom, ?_⟩
      have hd2_ne : (d_F : K) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hclear.2.1.ne')
      have hle0 := (valExp_le_zero_iff v (mul_ne_zero hd2_ne (inv_ne_zero hx0))).mpr hdom
      rw [valExp_mul v hd2_ne (inv_ne_zero hx0), valExp_inv v hx0] at hle0
      have hlb := valExp_nat_bound v hclear.2.1
      dsimp only [n] at *; omega
    have hsupp : ∀ v : FinitePlace K, v ∉ Tβ → v x = 1 := by
      intro v hvT
      have hv_β : v ((d_s * d_F : ℕ) : K) = 1 := by
        by_contra hne; exact hvT ((hTβ v).mpr hne)
      have hv_dF : v (d_F : K) = 1 := by
        have h1 : v (d_s : K) ≤ 1 := (ClearByPowers.integral_iff _).mp (isIntegral_natCast d_s) v
        have h2 : v (d_F : K) ≤ 1 := (ClearByPowers.integral_iff _).mp (isIntegral_natCast d_F) v
        have hprod : v (d_s : K) * v (d_F : K) = 1 := by simpa [Nat.cast_mul, map_mul] using hv_β
        nlinarith [(FinitePlace.pos_iff (w := v)).mpr (Nat.cast_ne_zero.mpr hclear.1.ne' : (d_s : K) ≠ 0),
          (FinitePlace.pos_iff (w := v)).mpr (Nat.cast_ne_zero.mpr hclear.2.1.ne' : (d_F : K) ≠ 0)]
      have hv_notS : v ∉ S_set := fun h => hvT (Finset.mem_filter.mp h).1
      have hle1 : v x ≤ 1 := by
        have h := (hpos_bound v hv_notS).1
        simpa [map_mul, map_pow, hv_dF] using h
      have hge1 : 1 ≤ v x := by
        rcases hbranch with ⟨hTS, _, _⟩ | ⟨_, hUN, _⟩
        · have h := (hneg_bound hTS v hv_notS).1
          rw [map_mul, map_pow, hv_dF, one_pow, one_mul, map_inv₀] at h
          exact (inv_le_one₀ (FinitePlace.pos_iff.mpr hx0)).mp h
        · have hσv_notT : sigmaFinitePlace σ v ∉ Tβ := fun h => hvT ((hTβ_sigma v).mpr h)
          have hσv_notS : sigmaFinitePlace σ v ∉ S_set := fun h => hσv_notT (Finset.mem_filter.mp h).1
          have hσ_dF : sigmaFinitePlace σ v (d_F : K) = 1 := by
            rw [sigmaFinitePlace_apply, show σ (d_F : K) = (d_F : K) from map_natCast σ d_F, hv_dF]
          have h := (hpos_bound (sigmaFinitePlace σ v) hσv_notS).1
          rw [map_mul, map_pow, hσ_dF, one_pow, one_mul, sigmaFinitePlace_apply] at h
          have h1 : v x * v (σ x) = 1 := by rw [← map_mul, hxn hUN, map_one]
          nlinarith [(FinitePlace.pos_iff (w := v)).mpr hx0]
      exact le_antisymm hle1 hge1
    have hbd_out : ∀ v ∈ Tβ,
        (useNorm = false → twoSided = true → v ∉ S_set → |valExp v x| ≤ 2 * (n : ℤ) * (d_F : ℤ)) ∧
        (useNorm = true → twoSided = true → v ∉ S_sym → |valExp v x| ≤ 2 * (n : ℤ) * (d_F : ℤ)) ∧
        (useNorm = true → twoSided = false → v ∉ S_sym →
          (v ∉ S_set ∧ sigmaFinitePlace σ v ∉ S_set → |valExp v x| ≤ 2 * (n : ℤ) * (d_F : ℤ)) ∧
          (v ∉ S_set ∧ sigmaFinitePlace σ v ∈ S_set → valExp v x ≤ 2 * (n : ℤ) * (d_F : ℤ))) := by
      intro v _
      refine ⟨fun _ hTS hv => ?_, fun hUN hTS hv => ?_, fun hUN _ _ => ⟨fun ⟨hv1, hv2⟩ => ?_, fun ⟨hv1, _⟩ => ?_⟩⟩
      · exact abs_le.mpr ⟨(hneg_bound hTS v hv).2, (hpos_bound v hv).2⟩
      · by_cases hvS : v ∈ S_set
        · have hσv_notS : sigmaFinitePlace σ v ∉ S_set := fun h => hv (Finset.mem_filter.mpr ⟨hvS, h⟩)
          have hσ_bd : |valExp (sigmaFinitePlace σ v) x| ≤ 2 * (n : ℤ) * (d_F : ℤ) :=
            abs_le.mpr ⟨(hneg_bound hTS _ hσv_notS).2, (hpos_bound _ hσv_notS).2⟩
          have hm := valExp_mul v hx0 (show σ x ≠ 0 from fun h => hx0 (σ.injective (by simpa using h)))
          rw [hxn hUN, valExp_one, hvalExp_sigma v hx0] at hm
          have hneg : valExp v x = -valExp (sigmaFinitePlace σ v) x := by omega
          rwa [hneg, abs_neg]
        · exact abs_le.mpr ⟨(hneg_bound hTS v hvS).2, (hpos_bound v hvS).2⟩
      · have hup := (hpos_bound v hv1).2
        have hupσ := (hpos_bound (sigmaFinitePlace σ v) hv2).2
        have hm := valExp_mul v hx0 (show σ x ≠ 0 from fun h => hx0 (σ.injective (by simpa using h)))
        rw [hxn hUN, valExp_one, hvalExp_sigma v hx0] at hm
        exact abs_le.mpr ⟨by omega, hup⟩
      · exact (hpos_bound v hv1).2
    obtain ⟨y, m, hxy, hm_cl, hy0, hyn, hy_supp, _, hHy⟩ := hreduce x hx0 hxn hsupp hbd_out
    have hcl_le : Submonoid.closure {g : K | g ∈ M ∧ Height.logHeight₁ g ≤ (B : ℝ)} ≤ M :=
      Submonoid.closure_le.mpr (fun g hg => hg.1)
    exact ⟨y, m, hxy, hcl_le hm_cl, hy0, hyn, fun v hv1 => hy_supp v (fun h => ((hTβ v).mp h) hv1), hHy⟩

/-- Bridge from `Height.logHeight₁ x ≤ B` (with `finrank ℚ K ≤ B`) to `FieldBoundedRootTable`'s
predicate `roots x (UnitAnn.cap (2 * B))`. -/
lemma roots_of_logHeight₁_le {x : K} {B : ℕ} (hd : Module.finrank ℚ K ≤ B)
    (hh : Height.logHeight₁ x ≤ (B : ℝ)) :
    ∃ f : Polynomial ℤ, f ≠ 0 ∧ f.natDegree ≤ UnitAnn.cap (2 * B) ∧
      (∀ j, (f.coeff j).natAbs ≤ UnitAnn.cap (2 * B)) ∧ Polynomial.aeval x f = 0 := by
  obtain ⟨f, hf0, hfx, e, he, hle, c, z, hmap, hmahler⟩ := UnitRelativeMahlerAux.main x B hd hh
  refine ⟨f, hf0, ?_, fun j => UnitAnn.height (2 * B) f e he hle c z hmap hmahler j, hfx⟩
  have h1 : f.natDegree ≤ 2 * B := he ▸ hle
  exact h1.trans (Nat.le_add_right (2 * B) _)

end MainBound

end

end LaurentOrbit
