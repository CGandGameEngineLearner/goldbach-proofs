import New.Reduction.Zeros.SplitTentUpper
import Mathlib.NumberTheory.Chebyshev

/-!
# A lower bound for the split-prime tent sum of a number field

Let `J` be a number field in which, for the rational primes `p > N₀`, one unramified prime of
degree one over `p` forces `p` to split completely (as in a Galois field). Then there is `C` with
`8 (e^{1/8} - 1)² e^V - C (V + 1) e^{(125/128) V} ≤ [J : ℚ] · levelSplitTent J V`
for `V ≥ 1` with `e^V ≥ N₀` and `e^V ≥ |disc J|`. With `finrank_mul_levelSplitTent_le` this gives
`[J : ℚ] · levelSplitTent J V ~ 8 (e^{1/8} - 1)² e^V`.
-/

noncomputable section

open Complex Real Set Filter NumberField Finset
open DedekindZetaZeroFree
open ArithmeticFunction (vonMangoldt)
open scoped Classical

namespace New

/-- The trivial one-member family has principal share one. -/
lemma rayFamilyPrincipalShare_trivial (J : Type) [Field J] [NumberField J] :
    rayFamilyPrincipalShare (trivialRayFamily J) = 1 := by
  have hprin (i : Unit) : (trivialRayFamily J i).IsPrincipal := by
    change (normRayClassChar J (1 : DirichletCharacter ℂ 1)).IsPrincipal
    rw [normRayClassChar_isPrincipal_iff]
    intro I _ _
    exact MulChar.one_apply (isUnit_of_subsingleton _)
  rw [rayFamilyPrincipalShare, Finset.filter_true_of_mem fun i _ ↦ hprin i]
  simp

/-- The tent function vanishes outside the open logarithmic window. -/
lemma tent_eq_zero_of_notMem {V y : ℝ} (h : y ∉ Set.Ioo V (V + 1 / 4)) :
    max 0 (1 - 8 * |y - V - 1 / 8|) = 0 := by
  rw [max_eq_left]
  have : 1 / 8 ≤ |y - V - 1 / 8| := by
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at h
    rcases h with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  linarith

/-- **Lower bound for the split-prime tent sum**, for a field in which a prime with one
unramified factor of degree one splits completely (beyond `N₀`). -/
theorem finrank_mul_levelSplitTent_ge (J : Type) [Field J] [NumberField J] (N₀ : ℕ)
    (hdeg : ∀ p : ℕ, p.Prime → N₀ < p →
      (∃ w : FinPlace J, (p : 𝓞 J) ∈ w.asIdeal ∧ w.q = p ∧ (p : 𝓞 J) ∉ w.asIdeal ^ 2) →
        SplitsCompletely J p) :
    ∃ C : ℝ, 0 < C ∧ ∀ V : ℝ, 1 ≤ V → (N₀ : ℝ) ≤ Real.exp V →
      ((NumberField.discr J).natAbs : ℝ) ≤ Real.exp V →
        levelTentConstant * Real.exp V - C * (V + 1) * Real.exp (125 / 128 * V) ≤
          (Module.finrank ℚ J : ℝ) * levelSplitTent J V := by
  obtain ⟨C, hC, hfam⟩ := abs_tentSum_rayFamilyWeight_sub_le J
  have hlog4 : 0 < Real.log (((Ideal.absNorm (Ideal.span {((1 : ℕ) : 𝓞 J)}) : ℕ) : ℝ) + 3) :=
    Real.log_pos (by
      have : (0 : ℝ) ≤ ((Ideal.absNorm (Ideal.span {((1 : ℕ) : 𝓞 J)}) : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      linarith)
  set Lg : ℝ := Real.log (((Ideal.absNorm (Ideal.span {((1 : ℕ) : 𝓞 J)}) : ℕ) : ℝ) + 3)
  set d : ℝ := (Module.finrank ℚ J : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨C * Lg + 3 * d + 1, by positivity, fun V hV hN₀ hdisc ↦ ?_⟩
  have hind := isIndicatorFamily_trivialRayFamily J
  set a := rayFamilyWeight (trivialRayFamily J)
  have ha_nn (n : ℕ) : 0 ≤ a n := hind.rayFamilyWeight_nonneg n
  have ha_le (n : ℕ) : a n ≤ d * vonMangoldt n :=
    (le_abs_self _).trans (abs_rayFamilyWeight_le (span_one_ne_bot J) (trivialRayFamily J) n)
  have hkey : levelTentConstant * Real.exp V - C * Lg * (V + 1) * Real.exp (125 / 128 * V) ≤
      tentSum a V := by
    have h1 := (abs_le.mp (hfam _ (span_one_ne_bot J) (trivialRayFamily J)
      (fun n ↦ hind.im_sum_vonMangoldtRay n) V hV)).1
    rw [rayFamilyPrincipalShare_trivial, one_mul] at h1
    rw [levelTentConstant]
    change -(C * Lg * (V + 1) * Real.exp (125 / 128 * V)) ≤
      tentSum a V - 8 * (Real.exp (1 / 8) - 1) ^ 2 * Real.exp V at h1
    linarith
  set N : ℕ := ⌊Real.exp (V + 1 / 4)⌋₊
  set t : ℕ → ℝ := fun n ↦ max 0 (1 - 8 * |Real.log n - V - 1 / 8|)
  have ht0 (n : ℕ) : 0 ≤ t n := le_max_left _ _
  have ht1 (n : ℕ) : t n ≤ 1 := max_le zero_le_one (by
    have := abs_nonneg (Real.log (n : ℝ) - V - 1 / 8)
    linarith)
  have hsplit : tentSum a V =
      ∑ n ∈ (Finset.Icc 1 N).filter Nat.Prime, a n * t n +
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime), a n * t n := by
    rw [tentSum, Finset.sum_filter_add_sum_filter_not]
  -- the proper prime powers
  have hX1 : (1 : ℝ) ≤ Real.exp (V + 1 / 4) := Real.one_le_exp (by linarith)
  have hnonprime : ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime), a n * t n ≤
      3 * d * ((V + 1) * Real.exp (125 / 128 * V)) := by
    have h1 : ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime), a n * t n ≤
        d * ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime), vonMangoldt n := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      calc a n * t n ≤ a n * 1 := mul_le_mul_of_nonneg_left (ht1 n) (ha_nn n)
        _ = a n := mul_one _
        _ ≤ d * vonMangoldt n := ha_le n
    have h2 : ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime), vonMangoldt n ≤
        2 * √(Real.exp (V + 1 / 4)) * Real.log (Real.exp (V + 1 / 4)) := by
      have h := Chebyshev.psi_sub_theta_le hX1
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime] at h
      have hIcc : Finset.Icc 1 N = Finset.Ioc 0 N := by ext n; simp [Nat.lt_iff_add_one_le]
      rw [hIcc]
      exact h
    have h3 : 2 * √(Real.exp (V + 1 / 4)) * Real.log (Real.exp (V + 1 / 4)) ≤
        3 * ((V + 1) * Real.exp (125 / 128 * V)) := by
      rw [Real.log_exp, Real.sqrt_eq_rpow, ← Real.exp_mul]
      have he1 : Real.exp ((V + 1 / 4) * (1 / 2 : ℝ)) =
          Real.exp (1 / 8) * Real.exp (V / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (1 / 8) ≤ 3 / 2 := by
        have h8 := Real.add_one_le_exp (-(1 / 8 : ℝ))
        rw [Real.exp_neg] at h8
        have hpos := Real.exp_pos (1 / 8 : ℝ)
        rw [show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num] at *
        have : (7 / 8 : ℝ) ≤ (Real.exp (8 : ℝ)⁻¹)⁻¹ := by linarith
        rw [le_inv_comm₀ (by norm_num) hpos] at this
        linarith
      have he3 : Real.exp (V / 2) ≤ Real.exp (125 / 128 * V) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [he1]
      have hp1 := Real.exp_pos (V / 2)
      have hp2 := Real.exp_pos (1 / 8 : ℝ)
      calc 2 * (Real.exp (1 / 8) * Real.exp (V / 2)) * (V + 1 / 4)
          ≤ 2 * (3 / 2 * Real.exp (125 / 128 * V)) * (V + 1) := by
            gcongr
            linarith
        _ = 3 * ((V + 1) * Real.exp (125 / 128 * V)) := by ring
    calc _ ≤ d * ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime), vonMangoldt n := h1
      _ ≤ d * (2 * √(Real.exp (V + 1 / 4)) * Real.log (Real.exp (V + 1 / 4))) :=
          mul_le_mul_of_nonneg_left h2 hd
      _ ≤ d * (3 * ((V + 1) * Real.exp (125 / 128 * V))) := mul_le_mul_of_nonneg_left h3 hd
      _ = 3 * d * ((V + 1) * Real.exp (125 / 128 * V)) := by ring
  -- the primes
  have hsub : levelRayWindow J V ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
    intro p hp
    obtain ⟨-, hprime, -, hlog⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.one_lt.le, Nat.le_floor ?_⟩, hprime⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    rw [← Real.exp_log hp0]
    exact Real.exp_le_exp.mpr hlog.2.le
  have hprime : ∑ n ∈ (Finset.Icc 1 N).filter Nat.Prime, a n * t n = d * levelSplitTent J V := by
    rw [levelSplitTent, Finset.mul_sum]
    symm
    refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp1
      have : Fact p.Prime := ⟨hpp⟩
      by_cases hlog : Real.log (p : ℝ) ∈ Set.Ioo V (V + 1 / 4)
      · -- then `p` does not split completely, so no prime of degree one lies over it
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        have hpV : Real.exp V < p := by
          rw [← Real.exp_log hp0]; exact Real.exp_lt_exp.mpr hlog.1
        have hnsplit : ¬ SplitsCompletely J p := by
          intro hs
          apply hp2
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, Nat.le_floor ?_⟩,
            hpp, hs, hlog⟩
          have h14 : Real.exp (V + 1 / 4) ≤ 2 * Real.exp V := by
            rw [Real.exp_add]
            have h4 := Real.add_one_le_exp (-(1 / 4 : ℝ))
            rw [Real.exp_neg] at h4
            have hpos := Real.exp_pos (1 / 4 : ℝ)
            have : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4))⁻¹ := by linarith
            rw [le_inv_comm₀ (by norm_num) hpos] at this
            have hV0 := Real.exp_pos V
            nlinarith
          calc (p : ℝ) = Real.exp (Real.log p) := (Real.exp_log hp0).symm
            _ ≤ Real.exp (V + 1 / 4) := Real.exp_le_exp.mpr hlog.2.le
            _ ≤ 2 * Real.exp V := h14
        have hN₀p : N₀ < p := by exact_mod_cast hN₀.trans_lt hpV
        have hndvd : ¬ ((p : ℤ) ∣ NumberField.discr J) := by
          intro hdvd
          have h1 : p ∣ (NumberField.discr J).natAbs := Int.natCast_dvd.mp hdvd
          have h2 : p ≤ (NumberField.discr J).natAbs :=
            Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero J)) h1
          have h3 : (p : ℝ) ≤ ((NumberField.discr J).natAbs : ℝ) := by exact_mod_cast h2
          linarith
        have hzero : a p = 0 := by
          change rayFamilyWeight (trivialRayFamily J) p = 0
          rw [hind.rayFamilyWeight_prime hpp]
          have hempty : ((finPlacesAbove J p).filter fun w ↦
              w.asIdeal.inertiaDeg ℤ = 1 ∧ w.asIdeal ∈ {I : Ideal (𝓞 J) | I ≠ ⊥}) = ∅ := by
            ext w
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hw hf _
            have hwp := (mem_finPlacesAbove_iff hpp).1 hw
            apply hnsplit
            refine hdeg p hpp hN₀p ⟨w, hwp, ?_, natCast_notMem_sq_of_not_dvd_discr hndvd w⟩
            rw [w.q_eq_pow_inertiaDeg hwp, hf, pow_one]
          have hcard : ((finPlacesAbove J p).filter fun w ↦
              w.asIdeal.inertiaDeg ℤ = 1 ∧ w.asIdeal ∈ {I : Ideal (𝓞 J) | I ≠ ⊥}).card = 0 := by
            rw [hempty, Finset.card_empty]
          convert zero_mul (Real.log (p : ℝ)) using 2
          exact_mod_cast hcard
        rw [hzero, zero_mul]
      · change a p * max 0 (1 - 8 * |Real.log p - V - 1 / 8|) = 0
        rw [tent_eq_zero_of_notMem hlog, mul_zero]
    · intro p hp
      obtain ⟨-, hpp, hs, -⟩ := Finset.mem_filter.mp hp
      rw [levelTentWeight]
      change _ = rayFamilyWeight (trivialRayFamily J) p * max 0 (1 - 8 * |Real.log p - V - 1 / 8|)
      rw [rayFamilyWeight_trivial_of_splitsCompletely J hpp hs]
      ring
  have hfinal : tentSum a V ≤ d * levelSplitTent J V +
      3 * d * ((V + 1) * Real.exp (125 / 128 * V)) := by
    rw [hsplit, hprime]
    linarith
  have hpos : 0 ≤ (V + 1) * Real.exp (125 / 128 * V) := by positivity
  nlinarith [hkey, hfinal, hpos]

end New

end
