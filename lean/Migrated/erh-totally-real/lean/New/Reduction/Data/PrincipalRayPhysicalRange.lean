import New.Reduction.Data.Existence
import New.Reduction.Data.FixedRayDegreeBound

/-! # The full conductor range of the principal-level prime count -/

noncomputable section

open Real Filter NumberField Finset
open scoped Classical

namespace New

/-- At the physical level window, all one-prime tests meet the size
hypothesis of the fixed-base ray-character count, including the norm of the
full modulus. The same window excludes its bad primes. The lower cutoff
may be any fixed constant of the base field. -/
theorem Parameters.eventually_levelRay_count_range {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) (B : Type) [Field B] [NumberField B]
    [Algebra P.F B] [Algebra B Ω] (V₀ : ℝ) :
    let C₀ := sqrt (100 * P.q₀ * P.d + 2)
    let W : ℕ → ℝ := fun x ↦ exp (C₀ * sqrt (log x * log (log x)))
    ∀ᶠ x : ℕ in atTop, ∀ s : ℕ, s ≤ 32 * log x → ∀ e : ℕ, 0 < e → e ≤ 3 →
      ∀ L ∈ Set.Icc (W x ^ 6) (W x ^ 6 + 1),
        let q := P.q₂ s ^ e
        let V := 21 * L / 2
        let H := localRayFixedField B q
        let bad := levelRayBad B q
        let I := Ideal.span {(q : 𝓞 B)}
        V₀ ≤ V ∧ 2^20 * (levelRaySize B q)^2 ≤ V ∧
          (Module.finrank ℚ B : ℝ) * log q + log ((discr B).natAbs : ℝ) ≤ V/2 ∧
          ∀ t : Finset ℕ, (t ⊆ bad ∨ ∃ l ∈ levelWindowTests bad V, t ⊆ insert l bad) →
            let M := Units.torsionOrder H * ∏ i ∈ t, i
            let J := CyclotomicField M H
            0 < M ∧ (q : ℝ) * M * (discr B).natAbs ≤ exp V ∧
              (Module.finrank ℚ J : ℝ) * (1 + V + log ((I.absNorm : ℝ) * M)) ≤
                (exp V) ^ (1/1000 : ℝ) := by
  intro C₀ W
  let u := P.q₀ * P.d
  have : NeZero u := ⟨Nat.mul_ne_zero (NeZero.ne P.q₀) P.d_prime.ne_zero⟩
  have : IsTotallyComplex B := isTotallyComplex_of_algebra P.F B
  obtain ⟨C, hC, hbound⟩ := levelRaySize_pow_bound B u
  let a := (Module.finrank ℚ B : ℝ) * log u
  let d := log ((discr B).natAbs : ℝ)
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (Nat.one_le_cast.mpr (NeZero.pos u)))
  have hd : 0 ≤ d := log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (discr_ne_zero B)))
  let K := 115 * (C + a + d) + |V₀|
  have hK : 1 ≤ K := by dsimp [K]; linarith only [hC, ha, hd, abs_nonneg V₀]
  obtain ⟨n, scale⟩ := P.exists_eventually_isLargeScale_subpower
  filter_upwards [scale, (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (1024*K)] with x scale_x hx
  intro s hs e he he₃ L hL q V H bad I
  let y := log (x : ℝ)
  change 1024 * K ≤ y at hx
  change (s : ℝ) ≤ 32*y at hs
  have hy : 1 ≤ y := by linarith
  have hyW : y ≤ W x := by linarith only [scale_x.mul_y_le_W, hy]
  have hLV : y^6 ≤ L := (pow_le_pow_left₀ (by linarith : 0 ≤ y) hyW 6).trans hL.1
  let n := (s+6)*e
  have hn : 0 < n := Nat.mul_pos (by omega) he
  have nt : 1 + (n : ℝ) ≤ 115*y := by
    dsimp only [n]
    push_cast
    calc 1 + ((s:ℝ)+6)*e ≤ 1 + ((s:ℝ)+6)*3 := by gcongr; exact_mod_cast he₃
      _ ≤ _ := by linarith only [hs, hy]
  have hq : q = u^n := by dsimp only [q, Parameters.q₂, n, u]; rw [pow_mul]
  have congr_size {i j : ℕ} [NeZero i] [NeZero j] (h : i = j) :
      levelRaySize B i = levelRaySize B j := by subst j; rfl
  obtain ⟨hr₀, hr⟩ := hbound n hn
  rw [← congr_size hq] at hr₀ hr
  have hmaj : C * (1 + (n:ℝ)) ≤ K*y := by
    calc _ ≤ C * (115*y) := mul_le_mul_of_nonneg_left nt (by linarith)
         _ = (115*C)*y := by ring
         _ ≤ K*y := by gcongr; dsimp [K]; linarith only [ha, hd, abs_nonneg V₀]
  have hbudget : 1024 * levelRaySize B q ≤ y^2 := calc
    _ ≤ (1024*K)*y := by linarith only [hr.trans hmaj]
    _ ≤ y^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hx (by linarith)
  have hy₂ := pow_le_pow_right₀ hy (by decide : 2 ≤ 6)
  have hy₁ : y ≤ y^6 := by simpa using pow_le_pow_right₀ hy (by decide : 1 ≤ 6)
  have hsize : 2^20 * (levelRaySize B q)^2 ≤ V := calc
    _ = (1024 * levelRaySize B q)^2 := by ring
    _ ≤ (y^2)^2 := pow_le_pow_left₀ (by positivity) hbudget _
    _ = y^4 := by ring
    _ ≤ y^6 := pow_le_pow_right₀ hy (by decide)
    _ ≤ V := by dsimp [V]; linarith only [hLV, pow_nonneg (by linarith : 0 ≤ y) 6]
  have hcost : (Module.finrank ℚ B : ℝ) * log q + d ≤ V/2 := by
    rw [hq, Nat.cast_pow, log_pow]
    calc
      _ = (n:ℝ)*a + d := by dsimp [a]; ring
      _ ≤ (1 + (n:ℝ))*(a+d) := by nlinarith only [ha, mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hd]
      _ ≤ (115*y)*(a+d) := mul_le_mul_of_nonneg_right nt (add_nonneg ha hd)
      _ ≤ K*y := by
        rw [show (115*y)*(a+d) = (115*(a+d))*y by ring]
        gcongr
        dsimp [K]
        linarith only [hC, abs_nonneg V₀]
      _ ≤ y^2 := by rw [sq]; gcongr; linarith
      _ ≤ V/2 := by dsimp [V]; linarith only [hLV, hy₂, sq_nonneg y]
  refine ⟨?_, hsize, hcost, levelRay_testField_count_range B q hsize hcost⟩
  dsimp [V]
  have hcut : V₀ ≤ K := by dsimp [K]; linarith only [le_abs_self V₀, hC, ha, hd]
  linarith only [hcut, hK, hx, hy₁, hLV]

/-- The two arithmetic identifications between the fixed-base prime-ideal
sum and rational primes splitting in the ray-cyclotomic field. The first
identifies the character-count density, and the second is an equality of
finite sums on windows beyond the bad primes. -/
def LevelRayPrimeIdealIdentities (B : Type) [Field B] [NumberField B] [Algebra B Ω]
    (q : ℕ) [NeZero q] : Prop :=
  let H := localRayFixedField B q
  let I := Ideal.span {(q : 𝓞 B)}
  let bad := levelRayBad B q
  ∀ (V : ℝ), 2^20 * (levelRaySize B q)^2 ≤ V → ∀ t : Finset ℕ,
    (t ⊆ bad ∨ ∃ l ∈ levelWindowTests bad V, t ⊆ insert l bad) →
      let M := Units.torsionOrder H * ∏ i ∈ t, i
      let J := CyclotomicField M H
      ∀ [NeZero M] (hI : I ≠ ⊥), (q : ℝ) * M * (discr B).natAbs ≤ exp V →
        rayCycDensity B hI M = (Module.finrank ℚ B : ℝ) / Module.finrank ℚ J ∧
          levelSplitTent J V = t14SplitPrimeIdealSum B hI M (exp V)

/-- The native fixed-base prime count supplies the relative estimates of the
admissible-data selector once its finite sums and densities are identified.
All analytic errors, conductor sizes and physical cutoffs are discharged. -/
theorem Parameters.eventually_levelRay_relative_counts {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) (B : Type) [Field B] [NumberField B]
    [Algebra P.F B] [Algebra B Ω] [IsGalois ℚ B]
    (identities : ∀ s, LevelRayPrimeIdealIdentities B (P.q₂ s ^ 2)) :
    let C := sqrt (100 * P.q₀ * P.d + 2)
    let W : ℕ → ℝ := fun x ↦ exp (C * sqrt (log x * log (log x)))
    ∀ᶠ x : ℕ in atTop, ∀ s : ℕ, s ≤ 32 * log x →
      ∀ L ∈ Set.Icc (W x ^ 6) (W x ^ 6 + 1),
        2^20 * (levelRaySize B (P.q₂ s ^ 2))^2 ≤ 21*L/2 ∧
          LevelRaySplitTentRelEstimates B (P.q₂ s ^ 2) (21*L/2) := by
  intro C W
  obtain ⟨V₀, _, count⟩ := t14_rayField_window_split_prime_count B
  filter_upwards [P.eventually_levelRay_count_range B V₀] with x hx
  intro s hs L hL
  let q := P.q₂ s ^ 2
  let V := 21*L/2
  let H := localRayFixedField B q
  let I := Ideal.span {(q : 𝓞 B)}
  have hI : I ≠ ⊥ := by
    simpa [I, Ideal.span_singleton_eq_bot] using (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q : 𝓞 B) ≠ 0)
  obtain ⟨hcut, hsize, _, htest⟩ := hx s hs 2 (by decide) (by decide) L hL
  refine ⟨hsize, ?_⟩
  intro t ht
  let M := Units.torsionOrder H * ∏ i ∈ t, i
  let J := CyclotomicField M H
  obtain ⟨hm, hbad, hfield⟩ := htest t ht
  have : NeZero M := ⟨hm.ne'⟩
  obtain ⟨hdens, hsum⟩ := identities s V hsize t ht hI hbad
  change rayCycDensity B hI M = (Module.finrank ℚ B : ℝ) / Module.finrank ℚ J at hdens
  have hB : (0 : ℝ) < Module.finrank ℚ B := Nat.cast_pos.mpr Module.finrank_pos
  have hJ : (0 : ℝ) < Module.finrank ℚ J := Nat.cast_pos.mpr Module.finrank_pos
  have hdeg : (Module.finrank ℚ B : ℝ) * (rayCycDensity B hI M)⁻¹ = Module.finrank ℚ J := by
    rw [hdens]; field_simp
  have err := count hI M hcut (by rw [hdeg]; exact hfield)
  let main := levelTentConstant * exp V / Module.finrank ℚ J
  have hk : (tentKernel (1/8) 1).re = levelTentConstant := by
    rw [tentKernel_one_re, levelTentConstant]; ring
  have hmain : rayCycDensity B hI M * (tentKernel (1/8) 1).re * exp V / Module.finrank ℚ B = main := by
    rw [hdens, hk]; dsimp [main]; field_simp
  change |levelSplitTent J V - main| ≤ main * exp (-V/72)
  rw [hsum]
  change |t14SplitPrimeIdealSum B hI M (exp V) - _| / _ ≤ (exp V) ^ (-(1/72 : ℝ)) at err
  rw [hmain] at err
  have hp : 0 < main := by
    have h : 0 < exp (1/8 : ℝ) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by norm_num))
    dsimp [main, levelTentConstant]
    positivity
  have he : (exp V) ^ (-(1/72 : ℝ)) = exp (-V/72) := by rw [← exp_mul]; congr 1; ring
  rw [he, div_le_iff₀ hp, mul_comm (exp _) main] at err
  exact err

end New
