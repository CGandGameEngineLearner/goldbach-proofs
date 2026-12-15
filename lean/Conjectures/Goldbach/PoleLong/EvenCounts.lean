import Conjectures.Goldbach.PoleLong.Bands

/-! Compare the population of one obstructed class with all central primes. -/
noncomputable section
namespace HeckeShadow.EvenKernel
open Filter Finset HeckeSparseMoments Chebyshev
open scoped Classical Topology

/-- Keep the main term from HeckeShadow.central_lower with a smaller log error. -/
theorem class_lower : ∀ᶠ n : ℕ in atTop, ∀ a : Fin 30,
    (cls (central n) a).Nonempty →
    (n:ℝ) ≤ 27 * (cls (central n) a).card * Real.log n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp residue_error
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/2048)
  filter_upwards [eventually_ge_atTop (3*N+4032),
    tendsto_natCast_atTop_atTop.eventually small] with n hn hl
  intro a ha
  obtain ⟨p,hp⟩ := ha
  obtain ⟨hpa,he⟩ := mem_filter.mp hp
  obtain ⟨hi,hpr⟩ := mem_filter.mp hpa
  have ht := (mem_Icc.mp hi).1
  have hc : a.val.Coprime 30 := by
    have hcp := (hpr.coprime_iff_not_dvd.mpr (show ¬ p ∣ 30 from
      fun h => by have := Nat.le_of_dvd (by decide : 0 < 30) h; omega)).symm
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, he] at hcp
    exact hcp
  have h1 := (abs_le.mp (hN (2*n/3) (by omega) a hc)).1
  have h2 := (abs_le.mp (hN (n/3) (by omega) a hc)).2
  have h3 : 2*(n:ℝ) ≤ 3*((2*n/3:ℕ):ℝ)+2 := by
    exact_mod_cast (show 2*n ≤ 3*(2*n/3)+2 by omega)
  have h4 : 3*((n/3:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 3*(n/3) ≤ n by omega)
  have hn' : (4032:ℝ) ≤ n := by exact_mod_cast (show 4032 ≤ n by omega)
  have hlp : 0 < Real.log n := Real.log_pos (by linarith)
  change ‖Real.log n‖ ≤ 1/2048 * ‖(n:ℝ)^(1/2:ℝ)‖ at hl
  rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_pos hlp,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hl
  have h5 : Real.sqrt n * Real.log n ≤ (n:ℝ)/2048 := by
    nlinarith [mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (n:ℝ)),
      Real.sq_sqrt (Nat.cast_nonneg n)]
  have h6 := Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ n by linarith)
  linarith [residue_mass n a]

theorem central_upper : ∀ᶠ n : ℕ in atTop,
    (central n).card * Real.log n ≤ 2/5 * (n:ℝ) := by
  have ht := tendsto_theta_div_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((ht.eventually (lt_mem_nhds (show (99:ℝ)/100 < 1 by norm_num))).and
      (ht.eventually (gt_mem_nhds (show (1:ℝ) < 101/100 by norm_num))))
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (10*N+4032),
    hl.eventually (eventually_ge_atTop (100*Real.log 3))] with n hn hlog
  change 100*Real.log 3 ≤ Real.log n at hlog
  let a := 3*n/10
  let b := 2*n/3
  have ha : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by unfold a; omega)
  have hb : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by unfold b; omega)
  have h₁ := (lt_div_iff₀ ha).mp (hN a (by unfold a; omega)).1
  have h₂ := (div_lt_iff₀ hb).mp (hN b (by unfold b; omega)).2
  have hu : theta b - theta a ≤ 38/100 * (n:ℝ) := by
    have hn' : (4032:ℝ) ≤ n := by exact_mod_cast (show 4032 ≤ n by omega)
    have h₃ : 3*(n:ℝ) ≤ 10*a + 9 := by exact_mod_cast (show 3*n ≤ 10*a + 9 by unfold a; omega)
    have h₄ : 3*(b:ℝ) ≤ 2*n := by exact_mod_cast (show 3*b ≤ 2*n by unfold b; omega)
    linarith
  have hs : (central n) ⊆ b.primesLE \ a.primesLE := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    obtain ⟨hp₁,hp₂⟩ := mem_Icc.mp hi
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hp₂,hp⟩,fun h => by
      have := (Nat.mem_primesLE.mp h).1
      unfold a at this
      omega⟩
  have hw : ∑ p ∈ central n, Real.log p ≤ theta b - theta a := by
    have hsub : a.primesLE ⊆ b.primesLE := Nat.primesLE_mono (by unfold a b; omega)
    rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE, Nat.floor_natCast, Nat.floor_natCast,
      ← sum_sdiff hsub, add_sub_cancel_right]
    exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => Real.log_natCast_nonneg _
  have ht' : ∑ _p ∈ central n, (99/100*Real.log n) ≤ ∑ p ∈ central n, Real.log p := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    have := (mem_Icc.mp hi).1
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hh := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast (show 0 < n by omega))
      (show (n:ℝ) ≤ 3*p by exact_mod_cast (show n ≤ 3*p by omega))
    rw [Real.log_mul (by norm_num) hp'.ne'] at hh
    linarith
  rw [sum_const, nsmul_eq_mul] at ht'
  linarith only [ht'.trans (hw.trans hu), Nat.cast_nonneg (α:=ℝ) n]

theorem failure_ratio : ∀ᶠ n : ℕ in atTop, Even n → ¬ GoalAt n →
    0 < (central n).card ∧ ((central n).card:ℝ)^2 ≤ 225 * deg n * closePairs n := by
  filter_upwards [failure_cover, class_lower, outside_small, central_upper,
    eventually_ge_atTop 2] with n hfail hl hsmall hu hn
  intro he hf
  obtain ⟨a,ha,Y,hy,ho⟩ := hfail he hf
  let F := cls (central n) a
  have h₁ : (n:ℝ) ≤ 27 * F.card * Real.log n := hl a ha
  have h₂ : ((F \ outside n F Y).card:ℝ) + (outside n F Y).card = F.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show outside n F Y ⊆ F from filter_subset _ _)
  have hlog := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have h₃ : ((central n).card:ℝ) ≤ 15 * (F \ outside n F Y).card := by
    apply le_of_mul_le_mul_right _ hlog
    change ((outside n F Y).card:ℝ) < _ at ho
    linarith [mul_le_mul_of_nonneg_right ho.le hlog.le, congrArg (· * Real.log n) h₂]
  have hp : 0 ≤ closePairs n := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  refine ⟨card_pos.mpr (ha.mono (filter_subset _ _)), ?_⟩
  calc
    _ ≤ (15 * ((F \ outside n F Y).card:ℝ))^2 := pow_le_pow_left₀ (by positivity) h₃ 2
    _ = 225 * ((F \ outside n F Y).card:ℝ)^2 := by ring
    _ ≤ 225 * ((deg n:ℝ) * closePairs n) :=
      mul_le_mul_of_nonneg_left ((covered_square n F (filter_subset _ _) Y).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hy) hp)) (by norm_num)
    _ = _ := by ring

end HeckeShadow.EvenKernel
