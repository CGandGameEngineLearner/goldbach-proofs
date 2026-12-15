import Conjectures.Goldbach.PoleLong.PrimeDistinct

/-! Prime counts on a shorter interval modulo 60. The proof adapts
HeckeShadow.residue_error, residue_mass and central_lower from
Conjectures.Goldbach.RedTeamAHeckeMomentShadow to a half-interval. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Filter Finset ArithmeticFunction OAI.LargePrimeGaps
open scoped Classical

def strip (n : ℕ) (a : Fin 60) :=
  ((Ioc (n/3) (5*n/12)).filter Nat.Prime).filter fun p => p%60 = a.val

theorem residue_error :
    ∀ᶠ N : ℕ in atTop, ∀ a : Fin 60, Nat.Coprime a.val 60 →
      |residuePrefix vonMangoldt N 60 a.val - (N:ℝ)/16| ≤ (N:ℝ)/2048 := by
  obtain ⟨M,hM,h⟩ := roughFifthBVSubHalf (1/4) 1 (by norm_num) (by norm_num)
  have hx : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hx
  filter_upwards [hx.eventually h, ht.eventually (eventually_ge_atTop (60:ℝ)),
    (Real.tendsto_log_atTop.comp hx).eventually (eventually_ge_atTop (2048*M))] with N hN hq hl
  intro a ha
  change 2048*M ≤ Real.log N at hl
  change (60:ℝ) ≤ (N:ℝ)^(1/4:ℝ) at hq
  have hu := endpointClassError_le N a.isLt ha
  rw [show Nat.totient 60 = 16 by decide, Nat.cast_ofNat] at hu
  refine hu.trans (le_trans ?_ (hN.trans ?_))
  · apply single_le_sum (f := fun q => (endpointError N q:ℝ)) (fun q _ => (endpointError N q).coe_nonneg)
    exact mem_Icc.mpr ⟨by decide,Nat.le_floor (by simpa using hq)⟩
  · rw [Real.rpow_neg (Real.log_natCast_nonneg _), Real.rpow_one, ← div_eq_mul_inv]
    apply (div_le_iff₀ (by linarith : 0 < Real.log N)).mpr
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) N)]

theorem residue_mass (n : ℕ) (a : Fin 60) :
    residuePrefix vonMangoldt (5*n/12) 60 a.val - residuePrefix vonMangoldt (n/3) 60 a.val
      ≤ (strip n a).card * Real.log n + (Chebyshev.psi n - Chebyshev.theta n) := by
  let S := fun b => (Ioc 0 b).filter (fun p : ℕ => p % 60 = a.val)
  let T := S (5*n/12) \ S (n/3)
  have hs : S (n/3) ⊆ S (5*n/12) := by
    intro p hp
    simp only [S,mem_filter,mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1,by omega⟩,hp.2⟩
  have ht (p : ℕ) (hp : p ∈ T) : n/3 < p ∧ p ≤ 5*n/12 ∧ p%60=a.val := by
    have hp := Finset.mem_sdiff.mp hp
    simp only [S,mem_filter,mem_Ioc] at hp
    exact ⟨by by_contra h; exact hp.2 ⟨⟨hp.1.1.1,by omega⟩,hp.1.2⟩,hp.1.1.2,hp.1.2⟩
  have he : residuePrefix vonMangoldt (5*n/12) 60 a.val - residuePrefix vonMangoldt (n/3) 60 a.val =
      ∑ p ∈ T, vonMangoldt p := (eq_sub_of_add_eq (sum_sdiff (f := fun p => vonMangoldt p) hs)).symm
  rw [he, ← sum_filter_add_sum_filter_not T Nat.Prime, Chebyshev.psi_sub_theta_eq_sum_not_prime,
    Nat.floor_natCast]
  apply add_le_add
  · calc
      _ ≤ ∑ _p ∈ T.filter Nat.Prime, Real.log n := by
        apply sum_le_sum
        intro p hp
        obtain ⟨h,hp⟩ := mem_filter.mp hp
        rw [vonMangoldt_apply_prime hp]
        have hle := (ht p h).2.1
        exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (show p ≤ n by omega))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
        apply Nat.cast_le.mpr
        apply card_le_card
        intro p hp
        obtain ⟨h,hp⟩ := mem_filter.mp hp
        obtain ⟨h1,h2,h3⟩ := ht p h
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1,h2⟩,hp⟩,h3⟩
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    have hi := mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp h).1).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hi.1,by omega⟩,hp⟩

theorem strip_lower : ∀ᶠ n : ℕ in atTop, ∀ a : Fin 60,
    a.val.Coprime 60 →
    (n:ℝ)^(1/2:ℝ) ≤ (strip n a).card ∧
    (n:ℝ) ≤ 512 * (strip n a).card * Real.log n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp residue_error
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/2048)
  filter_upwards [eventually_ge_atTop (3*N+4032),
    tendsto_natCast_atTop_atTop.eventually small] with n hn hl
  intro a ha
  have hc := ha
  have h1 := (abs_le.mp (hN (5*n/12) (by omega) a hc)).1
  have h2 := (abs_le.mp (hN (n/3) (by omega) a hc)).2
  have h3 : 5*(n:ℝ) ≤ 12*((5*n/12:ℕ):ℝ)+11 := by
    exact_mod_cast (show 5*n ≤ 12*(5*n/12)+11 by omega)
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
  have h7 : (n:ℝ) ≤ 512 * (strip n a).card * Real.log n := by
    linarith [residue_mass n a]
  refine ⟨?_,h7⟩
  rw [← Real.sqrt_eq_rpow]
  apply le_of_mul_le_mul_right _ hlp
  linarith

end HeckeShadow.Jacobi
