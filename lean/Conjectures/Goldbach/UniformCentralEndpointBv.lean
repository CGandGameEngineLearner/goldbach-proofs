import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

noncomputable section
open Finset Filter ArithmeticFunction
namespace CentralPrefix

private def mass (w : ℕ → ℝ) (x y d a : ℕ) :=
  ∑ k ∈ (Ioc x y).filter (fun k => k % d = a % d), w k

private def thetaWeight (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

private theorem mass_zero (t d a : ℕ) : mass Λ 0 t d a =
    ∑ k ∈ (range (t+1)).filter (fun k => k % d = a % d), Λ k := by
  apply sum_subset
  · intro k hk
    obtain ⟨hm,he⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hm).2),he⟩
  intro k hk hn
  obtain ⟨hk,he⟩ := mem_filter.mp hk
  rw [mem_range] at hk
  have h : k = 0 := by
    by_contra h
    exact hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,he⟩)
  simp [h]

private theorem powers (N x y d a : ℕ) (hn : 1 ≤ N) (hy : y ≤ N) :
    |mass Λ x y d a - mass thetaWeight x y d a| ≤
      2 * Real.sqrt N * Real.log N := by
  unfold mass
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (Chebyshev.psi_sub_theta_le (x := N) (by exact_mod_cast hn))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter (s := Ioc 0 N)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := (Ioc x y).filter
    (fun k => k % d = a % d)) (by
      intro k hk
      obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hk).1
      exact mem_Ioc.mpr ⟨by omega,by omega⟩) (by
      intros
      split <;> first | apply vonMangoldt_nonneg | exact le_rfl))
  apply sum_le_sum
  intro k hk
  by_cases hp : k.Prime
  · simp [thetaWeight,hp,vonMangoldt_apply_prime hp]
  · simp [thetaWeight,hp,abs_of_nonneg vonMangoldt_nonneg]

private theorem bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ N d a x y : ℕ, 3 ≤ N → 1 ≤ d → d ≤ N → a.Coprime d →
      2 ≤ x → x ≤ y → y ≤ N →
      |mass Λ 0 y d a - (y : ℝ)/d.totient| ≤ C * Real.sqrt N * Real.log N ^ 2 ∧
      |mass thetaWeight x y d a - ((y : ℝ)-x)/d.totient| ≤
        C * Real.sqrt N * Real.log N ^ 2 := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨18*C+2,by positivity,?_⟩
  intro N d a x y hn hd hdn ha hx hxy hy
  have hN : (3 : ℝ) ≤ N := by exact_mod_cast hn
  have hL : 1 ≤ Real.log N := by
    simpa using Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ (N : ℝ) by linarith [Real.exp_one_lt_d9])
  have hl := Real.sqrt_nonneg (N : ℝ)
  have hmain (t : ℕ) (ht : 2 ≤ t) (htn : t ≤ N) :
      |mass Λ 0 t d a - (t : ℝ)/d.totient| ≤ 9*C * Real.sqrt N * Real.log N ^ 2 := by
    rw [mass_zero]
    refine (h d a t hd ha ht).trans ?_
    have hs : Real.sqrt t ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast htn)
    have hp : (1 : ℝ) ≤ 2 * d * t := by
      exact_mod_cast (show 1 ≤ 2*d*t by nlinarith)
    have hlog : Real.log (2 * d * t) ≤ 3 * Real.log N := by
      have hb : (2 : ℝ) * d * t ≤ (N : ℝ)^3 := by
        rw [pow_succ, sq]
        gcongr
        linarith
      have he := Real.log_le_log (by linarith : (0 : ℝ) < 2*d*t) hb
      rw [Real.log_pow] at he
      norm_num at he
      exact he
    have hsq := pow_le_pow_left₀ (Real.log_nonneg hp) hlog 2
    calc
      _ ≤ C * Real.sqrt N * (3 * Real.log N)^2 := by gcongr
      _ = _ := by ring
  have ex := hmain x hx (hxy.trans hy)
  have ey := hmain y (hx.trans hxy) hy
  have hpow := powers N x y d a (by omega) hy
  have hsplit : mass Λ 0 x d a + mass Λ x y d a = mass Λ 0 y d a := by
    unfold mass
    simp only [sum_filter]
    exact sum_Ioc_consecutive _ (Nat.zero_le _) hxy
  have hsmall := mul_le_mul_of_nonneg_left (show Real.log N ≤ Real.log N ^ 2 by nlinarith) hl
  have hn0 := mul_nonneg (mul_nonneg hC.le hl) (sq_nonneg (Real.log N))
  constructor
  · linarith [mul_nonneg hl (sq_nonneg (Real.log N))]
  rw [sub_div]
  rw [abs_le] at ex ey hpow ⊢
  constructor <;> linarith

private theorem absorb (C A : ℝ) (hc : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, (D : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) →
      D ≤ N ∧ (D : ℝ)*(C * Real.sqrt N * Real.log N ^ 2) ≤ C*N / Real.log N ^ A := by
  have h := (isLittleO_log_rpow_rpow_atTop (A+2) (by norm_num : (0:ℝ) < 1/20)).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 3] with N hb hn
  intro D hd
  have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hp : (0:ℝ) < N := by linarith
  have hl := Real.log_pos hn'
  simp only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hp _),
    abs_of_pos (Real.rpow_pos_of_pos hl _)] at hb
  constructor
  · have hd' := hd.trans (Real.rpow_le_rpow_of_exponent_le hn'.le
      (show (9/20 : ℝ) ≤ 1 by norm_num))
    rw [Real.rpow_one] at hd'
    exact_mod_cast hd'
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = C * D * (N : ℝ) ^ (1/2 : ℝ) * Real.log N ^ (A+2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_add hl, Real.rpow_two]
      ring
    _ ≤ C * (N : ℝ)^(9/20 : ℝ) * (N : ℝ)^(1/2 : ℝ) * (N : ℝ)^(1/20 : ℝ) := by
      gcongr
    _ = C*N := by
      rw [mul_assoc C, ← Real.rpow_add hp, mul_assoc C, ← Real.rpow_add hp]
      norm_num

private theorem upper {N D P : ℕ} {C A : ℝ} (hc : 0 < C)
    (h : (D : ℝ)*(C * Real.sqrt N * Real.log N ^ 2) ≤ C*N / Real.log N ^ A)
    (f : ℕ → ℝ) (hf : ∀ d ∈ (Icc 1 D).filter (fun d => d ∣ P),
      f d ≤ C * Real.sqrt N * Real.log N ^ 2) :
    ∑ d ∈ (Icc 1 D).filter (fun d => d ∣ P), f d ≤ C*N / Real.log N ^ A := by
  refine (sum_le_sum hf).trans (le_trans ?_ h)
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_filter_le (Icc 1 D) (fun d => d ∣ P)).trans (by simp)

end CentralPrefix

open CentralPrefix

theorem Conjectures.Goldbach.UniformCentralEndpointBv : ((
∀ (A : ℝ), 0 < A →
  let bvAPMass : (ℕ → ℝ) → ℕ → ℕ → ℕ → ℕ → ℝ :=
    fun w x y d a => ∑ k ∈ (Finset.Ioc x y).filter (fun k => k % d = a % d), w k
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ D P : ℕ,
    (D : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) → N.Coprime P →
    ∀ t : ℕ, N/3 ≤ t → t ≤ (2*N-1)/3 →
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ P),
        |bvAPMass ArithmeticFunction.vonMangoldt 0 t d N - (t : ℝ)/d.totient|) ≤
        C*(N : ℝ)/(Real.log N)^A
) ∧ (
∀ (A : ℝ), 0 < A →
  let bvAPMass : (ℕ → ℝ) → ℕ → ℕ → ℕ → ℕ → ℝ :=
    fun w x y d a => ∑ k ∈ (Finset.Ioc x y).filter (fun k => k % d = a % d), w k
  let bvPrimeWeight : ℕ → ℝ := fun k => if k.Prime then Real.log k else 0
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ D P : ℕ,
    (D : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) → N.Coprime P →
    ∀ t : ℕ, N/3 ≤ t → t ≤ (2*N-1)/3 →
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ P),
        |bvAPMass bvPrimeWeight (N/3) t d N -
          ((t : ℝ) - ((N/3 : ℕ) : ℝ))/d.totient|) ≤
        C*(N : ℝ)/(Real.log N)^A
)) := by
  obtain ⟨C,hc,h⟩ := bounds
  constructor
  · intro A _ _
    refine ⟨C,hc,?_⟩
    filter_upwards [absorb C A hc, eventually_ge_atTop 6] with N hN hn
    intro D P hd hp t ht hu
    obtain ⟨hdn,hD⟩ := hN D hd
    apply upper (P := P) hc hD
    intro d hmem
    obtain ⟨hd,hdiv⟩ := mem_filter.mp hmem
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    exact (h N d N (N/3) t (by omega) h1 (h2.trans hdn)
      (hp.of_dvd_right hdiv) (by omega) ht (by omega)).1
  · intro A _ _ _
    refine ⟨C,hc,?_⟩
    filter_upwards [absorb C A hc, eventually_ge_atTop 6] with N hN hn
    intro D P hd hp t ht hu
    obtain ⟨hdn,hD⟩ := hN D hd
    apply upper (P := P) hc hD
    intro d hmem
    obtain ⟨hd,hdiv⟩ := mem_filter.mp hmem
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    exact (h N d N (N/3) t (by omega) h1 (h2.trans hdn)
      (hp.of_dvd_right hdiv) (by omega) ht (by omega)).2
