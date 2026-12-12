import B23ShoulderPairing
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy
import Conjectures.Goldbach.ChowlaMinorArcDeterminantForm

/-!
This bridge uses the project statements and proof fragments from skayla2007's
Apache-2.0 B22BalancedShortFactorResidual at 514ecf2557638022a33f8ef29b17a1bab192cbc2.
The B23 rectangle specialization uses the exact factor pools and pairing.
-/

namespace B23ShoulderRowEstimate

noncomputable section
open Finset
open scoped BigOperators Classical
open ErdosStraus.PrimeEstimates.Mertens
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337

set_option maxHeartbeats 1300000 in
private theorem reciprocal_euler_factor_bound (r : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ p : ℕ, p.Prime →
      (∑' j : ℕ, ((j+1 : ℕ) : ℝ)^r * ((p : ℝ)⁻¹)^j) ≤ 1 + C/(p : ℝ) := by
  let f (j : ℕ) : ℝ := ((j+2 : ℕ) : ℝ)^r * ((1/2 : ℝ))^j
  have hf : Summable f := by
    have h : Summable (fun j : ℕ => ((j+1 : ℕ) : ℝ)^r * (1/2 : ℝ)^j) :=
      (summable_successor_pow_geometric r (by norm_num) (by norm_num)).of_norm
    convert ((summable_nat_add_iff 1).2 h).mul_left (2 : ℝ) using 1
    funext j
    dsimp [f]
    push_cast
    rw [pow_succ ((1/2 : ℝ)) j]
    ring
  refine ⟨∑' j, f j, tsum_nonneg (fun j => by dsimp [f]; positivity), fun p hp => ?_⟩
  let q : ℝ := (p : ℝ)⁻¹
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hq : 0 < q := by dsimp [q]; positivity
  have hq2 : q ≤ 1/2 := by
    dsimp [q]
    exact (inv_le_iff_one_le_mul₀ (by positivity : (0 : ℝ) < p)).mpr (by linarith)
  have hq1 : q < 1 := hq2.trans_lt (by norm_num)
  let g (j : ℕ) : ℝ := ((j+1 : ℕ) : ℝ)^r * q^j
  have hg : Summable g := (summable_successor_pow_geometric r hq hq1).of_norm
  change (∑' j, g j) ≤ _
  have hadd : g 0 + (∑' j : ℕ, g (j+1)) = ∑' j : ℕ, g j :=
    (((summable_nat_add_iff 1).2 hg).hasSum.zero_add (f := g)).tsum_eq.symm
  rw [← hadd]
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0]
  have hle (j : ℕ) : g (j+1) ≤ q*f j := by
    dsimp only [g,f]
    rw [show j+1+1 = j+2 by omega,pow_succ q j]
    calc
      _ = q * (((j+2 : ℕ) : ℝ)^r * q^j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hq.le hq2 j) (by positivity)) hq.le
  have hb := ((summable_nat_add_iff 1).2 hg).tsum_le_tsum hle (hf.mul_left q)
  rw [tsum_mul_left] at hb
  rw [div_eq_inv_mul]
  linarith

/-- Uniform summatory divisor moments through the finite Euler product.
The proof uses only the explicitly imported Mertens estimate. -/
theorem divisor_moment_bound (r : ℕ) :
    ∃ C > (0 : ℝ), ∃ K : ℕ, ∀ N : ℕ, 2 ≤ N →
      (∑ n ∈ Ioc 0 N, (n.divisors.card : ℝ)^r) ≤
        C * (N : ℝ) * (1 + Real.log (N : ℝ))^K := by
  obtain ⟨A,hA,hEuler⟩ := reciprocal_euler_factor_bound r
  obtain ⟨M,hM,hPr⟩ := mertensSecond
  let D := mertensSecondConstant + M/Real.log 2
  let K := ⌈A⌉₊
  refine ⟨Real.exp (A*D),Real.exp_pos _,K,fun N hN => ?_⟩
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hNr
  have hlogN0 := hlog2.trans_le hlogN
  have hMertens := hPr (N : ℝ) hNr
  rw [Nat.floor_natCast] at hMertens
  have hrecip : primeReciprocalSum N ≤ Real.log (Real.log (N : ℝ)) + D := by
    dsimp [D]
    linarith [(abs_le.mp hMertens).2,div_le_div_of_nonneg_left hM.le hlog2 hlogN]
  have hbase : 1 ≤ 1+Real.log (N : ℝ) := by linarith
  have hsmooth (n : ℕ) (hn : n ∈ Ioc 0 N) : n ∈ (N+1).smoothNumbers :=
    Nat.mem_smoothNumbers_of_lt (mem_Ioc.mp hn).1 (Nat.lt_succ_of_le (mem_Ioc.mp hn).2)
  have hprime : (N+1).primesBelow = primesUpTo N := by
    ext p
    simp [Nat.mem_primesBelow, and_comm]
  have hseries := divisor_harmonic_sum_le_euler_product r (N+1) (Ioc 0 N) hsmooth
  rw [hprime] at hseries
  have hlocal :
      (∏ p ∈ primesUpTo N, ∑' j : ℕ, ((j+1 : ℕ) : ℝ)^r * ((p : ℝ)⁻¹)^j) ≤
        Real.exp (A*D) * (1+Real.log (N : ℝ))^K := by
    calc
      _ ≤ ∏ p ∈ primesUpTo N, Real.exp (A/(p : ℝ)) := by
        refine prod_le_prod₀ (fun _ _ => tsum_nonneg (fun _ => by positivity)) fun p hp => ?_
        exact (hEuler _ (mem_primesUpTo.mp hp).1).trans (by
          simpa only [add_comm] using Real.add_one_le_exp (A/(p : ℝ)))
      _ = Real.exp (A * primeReciprocalSum N) := by
        rw [← Real.exp_sum, primeReciprocalSum, mul_sum]
        congr 1
        exact sum_congr rfl fun p _ => by ring
      _ ≤ Real.exp (A*(Real.log (Real.log (N : ℝ))+D)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrecip hA)
      _ = Real.exp (A*D) * (Real.log (N : ℝ))^A := by
        rw [mul_add, Real.exp_add, mul_comm, Real.rpow_def_of_pos hlogN0, mul_comm (Real.log _) A]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        rw [← Real.rpow_natCast]
        exact (Real.rpow_le_rpow hlogN0.le (by linarith) hA).trans
          (Real.rpow_le_rpow_of_exponent_le hbase (Nat.le_ceil A))
  calc
    _ ≤ (N : ℝ) * ∑ n ∈ Ioc 0 N, (n.divisors.card : ℝ)^r / (n : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
      have hn1 : (n : ℝ) ≤ N := by exact_mod_cast (mem_Ioc.mp hn).2
      rw [← mul_div_assoc,le_div_iff₀ hn0]
      nlinarith [mul_le_mul_of_nonneg_right hn1 (show 0 ≤ (n.divisors.card : ℝ)^r by positivity)]
    _ ≤ (N : ℝ) * (Real.exp (A*D) * (1+Real.log (N : ℝ))^K) :=
      mul_le_mul_of_nonneg_left (hseries.trans hlocal) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- A fixed divisor bound on the combined q coefficient pays its complete
Chowla pairing norm, including the actual support q ≤ H/Y. -/
theorem short_support_coefficient_l2 :
    ∃ C > (0 : ℝ), ∃ J : ℝ, ∀ H Y : ℕ, 4 ≤ H → 0 < Y →
      ∀ B : ℕ → ℂ,
        (∀ q ∈ Icc 1 H, H/Y < q → B q = 0) →
        (∀ q ∈ Icc 1 H, ‖B q‖ ≤ Real.log (H : ℝ)*(q.divisors.card : ℝ)^3) →
        (∑ q ∈ Icc 1 H, ‖B q‖^2) ≤ C*((H : ℝ)/(Y : ℝ))*(Real.log (H : ℝ))^J := by
  obtain ⟨C,hC,K,hτ⟩ := divisor_moment_bound 6
  let C' := max 1 C
  refine ⟨C'*(2 : ℝ)^K,by dsimp [C']; positivity,(K : ℝ)+2,?_⟩
  intro H Y hH hY B hz hb
  let N := H/Y
  let L := Real.log (H : ℝ)
  have hN : N ≤ H := Nat.div_le_self _ _
  have hHreal : (4 : ℝ) ≤ H := by exact_mod_cast hH
  have hL1 : 1 ≤ L := by
    have h := Real.log_two_gt_d9
    have h4 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hHreal
    rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h4
    dsimp [L]
    linarith
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hYr : (0 : ℝ) < Y := by positivity
  have hNF : (N : ℝ) ≤ (H : ℝ)/(Y : ℝ) :=
    (le_div_iff₀ hYr).mpr (by exact_mod_cast Nat.div_mul_le_self H Y)
  have hsum : (∑ q ∈ Ioc 0 N, (q.divisors.card : ℝ)^6) ≤ C'*(N : ℝ)*(2*L)^K := by
    by_cases h2 : 2 ≤ N
    · have hlog : Real.log (N : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast (show 0 < N by omega))
        (by exact_mod_cast hN)
      have hL' : 1 + Real.log (N : ℝ) ≤ 2*L := by linarith
      exact (hτ N h2).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Nat.cast_nonneg _))
        (pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg N]) hL' K) (by positivity) (by positivity))
    · have hN' : N = 0 ∨ N = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ (not_le.mp h2))
      rcases hN' with h | h
      · simp [h,Ioc_eq_empty_of_le]
      · rw [h]
        have hI : Ioc 0 1 = ({1} : Finset ℕ) := by ext x; simp
        rw [hI]
        norm_num
        have h2L : (1 : ℝ) ≤ 2*L := by linarith
        exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ h2L)
  have hsupp : (Icc 1 H).filter (fun q => q ≤ N) = Ioc 0 N := by
    ext q
    simp only [mem_Ioc,mem_filter,mem_Icc]
    omega
  have he : (∑ q ∈ Icc 1 H, ‖B q‖^2) = ∑ q ∈ Ioc 0 N, ‖B q‖^2 := by
    rw [← hsupp,sum_filter]
    refine sum_congr rfl fun q hq => ?_
    by_cases hqN : q ≤ N
    · simp [hqN]
    · simp [hqN,hz q hq (not_le.mp hqN)]
  rw [he]
  calc
    _ ≤ ∑ q ∈ Ioc 0 N, L^2*(q.divisors.card : ℝ)^6 := by
      refine sum_le_sum fun q hq => ?_
      have hq' := mem_Ioc.mp hq
      have hB := hb q (mem_Icc.mpr ⟨hq'.1,hq'.2.trans hN⟩)
      calc
        _ ≤ (L*(q.divisors.card : ℝ)^3)^2 := pow_le_pow_left₀ (norm_nonneg _) hB _
        _ = _ := by ring
    _ ≤ L^2*(C'*(N : ℝ)*(2*L)^K) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ L^2*(C'*((H : ℝ)/(Y : ℝ))*(2*L)^K) := by
      have hC' : 0 ≤ C' := by dsimp [C']; positivity
      gcongr
    _ = _ := by
      rw [mul_pow,Real.rpow_add hL0,Real.rpow_natCast,Real.rpow_two]
      ring

def MajorStatement : Prop := (
by
  classical
  exact ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ A₀ : ℝ, 0 < A₀ → ∀ k : ℕ, 1 ≤ k → ∀ C_β A_Q : ℝ, 0 < C_β → 0 < A_Q →
    ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η →
      (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) → (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
    ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      (∀ u, |u| ≤ 4 → ψ u = 1) → (∀ u, 5 ≤ |u| → ψ u = 0) →
      (∀ u, ψ (-u) = ψ u) → (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) →
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
      let L := Real.log (H : ℝ)
      let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
      let z := Real.exp (L ^ ((3 : ℝ) / 4))
      let inInt := fun j p : ℕ =>
        p.Prime ∧ ¬ p ∣ H ∧
          Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
      ∀ Jp ∈ (Finset.range B).powersetCard k,
        (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂) →
      ∀ M N₀ M₁ M₂ N₁ N₂ Y : ℕ,
        (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M : ℝ) → (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (N₀ : ℝ) →
        M ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M →
        N₀ ≤ N₁ → N₁ ≤ N₂ → N₂ ≤ 2 * N₀ →
        M₂ * N₂ < H →
        1 ≤ Y → Real.exp (L ^ (ε / 8)) / 4 ≤ (Y : ℝ) →
        (Y : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) →
        (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
      ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C_β) →
        let isActiveProd := fun a : ℕ =>
          ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
        let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
        let I_M := (Finset.Ioc M₁ M₂).filter
          (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
        let I_N := Finset.Ioc N₁ N₂
        let M_arc : Set ℝ :=
          {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
            ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
              Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
        let H_maj := fun (t : ℤ) (a b : ℕ) =>
          if (H : ℤ) ∣ t then
            ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
                (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                  (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
          else 0
        let S_Y_maj : ℂ :=
          ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
            ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
              (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
              β n * star (β s) * H_maj ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
        ‖S_Y_maj‖ ≤ C * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q
)

def MinorStatement : Prop := (by
  classical
  exact ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ C_β A_Q : ℝ, 0 < C_β → 0 < A_Q →
    ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η →
      (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) → (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
    ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      (∀ u, |u| ≤ 4 → ψ u = 1) → (∀ u, 5 ≤ |u| → ψ u = 0) →
      (∀ u, ψ (-u) = ψ u) → (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) →
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧
      ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let z := Real.exp (L ^ ((3 : ℝ) / 4))
        let inInt := fun j p : ℕ =>
          p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
        ∀ Jp ∈ (Finset.range B).powersetCard k,
          (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂) →
        ∀ M N₀ M₁ M₂ N₁ N₂ Y : ℕ,
          (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M : ℝ) → (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (N₀ : ℝ) →
          M ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M →
          N₀ ≤ N₁ → N₁ ≤ N₂ → N₂ ≤ 2 * N₀ →
          M₂ * N₂ < H →
          1 ≤ Y → Real.exp (L ^ (ε / 8)) / 4 ≤ (Y : ℝ) →
          (Y : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) →
          (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
        ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C_β) →
          let isActiveProd := fun a : ℕ =>
            ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
          let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
          let I_M := (Finset.Ioc M₁ M₂).filter
            (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
          let I_N := Finset.Ioc N₁ N₂
          let S_Y : ℝ :=
            ∑ q ∈ Finset.Icc 1 H,
              ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
                ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * β n‖ ^ 2
          let M_arc : Set ℝ :=
            {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
              ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
                Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
          let H_maj := fun (t : ℤ) (a b : ℕ) =>
            if (H : ℤ) ∣ t then
              ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
                MeasureTheory.integral (MeasureTheory.volume.restrict M_arc)
                  (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                    (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
            else 0
          let S_Y_maj : ℂ :=
            ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N, ∑ s ∈ I_N,
              ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
                (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ)) : ℂ) *
                β n * star (β s) * H_maj ((b : ℤ) * m * n - (a : ℤ) * r * s) a b
          ‖(S_Y : ℂ) - S_Y_maj‖ ≤ C * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q)

def MarkedMeanSquare : Prop :=
  (by
  classical
  exact ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ C_β A_Q : ℝ, 0 < C_β → 0 < A_Q →
    ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η →
      (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) → (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
    ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      (∀ u, |u| ≤ 4 → ψ u = 1) → (∀ u, 5 ≤ |u| → ψ u = 0) →
      (∀ u, ψ (-u) = ψ u) → (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) →
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧
      ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let z := Real.exp (L ^ ((3 : ℝ) / 4))
        let inInt := fun j p : ℕ =>
          p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
        ∀ Jp ∈ (Finset.range B).powersetCard k,
          (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂) →
        ∀ M N₀ M₁ M₂ N₁ N₂ Y : ℕ,
          (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M : ℝ) → (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (N₀ : ℝ) →
          M ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M →
          N₀ ≤ N₁ → N₁ ≤ N₂ → N₂ ≤ 2 * N₀ →
          M₂ * N₂ < H →
          1 ≤ Y → Real.exp (L ^ (ε / 8)) / 4 ≤ (Y : ℝ) →
          (Y : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) →
          (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
        ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C_β) →
          let isActiveProd := fun a : ℕ =>
            ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
          let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
          let I_M := (Finset.Ioc M₁ M₂).filter
            (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
          let I_N := Finset.Ioc N₁ N₂
          let S_Y : ℝ :=
            ∑ q ∈ Finset.Icc 1 H,
              ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
                ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * β n‖ ^ 2
          S_Y ≤ C * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q)

theorem combine (minor : MinorStatement) (major : MajorStatement) : MarkedMeanSquare := by
  unfold MinorStatement at minor
  unfold MajorStatement at major
  unfold MarkedMeanSquare
  classical
  intro ε he he1 Cβ A_Q hCβ hAQ η hη₁ hη₂ hη ψ hψ₁ hψ₂ hψ₃ hψ₄ hψ
  obtain ⟨A₀, hA₀, k, hk, C₁, hC₁, H₁, hH₁, hminor⟩ :=
    minor ε he he1 Cβ A_Q hCβ hAQ
      η hη₁ hη₂ hη ψ hψ₁ hψ₂ hψ₃ hψ₄ hψ
  obtain ⟨C₂, hC₂, H₂, hH₂, hmajor⟩ :=
    major ε he he1 A₀ hA₀ k hk Cβ A_Q hCβ hAQ
      η hη₁ hη₂ hη ψ hψ₁ hψ₂ hψ₃ hψ₄ hψ
  refine ⟨A₀, hA₀, k, hk, C₁ + C₂, add_pos hC₁ hC₂, max H₁ H₂,
    hH₁.trans (le_max_left ..), ?_⟩
  intro H hH hEven L B z inInt Jp hJp hSep M N₀ M₁ M₂ N₁ N₂ Y
    hM hN hM₁ hM₁₂ hM₂ hN₁ hN₁₂ hN₂ hMN hY₁ hY₂ hY₃ hY₄
    β hβ isActiveProd A_Y I_M I_N S_Y
  have hm := hminor H ((le_max_left _ _).trans hH) hEven Jp hJp hSep
    M N₀ M₁ M₂ N₁ N₂ Y hM hN hM₁ hM₁₂ hM₂ hN₁ hN₁₂ hN₂ hMN hY₁ hY₂ hY₃ hY₄ β hβ
  have ha := hmajor H ((le_max_right _ _).trans hH) hEven Jp hJp hSep
    M N₀ M₁ M₂ N₁ N₂ Y hM hN hM₁ hM₁₂ hM₂ hN₁ hN₁₂ hN₂ hMN hY₁ hY₂ hY₃ hY₄ β hβ
  have htriangle (u v : ℂ) : ‖u‖ ≤ ‖u - v‖ + ‖v‖ :=
    by simpa only [sub_add_cancel] using norm_add_le (u - v) v
  have hnorm : ‖(S_Y : ℂ)‖ ≤
      C₁ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q +
      C₂ * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q :=
    (htriangle _ _).trans (add_le_add hm ha)
  have hnonneg : 0 ≤ S_Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Complex.norm_real, Real.norm_of_nonneg hnonneg] at hnorm
  exact hnorm.trans_eq (by ring)

theorem complex_pairing_sq_le {ι : Type*} (s : Finset ι) (B T : ι → ℂ) :
    ‖∑ q ∈ s, B q * T q‖ ^ 2 ≤
      (∑ q ∈ s, ‖B q‖ ^ 2) * (∑ q ∈ s, ‖T q‖ ^ 2) := by
  have h := norm_sum_le s (fun q => B q * T q)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The active product size cancels in the pairing bound with the other row. -/
theorem pairing_of_row_bounds {ι : Type*} (s : Finset ι) (B T : ι → ℂ)
    {H Y L C K A J : ℝ} (hH : 0 ≤ H) (hY : 0 < Y) (hL : 0 < L) (hK : 0 ≤ K)
    (hB : ∑ q ∈ s, ‖B q‖ ^ 2 ≤ K * (H / Y) * L ^ J)
    (hT : ∑ q ∈ s, ‖T q‖ ^ 2 ≤ C * H * Y / L ^ A) :
    ‖∑ q ∈ s, B q * T q‖ ^ 2 ≤ (K * C) * H ^ 2 * L ^ (J - A) := by
  calc
    _ ≤ (∑ q ∈ s, ‖B q‖ ^ 2) * (∑ q ∈ s, ‖T q‖ ^ 2) := complex_pairing_sq_le s B T
    _ ≤ (K * (H / Y) * L ^ J) * (C * H * Y / L ^ A) :=
      mul_le_mul hB hT (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub hL]
      field_simp

def detBump (u : ℝ) : ℝ :=
  Real.smoothTransition (u + 5) * Real.smoothTransition (5 - u)


theorem detBump_smooth : ContDiff ℝ (⊤ : ℕ∞) detBump := by
  unfold detBump
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem detBump_one (u : ℝ) (h : |u| ≤ 4) : detBump u = 1 := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  unfold detBump
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem detBump_support (u : ℝ) (h : 5 ≤ |u|) : detBump u = 0 := by
  unfold detBump
  rcases le_abs.mp h with h | h
  · have hz : Real.smoothTransition (5 - u) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hz, mul_zero]
  · have hz : Real.smoothTransition (u + 5) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hz, zero_mul]

theorem detBump_even (u : ℝ) : detBump (-u) = detBump u := by
  unfold detBump
  rw [show -u + 5 = 5 - u by ring, show 5 - -u = u + 5 by ring, mul_comm]

theorem detBump_bounds (u : ℝ) : 0 ≤ detBump u ∧ detBump u ≤ 1 := by
  unfold detBump
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · simpa only [one_mul] using mul_le_mul (Real.smoothTransition.le_one _)
      (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) zero_le_one

/-- The determinant row on one rectangle, specialized to the dyadic weight. -/
def markedRow (H Y M₁ M₂ V₁ V₂ : ℕ) (ε : ℝ) (Jp : Finset ℕ)
    (β : ℕ → ℂ) (q : ℕ) : ℂ :=
  let L := Real.log (H : ℝ)
  let z := Real.exp (L ^ ((3 : ℝ) / 4))
  let inInt := fun j p : ℕ =>
    p.Prime ∧ ¬ p ∣ H ∧
      Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
  let A_Y := (Icc Y (4*Y)).filter fun a =>
    ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
  let I_M := (Ioc M₁ M₂).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
  ∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ v ∈ (Ioc V₁ V₂).filter (fun v => H - m*v = a*q),
    ((B23ShoulderRecords.bump ((a:ℝ)/Y) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * β v


open B23ShoulderRecords B23ShoulderCandidates B23ShoulderRectangle
open B23ShoulderGeometry B23ShoulderPairing

private theorem bump_smooth : ContDiff ℝ (⊤ : ℕ∞) bump := by
  unfold bump
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private theorem bump_support (u : ℝ) (h : u ≤ 1 ∨ 4 ≤ u) : bump u = 0 := by
  unfold bump
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private theorem bump_bounds (u : ℝ) : 0 ≤ bump u ∧ bump u ≤ 1 := by
  constructor
  · by_cases h : u ≤ 1
    · rw [bump_support u (.inl h)]
    · exact sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith : u/2-1 ≤ u-1))
  · exact (sub_le_self _ (Real.smoothTransition.nonneg _)).trans
      (Real.smoothTransition.le_one _)

private theorem pairingRow_eq_markedRow (dir : Direction) (α η Cβ : ℝ) (k n j : ℕ)
    (P : Pattern) (g : Grid) (hg : RetainedGeometry α k n j η P g) (q : ℕ) :
    pairingRow dir α η Cβ k n j P g q =
      markedRow n (2^j) (endpoint η g.m) (endpoint η (g.m+1))
        (endpoint η g.v) (endpoint η (g.v+1)) α P.active
        (rightRow dir α η Cβ k n g) q := by
  unfold pairingRow markedRow
  rw [activeAtLabel_exact hg.mode hg.Yfits, roughAtLabel_exact hg.mFits]
  have hprod : (Icc (2^j) (4*2^j)).filter (readsProduct α n P.active) =
      (Icc (2^j) (4*2^j)).filter (fun u => ∃ f : ℕ → ℕ,
        (∀ i ∈ P.active, eligible α n i (f i)) ∧ u = ∏ i ∈ P.active, f i) := by
    ext u
    simp only [mem_filter, readsProduct, B23ShoulderEnumeration.indexedProd]
    constructor
    · rintro ⟨hu,f,hf,he⟩
      exact ⟨hu,f,hf,he.symm⟩
    · rintro ⟨hu,f,hf,he⟩
      exact ⟨hu,f,hf,he.symm⟩
  rw [hprod]
  simp only [eligible, bumpAt, Nat.cast_pow, Nat.cast_ofNat, μ,
    Complex.ofReal_mul, Complex.ofReal_intCast]
  apply sum_congr
  · exact filter_congr (fun _ _ => Iff.rfl)
  · intro u _
    apply sum_congr
    · ext m
      simp only [mem_filter]
    · intro m _
      apply sum_congr
      · ext v
        simp only [mem_filter]
      · intro v _
        rfl

/-- For any fixed logarithmic saving, one common choice of mark count works for
every retained rectangle and both orientations. Major is the published
Chowla major-arc estimate with its original quantifiers. -/
theorem rectangle_of_major (major : MajorStatement) {α Cβ G : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hβ : 0 < Cβ) (_hG : 0 < G) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ D > (0 : ℝ), ∃ N : ℕ,
      ∀ n ≥ N, Even n → ∀ (dir : Direction) (η : ℝ) (j : ℕ) (P : Pattern) (g : Grid),
        RetainedGeometry α k n j η P g →
        ‖∑ t ∈ independentTuples dir α η Cβ k n j P g,
          leftCoeff α n P t.1.2 * ((bumpAt t.1.1 j * μ t.2.1 : ℝ) : ℂ) *
            rightCoeff t.2.2‖ ≤ D*(n : ℝ)*(Real.log (n : ℝ))^(-G) := by
  obtain ⟨K,hK,J,hLeft⟩ := short_support_coefficient_l2
  let A := max 1 (J+2*G)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hb := combine Conjectures.Goldbach.ChowlaMinorArcDeterminantForm major
  obtain ⟨_,_,k,hk,C,hC,N,hN,hRight⟩ := hb α hα hα' Cβ A hβ hA
    bump bump_smooth bump_support bump_bounds
    detBump detBump_smooth detBump_one detBump_support detBump_even detBump_bounds
  refine ⟨k,hk,Real.sqrt (K*C),by positivity,N,?_⟩
  intro n hn heven dir η j P g hg
  let L := Real.log (n : ℝ)
  let Y : ℕ := 2^j
  let M := endpoint η g.m
  let V := endpoint η g.v
  let M₂ := endpoint η (g.m+1)
  let V₂ := endpoint η (g.v+1)
  let B := leftRow α η k n j P g
  let F := pairingRow dir α η Cβ k n j P g
  have hn4 := hN.trans hn
  have hL : 1 ≤ L := by
    have hs := Real.log_le_log (show (0 : ℝ) < 4 by norm_num) (by exact_mod_cast hn4 : (4 : ℝ) ≤ n)
    rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at hs
    dsimp only [L]
    linarith only [hs,Real.log_two_gt_d9]
  have hL₀ := zero_lt_one.trans_le hL
  have hY : 0 < Y := by unfold Y; positivity
  have hY' : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hpowers : P.active ∈ (markRange α n).powersetCard k :=
    mem_powersetCard.mpr ⟨hg.activeRange, hg.activeSize⟩
  have hB := hLeft n Y hn4 hY B (fun _ _ hq => leftRow_zero_of_large hq)
    (fun _ _ => leftRow_norm hg.mode.2.1)
  have hR := hRight n hn heven P.active hpowers hg.activeSpacing
    M V M M₂ V V₂ Y hg.minM hg.minV le_rfl hg.geometry.mLower hg.geometry.mUpper
    le_rfl hg.geometry.vLower hg.geometry.vUpper hg.geometry.product_lt hY
    (by simpa only [Y, Nat.cast_pow, Nat.cast_ofNat] using hg.Ylower)
    (by simpa only [Y, Nat.cast_pow, Nat.cast_ofNat] using hg.Yupper)
    (by simpa only [Y, Nat.cast_pow, Nat.cast_ofNat] using hg.geometry.product_ge) (rightRow dir α η Cβ k n g) (fun _ => rightRow_norm)
  have hF : (∑ q ∈ Icc 1 n, ‖F q‖^2) ≤ C*((M : ℝ)*(V : ℝ))*(Y : ℝ)/L^A := by
    simpa only [F, pairingRow_eq_markedRow dir α η Cβ k n j P g hg, markedRow, bumpAt,
      Complex.ofReal_mul, Complex.ofReal_intCast] using hR
  have hMVn : (M : ℝ)*(V : ℝ) ≤ n := by
    exact_mod_cast (Nat.mul_le_mul hg.geometry.mLower hg.geometry.vLower).trans
      hg.geometry.product_lt.le
  have hF' : (∑ q ∈ Icc 1 n, ‖F q‖^2) ≤ C*(n : ℝ)*(Y : ℝ)/L^A := by
    refine hF.trans ?_
    gcongr
  have hpair := pairing_of_row_bounds (Icc 1 n) B F (Nat.cast_nonneg n) hY' hL₀ hK.le hB hF'
  have hpow : L^(J-A) ≤ (L^(-G))^2 := by
    rw [← Real.rpow_mul_natCast hL₀.le]
    apply Real.rpow_le_rpow_of_exponent_le hL
    have h := le_max_right (1 : ℝ) (J+2*G)
    change J-A ≤ (-G)*(2 : ℝ)
    linarith [show J+2*G ≤ A from h]
  have hfinal : ‖∑ q ∈ Icc 1 n, B q * F q‖ ^ 2 ≤
      (Real.sqrt (K*C)*(n : ℝ)*L^(-G))^2 := by
    refine hpair.trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ K*C)]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  rw [determinant_pairing dir α η Cβ k n j P g hg.geometry]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp hfinal

end
end B23ShoulderRowEstimate
