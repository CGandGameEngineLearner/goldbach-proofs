import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsAnyResolution
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsDiLargeSieve
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsRegularSpectral
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part020
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part021

/- Kuznetsov resolution at coprime levels, retaining the contribution of each spectral component. -/
set_option maxRecDepth 2000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000

-- The continuous spectral estimates and resolution use the verified Goldbach BFI library.

noncomputable section

-- KernelSeven
section
open Goldbach.Dyadic2k.HighModulus MeasureTheory
open scoped ContDiff
noncomputable section
namespace WattLocal

variable {φ K : ℝ → ℂ} {X A B : ℝ} {j : ℕ}

theorem kernel_seven_factor {Λ : ℂ} (hl : (2:ℝ)^(4*j) ≤ 16*‖Λ‖) :
    ((j:ℝ)+1) * ((2:ℝ)^j)^7 ≤ 256 * ‖Λ‖^2 := by
  have hh : (j:ℝ)+1 ≤ (2:ℝ)^j := by exact_mod_cast (Nat.lt_two_pow_self (n := j))
  calc
    _ ≤ (2:ℝ)^j * ((2:ℝ)^j)^7 := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = ((2:ℝ)^(4*j))^2 := by
      rw [← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      omega
    _ ≤ (16*‖Λ‖)^2 := by gcongr
    _ = _ := by ring

/-- The holomorphic cost grows like 2^(6*j), so keep the seventh power. -/
theorem kernel_decay_seven (hx : 0 ≤ X) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ContDiff ℝ ∞ φ) (hs : Function.support φ ⊆ Set.Icc (-8:ℝ) 8)
    (hφ : ∀ u ∈ Set.Icc (-8:ℝ) 8, ∀ n : ℕ, n ≤ 4 → ‖iteratedDeriv n φ u‖ ≤ A)
    (hk : R7LogKernel j X B K) :
    ‖∫ u : ℝ, φ u * K u‖ ≤ r7KernelConstant * A * B * (1+X)^4 / ((2:ℝ)^j)^7 := by
  rw [le_div_iff₀ (by positivity)]
  rcases hk with ⟨hj,hk⟩|⟨ε,Λ,he,hlam,hg,heq,hk⟩
  · have hφ' (u : ℝ) (hu : u ∈ Set.Icc (-8:ℝ) 8) : ‖φ u‖ ≤ A :=
      by simpa using hφ _ hu 0 (by decide)
    have h₂ : ((2:ℝ)^j)^7 ≤ 128 := by
      refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀
        (show (1:ℝ) ≤ 2 by norm_num) hj) 7).trans ?_
      norm_num
    have hc : 2048 ≤ r7KernelConstant := by
      unfold r7KernelConstant
      linarith [Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 32)]
    calc
      _ ≤ 16*A*(B*(1+X)^4)*128 := mul_le_mul (r7_integral_norm hs ha hφ' hk) h₂
        (by positivity) (by positivity)
      _ = 2048*A*B*(1+X)^4 := by ring
      _ ≤ _ := by gcongr
  · have hsc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
    have heq' := r7_kernel_transfer_twice hf hsc hg (r7_potential_smooth ε X) heq
    have hs' := r7_op_support (r7Potential ε X) (r7_op_support (r7Potential ε X) hs)
    have hj := r7_integral_norm hs' (A := 12 * Real.exp 32 * (1+X)^4 * A) (by positivity)
      (fun u hu => r7_square_bound hf he hx ha hu (hφ u hu)) hk
    rw [← heq', norm_mul,norm_pow] at hj
    have hv : 0 < ‖Λ‖ := by
      have h : 0 < (2:ℝ)^(4*j) := by positivity
      linarith
    apply le_of_mul_le_mul_left _ (pow_pos hv 2)
    calc
      _ = (‖Λ‖^2 * ‖∫ u : ℝ, φ u * K u‖) * ((2:ℝ)^j)^7 := by rw [mul_assoc]
      _ ≤ (16 * (12 * Real.exp 32 * (1+X)^4 * A) * (B*((j:ℝ)+1))) * ((2:ℝ)^j)^7 :=
        mul_le_mul_of_nonneg_right hj (by positivity)
      _ = 192 * Real.exp 32 * (1+X)^4 * A * B * (((j:ℝ)+1) * ((2:ℝ)^j)^7) := by ring
      _ ≤ 192 * Real.exp 32 * (1+X)^4 * A * B * (256 * ‖Λ‖^2) :=
        mul_le_mul_of_nonneg_left (kernel_seven_factor hlam) (by positivity)
      _ = _ := by unfold r7KernelConstant; ring

end WattLocal
end
end

-- TransformSeven
section
open Goldbach.Dyadic2k.HighModulus MeasureTheory
open scoped ContDiff
noncomputable section
namespace WattLocal

def transformCost (A H X : ℝ) := r7KernelConstant * H * (A * (1 + |Real.log X|)) * (1+X)^4

theorem transformCost_nonneg {A H X : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ H) :
    0 ≤ transformCost A H X := by
  unfold transformCost r7KernelConstant
  positivity

theorem transform_seven {j : ℕ} {X A H : ℝ} {K φ : ℝ → ℂ}
    (hx : 0 < X) (ha : 0 ≤ A) (hh : 0 ≤ H)
    (hf : ContDiff ℝ ∞ φ) (hs : Function.support φ ⊆ Set.Icc (-8:ℝ) 8)
    (hφ : ∀ u ∈ Set.Icc (-8:ℝ) 8, ∀ n : ℕ, n ≤ 4 → ‖iteratedDeriv n φ u‖ ≤ H)
    (hk : R7LogKernel j X (A * (1 + |Real.log X|)) (fun v => K (X * Real.exp v))) :
    ‖r7SpectralIntegral X φ K‖ ≤ transformCost A H X / ((2:ℝ)^j)^7 := by
  unfold r7SpectralIntegral
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact kernel_decay_seven hx.le hh (by positivity) hf hs hφ hk
  · intro u hu
    rw [show φ u = 0 from not_ne_iff.mp (fun h => hu (hs h)), zero_mul]

theorem sum_bands {f : ℕ → ℂ} {A : ℝ} (ha : 0 ≤ A)
    (hf : ∀ j : ℕ, ‖f j‖ ≤ A / 2 ^ j) :
    ‖∑' j, f j‖ ≤ 2*A := by
  have hsum : HasSum (fun j : ℕ => A / 2 ^ j) (2*A) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left A
    convert h using 1
    · ext j; rw [div_pow, one_pow]; ring
    · ring
  exact (norm_tsum_le_tsum_norm (hsum.summable.of_nonneg_of_le
    (fun j => norm_nonneg _) hf)).trans ((Summable.tsum_le_tsum hf
      (hsum.summable.of_nonneg_of_le (fun j => norm_nonneg _) hf) hsum.summable).trans_eq hsum.tsum_eq)

end WattLocal
end
end

-- OrdinaryCost
section
/- The ordinary cost argument from ScsDiLargeSieve, used before tuning the spectral test. -/
noncomputable section

namespace WattLocal
open Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate BigOperators
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Goldbach.Dyadic2k.HighModulus.R15Gram

private theorem card_moduli_filter_le (N : ℕ) [NeZero N] (a Q : ℝ) (hQ : 0 ≤ Q) :
    (((moduli N a).filter (fun q => (q.val : ℝ) ≤ Q)).card : ℝ) ≤ Q / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  set F := (moduli N a).filter (fun q => (q.val : ℝ) ≤ Q)
  have hinj : Set.InjOn (fun q : R13Mass.EisensteinDenominator N => q.val / N) (F : Set (R13Mass.EisensteinDenominator N)) := by
    intro q₁ _ q₂ _ heq
    dsimp only at heq
    apply Subtype.ext
    rw [← Nat.mul_div_cancel' q₁.property.2, ← Nat.mul_div_cancel' q₂.property.2, heq]
  have hsub : F.image (fun q : R13Mass.EisensteinDenominator N => q.val / N) ⊆ Finset.Icc 1 ⌊Q / (N : ℝ)⌋₊ := by
    intro k hk
    obtain ⟨q, hqF, rfl⟩ := Finset.mem_image.mp hk
    have hq_le : (q.val : ℝ) ≤ Q := (Finset.mem_filter.mp hqF).2
    have hq_pos : 0 < q.val := q.property.1
    have hq_dvd : N ∣ q.val := q.property.2
    have hmul : N * (q.val / N) = q.val := Nat.mul_div_cancel' hq_dvd
    have hk_pos : 1 ≤ q.val / N := by
      by_contra h0; push Not at h0
      have hk0 : q.val / N = 0 := Nat.lt_one_iff.mp h0
      rw [hk0, mul_zero] at hmul; omega
    have hk_le : q.val / N ≤ ⌊Q / (N : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hNpos]
      have hcast : ((q.val / N : ℕ) : ℝ) * (N : ℝ) = (q.val : ℝ) := by
        rw [mul_comm]; exact_mod_cast hmul
      linarith
    exact Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩
  have hcard : F.card ≤ ⌊Q / (N : ℝ)⌋₊ := by
    calc F.card = (F.image (fun q : R13Mass.EisensteinDenominator N => q.val / N)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 ⌊Q / (N : ℝ)⌋₊).card := Finset.card_le_card hsub
      _ = ⌊Q / (N : ℝ)⌋₊ := by rw [Nat.card_Icc]; omega
  calc (F.card : ℝ) ≤ (⌊Q / (N : ℝ)⌋₊ : ℝ) := by exact_mod_cast hcard
    _ ≤ Q / (N : ℝ) := Nat.floor_le (div_nonneg hQ hNpos.le)

private theorem card_moduli_le (N : ℕ) [NeZero N] {a : ℝ} (ha : 0 < a) :
    ((moduli N a).card : ℝ) ≤ 1 / (a * (N : ℝ)) := by
  have heq : (moduli N a).filter (fun q => (q.val : ℝ) ≤ 1 / a) = moduli N a :=
    Finset.filter_true_of_mem fun q hq => (mem_moduli q).mp hq
  have h1 := card_moduli_filter_le N a (1 / a) (by positivity)
  rw [heq] at h1
  exact h1.trans_eq (by rw [div_div])

/-! ### 2. Small-`T` bound on `R15Spec.ordinaryCost` via `scs_small_q_bound` -/

set_option maxHeartbeats 800000 in
theorem ordinary_cost_box :
    ∃ C_ord : ℝ, 0 < C_ord ∧
      ∀ (N : ℕ) [NeZero N] (ε : ℤ), ε ≠ 0 → ∀ (T : ℕ), 1 ≤ T →
        ∀ {S : Finset ℕ} {J : ℝ}, freqBox S J → ∀ c : ℕ → ℂ,
          R15Spec.ordinaryCost N ε T S c ≤
            C_ord * (T : ℝ) ^ 2 * (1 + J / (N : ℝ)) * coeffSq S c := by
  let d_min : ℝ := min lowCenter R15Spec.small
  have hd_min_pos : 0 < d_min := lt_min lowCenter_pos R15Spec.small_pos
  have htl_pos : 0 < testLoss := testLoss_pos
  let C_probe : ℝ := 17 * (1 + 20001 * (4 * Real.pi * Real.exp 8 / d_min))
  have hCp_pos : 0 < C_probe := by positivity
  refine ⟨4 * testLoss * 257 * C_probe, by positivity,
    fun N _ ε hε T hT S J hbox c => ?_⟩
  have hJ_pos : 0 < J := by linarith [hbox.1]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hprobe_le : ∀ l : ℕ, R15Spec.cost N ε (R15Spec.probe l) S c ≤
      C_probe * (1 + J / (N : ℝ)) * coeffSq S c := fun l => by
    let d_l : ℝ := if l < 64 then lowCenter else R15Spec.small
    have hdl_ge : d_min ≤ d_l := by
      dsimp only [d_min, d_l]; split_ifs
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hdl_pos : 0 < d_l := lt_of_lt_of_le hd_min_pos hdl_ge
    obtain ⟨ha, hab, _⟩ := R15Gram.heights hdl_pos hJ_pos
    have hba : highHeight d_l J ≤ (10000 : ℕ) ^ 2 * lowHeight d_l J := by
      have hexp16 : Real.exp 16 ≤ 3 ^ 16 := by
        rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 16
      have hratio : highHeight d_l J / lowHeight d_l J = 2 * Real.exp 16 := by
        unfold highHeight lowHeight
        rw [show (16 : ℝ) = 8 - (-8) by norm_num, Real.exp_sub]
        field_simp [hdl_pos.ne', hJ_pos.ne', Real.pi_pos.ne']; ring
      rw [← div_le_iff₀ ha, hratio]
      have h316 : (2 : ℝ) * 3 ^ 16 ≤ ((10000 : ℕ) : ℝ) ^ 2 := by norm_num
      linarith
    have hsc := R15Gram.profile_scaled (testSpeed l) hdl_pos hbox
    have hcont := (R15Spec.profile_smooth (testSpeed l) hdl_pos).continuous
    have hdiag := R15Gram.profile_diagonal hε (testSpeed l) hdl_pos hbox c
    have hcost_eq := scs_cost_eq_signed N ε ha hcont hsc c
    have hprobe_eq : R15Spec.probe l = R15Spec.profile (testSpeed l) d_l := by
      unfold R15Spec.probe; rfl
    rw [hprobe_eq]
    have hcost_nn : 0 ≤ R15Spec.cost N ε (R15Spec.profile (testSpeed l) d_l) S c := by
      unfold R15Spec.cost; exact integral_nonneg fun _ => sq_nonneg _
    have hdiag_nn : 0 ≤ ∫ z in R13Mass.cuspStrip, ‖R15Gram.packet ε (R15Spec.profile (testSpeed l) d_l) S c z‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hnorm : R15Spec.cost N ε (R15Spec.profile (testSpeed l) d_l) S c ≤
        (∫ z in R13Mass.cuspStrip, ‖R15Gram.packet ε (R15Spec.profile (testSpeed l) d_l) S c z‖ ^ 2) +
        ∑ q ∈ moduli N (lowHeight d_l J),
          ‖∑ u : (ZMod q.val)ˣ, ∫ y in Icc (lowHeight d_l J) (highHeight d_l J),
            (((y ^ 2)⁻¹ : ℝ) : ℂ) *
              ∫ x, signedKernel (R15Gram.packet ε (R15Spec.profile (testSpeed l) d_l) S c) q.val u y x‖ := by
      have h1 := congrArg norm hcost_eq
      rw [Complex.norm_real, Real.norm_of_nonneg hcost_nn] at h1
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hdiag_nn]
      exact add_le_add le_rfl (norm_sum_le _ _)
    have hoff : (∑ q ∈ moduli N (lowHeight d_l J),
          ‖∑ u : (ZMod q.val)ˣ, ∫ y in Icc (lowHeight d_l J) (highHeight d_l J),
            (((y ^ 2)⁻¹ : ℝ) : ℂ) *
              ∫ x, signedKernel (R15Gram.packet ε (R15Spec.profile (testSpeed l) d_l) S c) q.val u y x‖) ≤
        ((moduli N (lowHeight d_l J)).card : ℝ) *
          (20001 * ∫ z in R13Mass.cuspStrip, ‖R15Gram.packet ε (R15Spec.profile (testSpeed l) d_l) S c z‖ ^ 2) := by
      calc _ ≤ ∑ _q ∈ moduli N (lowHeight d_l J),
            (20001 * ∫ z in R13Mass.cuspStrip, ‖R15Gram.packet ε (R15Spec.profile (testSpeed l) d_l) S c z‖ ^ 2) := by
            refine Finset.sum_le_sum fun q _ => ?_
            haveI : NeZero q.val := ⟨q.property.1.ne'⟩
            have hq := scs_small_q_bound 10000 ha (by simpa using hba)
              (packet_continuous ε hcont S c) (packet_periodic ε _ S c)
              (packet_supported ε hsc c) q.val
            exact hq.trans_eq (by push_cast; norm_num)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((moduli N (lowHeight d_l J)).card : ℝ) ≤
        (4 * Real.pi * Real.exp 8 / d_min) * (J / (N : ℝ)) := by
      refine (card_moduli_le N ha).trans ?_
      have heq : 1 / (lowHeight d_l J * (N : ℝ)) = (4 * Real.pi * Real.exp 8 / d_l) * (J / (N : ℝ)) := by
        unfold lowHeight; rw [Real.exp_neg]
        field_simp [hdl_pos.ne', hJ_pos.ne', hN_pos.ne', Real.pi_pos.ne', (Real.exp_pos 8).ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) hd_min_pos hdl_ge) (by positivity)
    calc R15Spec.cost N ε (R15Spec.profile (testSpeed l) d_l) S c
        ≤ (1 + 20001 * ((moduli N (lowHeight d_l J)).card : ℝ)) *
            ∫ z in R13Mass.cuspStrip, ‖R15Gram.packet ε (R15Spec.profile (testSpeed l) d_l) S c z‖ ^ 2 := by
          linarith
      _ ≤ (1 + 20001 * ((4 * Real.pi * Real.exp 8 / d_min) * (J / (N : ℝ)))) * (17 * coeffSq S c) :=
          mul_le_mul (by linarith) hdiag hdiag_nn (by positivity)
      _ ≤ C_probe * (1 + J / (N : ℝ)) * coeffSq S c := by
          have hc_nn := coeffSq_nonneg S c
          have hJN_nn : 0 ≤ J / (N : ℝ) := div_nonneg hJ_pos.le hN_pos.le
          have hpos_coef : 0 ≤ 20001 * (4 * Real.pi * Real.exp 8 / d_min) := by positivity
          have hcoef : (1 + 20001 * ((4 * Real.pi * Real.exp 8 / d_min) * (J / (N : ℝ)))) * 17 ≤
              C_probe * (1 + J / (N : ℝ)) := by
            dsimp only [C_probe]; nlinarith
          nlinarith
  unfold R15Spec.ordinaryCost
  have hsum : (∑ l ∈ Finset.range (256 * T + 1), R15Spec.cost N ε (R15Spec.probe l) S c) ≤
      (257 * (T : ℝ)) * (C_probe * (1 + J / (N : ℝ)) * coeffSq S c) := by
    calc _ ≤ ∑ _l ∈ Finset.range (256 * T + 1), (C_probe * (1 + J / (N : ℝ)) * coeffSq S c) :=
          Finset.sum_le_sum fun l _ => hprobe_le l
      _ = ((256 * T + 1 : ℕ) : ℝ) * (C_probe * (1 + J / (N : ℝ)) * coeffSq S c) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (257 * (T : ℝ)) * (C_probe * (1 + J / (N : ℝ)) * coeffSq S c) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (coeffSq_nonneg S c))
          push_cast; linarith
  calc 4 * testLoss * (T : ℝ) *
        ∑ l ∈ Finset.range (256 * T + 1), R15Spec.cost N ε (R15Spec.probe l) S c
      ≤ 4 * testLoss * (T : ℝ) *
        ((257 * (T : ℝ)) * (C_probe * (1 + J / (N : ℝ)) * coeffSq S c)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * testLoss * 257 * C_probe * (T : ℝ) ^ 2 * (1 + J / (N : ℝ)) * coeffSq S c := by ring

end WattLocal
end
end

-- BandEnergy
section
open Finset MeasureTheory
open scoped ComplexConjugate
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Bfi47Scs
noncomputable section

namespace WattLocal

def Dyad (M : ℕ) (S : Finset ℕ) : Prop :=
  1 ≤ M ∧ ∀ n ∈ S, M ≤ n ∧ n < 2 * M

lemma Dyad.pos {M : ℕ} {S : Finset ℕ} (h : Dyad M S) : ∀ n ∈ S, 0 < n :=
  fun n hn => h.1.trans (h.2 n hn).1

lemma Dyad.box {M : ℕ} {S : Finset ℕ} (h : Dyad M S) : freqBox S (M - 1/2 : ℝ) := by
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast h.1
  refine ⟨by linarith, fun n hn => ?_⟩
  have ha : (M:ℝ) ≤ n := by exact_mod_cast (h.2 n hn).1
  have hb : (n:ℝ)+1 ≤ 2*M := by exact_mod_cast (h.2 n hn).2
  constructor <;> linarith

def bandEnergy (N M : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) : ℝ :=
  (1 + (M : ℝ) / N) * coeffSq S c

lemma bandEnergy_nn (N M : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) : 0 ≤ bandEnergy N M S c :=
  mul_nonneg (by positivity) (coeffSq_nonneg _ _)

def BandCost (K : ℝ) : Prop :=
  ∀ (N j : ℕ) [NeZero N] (σ : ℤ), σ ≠ 0 →
    ∀ {M : ℕ} {S : Finset ℕ}, Dyad M S → ∀ c : ℕ → ℂ,
      (∑ k ∈ weightSet j, R15Spec.holCost N k S (fun n => conj (c n))) +
        (R15Spec.ordinaryCost N σ (2 ^ (2 * j)) S (fun n => conj (c n)) +
         R15Spec.ordinaryCost N (-σ) (2 ^ (2 * j)) S c) ≤
        K * ((2:ℝ)^j)^6 * bandEnergy N M S c

theorem band_cost_exists : ∃ K : ℝ, 0 < K ∧ BandCost K := by
  obtain ⟨O,hO,ho⟩ := ordinary_cost_box
  obtain ⟨H,hH,hh⟩ := scs_hol_cost_sum_le
  refine ⟨H + (O + O), by positivity, ?_⟩
  intro N j _ σ hσ M S hS c
  have hinc : S ⊆ Icc M (2*M) :=
    fun n hn => mem_Icc.mpr ⟨(hS.2 n hn).1, (hS.2 n hn).2.le⟩
  have h1 : 1 ≤ 2 ^ (2*j) := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpow : ((2:ℝ) ^ (2*j)) ^ 3 = ((2:ℝ)^j)^6 := by
    rw [← pow_mul, ← pow_mul, show 2*j*3 = j*6 by omega]
  have hreg (e : ℤ) (he : e ≠ 0) (a : ℕ → ℂ) (ha : coeffSq S a = coeffSq S c) :
      R15Spec.ordinaryCost N e (2 ^ (2*j)) S a ≤ O * ((2:ℝ)^j)^6 * bandEnergy N M S c := by
    have h := ho N e he _ h1 hS.box a
    rw [ha, Nat.cast_pow, Nat.cast_ofNat] at h
    refine h.trans ?_
    have hnn := coeffSq_nonneg S c
    have ht : 1 ≤ (2:ℝ) ^ (2*j) := one_le_pow₀ (by norm_num)
    rw [bandEnergy, ← hpow, ← mul_assoc _ (1 + (M:ℝ) / N)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 2 ≤ 3)) hO.le)
        (by gcongr; linarith)
        (by linarith [(show 0 ≤ ((M:ℝ) - 1/2)/N from
          div_nonneg (by linarith [hS.box.1]) (by positivity))]) (by positivity)) hnn
  have hl := hh N j M hS.1 hinc c
  rw [hpow, mul_assoc (H * _) (1 + (M:ℝ) / N)] at hl
  have hconj : coeffSq S (fun n => conj (c n)) = coeffSq S c := by simp [coeffSq]
  simp only [add_mul]
  exact add_le_add hl (add_le_add (hreg σ hσ _ hconj) (hreg (-σ) (neg_ne_zero.mpr hσ) c rfl))

end WattLocal
end
end

-- BandIntegral
section
open Finset MeasureTheory
open scoped ComplexConjugate ContDiff
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Bfi47Scs
noncomputable section
namespace WattLocal

theorem sqrt_cancel_band {T K L R B : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hR : 0 ≤ R) :
    B / T^7 * Real.sqrt (K*T^6*L) * Real.sqrt (K*T^6*R) =
      (B * K * Real.sqrt L * Real.sqrt R) / T := by
  rw [Real.sqrt_mul (show 0 ≤ K*T^6 by positivity), Real.sqrt_mul
    (show 0 ≤ K*T^6 by positivity), Real.sqrt_mul hK,
    show T^6 = (T^3)^2 by ring, Real.sqrt_sq (by positivity : 0 ≤ T^3)]
  field_simp
  ring_nf
  rw [Real.sq_sqrt hK]
  ring

theorem integral_band {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F L R : Ω → ℂ} {T K E₁ E₂ B : ℝ} (ht : 0 < T) (hk : 0 ≤ K)
    (hl : 0 ≤ E₁) (hr : 0 ≤ E₂) (hb : 0 ≤ B)
    (hF : ∀ᵐ i ∂μ, ‖F i‖ ≤ B / T^7)
    (hi : Integrable (fun i => F i * (conj (L i) * R i)) μ)
    (hL : Integrable (fun i => ‖L i‖ ^ 2) μ ∧
      (∫ i, ‖L i‖ ^ 2 ∂μ) ≤ K * T^6 * E₁)
    (hR : Integrable (fun i => ‖R i‖ ^ 2) μ ∧
      (∫ i, ‖R i‖ ^ 2 ∂μ) ≤ K * T^6 * E₂) :
    ‖∫ i, F i * (conj (L i) * R i) ∂μ‖ ≤ B * K * Real.sqrt E₁ * Real.sqrt E₂ / T := by
  refine (norm_integral_spectral_cs (by positivity) hF hi hL.1 hR.1).trans ?_
  rw [← sqrt_cancel_band ht hk hl hr]
  gcongr
  · exact hL.2
  · exact hR.2

variable {r s : ℕ} [NeZero (r*s)] {ε : ℤ} {A H X : ℝ} {φ : ℝ → ℂ}

theorem regular_transform (P : ScsAnyRes r s ε A) (hX : 0 < X)
    (ha : 0 ≤ A) (hH : 0 ≤ H)
    (hf : ContDiff ℝ ∞ φ) (hs : Function.support φ ⊆ Set.Icc (-8:ℝ) 8)
    (hφ : ∀ u ∈ Set.Icc (-8:ℝ) 8, ∀ n : ℕ, n ≤ 4 → ‖iteratedDeriv n φ u‖ ≤ H)
    (j : ℕ) :
    let _ := P.mΩ
    ∀ᵐ i ∂(P.μ_hol j + P.μ_reg j),
      ‖r7SpectralIntegral X φ (P.K i)‖ ≤ transformCost A H X / ((2:ℝ)^j)^7 := by
  let _ := P.mΩ
  have hz : ∀ᵐ i ∂(P.μ_hol j + P.μ_reg j), P.a i = 0 :=
    ae_add_measure_iff.mpr ⟨(P.hol_kernel j).mono fun _ h => h.1,
      (P.reg_kernel j).mono fun _ h => h.1⟩
  filter_upwards [hz, (ae_add_measure_iff.mp (P.kernel_log j X hX)).1] with i hi hk
  exact transform_seven hX ha hH hf hs hφ (by simpa only [hi, Real.rpow_zero, mul_one, pow_one] using hk)

theorem packet_band {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω} (f : Ω → ℂ)
    {A B C : ℝ}
    (hμ : Integrable (fun i => ‖f i‖^2) μ ∧ (∫ i, ‖f i‖^2 ∂μ) ≤ A)
    (hν : Integrable (fun i => ‖f i‖^2) ν ∧ (∫ i, ‖f i‖^2 ∂ν) ≤ B)
    (hc : A + B ≤ C) :
    Integrable (fun i => ‖f i‖^2) (μ+ν) ∧ (∫ i, ‖f i‖^2 ∂(μ+ν)) ≤ C := by
  refine ⟨hμ.1.add_measure hν.1, ?_⟩
  rw [integral_add_measure hμ.1 hν.1]
  exact (add_le_add hμ.2 hν.2).trans hc

end WattLocal
end
end

-- AnyNoExc
section
/- Same Kuznetsov assembly as ScsAnyResolution with the empty-index conclusion retained. -/
noncomputable section

namespace WattLocal.NoExc
open Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate BigOperators ContDiff Topology MatrixGroups InnerProductSpace
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Goldbach.Dyadic2k.HighModulus.R8Spectrum
open Goldbach.Dyadic2k.HighModulus.R9MS
open Bfi47Spec.Exc Bfi47Spec.Weighted
open UpperHalfPlane (petersson)

section AnyInternals

/-! ### 2. Holomorphic `W`-eigenbasis for ALL coprime `r, s > 0` (no `T_2`) -/

private structure AnyHolBasis {r s : ℕ} {b d : ℤ} (hr : (r : ℤ) ≠ 0)
    (hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1) (k : ℕ) where
  F : R12Ortho.Rank (r * s) k → PeterssonCuspSpace (r * s) k
  δ : R12Ortho.Rank (r * s) k → ℂ
  unit : ∀ i, ‖δ i‖ = 1
  gram : R8Gram (r * s) k (fun i => (F i : ℍ → ℂ))
  span : Submodule.span ℂ (Set.range F) = ⊤
  slash : ∀ i, r9Slash k (dyadicAtkinLehnerGL hr hw) (F i) = δ i • (F i : ℍ → ℂ)

private theorem anyHolBasis_nonempty {r s : ℕ} [NeZero (r * s)] {b d : ℤ}
    (hr : (r : ℤ) ≠ 0) (hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1) (k : ℕ) :
    Nonempty (AnyHolBasis hr hw k) := by
  let E := PeterssonCuspSpace (r * s) k
  letI : InnerProductSpace.Core ℂ E := R12Ortho.core (r * s) k
  letI : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ E := InnerProductSpace.ofCore _
  letI : FiniteDimensional ℂ E := R12Ortho.finite
  let W : Module.End ℂ E := R12Ortho.W hr hw k
  have hgram : ∀ v w : E, (∫ z, petersson (k : ℤ) v w z ∂levelMeasure (r * s)) = ⟪v, w⟫_ℂ :=
    fun _ _ => rfl
  have hinj : ∀ {v w : E}, (v : ℍ → ℂ) = (w : ℍ → ℂ) → v = w := fun {v w} he => by
    apply ext_inner_right ℂ; intro x; rw [← hgram, ← hgram, he]
  have hWact : ∀ v : E, (W v : ℍ → ℂ) = r9Slash k (dyadicAtkinLehnerGL hr hw) v := fun _ => rfl
  have hWsq : ∀ x : E, W (W x) = x := fun x => by
    apply hinj; rw [hWact, hWact]
    exact r9_slash_square (by exact_mod_cast hr : r ≠ 0) hw x
  have hW_inner : ∀ v w : E, ⟪W v, W w⟫_ℂ = ⟪v, w⟫_ℂ := fun v w => by
    rw [← hgram, ← hgram, hWact, hWact]
    exact r9_slash_inner hr hw v w
  have hWself : W.IsSymmetric := fun x y => by simpa only [hWsq] using hW_inner x (W y)
  have hTself : (0 : Module.End ℂ E).IsSymmetric := fun _ _ => by simp
  have hComm : Commute (0 : Module.End ℂ E) W := Commute.zero_left W
  obtain ⟨v, hv⟩ := r8_joint_involution hTself hWself hComm hWsq
  choose _ w hw_abs _ hw_act using hv
  refine ⟨⟨fun i => v i, fun i => (w i : ℂ), fun i => by simpa [Complex.norm_real] using hw_abs i,
    ⟨fun i => by simp [hgram, inner_self_eq_norm_sq_to_K, v.orthonormal.1],
      fun i j hij => by simp [hgram, v.orthonormal.2 hij]⟩,
    by simpa only [OrthonormalBasis.coe_toBasis] using v.toBasis.span_eq,
    fun i => by rw [← hWact, hw_act i]; rfl⟩⟩

private def anyHolBasis {r s : ℕ} [NeZero (r * s)] {b d : ℤ}
    (hr : (r : ℤ) ≠ 0) (hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1) (k : ℕ) :
    AnyHolBasis hr hw k :=
  Classical.choice (anyHolBasis_nonempty hr hw k)

/-! ### 3. Discrete Maass real `W`-eigenbasis for ALL coprime `r, s > 0` (no `T_2`) -/

private def AnyJoint {r s : ℕ} {b d : ℤ} (hr : (r : ℤ) ≠ 0)
    (hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1) (f : ℍ → ℂ) : Prop :=
  (∀ z, conj (f z) = f z) ∧
    ∃ δ : ℂ, ‖δ‖ = 1 ∧ ∀ z, f (dyadicAtkinLehnerGL hr hw • z) = δ * f z

section RealAmbientAny

local instance {E₀ : Type} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] :
    InnerProductSpace ℝ E₀ := R13Mass.realAmbient

private theorem any_joint_form {r s : ℕ} {b d : ℤ} (hr : (r : ℤ) ≠ 0)
    (hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (φ : E →ₗ[ℂ] (ℍ → ℂ)) (hi : Function.Injective φ)
    (hg : ∀ x y : E, (∫ z, conj (φ x z) * φ y z ∂R13Mass.cuspDomainMeasure (r * s)) = ⟪x, y⟫_ℂ)
    (hb : ∀ v, R13Mass.Basic (r * s) (φ v))
    (hc : ∀ v, R13Mass.conjugation (φ v) ∈ LinearMap.range φ)
    (hu : ∀ v, R13Mass.pull (dyadicAtkinLehnerGL hr hw) (φ v) ∈ LinearMap.range φ) :
    ∃ B : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E, ∀ i, AnyJoint hr hw (φ (B i)) := by
  let R := R13Mass.realSpace φ
  let F : R →ₗ[ℝ] (ℍ → ℂ) := R13Mass.realPhysical φ
  let W : Module.End ℝ R := R13Mass.induced φ _ (R13Mass.pull.real _) hu hi
  have hgram : ∀ v w : R, (∫ z, conj (F v z) * F w z ∂levelMeasure (r * s)) = (⟪v, w⟫_ℝ : ℂ) :=
    R13Mass.real_gram φ hg
  have hFinj : Function.Injective F := fun v w he => by
    apply ext_inner_right ℝ; intro x; apply Complex.ofReal_injective; rw [← hgram, ← hgram, he]
  have hWact : ∀ v z, F (W v) z = F v (dyadicAtkinLehnerGL hr hw • z) :=
    fun v => congrFun (R13Mass.induced_eq φ hi _ (R13Mass.pull.real _) hu v)
  have hWsq : ∀ x : R, W (W x) = x := fun x => by
    apply hFinj; funext z
    obtain ⟨γ, hγ⟩ := r8_atkin_square (by exact_mod_cast hr : r ≠ 0) hw
    rw [hWact, hWact, hγ]
    exact (hb x.val).invariant γ z
  have hW_inner : ∀ v w : R, ⟪W v, W w⟫_ℝ = ⟪v, w⟫_ℝ := fun v w => by
    apply Complex.ofReal_injective; rw [← hgram, ← hgram]
    simp_rw [hWact]
    exact r8_atkin_inner hr hw (hb v.val).continuous (hb w.val).continuous
      (hb v.val).invariant (hb w.val).invariant
  have hWself : W.IsSymmetric := fun x y => by simpa only [hWsq] using hW_inner x (W y)
  have hTself : (0 : Module.End ℝ R).IsSymmetric := fun _ _ => by simp
  have hComm : Commute (0 : Module.End ℝ R) W := Commute.zero_left W
  obtain ⟨B, hB⟩ := r8_joint_involution hTself hWself hComm hWsq
  refine R13Mass.complex_basis φ hg hc B (AnyJoint hr hw) fun i => ?_
  obtain ⟨_, w, hw_abs, _, hw_act⟩ := hB i
  refine ⟨(B i).property, (w : ℂ), by simpa [Complex.norm_real] using hw_abs, fun z => ?_⟩
  rw [← hWact, hw_act, map_smul, Pi.smul_apply, Complex.real_smul]
  rfl

end RealAmbientAny

private theorem any_joint_submodule {r s : ℕ} {b d : ℤ} (hr : (r : ℤ) ≠ 0)
    (hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1)
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (E : Submodule ℂ K) [FiniteDimensional ℂ E]
    (φ : E →ₗ[ℂ] (ℍ → ℂ)) (hi : Function.Injective φ)
    (hg : ∀ x y : E, (∫ z, conj (φ x z) * φ y z ∂R13Mass.cuspDomainMeasure (r * s)) = ⟪x.val, y.val⟫_ℂ)
    (hb : ∀ v, R13Mass.Basic (r * s) (φ v))
    (hc : ∀ v, R13Mass.conjugation (φ v) ∈ LinearMap.range φ)
    (hu : ∀ v, R13Mass.pull (dyadicAtkinLehnerGL hr hw) (φ v) ∈ LinearMap.range φ) :
    ∃ B : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E, ∀ i, AnyJoint hr hw (φ (B i)) :=
  any_joint_form hr hw φ hi hg hb hc hu

set_option maxHeartbeats 400000 in
private theorem any_local_basis {r s : ℕ} [NeZero (r * s)] {b d : ℤ}
    (hr : (r : ℤ) ≠ 0) (hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1) {w : ℂ} (h : w ≠ 0) :
    ∃ B : OrthonormalBasis (Fin (Module.finrank ℂ (R13Mass.cuspResolventEigenspace (r * s) w)))
        ℂ (R13Mass.cuspResolventEigenspace (r * s) w),
      ∀ i, AnyJoint hr hw (R13Mass.physical (N := r * s) h (B i)) := by
  let _ := R13Mass.cuspResolventEigenspace_finiteDimensional (r * s) h
  refine any_joint_submodule hr hw (R13Mass.cuspResolventEigenspace (r * s) w) (R13Mass.physical (N := r * s) h)
    (R13Mass.physical_inj (N := r * s) h) ?_
    (fun v => (R13Mass.point (N := r * s) h v).smooth.basic)
    ((R13Mass.conj_transports (N := r * s)).stable h)
    ((R13Mass.atkin_transports hr hw).stable h)
  intro x y
  change _ = ⟪x.val, y.val⟫_ℂ
  exact R13Mass.physical_inner (N := r * s) h h x y

private structure AnyDiscrete {r s : ℕ} [NeZero (r * s)] {b d : ℤ}
    (hr : (r : ℤ) ≠ 0) (hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1) where
  B : HilbertBasis (R13Mass.CuspMaassIndex (r * s)) ℂ (R13Mass.cuspMassSubmodule (r * s))
  hB : ∀ i, B i ∈ R13Mass.cuspResolventEigenspace (r * s) i.1.val
  joint : ∀ i, AnyJoint hr hw (R13Mass.physical (N := r * s) i.1.property ⟨B i, hB i⟩)

private theorem anyDiscrete_nonempty {r s : ℕ} [NeZero (r * s)] {b d : ℤ}
    (hr : (r : ℤ) ≠ 0) (hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1) :
    Nonempty (AnyDiscrete hr hw) := by
  let N := r * s
  let K := R13Mass.cuspMassSubmodule N
  let E (w : {w : ℂ // w ≠ 0}) := R13Mass.cuspResolventEigenspace N w.val
  let B (w : {w : ℂ // w ≠ 0}) : OrthonormalBasis (Fin (Module.finrank ℂ (E w))) ℂ (E w) :=
    (any_local_basis hr hw w.property).choose
  let v (i : R13Mass.CuspMaassIndex N) : K := B i.1 i.2
  have hHilbert := R13Mass.cuspEnergyResolvent_isHilbertSum (R13Mass.cuspEnergyEmbedding N)
    (R13Mass.cuspEnergyEmbedding_denseRange N) (R13Mass.cuspEnergyEmbedding_compact N)
  have hOrtho : Orthonormal ℂ v :=
    hHilbert.OrthogonalFamily.orthonormal_sigma_orthonormal (v_family := fun w i => B w i)
      (fun w => (B w).orthonormal)
  let S := Submodule.span ℂ (Set.range v)
  have hE (w : {w : ℂ // w ≠ 0}) (u : E w) : (u : K) ∈ S := by
    have h := congrArg (E w).subtype ((B w).sum_repr' u)
    rw [map_sum] at h
    change (E w).subtype u ∈ S
    rw [← h]
    exact Submodule.sum_mem _ fun j _ => by
      rw [map_smul]; exact S.smul_mem _ (Submodule.subset_span ⟨⟨w, j⟩, rfl⟩)
  have hdense : ⊤ ≤ S.topologicalClosure := by
    intro f _
    obtain ⟨u, hu⟩ := R13Mass.cuspEnergyEmbedding_resolvent_hasSum N f
    exact mem_closure_of_tendsto hu (Eventually.of_forall fun s => S.sum_mem fun w _ => hE w (u w))
  let b₀ := HilbertBasis.mk hOrtho hdense
  have hb₀ (i) : b₀ i = v i := congrFun (HilbertBasis.coe_mk hOrtho hdense) i
  have hmem (i) : b₀ i ∈ R13Mass.cuspResolventEigenspace N i.1.val := by rw [hb₀]; exact (B i.1 i.2).property
  refine ⟨⟨b₀, hmem, fun i => ?_⟩⟩
  have hEq : (⟨b₀ i, hmem i⟩ : E i.1) = B i.1 i.2 := Subtype.ext (hb₀ i)
  rw [hEq]
  exact (any_local_basis hr hw i.1.property).choose_spec i.2

private def AnyDiscrete.rep {r s : ℕ} [NeZero (r * s)] {b d : ℤ}
    {hr : (r : ℤ) ≠ 0} {hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1}
    (D : AnyDiscrete hr hw) (j : R13Mass.CuspMaassIndex (r * s)) :
    R13Mass.CuspMaassRepresentative (r * s) (j.1.val⁻¹ - 1) (D.B j) :=
  R13Mass.point (N := r * s) j.1.property ⟨D.B j, D.hB j⟩

private def AnyDiscrete.fn {r s : ℕ} [NeZero (r * s)] {b d : ℤ}
    {hr : (r : ℤ) ≠ 0} {hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1}
    (D : AnyDiscrete hr hw) (j : R13Mass.CuspMaassIndex (r * s)) : ℍ → ℂ :=
  (D.rep j).value

private theorem AnyDiscrete.gram {r s : ℕ} [NeZero (r * s)] {b d : ℤ}
    {hr : (r : ℤ) ≠ 0} {hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1}
    (D : AnyDiscrete hr hw) : R8MaassGram (r * s) D.fn := by
  have hprod : ∀ i j, (∫ z, UpperHalfPlane.petersson ((0 : ℕ) : ℤ) (D.fn i) (D.fn j) z ∂levelMeasure (r * s)) =
      ⟪D.B i, D.B j⟫_ℂ := fun i j => by
    simp only [UpperHalfPlane.petersson, Int.natCast_zero, zpow_zero, mul_one]
    exact R13Mass.physical_inner (N := r * s) i.1.property j.1.property ⟨D.B i, D.hB i⟩ ⟨D.B j, D.hB j⟩
  refine ⟨⟨fun i => by rw [hprod, orthonormal_iff_ite.mp D.B.orthonormal]; simp,
    fun i j hij => by rw [hprod, orthonormal_iff_ite.mp D.B.orthonormal, ite_eq_right hij]⟩,
    fun i => (D.rep i).smooth.continuous, fun i => (D.rep i).smooth.invariant⟩

private theorem AnyDiscrete.gram_sub {r s : ℕ} [NeZero (r * s)] {b d : ℤ}
    {hr : (r : ℤ) ≠ 0} {hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1}
    (D : AnyDiscrete hr hw) {ι : Type*} (f : ι → R13Mass.CuspMaassIndex (r * s)) (hf : Function.Injective f) :
    R8MaassGram (r * s) (fun i => D.fn (f i)) :=
  ⟨⟨fun i => D.gram.unit (f i), fun i j hij => D.gram.orth (f i) (f j) (hf.ne hij)⟩,
    fun i => D.gram.cont (f i), fun i => D.gram.inv (f i)⟩

private def AnyDiscrete.excParam {r s : ℕ} [NeZero (r * s)] {b d : ℤ}
    {hr : (r : ℤ) ≠ 0} {hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1}
    (D : AnyDiscrete hr hw) (j : R13Mass.ExcIndex (r * s)) : ℝ :=
  (R13Mass.exceptional_parameter D.B D.hB j).choose

private theorem AnyDiscrete.excParam_bounds {r s : ℕ} [NeZero (r * s)] {b d : ℤ}
    {hr : (r : ℤ) ≠ 0} {hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1}
    (D : AnyDiscrete hr hw) (j : R13Mass.ExcIndex (r * s)) :
    0 < D.excParam j ∧ D.excParam j < 1 / 2 :=
  (R13Mass.exceptional_parameter D.B D.hB j).choose_spec.1

private theorem AnyDiscrete.excParam_eq {r s : ℕ} [NeZero (r * s)] {b d : ℤ}
    {hr : (r : ℤ) ≠ 0} {hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1}
    (D : AnyDiscrete hr hw) (j : R13Mass.ExcIndex (r * s)) :
    j.val.1.val⁻¹ - 1 = 1 / 4 - (D.excParam j : ℂ) ^ 2 :=
  (R13Mass.exceptional_parameter D.B D.hB j).choose_spec.2

private theorem AnyDiscrete.exc_quarter {r s : ℕ} [NeZero (r * s)] {b d : ℤ}
    {hr : (r : ℤ) ≠ 0} {hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1}
    (D : AnyDiscrete hr hw) (j : R13Mass.ExcIndex (r * s)) :
    D.excParam j ≤ 1 / 4 := by
  have f := D.rep j.val
  rw [D.excParam_eq j] at f
  exact R13Mass.CuspMaassRepresentative.exceptionalParameter_le_quarter (D.B.orthonormal.ne_zero j.val)
    (D.excParam_bounds j).1.le ((D.excParam_bounds j).2.le.trans (by norm_num)) f

private theorem AnyDiscrete.projected_sum {r s : ℕ} [NeZero (r * s)] {b d : ℤ}
    {hr : (r : ℤ) ≠ 0} {hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1}
    (D : AnyDiscrete hr hw) {G : ℍ → ℂ} (hG : MemLp G 2 (R13Mass.cuspDomainMeasure (r * s)))
    {S : Set ℍ} (hS : MeasurableSet S) :
    HasSum (fun i => R13.coeff (r * s) G (D.fn i) * (∫ w in S, D.fn i w ∂R13Mass.cuspDomainMeasure (r * s)))
      (∫ w in S, ((R13Mass.cuspMassSubmodule (r * s)).starProjection (hG.toLp G)) w ∂R13Mass.cuspDomainMeasure (r * s)) := by
  let _ : IsFiniteMeasure (R13Mass.cuspDomainMeasure (r * s)) := r12_spec_level_finite (r * s)
  have hμ : R13Mass.cuspDomainMeasure (r * s) S ≠ ⊤ := measure_ne_top _ _
  rw [← L2.inner_indicatorConstLp_one hS hμ]
  apply (R13Mass.projection_sum D.B _ _).congr_fun
  intro i
  congr 1
  · symm; rw [L2.inner_def]
    change _ = ∫ z, G z * conj (D.fn i z) ∂R13Mass.cuspDomainMeasure (r * s)
    apply integral_congr_ae
    filter_upwards [(D.rep i).ae_eq_domain, hG.coeFn_toLp] with z hf hg
    rw [RCLike.inner_apply]; change (hG.toLp G) z * conj ((D.B i).val z) = _
    rw [hg]; exact congrArg (fun t => G z * conj t) hf
  · rw [L2.inner_indicatorConstLp_one]
    exact integral_congr_ae (ae_restrict_of_ae (D.rep i).ae_eq_domain.symm)

private theorem AnyDiscrete.projected {r s : ℕ} [NeZero (r * s)] {b d : ℤ}
    {hr : (r : ℤ) ≠ 0} {hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1}
    (D : AnyDiscrete hr hw) {G : ℍ → ℂ} (hG : MemLp G 2 (levelMeasure (r * s)))
    {S : Set ℍ} (hS : MeasurableSet S) :
    let _ : MeasurableSpace (R13Mass.OrdinaryCuspMaassIndex (r * s)) := ⊤
    let _ : MeasurableSpace (R13Mass.ExcIndex (r * s)) := ⊤
    R13.contribution (r * s) Measure.count (fun i : R13Mass.OrdinaryCuspMaassIndex (r * s) => D.fn i.val) G S +
      R13.contribution (r * s) Measure.count (fun i : R13Mass.ExcIndex (r * s) => D.fn i.val) G S =
        ∫ w in S, ((R13Mass.cuspMassSubmodule (r * s)).starProjection (hG.toLp G)) w ∂levelMeasure (r * s) := by
  let F (i : R13Mass.CuspMaassIndex (r * s)) :=
    R13.coeff (r * s) G (D.fn i) * (∫ w in S, D.fn i w ∂R13Mass.cuspDomainMeasure (r * s))
  let _ : MeasurableSpace (R13Mass.OrdinaryCuspMaassIndex (r * s)) := ⊤
  let _ : MeasurableSpace (R13Mass.ExcIndex (r * s)) := ⊤
  let _ : Finite (R13Mass.ExcIndex (r * s)) := R13Mass.cuspMaassIndex_finite_exceptional D.B D.hB
  let _ : Countable (R13Mass.OrdinaryCuspMaassIndex (r * s)) := by
    apply Set.countable_univ_iff.mp
    apply (Set.countable_iUnion (fun n : ℕ => (R13Mass.bounded_ordinary D.B D.hB n).countable)).mono
    intro i _
    obtain ⟨n, hn⟩ := exists_nat_gt |R13Mass.ordParam i|
    exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
  have hsum : HasSum F (∫ w in S, ((R13Mass.cuspMassSubmodule (r * s)).starProjection (hG.toLp G)) w ∂R13Mass.cuspDomainMeasure (r * s)) :=
    D.projected_sum hG hS
  have ho : Summable (fun i : R13Mass.OrdinaryCuspMaassIndex (r * s) => F i.val) :=
    hsum.summable.comp_injective Subtype.val_injective
  have he : Summable (fun i : R13Mass.ExcIndex (r * s) => F i.val) := Summable.of_finite
  exact (congrArg₂ (· + ·) (R13Mass.integral_count_top ho) (R13Mass.integral_count_top he)).trans
    ((R13Mass.cuspMaassIndex_hasSum_ordinary_add_exceptional D.B D.hB F ho.norm).unique hsum)

/-! ### 4. Frame continuity/invariance & `WeakChannel` for ALL `N ≥ 1` (no `Odd N`) -/

private theorem frame_wave_continuous {N : ℕ} [NeZero N] [Fintype (R14.Cusps.Label N)]
    (B : R14.Cusps.Frame N) (i : R14.Cusps.Label N) {t : ℝ} (ht : 0 < t) :
    Continuous (B.wave i t) := by
  have hp := B.wave_pair i i
  rw [ite_eq_left rfl] at hp
  obtain ⟨_, _, _, hbox⟩ := hp
  obtain ⟨P, _, _⟩ := hbox t t ht
  exact (P.ambient t ⟨le_rfl, le_rfl⟩).mode.continuous

private theorem frame_wave_invariant {N : ℕ} [NeZero N] [Fintype (R14.Cusps.Label N)]
    (B : R14.Cusps.Frame N) (i : R14.Cusps.Label N) {t : ℝ} (ht : 0 < t)
    (g : Gamma0Perm N) (z : ℍ) : B.wave i t (g • z) = B.wave i t z := by
  have hp := B.wave_pair i i
  rw [ite_eq_left rfl] at hp
  obtain ⟨_, _, _, hbox⟩ := hp
  obtain ⟨P, _, _⟩ := hbox t t ht
  exact (P.ambient t ⟨le_rfl, le_rfl⟩).invariant g z

private theorem frame_wave_atLevel {N : ℕ} [NeZero N] [Fintype (R14.Cusps.Label N)]
    (B : R14.Cusps.Frame N) (i : R14.Cusps.Label N) {t : ℝ} (ht : 0 < t) :
    atLevel N (B.wave i t) := by
  intro γ hγ z
  have h := frame_wave_invariant B i ht (gamma0PermHom N ⟨γ, hγ⟩) z
  change B.wave i t (modularPerm γ • z) = B.wave i t z at h
  rwa [modularPerm_smul, ModularGroup.sl_moeb] at h

private theorem frame_weak_channel {N : ℕ} [NeZero N] [Fintype (R14.Cusps.Label N)]
    (B : R14.Cusps.Frame N) : R14Mellin.WeakChannel N B.wave :=
  ⟨B.wave_meas, fun i _ ht => frame_wave_continuous B i ht,
    fun i _ ht g z => frame_wave_invariant B i ht g z,
    fun A => ⟨_, _, _, _, B.weak_diag A, B.scatt_incoming A, fun i _ ht _ hy => B.wave_mean i A ht hy⟩⟩

/-! ### 5. Channel-bound helpers (reused for `ScsAnyRes`) -/

private theorem any_integral_maassBand {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ι : Type*} [Fintype ι] (e : ι → Ω) (g : Ω → ℝ) :
    (∫ i, g i ∂maassBand e) = ∑ i : ι, g (e i) := by
  rw [maassBand, integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac]

private theorem any_integrable_maassBand {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ι : Type*} [Fintype ι] (e : ι → Ω) (g : Ω → ℝ) :
    Integrable g (maassBand e) :=
  integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (by simp)

private theorem any_integral_holBand {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)] (e : ∀ k, ι k → Ω) (j : ℕ) (g : Ω → ℝ) :
    (∫ i, g i ∂holBand e j) = ∑ k ∈ weightSet j, ∑ i : ι k, g (e k i) := by
  rw [holBand, integral_finsetSum_measure (fun _ _ =>
    integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (by simp))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac]

private theorem any_integrable_holBand {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)] (e : ∀ k, ι k → Ω) (j : ℕ) (g : Ω → ℝ) :
    Integrable g (holBand e j) :=
  integrable_finsetSum_measure.mpr fun _ _ =>
    integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (by simp)

private theorem any_hol_bound {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {N : ℕ} [NeZero N] {ε : ℤ} {p : R8Spectrum Ω} {B : Ω → ℕ → ℂ}
    (d : p.Expansion N ε B) (j : ℕ) {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    let _ := p.fH
    Integrable (fun i => ‖packet B S c 0 i‖ ^ 2) (holBand p.hol j) ∧
    (∫ i, ‖packet B S c 0 i‖ ^ 2 ∂holBand p.hol j) ≤
      ∑ k ∈ weightSet j, R15Spec.holCost N k S (fun n => conj (c n)) := by
  letI : ∀ k, Fintype (p.H k) := p.fH
  refine ⟨any_integrable_holBand p.hol j _, ?_⟩
  rw [any_integral_holBand]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨hl, _⟩ := Finset.mem_Ico.mp hk
  have hp : 0 < (2 : ℕ) ^ (2 * j) := by positivity
  have hk' : 2 ≤ k := by omega
  have heq : (∑ i : p.H k, ‖packet B S c 0 (p.hol k i)‖ ^ 2) =
      amplitudeSq (fun i => holCoeff (d.F k i)) S c := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [packet, pow_zero, one_mul, amplitude, d.holTable k hk']
  rw [heq]
  exact R15Spec.hol_weight hk' (d.F k) (d.holOrtho k hk') hS c

private theorem any_reg_bound {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {N : ℕ} [NeZero N] {ε : ℤ} {p : R8Spectrum Ω} {B : Ω → ℕ → ℂ}
    (d : p.Expansion N ε B) (w : R7Synthesis N (-ε) p.ν p.u B)
    (j : ℕ) {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    let _ := p.shellFintype
    Integrable (fun i => ‖packet B S c 0 i‖ ^ 2) (maassBand (fun i : p.shell j => p.ord i) + p.μc j) ∧
    (∫ i, ‖packet B S c 0 i‖ ^ 2 ∂(maassBand (fun i : p.shell j => p.ord i) + p.μc j)) ≤
      R15Spec.ordinaryCost N ε (2 ^ (2 * j)) S (fun n => conj (c n)) +
      R15Spec.ordinaryCost N (-ε) (2 ^ (2 * j)) S c := by
  letI : ∀ l, Fintype (p.shell l) := p.shellFintype
  have hT : 1 ≤ (2 : ℕ) ^ (2 * j) := one_le_pow₀ (by norm_num)
  have hord_int : Integrable (fun i => ‖packet B S c 0 i‖ ^ 2) (maassBand (fun i : p.shell j => p.ord i)) :=
    any_integrable_maassBand _ _
  have hord_le : (∫ i, ‖packet B S c 0 i‖ ^ 2 ∂maassBand (fun i : p.shell j => p.ord i)) ≤
      R15Spec.ordinaryCost N ε (2 ^ (2 * j)) S (fun n => conj (c n)) := by
    rw [any_integral_maassBand]
    have heq : (∑ i : p.shell j, ‖packet B S c 0 (p.ord i)‖ ^ 2) =
        amplitudeSq (fun i : p.shell j => B (p.ord i)) S c := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [packet, pow_zero, one_mul, amplitude]
    rw [heq]
    exact R15Spec.ordinary_band (d.ordOrtho _) (fun i => d.ordTable i) hT
      (fun i => by simpa using p.ord_range j i) hS c
  have ht : ∀ᵐ i ∂p.μc j, |p.u i| ≤ 4 * ((2 ^ (2 * j) : ℕ) : ℝ) := by
    simpa [R8Spectrum.μc] using r7_wave_cut_upper p.ν p.mu j
  have hc := R15Spec.continuous_band w (r7_wave_cut_le p.ν p.u j) hT ht hS c
  have hcont_int : Integrable (fun i => ‖packet B S c 0 i‖ ^ 2) (p.μc j) :=
    (memLp_two_iff_integrable_sq_norm hc.1.aestronglyMeasurable).mp hc.1
  refine ⟨hord_int.add_measure hcont_int, ?_⟩
  rw [integral_add_measure hord_int hcont_int]
  exact add_le_add hord_le hc.2

private theorem any_reg_test {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {N : ℕ} [NeZero N] {ε : ℤ} {p : R8Spectrum Ω} {B : Ω → ℕ → ℂ}
    (d : p.Expansion N ε B) (w : R7Synthesis N (-ε) p.ν p.u B)
    (j : ℕ) {F : ℝ → ℂ} {x₀ y₀ : ℝ} (hF : Continuous F) (hx₀ : 0 < x₀)
    (hsupp : ∀ v ∉ Set.Icc x₀ y₀, F v = 0)
    {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    let _ := p.shellFintype
    Integrable (fun i => ‖packet B S c 0 i * R15Spec.transform F (ordinaryK (p.u i))‖ ^ 2)
      (maassBand (fun i : p.shell j => p.ord i) + p.μc j) ∧
    (∫ i, ‖packet B S c 0 i * R15Spec.transform F (ordinaryK (p.u i))‖ ^ 2
        ∂(maassBand (fun i : p.shell j => p.ord i) + p.μc j)) ≤
      R15Spec.cost N ε F S (fun n => conj (c n)) + R15Spec.cost N (-ε) F S c := by
  letI : ∀ l, Fintype (p.shell l) := p.shellFintype
  have hord_int := any_integrable_maassBand (fun i : p.shell j => p.ord i)
    (fun i => ‖packet B S c 0 i * R15Spec.transform F (ordinaryK (p.u i))‖ ^ 2)
  have hord_le : (∫ i, ‖packet B S c 0 i * R15Spec.transform F (ordinaryK (p.u i))‖ ^ 2
        ∂maassBand (fun i : p.shell j => p.ord i)) ≤ R15Spec.cost N ε F S (fun n => conj (c n)) := by
    rw [any_integral_maassBand]
    have heq : (∑ i : p.shell j, ‖packet B S c 0 (p.ord i) * R15Spec.transform F (ordinaryK (p.u (p.ord i)))‖ ^ 2) =
        ∑ i : p.shell j, ‖amplitude (fun k : p.shell j => B (p.ord k)) S c i *
          R15Spec.transform F (ordinaryK (p.u (p.ord i)))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [packet, pow_zero, one_mul, amplitude]
    rw [heq]
    exact R15Spec.maass_packet (d.ordOrtho _) (fun i => d.ordTable i) hF hx₀ hsupp hS c
  have hct := R15Spec.continuous_test w hF hx₀ hsupp hS c
  have hcont_int : Integrable (fun i => ‖packet B S c 0 i * R15Spec.transform F (ordinaryK (p.u i))‖ ^ 2) (p.μc j) :=
    hct.1.mono_measure (r7_wave_cut_le p.ν p.u j)
  have hcont_le : (∫ i, ‖packet B S c 0 i * R15Spec.transform F (ordinaryK (p.u i))‖ ^ 2 ∂p.μc j) ≤
      R15Spec.cost N (-ε) F S c :=
    (MeasureTheory.integral_mono_measure (r7_wave_cut_le p.ν p.u j)
      (Eventually.of_forall fun _ => sq_nonneg _) hct.1).trans hct.2
  refine ⟨hord_int.add_measure hcont_int, ?_⟩
  rw [integral_add_measure hord_int hcont_int]
  exact add_le_add hord_le hcont_le

private theorem any_exc_bound {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {N : ℕ} [NeZero N] {ε : ℤ} {p : R8Spectrum Ω} {B : Ω → ℕ → ℂ}
    (d : p.Expansion N ε B) (ha : ∀ i, p.a i ≤ 1 / 4)
    {Y : ℝ} (hY : 1 ≤ Y) {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    let _ := p.fE
    Integrable (fun i => Y ^ (2 * p.a i) * ‖packet B S c 0 i‖ ^ 2) (maassBand p.exc) ∧
    (∫ i, Y ^ (2 * p.a i) * ‖packet B S c 0 i‖ ^ 2 ∂maassBand p.exc) ≤
      weightedExceptionalCost N ε Y S (fun n => conj (c n)) := by
  letI : Fintype p.E := p.fE
  refine ⟨any_integrable_maassBand _ _, ?_⟩
  rw [any_integral_maassBand]
  have heq : (∑ i : p.E, Y ^ (2 * p.a (p.exc i)) * ‖packet B S c 0 (p.exc i)‖ ^ 2) =
      ∑ i : p.E, Y ^ (2 * p.a (p.exc i)) * ‖amplitude (fun e => B (p.exc e)) S c i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [packet, pow_zero, one_mul, amplitude]
  rw [heq]
  exact exceptional_weighted_le_cost d.excOrtho d.excTable (p.exc_rangeQuarter ha) hY hS c

private theorem any_hol_kernel {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : R8Spectrum Ω) (ε : ℤ) (l : ℕ) :
    let _ := p.fH
    ∀ᵐ i ∂holBand p.hol l,
      p.a i = 0 ∧
        if ε = 1 then ∃ k ∈ weightSet l, ∀ x, p.K ε i x = r7HolKernel k x
        else ∀ x, p.K ε i x = 0 := by
  letI : ∀ k, Fintype (p.H k) := p.fH
  unfold holBand
  refine ae_finsetSum_measure_iff.mpr fun k hk => ae_finsetSum_measure_iff.mpr fun i _ => ?_
  rw [ae_dirac_eq]; refine Filter.eventually_pure.mpr ?_
  obtain ⟨hl_k, _⟩ := Finset.mem_Ico.mp hk
  have hp : 0 < (2 : ℕ) ^ (2 * l) := by positivity
  have hk2 : 2 ≤ k := by omega
  obtain ⟨hw, ha0⟩ := p.holData k hk2 i
  refine ⟨ha0, ?_⟩
  split_ifs with hε1
  · refine ⟨k, hk, fun x => ?_⟩
    unfold R8Spectrum.K; rw [hw, ite_eq_right (by omega : k ≠ 0), ite_eq_left hε1]
  · intro x; unfold R8Spectrum.K; rw [hw, ite_eq_right (by omega : k ≠ 0), ite_eq_right hε1]

private theorem any_reg_kernel {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : R8Spectrum Ω) (ε : ℤ) (l : ℕ) :
    let _ := p.shellFintype
    ∀ᵐ i ∂(maassBand (fun i : p.shell l => p.ord i) + p.μc l),
      p.a i = 0 ∧
        ((l = 0 ∨ (2 : ℝ) ^ (2 * l) ≤ 4 * |p.u i|) ∧ |p.u i| ≤ 4 * (2 : ℝ) ^ (2 * l)) ∧
        ∀ x, p.K ε i x =
          r7WaveKernel (if ε = 1 then r7BesselJ (p.u i : ℂ) else r7BesselK (p.u i : ℂ)) x := by
  letI : ∀ j, Fintype (p.shell j) := p.shellFintype
  refine ae_add_measure_iff.mpr ⟨?_, ?_⟩
  · unfold maassBand
    refine ae_finsetSum_measure_iff.mpr fun i _ => ?_
    rw [ae_dirac_eq]; refine Filter.eventually_pure.mpr ?_
    obtain ⟨hw, ha0⟩ := p.ordData i
    refine ⟨ha0, r7_window_band i.property, fun x => ?_⟩
    unfold R8Spectrum.K R8Spectrum.order
    rw [hw, ite_eq_left rfl, ha0, Complex.ofReal_zero, zero_mul, add_zero]
  · have hwd := ae_mono (r7_wave_cut_le p.ν p.u l) p.waveData
    have hbd := r7_wave_cut_band p.ν p.mu l
    filter_upwards [hwd, hbd] with i hi hbi
    refine ⟨hi.2, hbi, fun x => ?_⟩
    unfold R8Spectrum.K R8Spectrum.order
    rw [hi.1, ite_eq_left rfl, hi.2, Complex.ofReal_zero, zero_mul, add_zero]

private theorem any_exc_kernel {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : R8Spectrum Ω) (ε : ℤ) (haQ : ∀ i, p.a i ≤ 1 / 4) :
    let _ := p.fE
    ∀ᵐ i ∂maassBand p.exc,
      0 ≤ p.a i ∧ p.a i ≤ 1 / 4 ∧
        ∀ x, p.K ε i x =
          r7WaveKernel (if ε = 1 then r7BesselJ ((p.a i : ℂ) * I) else r7BesselK ((p.a i : ℂ) * I)) x := by
  letI : Fintype p.E := p.fE
  unfold maassBand
  refine ae_finsetSum_measure_iff.mpr fun i _ => ?_
  rw [ae_dirac_eq]; refine Filter.eventually_pure.mpr ?_
  obtain ⟨hw, hu, ha0⟩ := p.excData i
  refine ⟨ha0, haQ _, fun x => ?_⟩
  unfold R8Spectrum.K R8Spectrum.order
  rw [hw, ite_eq_left rfl, hu, Complex.ofReal_zero, zero_add]

/-! ### 6. Generalized `CommonTrace → Formula` without `R8Spectrum.Joint` -/

set_option maxHeartbeats 1200000 in
private theorem any_commonTrace_formulaQuarter {Ω : Type} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {p : R8Spectrum Ω} {r s : ℕ} [NeZero (r * s)]
    {ε εL εR : ℤ} {B B' : Ω → ℕ → ℂ} {hr : 0 < r} {hs : 0 < s} {hrs : r.Coprime s}
    (he : |ε| = 1) (ha : ∀ i, p.a i ≤ 1 / 4)
    (dL : p.Expansion (r * s) 1 B) (dR : p.Expansion (r * s) ε B')
    (wL : R7Synthesis (r * s) εL p.ν p.u B) (wR : R7Synthesis (r * s) εR p.ν p.u B')
    (q : R9Plane p.ν)
    (hpet : ε = 1 → R9Petersson dL dR hs hrs)
    (h : p.CommonTrace B B' hr hs hrs ε) :
    p.Formula r s ε B B' := by
  letI : ∀ k, Fintype (p.H k) := p.fH
  letI : Fintype p.E := p.fE
  have hD : ε ≠ 0 := by intro h0; simp [h0] at he
  have hex (i : p.E) : p.a (p.exc i) < 1 / 2 := (ha _).trans_lt (by norm_num)
  intro X hx φ hd hφ m n hm hn
  rw [← r8_matrix_geom,
    ← p.series_eqQuarter ha dL dR one_ne_zero hD wL wR ε hx hd hφ hm hn (r8_transform_log hx hφ)]
  obtain ⟨g, a, b, hg, h0, hab, hg₀, heq⟩ := (r8_test_log hx hd hφ).inverse
  have hP : IsKuzRadial (kuzRadialTestInverse g hg h0 hg₀ : ℂ → ℂ) := by
    unfold kuzRadialTestInverse
    rw [SchwartzMap.fourierInv_coe]
    exact (isKuzRadial_frequency _ _ _ _).fourierInv
  have hat : p.R11Abs B B' (kuzRadialTestInverse g hg h0 hg₀) ε m n := by
    have ht (K : ℝ → ℂ) : (∫ x in Icc a b, g x * K x) = r7SpectralIntegral X φ K := by
      rw [← r9_profile_transform h0 hg₀,
        ← r9_transform_agree (Φ := fun x => φ (Real.log (x / X))) heq, r8_transform_log hx hφ]
    obtain ⟨_, hh, hi⟩ := p.series_absoluteQuarter ha dL dR one_ne_zero hD wL wR ε hx hd hφ hm hn
      (T := fun K => ∫ x in Icc a b, g x * K x) ht
    have ho (i : Ω) := r10_product r10_positive ε B B' hg h0 hab hg₀ hm hn (p.u i : ℂ)
      (by simp) i (Real.cosh_pos (Real.pi * p.u i))
    exact ⟨hh.congr fun i => congrArg norm (ho (p.ord i)).symm,
      hi.congr (Eventually.of_forall fun i => (ho i).symm)⟩
  have hw := h.integrate he hex q hP hm hn hat
  rw [r10_series r10_positive ε B B' hg h0 hab hg₀ hm hn hex,
    (r10_orbital_sum hs hrs hr ε hm hn hg h0 hab hg₀).2, r10_center hg h0 hg₀] at hw
  rw [r9_geom_agree heq hr ε hm hn, r9_transform_agree heq]
  rw [← show r8Transform (r9Profile g) = _ from funext (r9_profile_transform h0 hg₀)] at hw
  unfold series
  rw [add_assoc, add_assoc, ← add_assoc (∑' i : p.I, _)]
  change _ = _ + p.waveSeries B B' (r8Transform (r9Profile g)) ε m n
  rw [hw]
  by_cases hp : ε = 1
  · simp only [hp, ite_true]
    have hh := r9_hol_disk dL dR hs hrs hr (hpet hp) hm hn h0 hab hg.continuous hg₀
    unfold r9Profile; rw [hh]; ring
  · simp [hp]

/-! ### 7. Direct assembly for ANY coprime `r, s > 0` -/

private inductive AnyLabel (N : ℕ) (I E : Type) where
  | hol (k : ℕ) (i : R12Ortho.H N k)
  | ord (i : I)
  | exc (i : E)

set_option maxHeartbeats 2400000 in
private theorem build_any_res {A : ℝ} (haB : R7BesselEstimate A)
    {r s : ℕ} (hr_pos : 0 < r) (hs_pos : 0 < s) (hc : r.Coprime s)
    {ε : ℤ} (he : |ε| = 1) [NeZero (r * s)] :
    IsEmpty (R13Mass.ExcIndex (r * s)) → ∃ P : ScsAnyRes r s ε A, P.μ_exc 0 = 0 := by
  classical
  have hD : ε ≠ 0 := by intro h0; simp [h0] at he
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr_pos.ne'
  obtain ⟨d, b₀, hb₀⟩ := (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc) : IsCoprime (r : ℤ) (s : ℤ))
  let b : ℤ := -b₀
  have hw : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1 := by dsimp only [b]; linear_combination hb₀
  let W_gl : GL (Fin 2) ℝ := dyadicAtkinLehnerGL hr' hw
  -- 1. Eisenstein continuous frame on `Γ₀(r * s)` (no `Odd` hypothesis!)
  letI : Fintype (R9MS.Mouth (r * s)) := Fintype.ofFinite _
  letI : Fintype (R14.Cusps.Label (r * s)) := Fintype.ofEquiv _ (R14Flux.cusps (r * s))
  obtain ⟨Fr⟩ := R14.Cusps.exists_frame (N := r * s)
  let C := R14.Cusps.Label (r * s)
  have hC_ne : Nonempty C := ⟨R13Mass.gamma0CuspAt (r * s) 1⟩
  choose! A_raw A'_raw hraw using fun (i : C) (t : ℝ) (ht : 0 < t) =>
    R14.raw_pair (R14.Cusps.weight_inv (Fr.f i)) (R14.Cusps.weight_even _) hr' hw (Fr.amp i) (t := t) ht
  have hphys : ∀ c e : C, PhysicalPair (r * s) (Fr.wave c) (Fr.wave e) (if c = e then 1 else 0) := fun c e => by
    have hp := Fr.wave_pair c e
    split_ifs at hp ⊢ <;> first | exact hp | contradiction
  -- 2. Discrete Maass eigenbasis (real + W-eigenbasis, no `T_2`!)
  obtain ⟨Disc⟩ := anyDiscrete_nonempty (r := r) (s := s) hr' hw
  let I₀ := R13Mass.OrdinaryCuspMaassIndex (r * s)
  let E := R13Mass.ExcIndex (r * s)
  let _ : Fintype E := by
    let _ := R13Mass.cuspMaassIndex_finite_exceptional Disc.B Disc.hB
    exact Fintype.ofFinite _
  let u_ord : I₀ → ℝ := R13Mass.ordParam
  let a_exc : E → ℝ := Disc.excParam
  let f_ord : I₀ → ℍ → ℂ := fun i => Disc.fn i.val
  let g_exc : E → ℍ → ℂ := fun i => Disc.fn i.val
  have hordGram : R8MaassGram (r * s) f_ord := Disc.gram_sub _ Subtype.val_injective
  have hexcGram : R8MaassGram (r * s) g_exc := Disc.gram_sub _ Subtype.val_injective
  have hordReal : ∀ i : I₀, ∀ z, conj (f_ord i z) = f_ord i z := fun i => (Disc.joint i.val).1
  have hexcReal : ∀ i : E, ∀ z, conj (g_exc i z) = g_exc i z := fun i => (Disc.joint i.val).1
  let δ_ord : I₀ → ℂ := fun i => (Disc.joint i.val).2.choose
  let δ_exc : E → ℂ := fun i => (Disc.joint i.val).2.choose
  have hδ_ord_unit : ∀ i, ‖δ_ord i‖ = 1 := fun i => (Disc.joint i.val).2.choose_spec.1
  have hδ_exc_unit : ∀ i, ‖δ_exc i‖ = 1 := fun i => (Disc.joint i.val).2.choose_spec.1
  have hordAtkin : ∀ i z, f_ord i (W_gl • z) = δ_ord i * f_ord i z :=
    fun i => (Disc.joint i.val).2.choose_spec.2
  have hexcAtkin : ∀ i z, g_exc i (W_gl • z) = δ_exc i * g_exc i z :=
    fun i => (Disc.joint i.val).2.choose_spec.2
  have hordTab_ex : ∀ i : I₀, ∃ o, whittakerTable (f_ord i) 1 o (ordinaryK (u_ord i)) :=
    fun i => (Disc.rep i.val).ordinary_table (R13Mass.ordParam_eq i)
  have hexcTab_ex : ∀ i : E, ∃ x, whittakerTable (g_exc i) 1 x (exceptionalK (a_exc i)) :=
    fun i => (Disc.rep i.val).exceptional_table (Disc.excParam_bounds i).1 (Disc.excParam_bounds i).2 (Disc.excParam_eq i)
  let o_ord : I₀ → ℕ → ℂ := fun i => (hordTab_ex i).choose
  let x_exc : E → ℕ → ℂ := fun i => (hexcTab_ex i).choose
  have hordTab : ∀ i, whittakerTable (f_ord i) 1 (o_ord i) (ordinaryK (u_ord i)) :=
    fun i => (hordTab_ex i).choose_spec
  have hexcTab : ∀ i, whittakerTable (g_exc i) 1 (x_exc i) (exceptionalK (a_exc i)) :=
    fun i => (hexcTab_ex i).choose_spec
  have hordLap : ∀ i : I₀, ContDiffOn ℝ 2 (f_ord i ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} ∧
      ∀ z, R13Mass.cuspPositiveLaplacianAt (f_ord i) z = (1 / 4 + (u_ord i : ℂ) ^ 2) * f_ord i z := fun i =>
    ⟨(Disc.rep i.val).contDiff_chart, fun z =>
      ((Disc.rep i.val).laplacian z).trans (congrArg (fun c : ℂ => c * Disc.fn i.val z) (R13Mass.ordParam_eq i))⟩
  have hexcLap : ∀ i : E, ContDiffOn ℝ 2 (g_exc i ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} ∧
      ∀ z, R13Mass.cuspPositiveLaplacianAt (g_exc i) z = (1 / 4 - (a_exc i : ℂ) ^ 2) * g_exc i z := fun i =>
    ⟨(Disc.rep i.val).contDiff_chart, fun z =>
      ((Disc.rep i.val).laplacian z).trans (congrArg (fun c : ℂ => c * Disc.fn i.val z) (Disc.excParam_eq i))⟩
  -- 3. Combined spectral space `Ω` & `R8Spectrum Ω`
  let L := AnyLabel (r * s) I₀ E
  let Ω := L ⊕ (C × Ioi (0 : ℝ))
  let _ : MeasurableSpace L := ⊤
  let _ : MeasurableSpace C := ⊤
  let _ : DiscreteMeasurableSpace L := ⟨fun _ => trivial⟩
  let _ : DiscreteMeasurableSpace C := ⟨fun _ => trivial⟩
  have mS_Ω : MeasurableSingletonClass Ω := ⟨by
    rintro (i | u)
    · simpa using (measurableSet_singleton i).inl_image (β := C × Ioi (0 : ℝ))
    · simpa using (measurableSet_singleton u).inr_image (α := L)⟩
  let e_ax : C → ℝ → Ω := fun c t => Sum.inr (c, ⟨R12Ortho.positive t, R12Ortho.positive_pos t⟩)
  have he_pos : ∀ (c : C) {t : ℝ} (ht : 0 < t), e_ax c t = Sum.inr (c, ⟨t, ht⟩) :=
    fun c {t} ht => by simp [e_ax, R12Ortho.positive_eq ht]
  have he_meas : ∀ c : C, Measurable (e_ax c) := fun c =>
    measurable_inr.comp (measurable_const.prodMk (R12Ortho.meas_positive.subtype_mk (h := R12Ortho.positive_pos)))
  have he_emb : ∀ c : C, MeasurableEmbedding (fun t : Ioi (0 : ℝ) => e_ax c t) := fun c => by
    rw [show (fun t : Ioi (0 : ℝ) => e_ax c t) = fun t => Sum.inr (c, t) by
      funext t; exact he_pos c t.property]
    exact MeasurableEmbedding.comp
      ⟨Sum.inr_injective, measurable_inr, fun _ hs => hs.inr_image⟩
      (measurableEmbedding_prodMk_left c)
  let ν : Measure Ω := Measure.sum fun c : C => (volume.restrict (Ioi (0 : ℝ))).map (e_ax c)
  let q_pl : R9Plane ν :=
    { C := C, finite := inferInstance, nonempty := hC_ne, e := e_ax,
      measAxis := he_meas, emb := he_emb,
      sep := fun c d t u _ _ h => congrArg Prod.fst (Sum.inr.inj h), push := rfl }
  have hwave_mem : ∀ (c : C) (t : Ioi (0 : ℝ)), Sum.inr (c, t) ∈ q_pl.W :=
    fun c t => ⟨c, t, t.property, he_pos c t.property⟩
  have hdisc_not_mem : ∀ l : L, Sum.inl l ∉ q_pl.W := fun l h => by
    rcases h with ⟨c, t, _, h'⟩; cases h'
  let p : R8Spectrum Ω :=
    { H := R12Ortho.H (r * s), fH := fun _ => inferInstance, I := I₀, E := E, fE := inferInstance,
      hol := fun k i => Sum.inl (.hol k i),
      ord := fun i => Sum.inl (.ord i),
      exc := fun i => Sum.inl (.exc i),
      u := Sum.elim (fun | .ord i => u_ord i | _ => 0) (fun z => z.2),
      a := Sum.elim (fun | .exc i => a_exc i | _ => 0) (fun _ => 0),
      w := Sum.elim (fun | .hol k _ => k | _ => 0) (fun _ => 0),
      ν := ν,
      mu := Measurable.of_discrete.sumElim measurable_snd.subtype_coe,
      ma := Measurable.of_discrete.sumElim measurable_const,
      mw := Measurable.of_discrete.sumElim measurable_const,
      discrete := R13Mass.bounded_ordinary Disc.B Disc.hB,
      holData := fun _ _ _ => ⟨rfl, rfl⟩,
      ordData := fun _ => ⟨rfl, rfl⟩,
      excData := fun i => ⟨rfl, rfl, (Disc.excParam_bounds i).1.le⟩,
      waveData := by filter_upwards [q_pl.full] with z hz; obtain ⟨c, t, _, rfl⟩ := hz; exact ⟨rfl, rfl⟩ }
  have haQ : ∀ i : Ω, p.a i ≤ 1 / 4 := by
    rintro (l | z)
    · cases l with
      | exc i => exact Disc.exc_quarter i
      | _ => norm_num [p]
    · norm_num [p]
  -- 4. Coefficients `B`, `B'` and Expansions `dL`, `dR`
  let holForm (k : ℕ) (i : R12Ortho.H (r * s) k) : PeterssonCuspSpace (r * s) k :=
    (anyHolBasis hr' hw k).F i.val
  let holδ (k : ℕ) (i : R12Ortho.H (r * s) k) : ℂ :=
    (anyHolBasis hr' hw k).δ i.val
  let B : Ω → ℕ → ℂ := Sum.elim (fun
    | .hol k i => holCoeff (holForm k i)
    | .ord i => o_ord i
    | .exc i => x_exc i)
    (fun z => r8Unbar (R12Ortho.atNonzero (A_raw z.1 z.2)) 1 z.2)
  let B' : Ω → ℕ → ℂ := Sum.elim (fun
    | .hol k i => fun n => holδ k i * holCoeff (holForm k i) n
    | .ord i => fun n => δ_ord i * r8Signed ε (o_ord i) n
    | .exc i => fun n => δ_exc i * r8Signed ε (x_exc i) n)
    (fun z => r8Unbar (R12Ortho.atNonzero (A'_raw z.1 z.2)) ε z.2)
  have hholGram : ∀ k, 2 ≤ k → R8Gram (r * s) k (fun i : R12Ortho.H (r * s) k => (holForm k i : ℍ → ℂ)) :=
    fun k _ => (anyHolBasis hr' hw k).gram.comp Subtype.val_injective
  let dL : p.Expansion (r * s) 1 B :=
    { F := holForm, f := f_ord, g := g_exc,
      holOrtho := fun k hk => (hholGram k hk).orthogonal,
      ordOrtho := fun S _ => hordGram.subfamily S,
      excOrtho := hexcGram.family,
      holTable := fun _ _ _ => rfl, ordTable := hordTab, excTable := hexcTab }
  let dR : p.Expansion (r * s) ε B' :=
    { F := fun k i => holδ k i • holForm k i,
      f := fun i z => δ_ord i * f_ord i z,
      g := fun i z => δ_exc i * g_exc i z,
      holOrtho := fun k hk => r8_hol_unit (dL.holOrtho k hk) (fun i => (anyHolBasis hr' hw k).unit i.val),
      ordOrtho := fun S _ => r8_maass_unit (dL.ordOrtho S) (fun i => hδ_ord_unit i),
      excOrtho := r8_maass_unit dL.excOrtho (fun i => hδ_exc_unit i),
      holTable := fun k _ i => by change (fun n => holδ k i * holCoeff (holForm k i) n) = _; rw [r8_hol_coeff],
      ordTable := fun i => r8_whittaker_scale (δ_ord i) (r8_real_sign (hordReal i) (hordTab i) he),
      excTable := fun i => r8_whittaker_scale (δ_exc i) (r8_real_sign (hexcReal i) (hexcTab i) he) }
  have hordR : ∀ i, whittakerTable (fun z => f_ord i (W_gl • z)) ε (B' (p.ord i)) (ordinaryK (p.u (p.ord i))) :=
    fun i => by rw [funext (hordAtkin i)]; exact dR.ordTable i
  have hexcR : ∀ i, whittakerTable (fun z => g_exc i (W_gl • z)) ε (B' (p.exc i)) (exceptionalK (p.a (p.exc i))) :=
    fun i => by rw [funext (hexcAtkin i)]; exact dR.excTable i
  have hpet : R9Petersson dL dR hs_pos hc := fun m n hm hn j => by
    let k := 2 * j + 2
    have hk : 2 ≤ k := by omega
    have hspan : Submodule.span ℂ (Set.range (holForm k)) = ⊤ := by
      rw [show Set.range (holForm k) = Set.range (anyHolBasis hr' hw k).F by
        ext f; exact ⟨fun ⟨i, h⟩ => ⟨i.val, h⟩, fun ⟨i, h⟩ => ⟨⟨i, hk⟩, h⟩⟩]
      exact (anyHolBasis hr' hw k).span
    exact R10Petersson.poincare_trace hr' hw hs_pos hc j (holForm k) (fun i => holδ k i • holForm k i)
      (hholGram k hk) hspan (fun i => ((anyHolBasis hr' hw k).slash i.val).symm)
      (R10Petersson.poincare_input hr' hw hs_pos hc) m n hm hn
  -- 5. Continuous wave family, Plancherel `R8Cover.Gram`, and `R7Synthesis` `wL`, `wR`
  let F_w : Ω → ℍ → ℂ := Sum.elim (fun _ => 0) (fun z => Fr.wave z.1 z.2)
  let A_w : Ω → ℤ → ℂ := Sum.elim (fun _ => 0) (fun z => R12Ortho.atNonzero (A_raw z.1 z.2))
  let A'_w : Ω → ℤ → ℂ := Sum.elim (fun _ => 0) (fun z => R12Ortho.atNonzero (A'_raw z.1 z.2))
  have hF_fam : ∀ c : C, q_pl.family F_w c = Fr.wave c ∘ R12Ortho.positive := fun c => by
    funext t; change F_w (e_ax c t) = _; rfl
  have hpair_fam : ∀ c e : C, PhysicalPair (r * s) (q_pl.family F_w c) (q_pl.family F_w e) (if c = e then 1 else 0) :=
    fun c e => by rw [hF_fam, hF_fam]; exact R12Ortho.pair_positive (hphys c e)
  have hgreen_fam : ∀ c e : C, GreenPair (r * s) (q_pl.family F_w c) (q_pl.family F_w e) (if c = e then 1 else 0) :=
    fun c e => (hpair_fam c e).greenPair
  have hloc_fam : ∀ c : C, LocalFamily (q_pl.family F_w c) := fun c => (hgreen_fam c c).1
  have hF_off : ∀ i ∉ q_pl.W, F_w i = 0 ∧ A_w i = 0 ∧ A'_w i = 0 := by
    rintro (l | ⟨c, t⟩) hn
    · exact ⟨rfl, rfl, rfl⟩
    · exact False.elim (hn (hwave_mem c t))
  have hF_joint : Measurable (Function.uncurry F_w) := q_pl.joint hloc_fam (fun i hi => (hF_off i hi).1)
  have hF_cont : ∀ i : Ω, Continuous (F_w i) := by
    rintro (l | ⟨c, t⟩)
    · exact continuous_const
    · exact frame_wave_continuous Fr c t.property
  have hF_inv : ∀ i : Ω, atLevel (r * s) (F_w i) := by
    rintro (l | ⟨c, t⟩)
    · exact fun _ _ _ => rfl
    · exact frame_wave_atLevel Fr c t.property
  have hF_inv_perm : ∀ i : Ω, ∀ γ : Gamma0Perm (r * s), ∀ w, F_w i (γ • w) = F_w i w := fun i γ w => by
    obtain ⟨a, rfl⟩ := gamma0PermHom_surjective _ γ
    exact hF_inv i a.val a.property w
  have hF_modes : ∀ i : Ω, rawExpansion (F_w i) (A_w i) (p.u i) := by
    rintro (l | ⟨c, t⟩)
    · simp [rawExpansion, Petersson.horizontal, F_w, A_w]
    · exact R12Ortho.nonzero_expansion (hraw c t.val t.property).1
  have hF_right : ∀ i : Ω, rawExpansion (fun z => F_w i (W_gl • z)) (A'_w i) (p.u i) := by
    rintro (l | ⟨c, t⟩)
    · simp [rawExpansion, Petersson.horizontal, F_w, A'_w]
    · exact R12Ortho.nonzero_expansion (hraw c t.val t.property).2
  have hnormL : ∀ n : ℕ, (fun i => channelCoeff A_w 1 p.u i n) =ᵐ[p.ν] fun i => conj (B i n) := fun n => by
    filter_upwards [q_pl.full] with i hi
    obtain ⟨c, t, ht, rfl⟩ := hi
    change channelCoeff A_w 1 p.u (e_ax c t) n = conj (B (e_ax c t) n)
    rw [he_pos c ht]; dsimp only [channelCoeff, B, A_w, p, r8Unbar, Sum.elim_inr]
    rw [map_div₀, Complex.conj_ofReal]
  have hnormR : ∀ n : ℕ, (fun i => channelCoeff A'_w ε p.u i n) =ᵐ[p.ν] fun i => conj (B' i n) := fun n => by
    filter_upwards [q_pl.full] with i hi
    obtain ⟨c, t, ht, rfl⟩ := hi
    change channelCoeff A'_w ε p.u (e_ax c t) n = conj (B' (e_ax c t) n)
    rw [he_pos c ht]; dsimp only [channelCoeff, B', A'_w, p, r8Unbar, Sum.elim_inr]
    rw [map_div₀, Complex.conj_ofReal]
  have hGram_w : q_pl.blocks.Gram (r * s) F_w := by
    have diag (c : C) : R9CorePair (r * s) (q_pl.family F_w c) (q_pl.family F_w c) 1 := by
      convert (hgreen_fam c c).corePair using 1; simp
    exact q_pl.atlas.gram hF_joint fun c d S T u v hu hS hT hs ht => by
      change (∫ z : ℍ, (∫ y in T, q_pl.family F_w d y z) *
          conj (∫ x in S, q_pl.family F_w c x z) ∂levelMeasure (r * s)) = _
      rw [r9_core_gram (diag c) (diag d) (hgreen_fam c d).corePair hu hS hT hs ht]
      congr 1
      by_cases hcd : c = d
      · rw [if_pos hcd]; exact if_pos hcd
      · rw [if_neg hcd]; exact if_neg hcd
  obtain ⟨J_w, hJ_w⟩ := hGram_w.isometry hF_joint
  have he1 : |(1 : ℤ)| = 1 := by norm_num
  let sampL : R8Sampling (r * s) 1 p.ν p.u (fun i n => conj (B i n)) :=
    { J := J_w, A := A_w, sign := he1,
      meas := fun n hn => (R8Sampling.measurable_coeff he1 p.mu hF_joint hF_modes n hn).aestronglyMeasurable,
      norm := fun n _ => hnormL n, F := F_w, joint := hF_joint, cont := hF_cont,
      inv := hF_inv, modes := hF_modes, block := q_pl.blocks.D, cover := q_pl.blocks.cover,
      measurable := q_pl.blocks.meas, finite := q_pl.blocks.fin,
      bounded := q_pl.bounded hloc_fam,
      packet := fun j S hs hm _ => hJ_w ⟨S, j, hs, hm⟩ }
  let sampR : R8Sampling (r * s) ε p.ν p.u (fun i n => conj (B' i n)) :=
    sampL.atkin hr' hw he p.mu hF_right (fun n _ => hnormR n)
  have wL : R7Synthesis (r * s) (-1) p.ν p.u B := by
    have l := sampL.flip.synthesis
    rwa [show (fun i n => conj (conj (B i n))) = B by funext i n; simp] at l
  have wR : R7Synthesis (r * s) (-ε) p.ν p.u B' := by
    have l := sampR.flip.synthesis
    rwa [show (fun i n => conj (conj (B' i n))) = B' by funext i n; simp] at l
  -- 6. Adjoint, Bessel, Orthogonality, WeakChannel → Completeness (`R13.Resolution`)
  have hJ_adj : ∀ G : ℍ → ℂ, Measurable G → (∃ A₀ : ℝ, ∀ z, ‖G z‖ ≤ A₀) →
      ∀ P : Lp ℂ 2 (levelMeasure (r * s)), (P : ℍ → ℂ) =ᵐ[levelMeasure (r * s)] G →
      (J_w.toContinuousLinearMap.adjoint P : Ω → ℂ) =ᵐ[p.ν] fun i => R13.coeff (r * s) G (F_w i) :=
    fun G hG hb P hP => R13.coeff_adjoint q_pl.atlas (fun c => ⟨_, hpair_fam c c⟩) hF_joint J_w hJ_w hG hb P hP
  have hBess_cont : R13.Bessel (r * s) p.ν F_w := R13.bessel_adjoint J_w hJ_adj
  have hOrth : (∀ U, J_w U ∈ (R13Mass.cuspMassSubmodule (r * s))ᗮ) ∧ (∀ U, ⟪J_w U, R13.oneVec (r * s)⟫_ℂ = 0) := by
    have hax : ∀ c t, 0 < t → p.u (q_pl.e c t) = t := fun c t ht => by
      change p.u (e_ax c t) = t; rw [he_pos c ht]; rfl
    have hh := @R13.orth_cont_eigen Ω _ p.ν (r * s) _ F_w J_w hJ_adj q_pl
      (fun c => ⟨_, hpair_fam c c⟩) p.u hax p.mu
    exact ⟨fun U => R13.orth_cusp_of_eigen (fun hf hfe _ hQ => hh hf hfe hQ U),
      fun U => hh measurable_const (R13.common_one (r * s)) (R13.oneVec_ae (r * s)) U⟩
  have hWaveAxis : ∀ (G : ℍ → ℂ), Measurable G → (∃ A₀ : ℝ, ∀ z, ‖G z‖ ≤ A₀) →
      (∫ i, R13.coeff (r * s) G (F_w i) * conj (R13.coeff (r * s) G (F_w i)) ∂p.ν) =
        ∑ c : C, ∫ t in Ioi (0 : ℝ), R13.coeff (r * s) G (Fr.wave c t) * conj (R13.coeff (r * s) G (Fr.wave c t)) := by
    intro G hG ⟨A₀, hA₀⟩
    have hm := R13.coeff_measurable (r * s) hF_joint hG
    have hi := (hBess_cont G hG |A₀| (abs_nonneg _) (fun z => (hA₀ z).trans (le_abs_self _))).1
    let Wf := fun i => R13.coeff (r * s) G (F_w i) * conj (R13.coeff (r * s) G (F_w i))
    have hWf : Integrable Wf p.ν := hi.mono' (hm.mul (Complex.continuous_conj.measurable.comp hm)).aestronglyMeasurable
      (Eventually.of_forall fun i => by simp [Wf, sq])
    let m : C → Measure Ω := fun c => (volume.restrict (Ioi (0 : ℝ))).map (e_ax c)
    refine (integral_sum_measure hWf).trans ?_
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc_int := hWf.mono_measure (Measure.le_sum m c)
    refine (integral_map (he_meas c).aemeasurable hc_int.aestronglyMeasurable).trans ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [he_pos c ht]; rfl
  have hTestEn : R13.TestEnergy (r * s) p.ν F_w := by
    have hwk := frame_weak_channel Fr
    intro A_sl V hV l u hl ht
    have hV' : R14Mellin.Test V := ⟨hV, l, u, hl, ht⟩
    have hwid := R14Mellin.width_pos (r * s) A_sl
    have hsc : R14Mellin.Test (fun y => V (y * R14Mellin.width (r * s) A_sl)) := by
      simpa only [div_inv_eq_mul] using hV'.rescale (inv_pos.mpr hwid)
    obtain ⟨R, hRR, hR⟩ := hwk.P_energy A_sl hsc
    rw [R14Mellin.P_rescale] at hR
    let G := R13Mass.incompleteEisensteinAtCusp (r * s) A_sl V
    have hGm : Measurable G := (R13Mass.continuous_incompleteEisensteinAtCusp (r * s) A_sl hV.continuous hl ht).measurable
    have hGb := R13.test_bounded (r * s) A_sl hV.continuous hl ht
    have hGlp := R13Mass.memLp_incompleteEisensteinAtCusp (r * s) A_sl hV.continuous hl ht
    have ha := hWaveAxis G hGm hGb
    exact R14Mellin.energy_eq J_w hJ_adj hOrth.2 hGm hGb hGlp R hRR (hR.trans (congrArg (_ + ·) ha.symm))
  have hRes : R13.Resolution (r * s) f_ord g_exc F_w p.ν := by
    have hp_cusp := R13.energy_cusp J_w hJ_adj hOrth.2 hTestEn
    intro G hG ⟨B₀, hB₀⟩ S hS
    let _ := r12_spec_level_finite (r * s)
    have hGlp : MemLp G 2 (levelMeasure (r * s)) :=
      MemLp.of_bound hG.aestronglyMeasurable B₀ (Eventually.of_forall hB₀)
    have h₀ := R13.integrate_split J_w hOrth.1 hOrth.2 hp_cusp hGlp S
    have h₁ := Disc.projected hGlp hS.measurableSet
    have h₂ := R13.contribution_cont_integral J_w hJ_adj hG ⟨B₀, hB₀⟩ hGlp hS.measurableSet
    refine h₀.trans ?_
    erw [← h₁, ← h₂, ← add_assoc]
  -- 7. Spectral eigenfunction action, Pretrace, Projection → `p.CommonTrace B B' hr_pos hs_pos hc ε`
  let _ : MeasurableSpace I₀ := ⊤
  let _ : MeasurableSpace E := ⊤
  let _ : DiscreteMeasurableSpace I₀ := ⟨fun _ => trivial⟩
  let _ : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
  let _ : Countable I₀ := p.countableI
  let _ : SFinite p.ν := q_pl.sfinite
  have hCoeff : ∀ k : ℝ → ℂ, R12SpecDecay k →
      (∃ c : ℂ, ∀ z, (∫ w, r11SpecOrbit (r * s) k z w ∂levelMeasure (r * s)) = c) ∧
      (∀ z i, R13.coeff (r * s) (r11SpecOrbit (r * s) k z) (f_ord i) = r12Abel k (u_ord i) * conj (f_ord i z)) ∧
      (∀ z i, R13.coeff (r * s) (r11SpecOrbit (r * s) k z) (g_exc i) = r12Abel k ((a_exc i : ℂ) * Complex.I) * conj (g_exc i z)) ∧
      (∀ z, ∀ᵐ i ∂p.ν, R13.coeff (r * s) (r11SpecOrbit (r * s) k z) (F_w i) = r12Abel k (p.u i) * conj (F_w i z)) := fun k hk => by
    refine ⟨⟨_, R13Spec.constant (r * s) hk⟩,
      fun z i => R13Spec.ordinary hk (hordGram.inv i) (R13Spec.gram_int hordGram i) (hordLap i).1 (hordLap i).2 z,
      fun z i => R13Spec.exceptional hk (hexcGram.inv i) (R13Spec.gram_int hexcGram i)
        ⟨(Disc.excParam_bounds i).1.le, (Disc.excParam_bounds i).2.le⟩ (hexcLap i).1 (hexcLap i).2 z,
      fun z => ?_⟩
    filter_upwards [q_pl.full] with i hi
    obtain ⟨c, t, ht, rfl⟩ := hi
    change R13.coeff (r * s) (r11SpecOrbit (r * s) k z) (q_pl.family F_w c t) =
      r12Abel k (p.u (e_ax c t)) * conj (q_pl.family F_w c t z)
    rw [he_pos c ht]
    exact R13Spec.physical hk (hpair_fam c c) ht z
  have hCommon : p.CommonTrace B B' hr_pos hs_pos hc ε := by
    intro P_sch hP_rad m n hm hn
    let k := r11SpecKernel P_sch ε
    let hO_fn : I₀ → ℂ := fun i => r12Abel k (u_ord i)
    let hE_fn : E → ℂ := fun i => r12Abel k ((a_exc i : ℂ) * Complex.I)
    let hC_fn : Ω → ℂ := fun i => r12Abel k (p.u i)
    have hD1 : R12.Diagonal Measure.count hO_fn f_ord :=
      R13.weighted_diag (t := u_ord) (R12.count_meas hordGram.cont) (measurable_of_countable _)
        (R13.bessel_disc hordGram) (fun T hT z => Eventually.of_forall ((hCoeff _ (r13_narrow_decay hT)).2.1 z))
        P_sch hP_rad ε
    have hD2 : R12.Diagonal p.ν hC_fn F_w :=
      R13.weighted_diag hF_joint p.mu hBess_cont
        (fun T hT z => (hCoeff _ (r13_narrow_decay hT)).2.2.2 z) P_sch hP_rad ε
    have hD3 : R12.Diagonal Measure.count hE_fn g_exc := R12.finite_diag hE_fn hexcGram.cont
    have hcm : Measurable hC_fn := (R12.abel_meas (r11_kcont P_sch ε)).comp (Complex.continuous_ofReal.measurable.comp p.mu)
    have hom : Measurable hO_fn := measurable_of_countable _
    have hem : Measurable hE_fn := measurable_of_countable _
    have hfO := R12.count_meas hordGram.cont
    have hfE := R12.count_meas hexcGram.cont
    obtain ⟨⟨c_tr, hc_tr⟩, ao, ae_c, ac⟩ := hCoeff k (r12_spec_decay P_sch ε)
    let b_tr := c_tr / ((levelMeasure (r * s)).real univ : ℂ)
    have hPre : ∀ z w : ℍ, r11SpecOrbit (r * s) k z w = b_tr +
        R12.block Measure.count hO_fn f_ord z w +
        R12.block Measure.count hE_fn g_exc z w +
        R12.block p.ν hC_fn F_w z w := fun z => by
      have hL : Continuous (r11SpecOrbit (r * s) k z) :=
        R13.right_cont (T := r11SpecOrbit (r * s) k) (r11_spec_orbit_continuous (r * s) P_sch ε) z
      refine R13.compact_sum (N := r * s) (c := b_tr) hL
        (R13.normal_right hD1 hom hfO hordGram.cont z)
        (R13.normal_right hD3 hem hfE hexcGram.cont z)
        (R13.normal_right hD2 hcm hF_joint hF_cont z)
        (R13.orbit_invariant _ _ _)
        (R13.block_inv hordGram.inv _ _ z) (R13.block_inv hexcGram.inv _ _ z)
        (R13.block_inv hF_inv_perm _ _ z) fun S hS => ?_
      obtain ⟨A₀, _, hA₀⟩ := r12_spec_sup (r * s) (r12_spec_decay P_sch ε) (isCompact_singleton (x := z))
      have hs_r := hRes (r11SpecOrbit (r * s) k z) hL.measurable ⟨A₀, hA₀ z (by simp)⟩ S hS
      rw [R13.block_integral (hD1.normal hom hfO) hom hfO z (Eventually.of_forall (ao z)) hS,
        R13.block_integral (hD3.normal hem hfE) hem hfE z (Eventually.of_forall (ae_c z)) hS,
        R13.block_integral (hD2.normal hcm hF_joint) hcm hF_joint z (ac z) hS]
      rw [hc_tr] at hs_r; exact hs_r
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    -- Step A: `R12.scaled = kernelSeries` (from `hPre` + `R12.Normal.project`)
    have hscaled_eq : R12.scaled W_gl ε m n u (r11SpecOrbit (r * s) k) =
        (∑' i : I₀, r12Term k (u_ord i) (f_ord i) W_gl ε m n u) +
        (∑ i : E, r12Term k ((a_exc i : ℂ) * Complex.I) (g_exc i) W_gl ε m n u) +
        (∫ i, r12Term k (p.u i) (F_w i) W_gl ε m n u ∂p.ν) := by
      have hy : 0 < u / m := by positivity
      have hv : 0 < u / n := by positivity
      obtain ⟨ao', bo', co'⟩ := (hD1.normal hom hfO).project hom hfO W_gl hy hv m (ε * n)
      obtain ⟨ae', be', ce'⟩ := (hD3.normal hem hfE).project hem hfE W_gl hy hv m (ε * n)
      obtain ⟨ac', bc', cc'⟩ := (hD2.normal hcm hF_joint).project hcm hF_joint W_gl hy hv m (ε * n)
      have hi_c : Integrable (fun q => b_tr * R12.character m (ε * n) q) (R12.dx.prod R12.dx) :=
        (integrable_const ‖b_tr‖).mono'
          (measurable_const.mul (R12.character_cont m (ε * n)).measurable).aestronglyMeasurable
          (Eventually.of_forall fun q => by simp [R12.character_norm])
      let pr := R12.pair W_gl (u / m) (u / n) m (ε * n)
      have hEq : pr (r11SpecOrbit (r * s) k) =
          (fun q => b_tr * R12.character m (ε * n) q) +
          pr (R12.block Measure.count hO_fn f_ord) +
          pr (R12.block Measure.count hE_fn g_exc) +
          pr (R12.block p.ν hC_fn F_w) := by
        funext q; simp only [pr, R12.pair, hPre, Pi.add_apply, add_mul]
      unfold R12.scaled
      change _ * (∫ q, pr (r11SpecOrbit (r * s) k) q ∂R12.dx.prod R12.dx) = _
      rw [hEq, integral_add' ((hi_c.add ao').add ae') ac', integral_add' (hi_c.add ao') ae',
        integral_add' hi_c ao', R12.char_int _ _ (by positivity), zero_add, co', ce', cc',
        integral_countable bo', MeasureTheory.integral_count]
      simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul,
        mul_add, ← tsum_mul_left, Finset.mul_sum, ← integral_const_mul]
      rfl
    -- Step B: `kernelSeries = p.r11Common B B' P_sch ε m n u` (via `r12_term_eq`)
    have hproj :
        (∑' i : I₀, r12Term k (u_ord i) (f_ord i) W_gl ε m n u) +
        (∑ i : E, r12Term k ((a_exc i : ℂ) * Complex.I) (g_exc i) W_gl ε m n u) +
        (∫ i, r12Term k (p.u i) (F_w i) W_gl ε m n u ∂p.ν) =
          p.r11Common B B' P_sch ε m n u := by
      dsimp only [r11Common]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (tsum_congr fun i => ?_)
        (Finset.sum_congr rfl fun i _ => ?_)) (integral_congr_ae ?_)
      · rw [r11_reg _ hu']; exact r12_term_eq P_sch _ (hordTab i) (hordR i) hm hn hu'
      · have ha' : |a_exc i| < 1 / 2 := by rw [abs_of_nonneg (Disc.excParam_bounds i).1.le]; exact (Disc.excParam_bounds i).2
        simp only [p, Sum.elim_inl]
        rw [r11_exc ha' hu']; exact r12_term_eq P_sch _ (hexcTab i) (hexcR i) hm hn hu'
      · filter_upwards [q_pl.full] with i hi
        obtain ⟨c, t, ht, rfl⟩ := hi
        change r12Term k (p.u (e_ax c t)) (F_w (e_ax c t)) W_gl ε m n u =
          r10Product ε P_sch B B' m n (p.u (e_ax c t)) (e_ax c t) * r11Regular (p.u (e_ax c t)) u
        rw [he_pos c ht]
        have hL := r12_raw_table (hF_modes (Sum.inr (c, ⟨t, ht⟩))) he1
        have hR := r12_raw_table (hF_right (Sum.inr (c, ⟨t, ht⟩))) he
        rw [r11_reg _ hu']
        exact r12_term_eq P_sch _ hL hR hm hn hu'
    -- Step C: combine with `R12.scaled_orbit` and `r11_spec_geometric`
    have horb := R12.scaled_orbit hr_pos (s := s) (b := b) (d := d) (by simpa using hw) P_sch hP_rad ε hm hn hu'
    have hgeo := r11_spec_geometric hr_pos hs_pos hc (b := b) (d := d) (by simpa using hw) P_sch hP_rad he hm hn hu'
    exact hproj.symm.trans (hscaled_eq.symm.trans (horb.trans hgeo))
  -- 8. Apply `any_commonTrace_formulaQuarter` & assemble `ScsAnyRes`
  have hFormula : p.Formula r s ε B B' :=
    any_commonTrace_formulaQuarter he haQ dL dR wL wR q_pl (fun _ => hpet) hCommon
  let _ : ∀ l, Fintype (p.shell l) := p.shellFintype
  let μ_hol : ℕ → Measure Ω := fun l => holBand p.hol l
  let μ_reg : ℕ → Measure Ω := fun l => maassBand (fun i : p.shell l => p.ord i) + p.μc l
  let μ_exc : ℕ → Measure Ω := fun l => if l = 0 then maassBand p.exc else 0
  have hmeas_eq : ∀ l, p.μd l + p.μc l = μ_hol l + μ_reg l + μ_exc l := fun l => by
    change ((holBand p.hol l + maassBand (fun i : p.shell l => p.ord i)) +
      (if l = 0 then maassBand p.exc else 0)) + p.μc l =
      (holBand p.hol l + (maassBand (fun i : p.shell l => p.ord i) + p.μc l)) +
      (if l = 0 then maassBand p.exc else 0)
    rw [add_assoc (holBand p.hol l + maassBand (fun i : p.shell l => p.ord i)), add_comm (if l = 0 then maassBand p.exc else 0) (p.μc l), ← add_assoc (holBand p.hol l + maassBand (fun i : p.shell l => p.ord i)), add_assoc (holBand p.hol l)]
  have hsum_eq : Measure.sum (fun l => μ_hol l + μ_reg l + μ_exc l) = p.mass := by
    rw [← p.total]; congr 1; funext l; exact (hmeas_eq l).symm
  intro hEmpty
  refine ⟨{
    Ω := Ω, mΩ := inferInstance, mS := mS_Ω,
    μ_hol := μ_hol, μ_reg := μ_reg, μ_exc := μ_exc,
    B := B, B' := B', a := p.a, u := p.u, K := p.K ε,
    a_le_quarter := haQ,
    exc_zero := fun l hl => by dsimp only [μ_exc]; simp [show l ≠ 0 by omega],
    K_meas := p.K_meas ε,
    hol_kernel := fun l => any_hol_kernel p ε l,
    reg_kernel := fun l => any_reg_kernel p ε l,
    exc_kernel := by dsimp only [μ_exc]; rw [ite_eq_left rfl]; exact any_exc_kernel p ε haQ,
    kernel_log := fun l X hX => by
      rw [← hmeas_eq l]
      filter_upwards [p.kernelQuarter ε haQ l] with i hi
      exact haB l (p.a i) (p.K ε i) hi X hX,
    hol_bound_L := fun l _ hS c => any_hol_bound dL l hS c,
    hol_bound_R := fun l _ hS c => any_hol_bound dR l hS c,
    reg_bound_L := fun l _ hS c => any_reg_bound dL wL l hS c,
    reg_bound_R := fun l _ hS c => any_reg_bound dR wR l hS c,
    reg_test_R := fun l _ _ _ hF hx₀ hs _ hS c => any_reg_test dR wR l hF hx₀ hs hS c,
    exc_bound_L := fun hY _ hS c => by
      dsimp only [μ_exc]; rw [ite_eq_left rfl]; exact any_exc_bound dL haQ hY hS c,
    exc_bound_R := fun hY _ hS c => by
      dsimp only [μ_exc]; rw [ite_eq_left rfl]; exact any_exc_bound dR haQ hY hS c,
    formula := fun X hX φ hφ hsupp m n hm hn => by
      rw [hsum_eq]
      exact ⟨p.absoluteQuarter haQ dL dR one_ne_zero hD wL wR ε hX hφ hsupp hm hn,
        hFormula X hX φ hφ hsupp m n hm hn⟩
  }, ?_⟩
  letI : IsEmpty E := hEmpty
  change μ_exc 0 = 0
  simp [μ_exc, maassBand]

end AnyInternals

/-! ### 8. Main Exported Theorem & Channel-Split Trace Formula -/

/-- Channel-split Kuznetsov resolution on `Γ₀(r * s)` for **all** coprime positive `r, s`
(even or odd!) with Selberg's `σ ≤ 1/4` (`comm_closure` unchanged). -/
theorem resolution :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ r s : ℕ, 0 < r → 0 < s → r.Coprime s →
      ∀ ε : ℤ, |ε| = 1 → ∀ [NeZero (r * s)], IsEmpty (R13Mass.ExcIndex (r * s)) → ∃ P : ScsAnyRes r s ε A, P.μ_exc 0 = 0 := by
  obtain ⟨B₀, hB₀, hb⟩ := r7_bessel_bounds
  obtain ⟨A, hA, haB⟩ := r7_kernel_apply hB₀ hb
  exact ⟨A, hA, fun _ _ hr hs hc _ he _ => build_any_res haB hr hs hc he⟩

end WattLocal.NoExc
end
end

-- GeomNorm
section
open Finset MeasureTheory
open scoped ComplexConjugate ContDiff
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Bfi47Scs
noncomputable section
namespace WattLocal

set_option maxHeartbeats 950000 in
theorem geom_bound_of_resolution {r s : ℕ} [NeZero (r*s)] {ε : ℤ}
    {A H X K : ℝ} {φ : ℝ → ℂ} {M N : ℕ} {S U : Finset ℕ}
    (P : ScsAnyRes r s ε A) (hempty : P.μ_exc 0 = 0)
    (he : ε ≠ 0) (hK : 0 < K) (hc : BandCost K) (hX : 0 < X)
    (ha : 0 ≤ A) (hH : 0 ≤ H)
    (hf : ContDiff ℝ ∞ φ) (hs : Function.support φ ⊆ Set.Icc (-8:ℝ) 8)
    (hφ : ∀ u ∈ Set.Icc (-8:ℝ) 8, ∀ n : ℕ, n ≤ 4 → ‖iteratedDeriv n φ u‖ ≤ H)
    (hS : Dyad M S) (hU : Dyad N U) (c d : ℕ → ℂ) :
    ‖∑ m ∈ S, ∑ n ∈ U, conj (c m) * d n *
      geom r s ε (fun w => φ (Real.log (w / X))) m n‖ ≤
      2 * (transformCost A H X * K * Real.sqrt (bandEnergy (r*s) M S c) *
        Real.sqrt (bandEnergy (r*s) N U d)) := by
  let _ := P.mΩ
  let L := packet P.B S c 0
  let R := packet P.B' U d 0
  let F (i : P.Ω) := r7SpectralIntegral X φ (P.K i) * (conj (L i) * R i)
  obtain ⟨hi,hhol,hreg,h⟩ := scs_any_formula_split P hX hf hs hS.pos hU.pos c d
  have hb := transformCost_nonneg (X := X) ha hH
  rw [h, hempty, integral_zero_measure, add_zero, ← hhol.tsum_add hreg]
  refine sum_bands (by positivity) ?_
  intro j
  have hj : Integrable F (P.μ_hol j + P.μ_reg j) := hi.mono_measure
    ((Measure.le_add_right le_rfl).trans
      (Measure.le_sum (fun k => P.μ_hol k + P.μ_reg k + P.μ_exc k) j))
  obtain ⟨hjh,hjr⟩ := integrable_add_measure.mp hj
  change ‖(∫ i, F i ∂P.μ_hol j) + (∫ i, F i ∂P.μ_reg j)‖ ≤ _
  rw [← integral_add_measure hjh hjr]
  exact integral_band (L := L) (R := R) (by positivity) hK.le
    (bandEnergy_nn _ M S c) (bandEnergy_nn _ N U d) hb
    (regular_transform P hX ha hH hf hs hφ j) hj
    (packet_band L (P.hol_bound_L j hS.pos c) (P.reg_bound_L j hS.pos c)
      (hc (r*s) j 1 one_ne_zero hS c))
    (packet_band R (P.hol_bound_R j hU.pos d) (P.reg_bound_R j hU.pos d)
      (hc (r*s) j ε he hU d))

def FlatTrace (K : ℝ) : Prop :=
  ∀ {r s : ℕ} {ε : ℤ}, 0 < r → 0 < s → r.Coprime s → |ε| = 1 →
    ∀ {H X : ℝ} {φ : ℝ → ℂ}, 0 < X → 0 ≤ H →
      ContDiff ℝ ∞ φ → Function.support φ ⊆ Set.Icc (-8:ℝ) 8 →
      (∀ u ∈ Set.Icc (-8:ℝ) 8, ∀ n : ℕ, n ≤ 4 → ‖iteratedDeriv n φ u‖ ≤ H) →
      ∀ {M N : ℕ} {S U : Finset ℕ}, Dyad M S → Dyad N U → ∀ c d : ℕ → ℂ,
      ‖∑ m ∈ S, ∑ n ∈ U, conj (c m) * d n *
        geom r s ε (fun w => φ (Real.log (w / X))) m n‖ ≤
        K * H * (1 + |Real.log X|) * (1+X)^4 *
          Real.sqrt (bandEnergy (r*s) M S c) * Real.sqrt (bandEnergy (r*s) N U d)

theorem flat_trace_of_empty
    (he : ∀ (N : ℕ) [NeZero N], IsEmpty (R13Mass.ExcIndex N)) :
    ∃ C : ℝ, 0 < C ∧ FlatTrace C := by
  obtain ⟨A,hA,h⟩ := NoExc.resolution
  obtain ⟨K,hK,hc⟩ := band_cost_exists
  have ha : 0 < A := zero_lt_one.trans_le hA
  refine ⟨2 * r7KernelConstant * A * K, by unfold r7KernelConstant; positivity, ?_⟩
  intro r s ε hr hs hrs hε H X φ hX hH hf ht hφ M N S U hS hU c d
  haveI : NeZero (r*s) := ⟨(Nat.mul_pos hr hs).ne'⟩
  obtain ⟨P,hP⟩ := h r s hr hs hrs ε hε (he (r*s))
  have hε' : ε ≠ 0 := fun hz => by simp [hz] at hε
  refine (geom_bound_of_resolution P hP hε' hK hc hX ha.le hH hf ht hφ hS hU c d).trans_eq ?_
  unfold transformCost
  ring

end WattLocal
end
end
