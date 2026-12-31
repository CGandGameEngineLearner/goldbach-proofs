import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.Pillar.Regular
-- SPDX-License-Identifier: Apache-2.0

/-! ### Seven -/

/-! Gain one more power of the spectral index in the fourth-order
    kernel estimate. Adapted from the R7 kernel bounds in Part020
    of Goldbach-Proofs, Dyadic2kLitHighModulusGhClosure (Apache-2.0).
    Use j+1 ≤ 2^j without weakening the right hand side to 4^j. -/

noncomputable section
namespace WattSpec
open Goldbach.Dyadic2k.HighModulus MeasureTheory
open scoped ContDiff

variable {φ K : ℝ → ℂ} {X A B : ℝ} {j : ℕ}

theorem freq_seven {Λ : ℂ} (hl : (2:ℝ)^(4*j) ≤ 16*‖Λ‖) :
    ((j:ℝ)+1) * ((2:ℝ)^j)^7 ≤ 256 * ‖Λ‖^2 := by
  have hh : (j:ℝ)+1 ≤ (2:ℝ)^j := by exact_mod_cast (Nat.lt_two_pow_self (n := j))
  calc
    _ ≤ ((2:ℝ)^j)^1 * ((2:ℝ)^j)^7 :=
      mul_le_mul_of_nonneg_right (by simpa using hh) (by positivity)
    _ = ((2:ℝ)^(4*j))^2 := by
      rw [← pow_add,← pow_mul,← pow_mul]
      congr 1
      omega
    _ ≤ (16*‖Λ‖)^2 := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 500000 in
theorem decay_seven (hx : 0 ≤ X) (ha : 0 ≤ A) (hb : 0 ≤ B)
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
    calc
      _ ≤ 16*A*(B*(1+X)^4)*128 := mul_le_mul (r7_integral_norm hs ha hφ' hk) h₂
        (by positivity) (by positivity)
      _ = 2048*A*B*(1+X)^4 := by ring
      _ ≤ _ := by
                have h : 2048 ≤ r7KernelConstant := by
                  unfold r7KernelConstant
                  linarith [Real.add_one_le_exp 32]
                gcongr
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
        mul_le_mul_of_nonneg_left (freq_seven hlam) (by positivity)
      _ = _ := by unfold r7KernelConstant; ring


end WattSpec
end

/-! ### Integral -/

/-! A version of integral Cauchy–Schwarz applicable to weighted spectral costs. -/

noncomputable section
namespace WattSpec
open MeasureTheory Filter

theorem cs_weight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} {u v : Ω → ℝ} {K A B : ℝ}
    (hk : 0 ≤ K) (hf : Integrable f μ) (hu : Integrable (fun i => u i ^ 2) μ)
    (hv : Integrable (fun i => v i ^ 2) μ)
    (hA : (∫ i, u i ^ 2 ∂μ) ≤ A) (hB : (∫ i, v i ^ 2 ∂μ) ≤ B)
    (h : ∀ᵐ i ∂μ, ‖f i‖ ≤ K * (u i * v i)) :
    ‖∫ i, f i ∂μ‖ ≤ K * Real.sqrt A * Real.sqrt B := by
  have ha : 0 ≤ A := (integral_nonneg fun i => sq_nonneg _).trans hA
  have hb : 0 ≤ B := (integral_nonneg fun i => sq_nonneg _).trans hB
  let F := ‖∫ i, f i ∂μ‖
  have hq (t : ℝ) : 0 ≤ K*A*(t*t) + (-2*F)*t + K*B := by
    rcases le_or_gt t 0 with ht|ht
    · have hf' : 0 ≤ F := norm_nonneg _
      exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hk ha) (mul_self_nonneg _))
        (mul_nonneg_of_nonpos_of_nonpos (by nlinarith) ht)) (mul_nonneg hk hb)
    have hp : 2*t*F ≤ (K*t^2)*A+K*B := by
      calc
        _ ≤ 2*t * ∫ i, ‖f i‖ ∂μ := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
          (by positivity)
        _ ≤ (K*t^2)*(∫ i, u i ^ 2 ∂μ)+K*(∫ i, v i ^ 2 ∂μ) := by
          rw [←integral_const_mul,←integral_const_mul,←integral_const_mul,
            ←integral_add (hu.const_mul _) (hv.const_mul _)]
          refine integral_mono_ae (hf.norm.const_mul _) ((hu.const_mul _).add (hv.const_mul _)) ?_
          filter_upwards [h] with i hi
          refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2*t)).trans ?_
          linarith only [mul_nonneg hk (sq_nonneg (t*u i-v i))]
        _ ≤ _ := by gcongr
    linarith only [hp]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
  change F^2 ≤ _
  linarith only [hd]

end WattSpec
end

/-! ### Sieve -/

/-! The same quadratic estimate on both sides of the regular and holomorphic spectra. -/

noncomputable section
namespace WattSpec
open MeasureTheory Finset Bfi47Scs
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ContDiff ComplexConjugate

variable {M q r s : ℕ} {S : Finset ℕ} {A δ C : ℝ} {ε : ℤ}

structure Slot (S : Finset ℕ) (M : ℕ) : Prop where
  one : 1 ≤ M
  sub : S ⊆ Ico M (2*M)

lemma Slot.incl (h : Slot S M) : S ⊆ Icc M (2*M) :=
  h.sub.trans Ico_subset_Icc_self

lemma Slot.pos (h : Slot S M) (m : ℕ) (hm : m ∈ S) : 0 < m :=
  h.one.trans (mem_Ico.mp (h.sub hm)).1

lemma Slot.card (h : Slot S M) : S.card ≤ M := by
  refine (card_le_card h.sub).trans ?_
  rw [Nat.card_Ico]
  omega

lemma Slot.box (h : Slot S M) : freqBox S ((M:ℝ)-1/2) := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast h.one
  refine ⟨by linarith,fun m hm' => ?_⟩
  obtain ⟨hl,hu⟩ := mem_Ico.mp (h.sub hm')
  have h₁ : (M:ℝ) ≤ m := by exact_mod_cast hl
  have h₂ : (m:ℝ)+1 ≤ 2*M := by exact_mod_cast (show m+1 ≤ 2*M from hu)
  constructor <;> linarith

def cost (δ : ℝ) (q M : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) :=
  ((M:ℝ)*q)^δ * (1+(M:ℝ)/q) * coeffSq S c

lemma cost_nn (δ : ℝ) (q M : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) :
    0 ≤ cost δ q M S c := by
  have := coeffSq_nonneg S c
  unfold cost
  positivity

lemma hol_pay [NeZero q] (hδ : 0 < δ) (hM : 1 ≤ M) (j : ℕ) (c : ℕ → ℂ) (hC : 0 ≤ C) :
    C * ((2 : ℝ) ^ (2 * j)) ^ 3 * (1 + (M : ℝ) / q) * coeffSq S c ≤
      C * ((2:ℝ)^j)^6 * cost δ q M S c := by
  have h₁ := coeffSq_nonneg S c
  have h₂ : (1:ℝ) ≤ M := by exact_mod_cast hM
  have h₃ : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from NeZero.pos q)
  have h := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le h₂ h₃) hδ.le
  refine (le_mul_of_one_le_right (by positivity) h).trans_eq ?_
  rw [cost, mul_comm 2 j,pow_mul]
  ring

lemma regular_pay (hδ : δ ≤ 1) (j M q : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) (hC : 0 ≤ C) :
    C * (((2:ℝ)^(2*j)) * (M:ℝ) * q)^δ *
      (((2:ℝ)^(2*j))^2 + (M:ℝ)/q) * coeffSq S c ≤
    C * ((2:ℝ)^j)^6 * cost δ q M S c := by
  let T := (2:ℝ)^(2*j)
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have ht := Real.rpow_le_self_of_one_le hT hδ
  have hu : T^2 + (M:ℝ)/q ≤ T^2 * (1 + (M:ℝ)/q) := by
    rw [mul_add,mul_one]
    exact add_le_add_right (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hT)) _
  have h₁ := coeffSq_nonneg S c
  rw [mul_assoc ((2:ℝ)^(2*j)),Real.mul_rpow (by positivity) (by positivity)]
  calc
    _ ≤ C * (T * ((M:ℝ)*q)^δ) * (T^2 * (1 + (M:ℝ)/q)) * coeffSq S c := by
      change C * (T^δ * _) * (T^2 + _) * _ ≤ _
      have : 0 < T := one_pos.trans_le hT
      gcongr
    _ = _ := by
      unfold T cost
      rw [mul_comm 2 j,pow_mul]
      ring

def MeanSquare {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (v : Ω → ℂ) (K : ℝ) :=
  Integrable (fun i => ‖v i‖^2) μ ∧ (∫ i, ‖v i‖^2 ∂μ) ≤ K

lemma MeanSquare.both {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω} {v : Ω → ℂ}
    {H K L : ℝ} (h : MeanSquare μ v H) (k : MeanSquare ν v K) (hle : H+K ≤ L) :
    MeanSquare (μ+ν) v L := by
  refine ⟨h.1.add_measure k.1,?_⟩
  rw [integral_add_measure h.1 k.1]
  exact (add_le_add h.2 k.2).trans hle

variable [NeZero (r*s)]

def RegularSieve (δ C : ℝ) : Prop :=
    ∀ {r s : ℕ} [NeZero (r*s)] {ε : ℤ} {A : ℝ} (P : Both r s ε A),
      |ε| = 1 → ∀ (j M : ℕ) (S : Finset ℕ), Slot S M → ∀ c : ℕ → ℂ,
      let _ := P.mΩ
      let μ := P.μ_hol j + P.μ_reg j
      let K := C * ((2:ℝ)^j)^6 * cost δ (r*s) M S c
      MeanSquare μ (packet P.B S c 0) K ∧ MeanSquare μ (packet P.B' S c 0) K

theorem regular_sieve (hδ : 0 < δ) (hδ' : δ ≤ 1) : ∃ C : ℝ, 0 < C ∧ RegularSieve δ C := by
  obtain ⟨CH,hH,hhol⟩ := scs_hol_cost_sum_le
  obtain ⟨CL,hL,hleft⟩ := regular_left hδ
  obtain ⟨CR,hR,hright⟩ := scs_di_regular_large_sieve_any hδ
  refine ⟨CH+CL+CR,by positivity,?_⟩
  intro r s _ ε A P he j M S hS c
  let _ : MeasurableSpace P.Ω := P.mΩ
  have hh := (hhol (r*s) j M hS.one hS.incl c).trans (hol_pay hδ hS.one j c hH.le)
  have h₁ := (hleft P he j M hS.one hS.incl c).trans (regular_pay hδ' j M (r*s) S c hL.le)
  have h₂ := (hright P.toScsAnyRes he j M hS.one hS.incl c).trans (regular_pay hδ' j M (r*s) S c hR.le)
  have hc := cost_nn δ (r*s) M S c
  obtain ⟨hL₁,hL₂⟩ := P.hol_bound_L j hS.pos c
  obtain ⟨hR₁,hR₂⟩ := P.hol_bound_R j hS.pos c
  dsimp only
  constructor
  · refine MeanSquare.both ⟨hL₁,hL₂.trans hh⟩ ⟨(P.reg_bound_L j hS.pos c).1,h₁⟩ ?_
    rw [add_mul (CH+CL),add_mul,add_mul,add_mul]
    exact le_add_of_nonneg_right (by positivity)
  · refine MeanSquare.both ⟨hR₁,hR₂.trans hh⟩ ⟨(P.reg_bound_R j hS.pos c).1,h₂⟩ ?_
    linarith only [show 0 ≤ CL*((2:ℝ)^j)^6*cost δ (r*s) M S c by positivity]

end WattSpec
end

/-! ### Spectral -/

/-! The regular and holomorphic part of the bilinear geometric trace. -/

noncomputable section
namespace WattSpec
open MeasureTheory Filter Finset Bfi47Scs
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ContDiff ComplexConjugate

structure Test (φ : ℝ → ℂ) (K : ℝ) : Prop where
  nn : 0 ≤ K
  smooth : ContDiff ℝ ∞ φ
  supp : Function.support φ ⊆ Set.Icc (-8:ℝ) 8
  bound : ∀ u ∈ Set.Icc (-8:ℝ) 8, ∀ j : ℕ, j ≤ 4 → ‖iteratedDeriv j φ u‖ ≤ K

def mult (A K X : ℝ) := r7KernelConstant * K * (A * (1 + |Real.log X|)) * (1+X)^4
def depth (X : ℝ) := max 1 ((4*Real.pi/X)^2)

variable {r s M N j : ℕ} {S T : Finset ℕ} {c d : ℕ → ℂ} {ε : ℤ} {A K X C δ : ℝ} {φ : ℝ → ℂ}

lemma mult_nn (X : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) : 0 ≤ mult A K X := by
  have := le_trans (by norm_num : (0:ℝ) ≤ 1024) r7_kernel_constant
  unfold mult
  positivity

lemma depth_one (X : ℝ) : 1 ≤ depth X := le_max_left ..

lemma Test.transform {B : ℝ} {k : ℝ → ℂ}
    (ht : Test φ K) (hX : 0 < X) (hB : 0 ≤ B)
    (hk : R7LogKernel j X B (fun v => k (X * Real.exp v))) :
    ‖r7SpectralIntegral X φ k‖ ≤ r7KernelConstant*K*B*(1+X)^4/((2:ℝ)^j)^7 := by
  rw [r7SpectralIntegral,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun u hu => mul_eq_zero_of_left (by_contra fun h => hu (ht.supp h)) _)]
  exact decay_seven hX.le ht.nn hB ht.smooth ht.supp ht.bound hk

def trace (r s : ℕ) (ε : ℤ) (X : ℝ) (φ : ℝ → ℂ)
    (S T : Finset ℕ) (c d : ℕ → ℂ) :=
  ∑ m ∈ S, ∑ n ∈ T, conj (c m) * d n * geom r s ε (fun w => φ (Real.log (w/X))) m n

variable [NeZero (r*s)]

namespace Both
variable (P : Both r s ε A)

def summand (X : ℝ) (φ : ℝ → ℂ) (S T : Finset ℕ) (c d : ℕ → ℂ) (i : P.Ω) :=
  r7SpectralIntegral X φ (P.K i) * (conj (packet P.B S c 0 i) * packet P.B' T d 0 i)

def exceptional (X : ℝ) (φ : ℝ → ℂ) (S T : Finset ℕ) (c d : ℕ → ℂ) :=
  let _ := P.mΩ
  ∫ i, P.summand X φ S T c d i ∂P.μ_exc 0

def good (j : ℕ) : @Measure P.Ω P.mΩ :=
  let _ := P.mΩ
  P.μ_hol j + P.μ_reg j

lemma on_good (j : ℕ) (ht : Test φ K) (hA : 0 ≤ A) (hX : 0 < X) :
    let _ := P.mΩ
    ∀ᵐ i ∂P.good j, ‖r7SpectralIntegral X φ (P.K i)‖ ≤ mult A K X / ((2:ℝ)^j)^7 := by
  let _ := P.mΩ
  have hz : ∀ᵐ i ∂P.good j, P.a i = 0 := ae_add_measure_iff.mpr
    ⟨(P.hol_kernel j).mono (fun _ h => h.1),(P.reg_kernel j).mono (fun _ h => h.1)⟩
  have hle : P.good j ≤ P.μ_hol j + P.μ_reg j + P.μ_exc j := Measure.le_add_right le_rfl
  filter_upwards [hz,ae_mono hle (P.kernel_log j X hX)] with i h0 hk
  rw [h0,Real.rpow_zero,mul_one,pow_one] at hk
  exact ht.transform hX (by positivity) hk

lemma band_bound (hS : Slot S M) (hT : Slot T N) (ht : Test φ K)
    (hA : 0 ≤ A) (hX : 0 < X) (he : |ε| = 1) (hC : 0 < C)
    (hd : RegularSieve δ C) (j : ℕ)
    (hf : let _ := P.mΩ; Integrable (P.summand X φ S T c d) (P.good j)) :
    let _ := P.mΩ
    ‖∫ i, P.summand X φ S T c d i ∂P.good j‖ ≤
      (mult A K X * C * Real.sqrt (cost δ (r*s) M S c) * Real.sqrt (cost δ (r*s) N T d)) *
        ((1:ℝ)/2)^j := by
  let _ := P.mΩ
  have hl := (hd P he j M S hS c).1
  have hr := (hd P he j N T hT d).2
  have h₀ := mult_nn X hA ht.nn
  have hprod : ∀ᵐ i ∂P.good j, ‖P.summand X φ S T c d i‖ ≤
      mult A K X/((2:ℝ)^j)^7 * (‖packet P.B S c 0 i‖ * ‖packet P.B' T d 0 i‖) := by
    filter_upwards [P.on_good j ht hA hX] with i hi
    rw [summand,norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right hi (by positivity)
  refine (cs_weight (by positivity) hf hl.1 hr.1 hl.2 hr.2 hprod).trans_eq ?_
  have hcc : 0 ≤ C*((2:ℝ)^j)^6 := by positivity
  rw [Real.sqrt_mul hcc,Real.sqrt_mul hcc,div_pow,one_pow]
  generalize he' : C*((2:ℝ)^j)^6 = W at hcc ⊢
  calc
    _ = (mult A K X/((2:ℝ)^j)^7) * (Real.sqrt W)^2 *
          Real.sqrt (cost δ (r*s) M S c) * Real.sqrt (cost δ (r*s) N T d) := by ring
    _ = _ := by rw [Real.sq_sqrt hcc,←he']; field_simp

theorem regular_bound (hS : Slot S M) (hT : Slot T N) (ht : Test φ K)
    (hA : 0 ≤ A) (hX : 0 < X) (he : |ε| = 1) (hC : 0 < C)
    (hd : RegularSieve δ C) (c d : ℕ → ℂ) :
    ‖trace r s ε X φ S T c d - P.exceptional X φ S T c d‖ ≤
      2 * mult A K X * C * Real.sqrt (cost δ (r*s) M S c) *
        Real.sqrt (cost δ (r*s) N T d) := by
  let _ := P.mΩ
  let f := P.summand X φ S T c d
  obtain ⟨hf,hhol,hreg,heq⟩ :=
    scs_any_formula_split P.toScsAnyRes hX ht.smooth ht.supp hS.pos hT.pos c d
  have hint (j : ℕ) : Integrable f (P.good j) := hf.mono_measure
    (le_trans (Measure.le_add_right le_rfl)
      (Measure.le_sum (fun j => P.μ_hol j + P.μ_reg j + P.μ_exc j) j))
  have ha (j : ℕ) : (∫ i, f i ∂P.good j) =
      (∫ i, f i ∂P.μ_hol j) + (∫ i, f i ∂P.μ_reg j) :=
    integral_add_measure (integrable_add_measure.mp (hint j)).1 (integrable_add_measure.mp (hint j)).2
  have hseries : HasSum (fun j => ∫ i, f i ∂P.good j)
      (trace r s ε X φ S T c d - P.exceptional X φ S T c d) := by
    unfold trace exceptional
    rw [heq]
    dsimp only [summand]
    rw [add_sub_cancel_right]
    simp_rw [ha]
    exact hhol.hasSum.add hreg.hasSum
  have hgeom := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  let Z := mult A K X*C * Real.sqrt (cost δ (r*s) M S c) * Real.sqrt (cost δ (r*s) N T d)
  rw [←hseries.tsum_eq]
  refine (norm_tsum_le_tsum_norm hseries.summable.norm).trans ?_
  refine (hseries.summable.norm.tsum_le_tsum (fun j =>
    P.band_bound hS hT ht hA hX he hC hd j (hint j)) (hgeom.mul_left Z).summable).trans_eq ?_
  rw [(hgeom.mul_left Z).tsum_eq]
  unfold Z
  ring

end Both
end WattSpec
end

/-! ### Exceptional -/

/-! Exceptional contribution with explicit height dependence at arbitrary level. -/

noncomputable section
namespace WattSpec
open MeasureTheory Filter Finset Bfi47Scs Bfi47Spec.Weighted
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ContDiff ComplexConjugate

def height (q M : ℕ) := max 1 ((q:ℝ)/M)
lemma height_one (q M : ℕ) : 1 ≤ height q M := le_max_left ..
lemma height_pos (q M : ℕ) : 0 < height q M := one_pos.trans_le (height_one ..)

variable {q r s M N : ℕ} {S T : Finset ℕ} {c d : ℕ → ℂ} {ε : ℤ} {A K X C δ θ : ℝ} {φ : ℝ → ℂ}

lemma height_pay [NeZero q] (hm : 1 ≤ M) :
    1 + height q M * ((M:ℝ)-1/2)/q ≤ 2*(1+(M:ℝ)/q) := by
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have h : (0:ℝ) ≤ (M:ℝ)/q := by positivity
  refine le_trans (b := 1 + height q M * M / q)
    (by have := height_pos q M; gcongr; linarith) ?_
  unfold height
  rcases le_total ((q:ℝ)/M) 1 with h'|h'
  · rw [max_eq_left h',one_mul]; linarith
  · rw [max_eq_right h', div_mul_cancel₀ _ hm'.ne',div_self hq.ne']; linarith

def ExcSieve (δ C : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (ε : ℤ), ε ≠ 0 →
    ∀ {M : ℕ} {S : Finset ℕ}, Slot S M → ∀ c : ℕ → ℂ,
      weightedExceptionalCost q ε (height q M) S (fun n => conj (c n)) ≤ C * cost δ q M S c

theorem exc_sieve (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ExcSieve δ C := by
  obtain ⟨C,hC,h⟩ := scs_di_exceptional_fallback_le
  refine ⟨2*C,by positivity,?_⟩
  intro q _ ε he M S hS c
  have hconj : coeffSq S (fun n => conj (c n)) = coeffSq S c := by
    unfold coeffSq
    exact sum_congr rfl fun n _ => by rw [Complex.norm_conj]
  have h₁ := coeffSq_nonneg S c
  have h₂ : (1:ℝ) ≤ M := by exact_mod_cast hS.one
  have h₃ : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from NeZero.pos q)
  have h₄ := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le h₂ h₃) hδ.le
  refine (h q ε he _ (height_one q M) hS.box (fun n => conj (c n))).trans ?_
  rw [hconj]
  calc
    _ ≤ C * (2*(1+(M:ℝ)/q)) * coeffSq S c := by gcongr; exact height_pay hS.one
    _ ≤ _ := (le_mul_of_one_le_right (by positivity) h₄).trans_eq (by unfold cost; ring)

def excess (q M N : ℕ) (X : ℝ) := max 1 (depth X / (height q M * height q N))
lemma excess_one (q M N : ℕ) (X : ℝ) : 1 ≤ excess q M N X := le_max_left ..
lemma excess_pos (q M N : ℕ) (X : ℝ) : 0 < excess q M N X := one_pos.trans_le (excess_one ..)

lemma depth_bound {a : ℝ} (q M N : ℕ) (X : ℝ) (ha : 0 ≤ a) (hb : a ≤ θ) :
    depth X ^ a ≤ excess q M N X ^ θ * (height q M ^ a * height q N ^ a) := by
  have hm := height_pos q M
  have hn := height_pos q N
  have hx := one_pos.trans_le (depth_one X)
  have he := excess_pos q M N X
  have h : depth X ≤ excess q M N X * (height q M * height q N) :=
    (div_le_iff₀ (by positivity)).mp (le_max_right ..)
  refine (Real.rpow_le_rpow hx.le h ha).trans ?_
  rw [Real.mul_rpow he.le (by positivity),Real.mul_rpow hm.le hn.le]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (excess_one ..) hb) (by positivity)

theorem cs_exc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} {u v a : Ω → ℝ} {B Y Z : ℝ}
    (hy : 0 < Y) (hz : 0 < Z) (hk : 0 ≤ K) (hf : Integrable f μ)
    (hu : Integrable (fun i => Y^(2*a i) * u i ^ 2) μ)
    (hv : Integrable (fun i => Z^(2*a i) * v i ^ 2) μ)
    (hA : (∫ i, Y^(2*a i) * u i ^ 2 ∂μ) ≤ A) (hB : (∫ i, Z^(2*a i) * v i ^ 2 ∂μ) ≤ B)
    (h : ∀ᵐ i ∂μ, ‖f i‖ ≤ K * (Y^a i * Z^a i) * (u i * v i)) :
    ‖∫ i, f i ∂μ‖ ≤ K * Real.sqrt A * Real.sqrt B := by
  have eq (t : ℝ) (ht : 0 < t) (b : ℝ) : t^(2*b) = (t^b)^2 := by
    rw [two_mul,Real.rpow_add ht,sq]
  simp_rw [eq Y hy,←mul_pow] at hu hA
  simp_rw [eq Z hz,←mul_pow] at hv hB
  refine cs_weight (u := fun i => Y^a i * u i) (v := fun i => Z^a i * v i) hk hf hu hv hA hB ?_
  exact h.mono fun i hi => hi.trans_eq (by ring)

variable [NeZero (r*s)]
namespace Both
variable (P : Both r s ε A)

def Gap (θ : ℝ) := let _ := P.mΩ; ∀ᵐ i ∂P.μ_exc 0, P.a i ≤ θ
lemma quarter : P.Gap (1/4) := P.exc_kernel.mono fun _ h => h.2.1

lemma on_exc (ht : Test φ K) (hA : 0 ≤ A) (hX : 0 < X) :
    let _ := P.mΩ
    ∀ᵐ i ∂P.μ_exc 0, ‖r7SpectralIntegral X φ (P.K i)‖ ≤ mult A K X * (depth X ^ P.a i) := by
  let _ := P.mΩ
  have hle : P.μ_exc 0 ≤ P.μ_hol 0 + P.μ_reg 0 + P.μ_exc 0 := Measure.le_add_left le_rfl
  filter_upwards [ae_mono hle (P.kernel_log 0 X hX)] with i hk
  refine (ht.transform hX (by positivity) hk).trans_eq ?_
  unfold mult depth
  ring

theorem exceptional_bound (hS : Slot S M) (hT : Slot T N) (ht : Test φ K)
    (hA : 0 ≤ A) (hX : 0 < X) (he : |ε| = 1) (hC : 0 < C)
    (hd : ExcSieve δ C) (hg : P.Gap θ) (c d : ℕ → ℂ) :
    ‖P.exceptional X φ S T c d‖ ≤
      mult A K X * excess (r*s) M N X ^ θ * C * Real.sqrt (cost δ (r*s) M S c) *
        Real.sqrt (cost δ (r*s) N T d) := by
  let _ := P.mΩ
  obtain ⟨hf,_,_,_⟩ :=
    scs_any_formula_split P.toScsAnyRes hX ht.smooth ht.supp hS.pos hT.pos c d
  have hint : Integrable (P.summand X φ S T c d) (P.μ_exc 0) := hf.mono_measure
    (le_trans (Measure.le_add_left le_rfl)
      (Measure.le_sum (fun j => P.μ_hol j + P.μ_reg j + P.μ_exc j) 0))
  have hl := P.exc_bound_L (height_one (r*s) M) hS.pos c
  have hr := P.exc_bound_R (height_one (r*s) N) hT.pos d
  have he' : ε ≠ 0 := by rintro rfl; norm_num at he
  have h₀ := mult_nn X hA ht.nn
  have h₁ := excess_pos (r*s) M N X
  have hprod : ∀ᵐ i ∂P.μ_exc 0, ‖P.summand X φ S T c d i‖ ≤
      mult A K X * excess (r*s) M N X ^ θ *
        (height (r*s) M ^ P.a i * height (r*s) N ^ P.a i) *
        (‖packet P.B S c 0 i‖ * ‖packet P.B' T d 0 i‖) := by
    unfold Gap at hg
    filter_upwards [P.on_exc ht hA hX,P.exc_kernel,hg] with i hi hi' hig
    rw [summand,norm_mul,norm_mul,Complex.norm_conj,mul_assoc (mult ..)]
    exact mul_le_mul_of_nonneg_right (hi.trans (mul_le_mul_of_nonneg_left
      (depth_bound (r*s) M N X hi'.1 hig) h₀)) (by positivity)
  refine (cs_exc (a := P.a) (u := fun i => ‖packet P.B S c 0 i‖)
    (v := fun i => ‖packet P.B' T d 0 i‖) (height_pos (r*s) M) (height_pos (r*s) N)
    (by positivity) hint hl.1 hr.1 (hl.2.trans (hd _ 1 one_ne_zero hS c))
    (hr.2.trans (hd _ ε he' hT d)) hprod).trans_eq ?_
  rw [Real.sqrt_mul hC.le, Real.sqrt_mul hC.le]
  calc
    _ = mult A K X * excess (r*s) M N X ^ θ * (Real.sqrt C)^2 *
          Real.sqrt (cost δ (r*s) M S c) * Real.sqrt (cost δ (r*s) N T d) := by ring
    _ = _ := by rw [Real.sq_sqrt hC.le]

end Both
end WattSpec
end

/-! ### Trace -/

/-! A uniform bilinear Kuznetsov estimate, with the spectral gap isolated. -/

noncomputable section
namespace WattSpec
open Finset Bfi47Scs
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate

def Spectrum (θ : ℝ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ r s : ℕ, 0 < r → 0 < s → r.Coprime s →
    ∀ ε : ℤ, |ε| = 1 → ∀ [NeZero (r*s)], ∃ P : Both r s ε A, P.Gap θ

theorem selberg : Spectrum (1/4) := by
  obtain ⟨A,hA,h⟩ := resolution
  refine ⟨A,hA,fun r s hr hs hc ε he _ => ?_⟩
  obtain ⟨P⟩ := h r s hr hs hc ε he
  exact ⟨P,P.quarter⟩

def size (δ : ℝ) (q M : ℕ) := Real.sqrt (((M:ℝ)*q)^δ * (1+(M:ℝ)/q) * M)
def profile (δ θ X : ℝ) (q M N : ℕ) :=
  (1+|Real.log X|)*(1+X)^4 * excess q M N X ^ θ * size δ q M * size δ q N

lemma size_nn (δ : ℝ) (q M : ℕ) : 0 ≤ size δ q M := Real.sqrt_nonneg _
lemma profile_nn (δ θ X : ℝ) (q M N : ℕ) : 0 ≤ profile δ θ X q M N := by
  have := excess_pos q M N X
  unfold profile size
  positivity

variable {δ θ C A X K U V : ℝ} {r s M N : ℕ} {S T : Finset ℕ} {φ : ℝ → ℂ} {c d : ℕ → ℂ}

lemma Slot.pay (h : Slot S M) (hu : 0 ≤ U) (hc : ∀ i ∈ S, ‖c i‖ ≤ U) (δ : ℝ) (q : ℕ) :
    Real.sqrt (cost δ q M S c) ≤ U * size δ q M := by
  have h' : coeffSq S c ≤ M*U^2 := by
    calc
      _ ≤ ∑ _ ∈ S, U^2 := sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hc i hi) _
      _ = (S.card:ℝ)*U^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by gcongr; exact h.card
  unfold size cost
  rw [←Real.sqrt_sq hu,←Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq ?_)
  ring

def TraceBound (δ θ C : ℝ) : Prop :=
  ∀ {r s : ℕ}, 0 < r → 0 < s → r.Coprime s →
    ∀ {ε : ℤ}, |ε| = 1 → ∀ {X : ℝ}, 0 < X →
    ∀ {M N : ℕ} {S T : Finset ℕ}, Slot S M → Slot T N →
    ∀ {c d : ℕ → ℂ} {U V : ℝ}, 0 ≤ U → 0 ≤ V → (∀ i ∈ S, ‖c i‖ ≤ U) →
    (∀ j ∈ T, ‖d j‖ ≤ V) → ∀ {φ : ℝ → ℂ} {K : ℝ}, Test φ K →
    ‖trace r s ε X φ S T c d‖ ≤ K * (C * U * V * profile δ θ X (r*s) M N)

theorem Spectrum.trace_bound (hg : Spectrum θ) (hθ : 0 ≤ θ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ TraceBound δ θ C := by
  obtain ⟨A,hA,h⟩ := hg
  obtain ⟨C,hC,hreg⟩ := regular_sieve hδ hδ'
  obtain ⟨D,hD,hexc⟩ := exc_sieve hδ
  have h₀ : 0 < A := one_pos.trans_le hA
  have hk := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1024) r7_kernel_constant
  refine ⟨r7KernelConstant*A*(2*C+D),by positivity,?_⟩
  intro r s hr hs hrs ε he X hX M N S T hS hT c d U V hu hv hc hd φ K ht
  letI : NeZero (r*s) := ⟨(Nat.mul_pos hr hs).ne'⟩
  obtain ⟨P,hp⟩ := h r s hr hs hrs ε he
  have h₁ := mult_nn X h₀.le ht.nn
  have h₂ := Real.one_le_rpow (excess_one (r*s) M N X) hθ
  have h₃ := one_pos.trans_le h₂
  let Z := P.exceptional X φ S T c d
  calc
    _ ≤ ‖trace r s ε X φ S T c d - Z‖ + ‖Z‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := add_le_add (P.regular_bound hS hT ht h₀.le hX he hC hreg c d)
        (P.exceptional_bound hS hT ht h₀.le hX he hD hexc hp c d)
    _ ≤ mult A K X * excess (r*s) M N X ^ θ * (2*C+D) *
        Real.sqrt (cost δ (r*s) M S c) * Real.sqrt (cost δ (r*s) N T d) := by
      linarith only [mul_nonneg (sub_nonneg.mpr h₂)
        (show 0 ≤ 2 * mult A K X * C * Real.sqrt (cost δ (r*s) M S c) *
          Real.sqrt (cost δ (r*s) N T d) by positivity)]
    _ ≤ mult A K X * excess (r*s) M N X ^ θ * (2*C+D) *
        (U * size δ (r*s) M) * (V * size δ (r*s) N) := by
      have := size_nn δ (r*s) M
      gcongr
      · exact hS.pay hu hc _ _
      · exact hT.pay hv hd _ _
    _ = _ := by unfold profile mult; ring

end WattSpec
end

/-! ### Absorb -/

/-! Fourier inversion with summable majorants for separating log-coordinate weights. -/

noncomputable section
namespace WattSpec
open MeasureTheory Filter Finset
open Bfi47Spec.Watt
open scoped FourierTransform ContDiff Topology

def wave (x : ℝ) := Complex.exp (2 * Real.pi * Complex.I * (x:ℂ))

lemma wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  unfold wave
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]

@[simp] lemma norm_wave (x : ℝ) : ‖wave x‖ = 1 := by
  unfold wave
  rw [Complex.norm_exp]
  simp

lemma smooth_wave : ContDiff ℝ ∞ wave := by
  unfold wave
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

def cap (ξ : ℝ) := (1+|ξ|)^4
lemma cap_pos (ξ : ℝ) : 0 < cap ξ := by unfold cap; positivity
lemma cap_sub (ξ η : ℝ) : cap (ξ - η) ≤ cap ξ * cap η := by
  unfold cap
  rw [←mul_pow]
  gcongr
  linarith only [abs_sub ξ η, mul_nonneg (abs_nonneg ξ) (abs_nonneg η)]

def major (K ξ : ℝ) := 1024 * K * (1+ξ^2)⁻¹ / cap ξ
def tax (K : ℝ) := 1024 * K * Real.pi
lemma major_nn {K : ℝ} (h : 0 ≤ K) (ξ : ℝ) : 0 ≤ major K ξ := by
  have := cap_pos ξ
  unfold major
  positivity
lemma tax_nn {K : ℝ} (h : 0 ≤ K) : 0 ≤ tax K := by unfold tax; positivity

structure Envelope (f : ℝ → ℂ) (K : ℝ) : Prop where
  nn : 0 ≤ K
  smooth : ContDiff ℝ ∞ f
  zero : ∀ x ∉ Set.Icc (-8:ℝ) 8, f x = 0
  deriv : ∀ j ≤ 6, ∀ x ∈ Set.Icc (-8:ℝ) 8, ‖iteratedDeriv j f x‖ ≤ K

variable {K J : ℝ} {f : ℝ → ℂ}
lemma Envelope.all (h : Envelope f K) {j : ℕ} (hj : j ≤ 6) (x : ℝ) :
    ‖iteratedDeriv j f x‖ ≤ K := by
  by_cases hx : x ∈ Set.Icc (-8:ℝ) 8
  · exact h.deriv j hj x hx
  · have he : f =ᶠ[𝓝 x] 0 :=
      (isClosed_Icc.isOpen_compl.eventually_mem hx).mono fun y hy => h.zero y hy
    rw [he.iteratedDeriv_eq,iteratedDeriv_const_zero,norm_zero]
    exact h.nn

lemma Envelope.inverse (h : Envelope f K) :
    Integrable (𝓕 f) ∧ ∀ x : ℝ, f x = ∫ ξ : ℝ, wave (ξ*x) * 𝓕 f ξ := by
  obtain ⟨ha,hb⟩ := fourier_inv_c2_compact (by norm_num : (-8:ℝ) ≤ 8)
    (h.smooth.of_le (by norm_cast)) h.zero
  refine ⟨ha,fun x => (hb x).trans ?_⟩
  simp only [wave,Complex.ofReal_mul,mul_assoc]

lemma growth (ξ : ℝ) :
    (1+ξ^2)*cap ξ ≤ 32*(1+(2*Real.pi*|ξ|)^6) := by
  have hx := abs_nonneg ξ
  have hp : |ξ| ≤ 2 * Real.pi * |ξ| :=
    le_mul_of_one_le_left hx (by linarith [Real.pi_gt_three])
  unfold cap
  rcases le_total |ξ| 1 with h|h
  · have h₂ := pow_le_pow_left₀ hx h 2
    rw [sq_abs,one_pow] at h₂
    calc
      _ ≤ (1+1)*(1+1:ℝ)^4 := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ (2*Real.pi*|ξ|)^6 by positivity]
  · have h₂ := pow_le_pow_left₀ zero_le_one h 2
    rw [sq_abs,one_pow] at h₂
    calc
      _ ≤ (ξ^2+ξ^2)*(|ξ|+|ξ|)^4 := by gcongr
      _ = 32 * |ξ|^6 := by rw [←sq_abs ξ]; ring
      _ ≤ _ := by gcongr; exact (pow_le_pow_left₀ hx hp 6).trans (le_add_of_nonneg_left zero_le_one)

lemma Envelope.hat (h : Envelope f K) (ξ : ℝ) : ‖𝓕 f ξ‖ ≤ major K ξ := by
  obtain ⟨h₁,h₂⟩ := fourier_ck_decay (k := 6) (by norm_num : (-8:ℝ) ≤ 8) h.nn h.nn
    (h.smooth.of_le (by simp)) h.zero (by simpa using h.all (j := 0) (by norm_num)) (h.all le_rfl) ξ
  unfold major
  rw [le_div_iff₀ (cap_pos _),←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ = (1+ξ^2)*cap ξ*‖𝓕 f ξ‖ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (growth ξ) (norm_nonneg _)).trans
      (by linarith only [h₁,h₂])

lemma Envelope.inverse_int (h : Envelope f K) (x : ℝ) :
    Integrable (fun ξ => wave (ξ*x) * 𝓕 f ξ) := by
  have hcont : Continuous (fun ξ => wave (ξ*x)) :=
    smooth_wave.continuous.comp (continuous_id.mul continuous_const)
  exact h.inverse.1.bdd_mul (c := 1) hcont.aestronglyMeasurable
    (Eventually.of_forall fun _ => (norm_wave _).le)

theorem absorb {ι : Type*} (s : Finset ι) (a : ι → ℂ) (x : ι → ℝ) (F : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Envelope (F i) K)
    (h : ∀ ξ, ‖∑ i ∈ s, a i * (wave (ξ*x i) * 𝓕 (F i) ξ)‖ ≤ J * cap ξ * major K ξ) :
    ‖∑ i ∈ s, a i * F i (x i)‖ ≤ J * tax K := by
  let g := fun i ξ => a i * (wave (ξ*x i) * 𝓕 (F i) ξ)
  have hg : ∀ i ∈ s, Integrable (g i) :=
    fun i hi => ((hf i hi).inverse_int (x i)).const_mul _
  have hi := integrable_finsetSum s hg
  have he : ∑ i ∈ s, a i * F i (x i) = ∫ ξ, ∑ i ∈ s, g i ξ := by
    rw [integral_finsetSum s hg]
    refine sum_congr rfl fun i h' => ?_
    rw [(hf i h').inverse.2,←integral_const_mul]
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono hi.norm (integrable_inv_one_add_sq.const_mul (J*(1024*K))) ?_).trans_eq ?_
  · intro ξ
    refine (h ξ).trans_eq ?_
    dsimp only [major]
    have := cap_pos ξ
    field_simp
  · rw [integral_const_mul,integral_univ_inv_one_add_sq]
    unfold tax
    ring

end WattSpec
end

/-! ### Chain -/

/-! Uniform derivative estimates on a fixed logarithmic interval. -/

noncomputable section
namespace WattSpec
open Finset
open scoped ContDiff

structure Jet (f : ℝ → ℂ) (n : ℕ) (K : ℝ) : Prop where
  nn : 0 ≤ K
  smooth : ContDiff ℝ ∞ f
  bound : ∀ j ≤ n, ∀ u ∈ Set.Icc (-8:ℝ) 8, ‖iteratedDeriv j f u‖ ≤ K

variable {n m : ℕ} {f g : ℝ → ℂ} {K L : ℝ}

lemma Jet.mono (h : Jet f n K) (hm : m ≤ n) (hl : K ≤ L) : Jet f m L :=
  ⟨h.nn.trans hl,h.smooth,fun j hj u hu => (h.bound j (hj.trans hm) u hu).trans hl⟩

lemma jet_of_smooth (h : ContDiff ℝ ∞ f) (n : ℕ) : ∃ K : ℝ, 0 < K ∧ Jet f n K := by
  have h₀ (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Set.Icc (-8:ℝ) 8, ‖iteratedDeriv j f u‖ ≤ M := by
    have hc := h.continuous_iteratedDeriv j (by simp)
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn (s:=Set.Icc (-8:ℝ) 8)
    exact ⟨max 0 M,le_max_left ..,fun u hu => (hM u hu).trans (le_max_right ..)⟩
  choose M hM hM' using h₀
  have hp : 0 < 1 + ∑ i ∈ range (n+1), M i := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => hM i)
  refine ⟨_,hp,hp.le,h,fun j hj u hu => (hM' j u hu).trans ?_⟩
  exact (single_le_sum (f:=M) (fun i _ => hM i) (mem_range.mpr (Nat.lt_succ_of_le hj))).trans
    (le_add_of_nonneg_left zero_le_one)

lemma Jet.const_mul (h : Jet f n K) (c : ℂ) :
    Jet (fun u => c*f u) n (‖c‖*K) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.nn,contDiff_const.mul h.smooth,fun j hj u hu => ?_⟩
  rw [iteratedDeriv_const_mul c (h.smooth.contDiffAt.of_le (by simp)),norm_mul]
  exact mul_le_mul_of_nonneg_left (h.bound _ hj _ hu) (norm_nonneg _)

lemma Jet.mul (h : Jet f n K) (k : Jet g n L) :
    Jet (fun u => f u * g u) n (2^n * (K*L)) := by
  have := h.nn
  have := k.nn
  refine ⟨by positivity,h.smooth.mul k.smooth,fun j hj u hu => ?_⟩
  change ‖iteratedDeriv j (f*g) u‖ ≤ _
  rw [iteratedDeriv_mul (h.smooth.contDiffAt.of_le (by simp)) (k.smooth.contDiffAt.of_le (by simp))]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (j+1), (j.choose i:ℝ) * (K*L) := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul,norm_mul,Complex.norm_natCast,mul_assoc]
      have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (h.bound _ (hi'.trans hj) u hu) (k.bound _ (by omega) u hu)
          (norm_nonneg _) h.nn) (Nat.cast_nonneg _)
    _ = 2^j * (K*L) := by rw [←sum_mul,←Nat.cast_sum,Nat.sum_range_choose]; norm_cast
    _ ≤ _ := by gcongr; norm_num

lemma jet_succ (h : ContDiff ℝ ∞ f) (h₀ : 0 ≤ L)
    (hv : ∀ u ∈ Set.Icc (-8:ℝ) 8, ‖f u‖ ≤ L)
    (hd : Jet (deriv f) n K) : Jet f (n+1) (L+K) := by
  refine ⟨add_nonneg h₀ hd.nn,h,?_⟩
  rintro (_|j) hj u hu
  · rw [iteratedDeriv_zero]
    exact (hv u hu).trans (le_add_of_nonneg_right hd.nn)
  · rw [iteratedDeriv_succ']
    exact (hd.bound _ (by omega) u hu).trans (le_add_of_nonneg_left h₀)

/-- A derivative chain with a common factor. It covers compositions with exp,
as well as the additive characters occurring before and after inversion. -/
theorem jet_chain (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (f : ℕ → ℝ → ℂ) (c : ℂ) (M : ℝ), 0 ≤ M →
      (∀ j, ContDiff ℝ ∞ (f j)) →
      (∀ j, deriv (f j) = fun u => c * (g u * f (j+1) u)) →
      (∀ j ≤ n, ∀ u ∈ Set.Icc (-8:ℝ) 8, ‖f j u‖ ≤ M) →
      Jet (f 0) n (A * M * (1+‖c‖)^n) := by
  induction n with
  | zero =>
    refine ⟨1,one_pos,fun f c M hM hd _ hv => ?_⟩
    simp only [pow_zero,mul_one,one_mul]
    refine ⟨hM,hd _,fun j hj u hu => ?_⟩
    simpa only [Nat.eq_zero_of_le_zero hj,iteratedDeriv_zero] using hv 0 le_rfl u hu
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨K,hK,hg'⟩ := jet_of_smooth hg n
    refine ⟨1 + 2^n*K*A,by positivity,?_⟩
    intro f c M hM hd he hv
    have h' := ha (fun j => f (j+1)) c M hM (fun j => hd _) (fun j => he _)
      (fun j hj => hv _ (Nat.succ_le_succ hj))
    have hh : Jet (deriv (f 0)) n (‖c‖ * (2^n * (K * (A*M*(1+‖c‖)^n)))) := by
      rw [he]
      exact (hg'.mul h').const_mul _
    refine (jet_succ (hd _) hM (hv _ (Nat.zero_le _)) hh).mono le_rfl ?_
    have hc : 1 ≤ (1+‖c‖)^(n+1) := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    calc
      _ ≤ M * (1+‖c‖)^(n+1) + (1+‖c‖) * (2^n * (K * (A*M*(1+‖c‖)^n))) := add_le_add (le_mul_of_one_le_right hM hc)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
      _ = _ := by ring

end WattSpec
end

/-! ### LogWindow -/

/-! Smooth log cutoffs for the trace and the Fourier variable of the d-sum. -/

noncomputable section
namespace WattSpec
open scoped ContDiff

def bump : ContDiffBump (0:ℝ) := ⟨4,8,by norm_num,by norm_num⟩
def cut (x : ℝ) : ℂ := bump x
lemma cut_smooth : ContDiff ℝ ∞ cut := Complex.ofRealCLM.contDiff.comp bump.contDiff
lemma cut_one {x : ℝ} (hx : |x| ≤ 4) : cut x = 1 := by
  unfold cut
  rw [bump.one_of_mem_closedBall,Complex.ofReal_one]
  rwa [Metric.mem_closedBall,Real.dist_eq,sub_zero]
lemma cut_zero {x : ℝ} (hx : x ∉ Set.Icc (-8:ℝ) 8) : cut x = 0 := by
  have h : 8 ≤ |x| := le_of_not_gt fun h => hx (abs_le.mp h.le)
  unfold cut
  rw [bump.zero_of_le_dist,Complex.ofReal_zero]
  rwa [Real.dist_eq,sub_zero]

def linear (ξ u : ℝ) := cut u * wave (ξ*u)
def twist (ξ u : ℝ) := cut u * wave (ξ * Real.exp u)

lemma jet_cut {g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (he : ∀ u, HasDerivAt g (h u) u) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ ξ : ℝ, Jet (fun u => cut u * wave (ξ * g u)) n (A * (1+|ξ|)^n) := by
  obtain ⟨B,hB,hb⟩ := jet_of_smooth cut_smooth n
  obtain ⟨C,hC,hc⟩ := jet_chain (Complex.ofRealCLM.contDiff.comp hh) n
  refine ⟨2^n * B * C * (2*Real.pi)^n,by positivity,fun ξ => ?_⟩
  let c : ℂ := 2*Real.pi*Complex.I*(ξ:ℂ)
  let f : ℕ → ℝ → ℂ := fun _ u => wave (ξ*g u)
  have hs : ∀ j, ContDiff ℝ ∞ (f j) :=
    fun _ => smooth_wave.comp (contDiff_const.mul hg)
  have hd : ∀ j, deriv (f j) = fun u => c * (((h u):ℂ) * f (j+1) u) := by
    intro j
    ext u : 1
    have h' := (((he u).const_mul ξ).ofReal_comp.const_mul (2*Real.pi*Complex.I)).cexp
    change deriv (fun x => Complex.exp (2*Real.pi*Complex.I*((ξ*g x:ℝ):ℂ))) u = _
    rw [h'.deriv]
    unfold f c wave
    push_cast
    ring
  have hj := hc f c 1 zero_le_one hs hd (fun j _ u _ => (norm_wave _).le)
  refine (hb.mul hj).mono le_rfl ?_
  have hn : ‖c‖ = 2*Real.pi*|ξ| := by
    simp [c]
  rw [hn,mul_one]
  calc
    _ ≤ 2^n * (B*(C*(2*Real.pi*(1+|ξ|))^n)) := by
      gcongr
      linarith [Real.pi_gt_three]
    _ = _ := by rw [mul_pow (2*Real.pi)]; ring

theorem linear_test :
    ∃ A : ℝ, 0 < A ∧ ∀ ξ, Test (linear ξ) (A*cap ξ) := by
  obtain ⟨A,hA,h⟩ := jet_cut (g:=id) (h:=fun _ => 1) contDiff_id contDiff_const hasDerivAt_id 4
  refine ⟨A,hA,fun ξ => ⟨(h ξ).nn,(h ξ).smooth,?_,fun u hu j hj => (h ξ).bound j hj u hu⟩⟩
  intro u hu
  exact by_contra fun hh => hu (by rw [linear,cut_zero hh,zero_mul])

theorem twist_envelope :
    ∃ A : ℝ, 0 < A ∧ ∀ (L ξ : ℝ), |ξ| ≤ L → Envelope (twist ξ) (A*(1+L)^6) := by
  obtain ⟨A,hA,h⟩ := jet_cut Real.contDiff_exp Real.contDiff_exp Real.hasDerivAt_exp 6
  refine ⟨A,hA,fun L ξ hξ => ?_⟩
  have hj := (h ξ).mono le_rfl (show A*(1+|ξ|)^6 ≤ A*(1+L)^6 by gcongr)
  exact ⟨hj.nn,hj.smooth,fun u hu => by rw [twist,cut_zero hu,zero_mul],hj.bound⟩

end WattSpec
end
