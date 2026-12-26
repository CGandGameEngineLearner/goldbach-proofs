import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.SmoothPrime2

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

def primeSum (L U : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ (Finset.Ico L U).filter Nat.Prime, ((Real.log p : ℝ) : ℂ) * (p : ℂ) ^ (-s)

def mainTerm (L U : ℕ) (Δ : ℝ) (s : ℂ) : ℂ :=
  (B1 Δ (1 - s)) ^ 2 * intervalPow (L : ℝ) (U : ℝ) (1 - s)

lemma primePower_sum_bound {L U : ℝ} (hL : 2 ≤ L) (hU : U ≤ 8 * L) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 3) :
    ∑ m ∈ (Finset.Icc 1 ⌊U⌋₊).filter (fun m : ℕ => L ≤ (m : ℝ) ∧ ¬m.Prime),
      ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-σ) ≤
    512 * L ^ (1 / 2 - σ) * (Real.log (8 * L)) ^ 2 := by
  have hL_pos : 0 < L := by linarith
  have hlog_ge : (1 : ℝ) ≤ Real.log (8 * L) := by
    have he : Real.exp 1 ≤ 16 := by linarith [Real.exp_one_lt_d9]
    exact (show (1:ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm).trans_le
      (Real.log_le_log (Real.exp_pos 1) (he.trans (by linarith)))
  let S := (Finset.Icc 1 ⌊U⌋₊).filter (fun m : ℕ => L ≤ (m : ℝ) ∧ ¬m.Prime ∧ IsPrimePow m)
  have hred : ∑ m ∈ (Finset.Icc 1 ⌊U⌋₊).filter (fun m : ℕ => L ≤ (m : ℝ) ∧ ¬m.Prime),
        ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-σ) =
      ∑ m ∈ S, ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-σ) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h1 : L ≤ (m : ℝ) ∧ ¬m.Prime
    · by_cases hpp : IsPrimePow m
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2, hpp⟩]
      · rw [ite_eq_left h1, ite_eq_right (fun h => hpp h.2.2),
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, zero_mul]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩)]
  rw [hred]
  have hterm_bd : ∀ m ∈ S, ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-σ) ≤
      Real.log (8 * L) * L ^ (-σ) := fun m hm => by
    have ⟨hI, hLm, _, _⟩ := Finset.mem_filter.mp hm
    have hU_nn : 0 ≤ U := by
      by_contra hlt; push Not at hlt
      have h0 : ⌊U⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      have := (Finset.mem_Icc.mp hI).1; have := (Finset.mem_Icc.mp hI).2; omega
    have hmU : (m : ℝ) ≤ 8 * L := (Nat.le_floor_iff hU_nn).mp (Finset.mem_Icc.mp hI).2 |>.trans hU
    have hm_pos : (0 : ℝ) < m := by linarith
    have hΛ : ArithmeticFunction.vonMangoldt m ≤ Real.log (8 * L) :=
      ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hm_pos hmU)
    have hp : (m : ℝ) ^ (-σ) ≤ L ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hL_pos hLm (by linarith)
    exact mul_le_mul hΛ hp (Real.rpow_nonneg hm_pos.le _) (by linarith)
  have hcard : (S.card : ℝ) ≤ 16 * L ^ ((1:ℝ)/2) * Real.log (8 * L) := by
    let P_max : ℕ := ⌊Real.sqrt (8 * L)⌋₊
    let J_max : ℕ := ⌊Real.log (8 * L) / Real.log 2⌋₊ + 1
    let T := (Finset.Icc 2 P_max) ×ˢ (Finset.Icc 2 J_max)
    have hsub : S ⊆ T.image (fun pj => pj.1 ^ pj.2) := fun m hm => by
      have ⟨hI, _, hnp, hpp⟩ := Finset.mem_filter.mp hm
      obtain ⟨p, k, hp, hk, rfl⟩ := hpp
      have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp
      have hk2 : 2 ≤ k := by
        by_contra hlt; have : k = 1 := by omega
        subst this; simp at hnp; exact hnp hp_nat
      have hU_nn : 0 ≤ U := by
        by_contra hlt; push Not at hlt
        have h0 : ⌊U⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        have := (Finset.mem_Icc.mp hI).1; have := (Finset.mem_Icc.mp hI).2; omega
      have hpk_le : ((p ^ k : ℕ) : ℝ) ≤ 8 * L :=
        (Nat.le_floor_iff hU_nn).mp (Finset.mem_Icc.mp hI).2 |>.trans hU
      have hp_sq : (p : ℝ) ^ 2 ≤ 8 * L := by
        have : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp_nat.pos hk2
        exact (by exact_mod_cast this : (p : ℝ) ^ 2 ≤ ((p ^ k : ℕ) : ℝ)).trans hpk_le
      have hp_le : p ≤ P_max := Nat.le_floor (by
        rw [Real.le_sqrt (Nat.cast_nonneg p) (by linarith)]; exact hp_sq)
      have hk_le : k ≤ J_max := by
        have h2k : (2 : ℝ) ^ k ≤ 8 * L := by
          have : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_nat.two_le k
          exact (by exact_mod_cast this : (2 : ℝ) ^ k ≤ ((p ^ k : ℕ) : ℝ)).trans hpk_le
        have hlog : (k : ℝ) * Real.log 2 ≤ Real.log (8 * L) := by
          have := Real.log_le_log (by positivity) h2k
          rwa [Real.log_pow] at this
        have hdiv : (k : ℝ) ≤ Real.log (8 * L) / Real.log 2 :=
          (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
        exact (Nat.le_floor hdiv).trans (Nat.le_succ _)
      exact Finset.mem_image.mpr ⟨(p, k),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp_nat.two_le, hp_le⟩, Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, rfl⟩
    have hc1 : S.card ≤ T.card := (Finset.card_le_card hsub).trans Finset.card_image_le
    have hc2 : T.card ≤ P_max * J_max := by
      simp only [T, Finset.card_product, Nat.card_Icc]; exact Nat.mul_le_mul (by omega) (by omega)
    have hP_bd : (P_max : ℝ) ≤ 4 * L ^ ((1:ℝ)/2) := by
      calc (P_max : ℝ) ≤ Real.sqrt (8 * L) := Nat.floor_le (Real.sqrt_nonneg _)
        _ = Real.sqrt 8 * Real.sqrt L := Real.sqrt_mul (by norm_num) L
        _ ≤ 4 * Real.sqrt L := by
            have : Real.sqrt 8 ≤ 4 := by rw [Real.sqrt_le_iff]; norm_num
            nlinarith [Real.sqrt_nonneg L]
        _ = 4 * L ^ ((1:ℝ)/2) := by rw [Real.sqrt_eq_rpow]
    have hJ_bd : (J_max : ℝ) ≤ 4 * Real.log (8 * L) := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
      have h1 : (⌊Real.log (8 * L) / Real.log 2⌋₊ : ℝ) ≤ Real.log (8 * L) / Real.log 2 :=
        Nat.floor_le (div_nonneg (by linarith) (by linarith))
      have h2 : Real.log (8 * L) / Real.log 2 ≤ 2 * Real.log (8 * L) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      push_cast [J_max]; linarith
    calc (S.card : ℝ) ≤ (P_max : ℝ) * (J_max : ℝ) := by exact_mod_cast hc1.trans hc2
      _ ≤ (4 * L ^ ((1:ℝ)/2)) * (4 * Real.log (8 * L)) :=
          mul_le_mul hP_bd hJ_bd (Nat.cast_nonneg _) (by positivity)
      _ = 16 * L ^ ((1:ℝ)/2) * Real.log (8 * L) := by ring
  calc ∑ m ∈ S, ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-σ)
      ≤ ∑ _m ∈ S, (Real.log (8 * L) * L ^ (-σ)) := Finset.sum_le_sum hterm_bd
    _ = (S.card : ℝ) * (Real.log (8 * L) * L ^ (-σ)) := by simp
    _ ≤ (16 * L ^ ((1:ℝ)/2) * Real.log (8 * L)) * (Real.log (8 * L) * L ^ (-σ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 16 * L ^ (1 / 2 - σ) * (Real.log (8 * L)) ^ 2 := by
        have hp : L ^ ((1:ℝ)/2) * L ^ (-σ) = L ^ (1 / 2 - σ) := by
          rw [← Real.rpow_add hL_pos]; congr 1
        linear_combination 16 * (Real.log (8 * L)) ^ 2 * hp
    _ ≤ 512 * L ^ (1 / 2 - σ) * (Real.log (8 * L)) ^ 2 := by
        have : 0 ≤ L ^ (1 / 2 - σ) * (Real.log (8 * L)) ^ 2 := by positivity
        nlinarith

set_option maxHeartbeats 800000 in
lemma primeSum_approx_explicit (hRH : RiemannHypothesis) {L : ℕ} (hL : 10000 ≤ L)
    {δ0 : ℝ} (hδ0 : 0 < δ0) (hδ1 : δ0 ≤ 1 / 4) {s : ℂ} (hlo : 0 ≤ s.re) (hhi : s.re ≤ 3) :
    let Δ := (L : ℝ) ^ (-(1:ℝ)/2)
    ‖primeSum L (2 * L) s - mainTerm L (2 * L) Δ s‖ ≤
      (4 * 10 ^ 7 / δ0 ^ 2) * (L : ℝ) ^ (1 / 2 + δ0 - s.re) *
        Real.log (8 * (L : ℝ)) * (Real.log (2 + |s.im|) + Real.log (8 * (L : ℝ))) := by
  have hLR : (10000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  set Δ := (L : ℝ) ^ (-(1:ℝ)/2)
  have hΔ0 : 0 < Δ := by positivity
  have hΔ1 : Δ ≤ 1 / 4 := by
    have : (100 : ℝ) ≤ (L : ℝ) ^ ((1:ℝ)/2) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hLpos.le]; linarith
    rw [show Δ = ((L : ℝ) ^ ((1:ℝ)/2))⁻¹ by unfold Δ; rw [show (-(1:ℝ)/2 : ℝ) = -((1:ℝ)/2) by ring, Real.rpow_neg hLpos.le]]
    exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hΔ_inv : Δ⁻¹ = (L : ℝ) ^ ((1:ℝ)/2) := by
    unfold Δ; rw [show (-(1:ℝ)/2 : ℝ) = -((1:ℝ)/2) by ring, Real.rpow_neg hLpos.le, inv_inv]
  have hlog_ge : (1 : ℝ) ≤ Real.log (8 * (L : ℝ)) := by
    have he : Real.exp 1 ≤ 8 * (L : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (show (1:ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm).trans_le
      (Real.log_le_log (Real.exp_pos 1) he)
  have hlogΔ : Real.log (2 + Δ⁻¹) ≤ Real.log (8 * (L : ℝ)) := by
    rw [hΔ_inv]
    have hsq : (L : ℝ) ^ ((1:ℝ)/2) ≤ (L : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ L) (by norm_num : (1:ℝ)/2 ≤ 1)
    exact Real.log_le_log (by positivity) (by linarith)
  have hlog2 : 4 + 2 * Real.log ((2 * L : ℝ) / (L : ℝ)) ≤ 6 := by
    rw [mul_div_cancel_right₀ _ hLpos.ne']
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hsm := smoothPrimeSum_error_bound hRH (L := (L : ℝ)) (U := (2 * L : ℝ)) (Δ := Δ) (δ0 := δ0)
    (by linarith) (by linarith) (by linarith) hΔ0 hΔ1 hδ0 hδ1 hlo hhi
  have hexp_hi : Real.exp (2 * Δ) ≤ 2 := by
    have h1 := Real.exp_le_exp.mpr (show 2 * Δ ≤ 1 / 2 by linarith)
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have := Real.exp_bound (x := (1/2 : ℝ)) (n := 2) (by norm_num) (by norm_num)
      simp [Finset.sum_range_succ, Nat.factorial] at this
      have := (abs_le.mp (by simpa [abs_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num)] using this)).2
      norm_num at this; linarith
    exact h1.trans h2
  have hexp_lo : (1 / 2 : ℝ) ≤ Real.exp (-2 * Δ) := by
    rw [show -2 * Δ = -(2 * Δ) by ring, Real.exp_neg]
    exact (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mpr (by linarith)
  have hsupp_all : ∀ m : ℕ, m ∉ Finset.Icc ⌈(L : ℝ) / 2⌉₊ ⌊4 * (L : ℝ)⌋₊ →
      (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s) *
        ((step2 Δ (Real.log (2 * L : ℝ) - Real.log m) - step2 Δ (Real.log (L : ℝ) - Real.log m) : ℝ) : ℂ) = 0 := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
      simp only [Finset.mem_Icc, not_and_or, not_le] at hm
      rcases hm with hlt | hgt
      · have hm_lt : (m : ℝ) < (L : ℝ) / 2 := (Nat.lt_ceil).mp hlt
        have h1 : 2 * Δ ≤ Real.log (L : ℝ) - Real.log m := by
          have := Real.log_le_log hm_pos (show (m : ℝ) ≤ (L : ℝ) * Real.exp (-2 * Δ) by nlinarith)
          rw [Real.log_mul hLpos.ne' (Real.exp_pos _).ne', Real.log_exp] at this; linarith
        have h2 : 2 * Δ ≤ Real.log (2 * L : ℝ) - Real.log m := by
          linarith [Real.log_le_log hLpos (show (L : ℝ) ≤ 2 * L by linarith)]
        rw [step2_eq_one_of_ge hΔ0 h1, step2_eq_one_of_ge hΔ0 h2]; simp
      · have hm_gt : 4 * (L : ℝ) < (m : ℝ) := (Nat.floor_lt (by linarith)).mp hgt
        have h1 : Real.log (2 * L : ℝ) - Real.log m ≤ -2 * Δ := by
          have := Real.log_le_log (by positivity) (show (2 * L : ℝ) * Real.exp (2 * Δ) ≤ (m : ℝ) by nlinarith)
          rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at this; linarith
        have h2 : Real.log (L : ℝ) - Real.log m ≤ -2 * Δ := by
          linarith [Real.log_le_log hLpos (show (L : ℝ) ≤ 2 * L by linarith)]
        rw [step2_eq_zero_of_le hΔ0 h1, step2_eq_zero_of_le hΔ0 h2]; simp
  let I_all := Finset.Icc ⌈(L : ℝ) / 2⌉₊ ⌊4 * (L : ℝ)⌋₊
  have hsmooth_fin : smoothPrimeSum (L : ℝ) (2 * L : ℝ) Δ s =
      ∑ m ∈ I_all, (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s) *
        ((step2 Δ (Real.log (2 * L : ℝ) - Real.log m) - step2 Δ (Real.log (L : ℝ) - Real.log m) : ℝ) : ℂ) :=
    tsum_eq_sum hsupp_all
  have hprime_fin : primeSum L (2 * L) s =
      ∑ m ∈ I_all, (if m.Prime ∧ L ≤ m ∧ m < 2 * L then
        (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s) else 0) := by
    unfold primeSum; rw [Finset.sum_filter]
    symm
    have hsub : (Finset.Ico L (2 * L)) ⊆ I_all := fun m hm => by
      have ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by
        have h1' : (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
        linarith),
        Nat.le_floor (by
          have h2' : (m : ℝ) < 2 * (L : ℝ) := by exact_mod_cast h2
          linarith)⟩
    calc ∑ m ∈ I_all, (if m.Prime ∧ L ≤ m ∧ m < 2 * L then
            (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s) else 0)
        = ∑ m ∈ Finset.Ico L (2 * L), (if m.Prime ∧ L ≤ m ∧ m < 2 * L then
            (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s) else 0) := by
          symm; refine Finset.sum_subset hsub fun m _ hnm => ?_
          simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnm
          exact ite_eq_right fun h => by rcases hnm with h1 | h2 <;> omega
      _ = ∑ m ∈ Finset.Ico L (2 * L), (if m.Prime then
            ((Real.log m : ℝ) : ℂ) * (m : ℂ) ^ (-s) else 0) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
          by_cases hp : m.Prime
          · rw [ite_eq_left ⟨hp, h1, h2⟩, ite_eq_left hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
          · rw [ite_eq_right (fun h => hp h.1), ite_eq_right hp]
  have hdisc : ‖primeSum L (2 * L) s - smoothPrimeSum (L : ℝ) (2 * L : ℝ) Δ s‖ ≤
      5000 * (L : ℝ) ^ (1 / 2 - s.re) * (Real.log (8 * (L : ℝ))) ^ 2 := by
    rw [hprime_fin, hsmooth_fin, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    let B_L := Finset.Icc ⌈(L : ℝ) * Real.exp (-2 * Δ)⌉₊ ⌊(L : ℝ) * Real.exp (2 * Δ)⌋₊
    let B_U := Finset.Icc ⌈(2 * L : ℝ) * Real.exp (-2 * Δ)⌉₊ ⌊(2 * L : ℝ) * Real.exp (2 * Δ)⌋₊
    let PP := (Finset.Icc 1 ⌊4 * (L : ℝ)⌋₊).filter (fun m : ℕ => (L : ℝ) / 2 ≤ (m : ℝ) ∧ ¬m.Prime)
    have hpt_bd : ∀ m ∈ I_all,
        ‖(if m.Prime ∧ L ≤ m ∧ m < 2 * L then
            (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s) else 0) -
          (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s) *
            ((step2 Δ (Real.log (2 * L : ℝ) - Real.log m) - step2 Δ (Real.log (L : ℝ) - Real.log m) : ℝ) : ℂ)‖ ≤
        (if m ∈ B_L ∨ m ∈ B_U then ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-s.re) else 0) +
        (if m ∈ PP then ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-s.re) else 0) := fun m hm => by
      have hm_lo : (L : ℝ) / 2 ≤ (m : ℝ) := (Nat.ceil_le).mp (Finset.mem_Icc.mp hm).1
      have hm_hi : (m : ℝ) ≤ 4 * (L : ℝ) := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hm).2
      have hm_pos : (0 : ℝ) < m := by linarith
      have hm_n : 1 ≤ m := by exact_mod_cast (show (1:ℝ) ≤ m by linarith)
      have hw_bd : 0 ≤ step2 Δ (Real.log (2 * L : ℝ) - Real.log m) - step2 Δ (Real.log (L : ℝ) - Real.log m) ∧
          step2 Δ (Real.log (2 * L : ℝ) - Real.log m) - step2 Δ (Real.log (L : ℝ) - Real.log m) ≤ 1 := by
        have h1 := step2_mono hΔ0 (show Real.log (L : ℝ) - Real.log m ≤ Real.log (2 * L : ℝ) - Real.log m by
          linarith [Real.log_le_log hLpos (show (L : ℝ) ≤ 2 * L by linarith)])
        have h2 := step2_bounds hΔ0 (Real.log (2 * L : ℝ) - Real.log m)
        have h3 := step2_bounds hΔ0 (Real.log (L : ℝ) - Real.log m)
        exact ⟨by linarith, by linarith⟩
      have hterm_norm : ‖(ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s)‖ =
          ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-s.re) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos hm_n, Complex.neg_re]
      by_cases hp : m.Prime
      · have hnotPP : m ∉ PP := fun h => (Finset.mem_filter.mp h).2.2 hp
        rw [ite_eq_right hnotPP, add_zero]
        by_cases hB : m ∈ B_L ∨ m ∈ B_U
        · rw [ite_eq_left hB]
          have heq : (if m.Prime ∧ L ≤ m ∧ m < 2 * L then
                (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s) else 0) -
              (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s) *
                ((step2 Δ (Real.log (2 * L : ℝ) - Real.log m) - step2 Δ (Real.log (L : ℝ) - Real.log m) : ℝ) : ℂ) =
              ((if L ≤ m ∧ m < 2 * L then (1 : ℝ) else 0) -
                (step2 Δ (Real.log (2 * L : ℝ) - Real.log m) - step2 Δ (Real.log (L : ℝ) - Real.log m)) : ℝ) *
                ((ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s)) := by
            by_cases hin : L ≤ m ∧ m < 2 * L <;> simp [hp, hin] <;> ring
          rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, hterm_norm]
          have hab : |(if L ≤ m ∧ m < 2 * L then (1 : ℝ) else 0) -
              (step2 Δ (Real.log (2 * L : ℝ) - Real.log m) - step2 Δ (Real.log (L : ℝ) - Real.log m))| ≤ 1 := by
            split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
          exact mul_le_of_le_one_left (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) hab
        · rw [ite_eq_right hB]
          simp only [not_or, B_L, B_U, Finset.mem_Icc, not_and_or, not_le] at hB
          have hzero : (if m.Prime ∧ L ≤ m ∧ m < 2 * L then
                (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s) else 0) =
              (ArithmeticFunction.vonMangoldt m : ℂ) * (m : ℂ) ^ (-s) *
                ((step2 Δ (Real.log (2 * L : ℝ) - Real.log m) - step2 Δ (Real.log (L : ℝ) - Real.log m) : ℝ) : ℂ) := by
            by_cases h1 : (m : ℝ) < (L : ℝ) * Real.exp (-2 * Δ)
            · have hm_lt : m < L := by
                have : (m : ℝ) < (L : ℝ) := by
                  have : Real.exp (-2 * Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
                  nlinarith
                exact_mod_cast this
              have hsL : step2 Δ (Real.log (L : ℝ) - Real.log m) = 1 :=
                step2_eq_one_of_ge hΔ0 (by
                  have := Real.log_le_log hm_pos h1.le
                  rw [Real.log_mul hLpos.ne' (Real.exp_pos _).ne', Real.log_exp] at this; linarith)
              have hsU : step2 Δ (Real.log (2 * L : ℝ) - Real.log m) = 1 :=
                step2_eq_one_of_ge hΔ0 (by
                  have := Real.log_le_log hm_pos (by linarith : (m : ℝ) ≤ (2 * L : ℝ) * Real.exp (-2 * Δ))
                  rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at this; linarith)
              rw [ite_eq_right (by intro h; omega), hsL, hsU]; simp
            · have h1' : (L : ℝ) * Real.exp (2 * Δ) < (m : ℝ) := by
                rcases hB.1 with hl | hr
                · exact absurd (Nat.lt_ceil.mp hl) h1
                · exact (Nat.floor_lt (by positivity)).mp hr
              have hm_ge : L ≤ m := by
                have : (L : ℝ) ≤ (m : ℝ) := by
                  have : 1 ≤ Real.exp (2 * Δ) := Real.one_le_exp (by linarith)
                  nlinarith
                exact_mod_cast this
              have hsL0 : step2 Δ (Real.log (L : ℝ) - Real.log m) = 0 :=
                step2_eq_zero_of_le hΔ0 (by
                  have := Real.log_le_log (by positivity) h1'.le
                  rw [Real.log_mul hLpos.ne' (Real.exp_pos _).ne', Real.log_exp] at this; linarith)
              by_cases h2 : (m : ℝ) < (2 * L : ℝ) * Real.exp (-2 * Δ)
              · have hm_lt2 : m < 2 * L := by
                  have : (m : ℝ) < (2 * L : ℝ) := by
                    have : Real.exp (-2 * Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
                    nlinarith
                  exact_mod_cast this
                have hsU1 : step2 Δ (Real.log (2 * L : ℝ) - Real.log m) = 1 :=
                  step2_eq_one_of_ge hΔ0 (by
                    have := Real.log_le_log hm_pos h2.le
                    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at this; linarith)
                rw [ite_eq_left ⟨hp, hm_ge, hm_lt2⟩, hsL0, hsU1]; simp
              · have h2' : (2 * L : ℝ) * Real.exp (2 * Δ) < (m : ℝ) := by
                  rcases hB.2 with hl | hr
                  · exact absurd (Nat.lt_ceil.mp hl) h2
                  · exact (Nat.floor_lt (by positivity)).mp hr
                have hm_ge2 : 2 * L ≤ m := by
                  have : (2 * L : ℝ) ≤ (m : ℝ) := by
                    have : 1 ≤ Real.exp (2 * Δ) := Real.one_le_exp (by linarith)
                    nlinarith
                  exact_mod_cast this
                have hsU0 : step2 Δ (Real.log (2 * L : ℝ) - Real.log m) = 0 :=
                  step2_eq_zero_of_le hΔ0 (by
                    have := Real.log_le_log (by positivity) h2'.le
                    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at this; linarith)
                rw [ite_eq_right (by intro h; omega), hsL0, hsU0]; simp
          rw [hzero, sub_self, norm_zero]
      · have hmemPP : m ∈ PP := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hm_n, Nat.le_floor hm_hi⟩, hm_lo, hp⟩
        rw [ite_eq_right (fun h => hp h.1), zero_sub, norm_neg, ite_eq_left hmemPP,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hterm_norm]
        have hnn : 0 ≤ (if m ∈ B_L ∨ m ∈ B_U then ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-s.re) else 0) := by
          split_ifs <;> [exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity); exact le_rfl]
        have hle := mul_le_of_le_one_right
          (show 0 ≤ ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-s.re) from
            mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hm_pos.le _)) hw_bd.2
        linarith
    have hsum_le := (Finset.sum_le_sum hpt_bd).trans_eq (Finset.sum_add_distrib)
    have hB_card : ∀ (r : ℝ), (L : ℝ) ≤ r → r ≤ 2 * (L : ℝ) →
        ((Finset.Icc ⌈r * Real.exp (-2 * Δ)⌉₊ ⌊r * Real.exp (2 * Δ)⌋₊).card : ℝ) ≤ 18 * (L : ℝ) * Δ := fun r hrl hru => by
      have hexp_diff : Real.exp (2 * Δ) - Real.exp (-2 * Δ) ≤ 8 * Δ := by
        have h1 : Real.exp (2 * Δ) ≤ 1 + 4 * Δ := by
          have hb := Real.exp_bound (x := 2 * Δ) (n := 1) (by rw [abs_of_pos (by linarith)]; linarith) (by norm_num)
          simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
            pow_one, Nat.factorial_one, mul_one] at hb
          have := (abs_le.mp (by simpa [abs_of_pos (by linarith : 0 < 2 * Δ)] using hb)).2
          linarith
        have h2 : 1 - 2 * Δ ≤ Real.exp (-2 * Δ) := by linarith [Real.add_one_le_exp (-2 * Δ)]
        linarith
      have hLΔ : 1 ≤ (L : ℝ) * Δ := by
        have : (L : ℝ) * Δ = (L : ℝ) ^ ((1:ℝ)/2) := by
          rw [← Real.rpow_one (L : ℝ)]; unfold Δ; rw [← Real.rpow_add hLpos]; norm_num
        rw [this, ← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hLpos.le]; linarith
      have hc1 : (Finset.Icc ⌈r * Real.exp (-2 * Δ)⌉₊ ⌊r * Real.exp (2 * Δ)⌋₊).card ≤
          ⌊r * Real.exp (2 * Δ)⌋₊ + 1 - ⌈r * Real.exp (-2 * Δ)⌉₊ := by rw [Nat.card_Icc]
      by_cases hemp : (Finset.Icc ⌈r * Real.exp (-2 * Δ)⌉₊ ⌊r * Real.exp (2 * Δ)⌋₊).card = 0
      · rw [hemp]; simp; positivity
      · have hle_n : ⌈r * Real.exp (-2 * Δ)⌉₊ ≤ ⌊r * Real.exp (2 * Δ)⌋₊ := by
          rw [Nat.card_Icc] at hemp; omega
        have hR : ((⌊r * Real.exp (2 * Δ)⌋₊ + 1 - ⌈r * Real.exp (-2 * Δ)⌉₊ : ℕ) : ℝ) =
            (⌊r * Real.exp (2 * Δ)⌋₊ : ℝ) + 1 - (⌈r * Real.exp (-2 * Δ)⌉₊ : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        calc _ ≤ (⌊r * Real.exp (2 * Δ)⌋₊ : ℝ) + 1 - (⌈r * Real.exp (-2 * Δ)⌉₊ : ℝ) := by
              rw [← hR]; exact_mod_cast hc1
          _ ≤ r * Real.exp (2 * Δ) + 1 - r * Real.exp (-2 * Δ) := by
              have hfl : (⌊r * Real.exp (2 * Δ)⌋₊ : ℝ) ≤ r * Real.exp (2 * Δ) :=
                Nat.floor_le (mul_nonneg (by linarith : 0 ≤ r) (Real.exp_pos (2 * Δ)).le)
              have hcl : r * Real.exp (-2 * Δ) ≤ (⌈r * Real.exp (-2 * Δ)⌉₊ : ℝ) :=
                Nat.le_ceil (r * Real.exp (-2 * Δ))
              linarith
          _ = r * (Real.exp (2 * Δ) - Real.exp (-2 * Δ)) + 1 := by ring
          _ ≤ (2 * L) * (8 * Δ) + 1 := by nlinarith
          _ ≤ 18 * (L : ℝ) * Δ := by linarith
    have hB_sum : ∑ m ∈ I_all, (if m ∈ B_L ∨ m ∈ B_U then
          ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-s.re) else 0) ≤
        288 * (L : ℝ) ^ (1 / 2 - s.re) * Real.log (8 * (L : ℝ)) := by
      have hterm : ∀ m ∈ I_all, ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-s.re) ≤
          Real.log (8 * (L : ℝ)) * (8 * (L : ℝ) ^ (-s.re)) := fun m hm => by
        have hm_lo : (L : ℝ) / 2 ≤ (m : ℝ) := (Nat.ceil_le).mp (Finset.mem_Icc.mp hm).1
        have hm_hi : (m : ℝ) ≤ 4 * (L : ℝ) := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hm).2
        have hΛ := ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by linarith) (by linarith : (m : ℝ) ≤ 8 * L))
        have hp : (m : ℝ) ^ (-s.re) ≤ 8 * (L : ℝ) ^ (-s.re) := by
          refine (Real.rpow_le_rpow_of_nonpos (by linarith) hm_lo (by linarith)).trans ?_
          rw [div_eq_mul_inv, Real.mul_rpow hLpos.le (by norm_num),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
          have : (2 : ℝ) ^ s.re ≤ 8 := by
            calc (2 : ℝ) ^ s.re ≤ (2 : ℝ) ^ (3 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hhi
              _ = 8 := by norm_num
          nlinarith [Real.rpow_nonneg hLpos.le (-s.re)]
        exact mul_le_mul hΛ hp (by positivity) (by linarith)
      have hsub : (I_all.filter (fun m => m ∈ B_L ∨ m ∈ B_U)) ⊆ B_L ∪ B_U := fun m hm =>
        Finset.mem_union.mpr (Finset.mem_filter.mp hm).2
      have hcard_B : ((B_L ∪ B_U).card : ℝ) ≤ 36 * (L : ℝ) * Δ := by
        have h1 : ((B_L ∪ B_U).card : ℝ) ≤ (B_L.card : ℝ) + (B_U.card : ℝ) := by
          exact_mod_cast Finset.card_union_le B_L B_U
        linarith [hB_card (L : ℝ) le_rfl (by linarith), hB_card (2 * L : ℝ) (by linarith) le_rfl]
      rw [← Finset.sum_filter]
      calc _ ≤ ∑ _m ∈ I_all.filter (fun m => m ∈ B_L ∨ m ∈ B_U),
              (Real.log (8 * (L : ℝ)) * (8 * (L : ℝ) ^ (-s.re))) :=
            Finset.sum_le_sum fun m hm => hterm m (Finset.mem_filter.mp hm).1
        _ ≤ ∑ _m ∈ B_L ∪ B_U, (Real.log (8 * (L : ℝ)) * (8 * (L : ℝ) ^ (-s.re))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = ((B_L ∪ B_U).card : ℝ) * (Real.log (8 * (L : ℝ)) * (8 * (L : ℝ) ^ (-s.re))) := by simp
        _ ≤ (36 * (L : ℝ) * Δ) * (Real.log (8 * (L : ℝ)) * (8 * (L : ℝ) ^ (-s.re))) :=
            mul_le_mul_of_nonneg_right hcard_B (by positivity)
        _ = 288 * (L : ℝ) ^ (1 / 2 - s.re) * Real.log (8 * (L : ℝ)) := by
            have hp : (L : ℝ) * Δ * (L : ℝ) ^ (-s.re) = (L : ℝ) ^ (1 / 2 - s.re) := by
              rw [show (L : ℝ) * Δ = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(1:ℝ)/2) by rw [Real.rpow_one],
                ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
            linear_combination 288 * Real.log (8 * (L : ℝ)) * hp
    have hPP_sum : ∑ m ∈ I_all, (if m ∈ PP then
          ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-s.re) else 0) ≤
        4096 * (L : ℝ) ^ (1 / 2 - s.re) * (Real.log (8 * (L : ℝ))) ^ 2 := by
      rw [← Finset.sum_filter]
      have hsub : I_all.filter (fun m => m ∈ PP) ⊆ PP := fun _ h => (Finset.mem_filter.mp h).2
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))).trans ?_
      have hpp := primePower_sum_bound (L := (L : ℝ) / 2) (U := 4 * (L : ℝ)) (σ := s.re)
        (by linarith) (by linarith) hlo hhi
      refine hpp.trans ?_
      have hpow : ((L : ℝ) / 2) ^ (1 / 2 - s.re) ≤ 8 * (L : ℝ) ^ (1 / 2 - s.re) := by
        rw [div_eq_mul_inv, Real.mul_rpow hLpos.le (by norm_num),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        have : (2 : ℝ) ^ (-(1 / 2 - s.re)) ≤ 8 := by
          calc _ ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 8 := by norm_num
        nlinarith [Real.rpow_nonneg hLpos.le (1 / 2 - s.re)]
      have hlog4 : Real.log (8 * ((L : ℝ) / 2)) ≤ Real.log (8 * (L : ℝ)) :=
        Real.log_le_log (by linarith) (by linarith)
      have hsq : (Real.log (8 * ((L : ℝ) / 2))) ^ 2 ≤ (Real.log (8 * (L : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog4 2
      have hnn : 0 ≤ (L : ℝ) ^ (1 / 2 - s.re) * (Real.log (8 * (L : ℝ))) ^ 2 := by positivity
      calc 512 * ((L : ℝ) / 2) ^ (1 / 2 - s.re) * (Real.log (8 * ((L : ℝ) / 2))) ^ 2
          ≤ 512 * (8 * (L : ℝ) ^ (1 / 2 - s.re)) * (Real.log (8 * (L : ℝ))) ^ 2 := by gcongr
        _ = 4096 * (L : ℝ) ^ (1 / 2 - s.re) * (Real.log (8 * (L : ℝ))) ^ 2 := by ring
    have hnn_B : 0 ≤ (L : ℝ) ^ (1 / 2 - s.re) * Real.log (8 * (L : ℝ)) := by positivity
    nlinarith
  have htri : ‖primeSum L (2 * L) s - mainTerm L (2 * L) Δ s‖ ≤
      ‖primeSum L (2 * L) s - smoothPrimeSum (L : ℝ) (2 * L : ℝ) Δ s‖ +
      ‖smoothPrimeSum (L : ℝ) (2 * L : ℝ) Δ s - mainTerm L (2 * L) Δ s‖ := by
    have heq : primeSum L (2 * L) s - mainTerm L (2 * L) Δ s =
        (primeSum L (2 * L) s - smoothPrimeSum (L : ℝ) (2 * L : ℝ) Δ s) +
        (smoothPrimeSum (L : ℝ) (2 * L : ℝ) Δ s - mainTerm L (2 * L) Δ s) := by ring
    rw [heq]; exact norm_add_le _ _
  have hsm' : ‖smoothPrimeSum (L : ℝ) (2 * L : ℝ) Δ s - mainTerm L (2 * L) Δ s‖ ≤
      (9600000 / δ0 ^ 2) * (L : ℝ) ^ (1 / 2 + δ0 - s.re) *
        Real.log (8 * (L : ℝ)) * (Real.log (2 + |s.im|) + Real.log (8 * (L : ℝ))) := by
    have h1 : ‖smoothPrimeSum (L : ℝ) (2 * L : ℝ) Δ s - mainTerm L (2 * L) Δ s‖ ≤
        (400000 / δ0 ^ 2) * (4 + 2 * Real.log ((2 * L : ℝ) / (L : ℝ))) *
        (4 * (L : ℝ) ^ (1 / 2 + δ0 - s.re)) * Real.log (2 + Δ⁻¹) *
        (Real.log (2 + |s.im|) + Real.log (2 + Δ⁻¹)) := by
      unfold mainTerm; push_cast; exact hsm
    refine h1.trans ?_
    have hlogt : 0 ≤ Real.log (2 + |s.im|) := Real.log_nonneg (by linarith [abs_nonneg s.im])
    have hlogd : 0 ≤ Real.log (2 + Δ⁻¹) := Real.log_nonneg (by linarith [inv_pos.mpr hΔ0])
    calc _ ≤ (400000 / δ0 ^ 2) * 6 * (4 * (L : ℝ) ^ (1 / 2 + δ0 - s.re)) *
              Real.log (8 * (L : ℝ)) * (Real.log (2 + |s.im|) + Real.log (8 * (L : ℝ))) := by
            gcongr
      _ = _ := by ring
  have hdisc' : 5000 * (L : ℝ) ^ (1 / 2 - s.re) * (Real.log (8 * (L : ℝ))) ^ 2 ≤
      (5000 / δ0 ^ 2) * (L : ℝ) ^ (1 / 2 + δ0 - s.re) *
        Real.log (8 * (L : ℝ)) * (Real.log (2 + |s.im|) + Real.log (8 * (L : ℝ))) := by
    have h1 : (1 : ℝ) ≤ 1 / δ0 ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have h2 : (L : ℝ) ^ (1 / 2 - s.re) ≤ (L : ℝ) ^ (1 / 2 + δ0 - s.re) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h3 : Real.log (8 * (L : ℝ)) ≤ Real.log (2 + |s.im|) + Real.log (8 * (L : ℝ)) := by
      linarith [Real.log_nonneg (show 1 ≤ 2 + |s.im| by linarith [abs_nonneg s.im])]
    calc 5000 * (L : ℝ) ^ (1 / 2 - s.re) * (Real.log (8 * (L : ℝ))) ^ 2
        = 5000 * 1 * (L : ℝ) ^ (1 / 2 - s.re) * Real.log (8 * (L : ℝ)) * Real.log (8 * (L : ℝ)) := by ring
      _ ≤ 5000 * (1 / δ0 ^ 2) * (L : ℝ) ^ (1 / 2 + δ0 - s.re) * Real.log (8 * (L : ℝ)) *
            (Real.log (2 + |s.im|) + Real.log (8 * (L : ℝ))) := by gcongr
      _ = _ := by ring
  have htot := htri.trans (add_le_add (hdisc.trans hdisc') hsm')
  refine htot.trans ?_
  have hnn : 0 ≤ (L : ℝ) ^ (1 / 2 + δ0 - s.re) * Real.log (8 * (L : ℝ)) *
      (Real.log (2 + |s.im|) + Real.log (8 * (L : ℝ))) / δ0 ^ 2 := by
    have : 0 ≤ Real.log (2 + |s.im|) := Real.log_nonneg (by linarith [abs_nonneg s.im])
    positivity
  calc _ = 9605000 * ((L : ℝ) ^ (1 / 2 + δ0 - s.re) * Real.log (8 * (L : ℝ)) *
            (Real.log (2 + |s.im|) + Real.log (8 * (L : ℝ))) / δ0 ^ 2) := by ring
    _ ≤ (4 * 10 ^ 7) * ((L : ℝ) ^ (1 / 2 + δ0 - s.re) * Real.log (8 * (L : ℝ)) *
            (Real.log (2 + |s.im|) + Real.log (8 * (L : ℝ))) / δ0 ^ 2) := by gcongr; norm_num
    _ = _ := by ring

lemma mainTerm_norm_bound {L : ℕ} (hL : 10000 ≤ L) {s : ℂ} (hlo : 0 ≤ s.re) (hhi : s.re ≤ 3) :
    ‖mainTerm L (2 * L) ((L : ℝ) ^ (-(1:ℝ)/2)) s‖ ≤
      432 * (L : ℝ) ^ (1 - s.re) / (1 + |s.im|) := by
  have hLR : (10000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  set Δ := (L : ℝ) ^ (-(1:ℝ)/2)
  have hΔ0 : 0 < Δ := by positivity
  have hΔ1 : Δ ≤ 1 / 4 := by
    have : (100 : ℝ) ≤ (L : ℝ) ^ ((1:ℝ)/2) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hLpos.le]; linarith
    rw [show Δ = ((L : ℝ) ^ ((1:ℝ)/2))⁻¹ by unfold Δ; rw [show (-(1:ℝ)/2 : ℝ) = -((1:ℝ)/2) by ring, Real.rpow_neg hLpos.le]]
    exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hΔσ : Δ * |1 - s.re| ≤ 1 := by
    have : |1 - s.re| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have hb1 := norm_B1_div_bound hΔ0 hΔσ (t := -s.im)
  have hb1' : ‖B1 Δ (1 - s)‖ ≤ 6 := by
    have heq : 1 - s = ((1 - s.re : ℝ) : ℂ) + ((-s.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [heq]; refine hb1.trans ?_
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg hΔ0.le (abs_nonneg (-s.im))])
  have hip := intervalPow_norm_bound hLpos (by linarith : (L : ℝ) < (2 * L : ℝ)) (1 - s)
  have hre : (1 - s).re = 1 - s.re := by simp
  have him : |(1 - s).im| = |s.im| := by simp
  have hlog2 : 4 + 2 * Real.log ((2 * L : ℝ) / (L : ℝ)) ≤ 6 := by
    rw [mul_div_cancel_right₀ _ hLpos.ne']
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hmax : max ((L : ℝ) ^ (1 - s.re)) ((2 * L : ℝ) ^ (1 - s.re)) ≤ 2 * (L : ℝ) ^ (1 - s.re) := by
    refine max_le (by linarith [Real.rpow_nonneg hLpos.le (1 - s.re)]) ?_
    by_cases hsgn : 0 ≤ 1 - s.re
    · rw [Real.mul_rpow (by norm_num) hLpos.le]
      have : (2 : ℝ) ^ (1 - s.re) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : 1 - s.re ≤ 1)
      nlinarith [Real.rpow_nonneg hLpos.le (1 - s.re)]
    · exact (Real.rpow_le_rpow_of_nonpos hLpos (by linarith) (by linarith)).trans
        (by linarith [Real.rpow_nonneg hLpos.le (1 - s.re)])
  rw [hre, him] at hip
  unfold mainTerm; push_cast; rw [norm_mul, norm_pow]
  calc ‖B1 Δ (1 - s)‖ ^ 2 * ‖intervalPow (L : ℝ) (2 * L : ℝ) (1 - s)‖
      ≤ 6 ^ 2 * ((4 + 2 * Real.log ((2 * L : ℝ) / (L : ℝ))) *
          max ((L : ℝ) ^ (1 - s.re)) ((2 * L : ℝ) ^ (1 - s.re)) / (1 + |s.im|)) := by gcongr
    _ ≤ 36 * (6 * (2 * (L : ℝ) ^ (1 - s.re)) / (1 + |s.im|)) := by
        have hlog_nn : 0 ≤ Real.log ((2 * L : ℝ) / (L : ℝ)) :=
          Real.log_nonneg (by rw [mul_div_cancel_right₀ _ hLpos.ne']; norm_num)
        have hmax_nn : 0 ≤ max ((L : ℝ) ^ (1 - s.re)) ((2 * L : ℝ) ^ (1 - s.re)) :=
          le_trans (Real.rpow_nonneg hLpos.le _) (le_max_left _ _)
        refine mul_le_mul (by norm_num)
          (div_le_div_of_nonneg_right (mul_le_mul hlog2 hmax hmax_nn (by norm_num)) (by positivity))
          (div_nonneg (mul_nonneg (by linarith) hmax_nn) (by positivity)) (by norm_num)
    _ = 432 * (L : ℝ) ^ (1 - s.re) / (1 + |s.im|) := by ring

lemma primeSum_zero_approx (hRH : RiemannHypothesis) {L : ℕ} (hL : 10000 ≤ L) :
    |(primeSum L (2 * L) 0).re - (L : ℝ)| ≤
      2 * 10 ^ 9 * (L : ℝ) ^ ((3:ℝ)/4) * (Real.log (8 * (L : ℝ))) ^ 2 := by
  have h := primeSum_approx_explicit hRH hL (δ0 := 1 / 4) (by norm_num) (by norm_num)
    (s := 0) (by norm_num) (by norm_num)
  have hLR : (10000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  set Δ := (L : ℝ) ^ (-(1:ℝ)/2)
  have hΔ0 : 0 < Δ := by positivity
  have hΔ1 : Δ ≤ 1 / 4 := by
    have : (100 : ℝ) ≤ (L : ℝ) ^ ((1:ℝ)/2) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hLpos.le]; linarith
    rw [show Δ = ((L : ℝ) ^ ((1:ℝ)/2))⁻¹ by unfold Δ; rw [show (-(1:ℝ)/2 : ℝ) = -((1:ℝ)/2) by ring, Real.rpow_neg hLpos.le]]
    exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hm_eq : mainTerm L (2 * L) Δ 0 = (B1 Δ 1) ^ 2 * (L : ℂ) := by
    unfold mainTerm intervalPow
    simp only [sub_zero, one_ne_zero, ↓reduceIte, Complex.cpow_one, Nat.cast_mul, Nat.cast_ofNat, div_one]
    push_cast; ring
  have hm_diff : ‖mainTerm L (2 * L) Δ 0 - (L : ℂ)‖ ≤ 3 := by
    rw [hm_eq, show (B1 Δ 1) ^ 2 * (L : ℂ) - (L : ℂ) = ((B1 Δ 1 - 1) * (B1 Δ 1 + 1)) * (L : ℂ) by ring,
      norm_mul, norm_mul, Complex.norm_natCast]
    have hb : ‖B1 Δ 1 - 1‖ ≤ Δ ^ 2 := by
      have h0 := norm_B1_sub_one_le hΔ0 (z := 1) (by simp; linarith)
      simpa only [norm_one, mul_one, one_pow] using h0
    have hΔsq : Δ ^ 2 = (L : ℝ)⁻¹ := by
      unfold Δ; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hLpos.le]; norm_num
      exact Real.rpow_neg_one (L : ℝ)
    have hadd : ‖B1 Δ 1 + 1‖ ≤ 3 := by
      have h0 := norm_add_le (B1 Δ 1 - 1) 2
      have hsub : B1 Δ 1 + 1 = (B1 Δ 1 - 1) + 2 := by ring
      rw [hsub]; refine h0.trans ?_; norm_num; nlinarith
    calc ‖B1 Δ 1 - 1‖ * ‖B1 Δ 1 + 1‖ * (L : ℝ)
        ≤ Δ ^ 2 * 3 * (L : ℝ) := by gcongr
      _ = 3 := by rw [hΔsq]; field_simp
  have hre_bd : |(primeSum L (2 * L) 0).re - (L : ℝ)| ≤ ‖primeSum L (2 * L) 0 - (L : ℂ)‖ := by
    have : (primeSum L (2 * L) 0 - (L : ℂ)).re = (primeSum L (2 * L) 0).re - (L : ℝ) := by simp
    rw [← this]; exact Complex.abs_re_le_norm _
  have hlog_ge : (1 : ℝ) ≤ Real.log (8 * (L : ℝ)) := by
    have he : Real.exp 1 ≤ 8 * (L : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (show (1:ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm).trans_le
      (Real.log_le_log (Real.exp_pos 1) he)
  have hlog2 : Real.log 2 ≤ Real.log (8 * (L : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have htri : ‖primeSum L (2 * L) 0 - (L : ℂ)‖ ≤
      ‖primeSum L (2 * L) 0 - mainTerm L (2 * L) Δ 0‖ + ‖mainTerm L (2 * L) Δ 0 - (L : ℂ)‖ := by
    have : primeSum L (2 * L) 0 - (L : ℂ) =
        (primeSum L (2 * L) 0 - mainTerm L (2 * L) Δ 0) + (mainTerm L (2 * L) Δ 0 - (L : ℂ)) := by ring
    rw [this]; exact norm_add_le _ _
  refine hre_bd.trans (htri.trans ?_)
  have h1 : 4 * 10 ^ 7 / (1 / 4 : ℝ) ^ 2 * (L : ℝ) ^ (1 / 2 + 1 / 4 - (0 : ℂ).re) *
      Real.log (8 * (L : ℝ)) * (Real.log (2 + |(0 : ℂ).im|) + Real.log (8 * (L : ℝ))) ≤
      1280000000 * (L : ℝ) ^ ((3:ℝ)/4) * (Real.log (8 * (L : ℝ))) ^ 2 := by
    simp only [Complex.zero_re, Complex.zero_im, abs_zero, add_zero, sub_zero]
    rw [show (1 / 2 + 1 / 4 : ℝ) = 3 / 4 by norm_num,
        show (4 * 10 ^ 7 : ℝ) / (1 / 4 : ℝ) ^ 2 = 640000000 by norm_num]
    have hl : Real.log 2 + Real.log (8 * (L : ℝ)) ≤ 2 * Real.log (8 * (L : ℝ)) := by linarith
    calc 640000000 * (L : ℝ) ^ ((3:ℝ)/4) * Real.log (8 * (L : ℝ)) * (Real.log 2 + Real.log (8 * (L : ℝ)))
        ≤ 640000000 * (L : ℝ) ^ ((3:ℝ)/4) * Real.log (8 * (L : ℝ)) * (2 * Real.log (8 * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 1280000000 * (L : ℝ) ^ ((3:ℝ)/4) * (Real.log (8 * (L : ℝ))) ^ 2 := by ring
  have h3 : (3 : ℝ) ≤ 10 ^ 8 * (L : ℝ) ^ ((3:ℝ)/4) * (Real.log (8 * (L : ℝ))) ^ 2 := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ ((3:ℝ)/4) := Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith
  linarith

end BH04
end
