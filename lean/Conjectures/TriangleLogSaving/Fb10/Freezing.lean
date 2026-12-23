import Mathlib
import Conjectures.TriangleLogSaving.Fb10.FreezingG

namespace Fb10
noncomputable section

open scoped BigOperators Classical ArithmeticFunction.vonMangoldt
open Finset

/-- Shared pointwise log-weight sandwich for `fSemi` (covers BOTH `D` and `A`). -/
theorem wConv_fSemi_sandwich {Y s n : ℕ} (hY : 1025 ≤ Y) (h100s : 100 * s ≤ Y)
    (hnlo : Y ≤ n) (hnhi : n < Y + s)
    (P : Finset ℕ) (isPred : ℕ → Prop)
    (hP_spec : ∀ p ∈ P, p.Prime ∧ Y < p ^ 3 ∧ p ^ 2 < boxD Y s)
    (hPred_iff : ∀ x ∈ Ioc (boxC Y) (boxD Y s),
      isPred x ↔ ∃ p₁ ∈ P, ∃ p₂ : ℕ, p₂.Prime ∧ p₁ < p₂ ∧ x = p₁ * p₂) :
    (1 - 5 / Real.log (Y : ℝ)) * (((Ioc (boxA Y s) (boxB Y)).filter fun q => q.Prime ∧ isPred (n - q)).card : ℝ) ≤
      wConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (fSemi Y (boxC Y) (boxD Y s) P) n ∧
    wConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (fSemi Y (boxC Y) (boxD Y s) P) n ≤
      (((Ioc (boxA Y s) (boxB Y)).filter fun q => q.Prime ∧ isPred (n - q)).card : ℝ) +
        16 * (Y : ℝ) ^ (3 / 4 : ℝ) * Real.log (Y : ℝ) := by
  set a := boxA Y s
  set b := boxB Y
  set c := boxC Y
  set d := boxD Y s
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hdY : d ≤ Y := by unfold d boxD; omega
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog5_lt : Real.log 5 < 2 := by
    have h5 : (5 : ℝ) < Real.exp 2 := by
      have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        Nat.factorial, Nat.cast_one, div_one, pow_one, Nat.cast_mul] at this
      norm_num at this; linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h5
  have hlogY_ge5 : 5 ≤ Real.log (Y : ℝ) := by
    rw [Real.le_log_iff_exp_le hY_pos]
    have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    have : (Real.exp 1) ^ 5 < 243 := by
      have hpos := Real.exp_pos 1
      calc (Real.exp 1) ^ 5 < 3 ^ 5 := pow_lt_pow_left₀ h1 hpos.le (by norm_num)
        _ = 243 := by norm_num
    have : (1025 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    linarith
  have hmem_cd : ∀ q ∈ Ioc a b, n - q ∈ Ioc c d := fun q hq =>
    (mem_box_implies_win h100s hY hnlo hnhi hq).2.2
  have hrew : wConv Y a b c d (fSemi Y c d P) n =
      ∑ q ∈ Ioc a b, (Λ q / Real.log (Y : ℝ)) * fSemi Y c d P (n - q) := by
    unfold wConv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [ite_eq_left (hmem_cd q hq)]; ring
  rw [hrew]
  constructor
  · -- Lower bound
    set Q := (Ioc a b).filter fun q => q.Prime ∧ isPred (n - q)
    calc (1 - 5 / Real.log (Y : ℝ)) * (Q.card : ℝ)
        = ∑ _q ∈ Q, (1 - 5 / Real.log (Y : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ Q, (Λ q / Real.log (Y : ℝ)) * fSemi Y c d P (n - q) := by
          refine Finset.sum_le_sum fun q hq => ?_
          rcases mem_filter.mp hq with ⟨hqI, hqp, hpred⟩
          have hxcd := hmem_cd q hqI
          obtain ⟨p₁, hp₁P, p₂, hp₂, hp12, heq⟩ := (hPred_iff (n - q) hxcd).mp hpred
          have hp₁_spec := hP_spec p₁ hp₁P
          have hdiv_eq : (n - q) / p₁ = p₂ := by rw [heq, Nat.mul_div_cancel_left _ hp₁_spec.1.pos]
          have hcond : p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁ := by
            rw [hdiv_eq]
            refine ⟨⟨p₂, heq⟩, max_lt hp12 ?_, ?_⟩
            · rw [Nat.div_lt_iff_lt_mul hp₁_spec.1.pos, mul_comm, ← heq]; exact (mem_Ioc.mp hxcd).1
            · rw [Nat.le_div_iff_mul_le hp₁_spec.1.pos, mul_comm, ← heq]; exact (mem_Ioc.mp hxcd).2
          have hf_ge : Λ p₂ / Real.log ((Y : ℝ) / (p₁ : ℝ)) ≤ fSemi Y c d P (n - q) := by
            unfold fSemi
            have hsingle := Finset.single_le_sum
              (f := fun p => if p ∣ n - q ∧ max p (c / p) < (n - q) / p ∧ (n - q) / p ≤ d / p
                then Λ ((n - q) / p) / Real.log ((Y : ℝ) / (p : ℝ)) else 0)
              (fun p hp => by
                split_ifs
                · have hsp := hP_spec p hp
                  have hhalf := log_div_p1_ge_half (by omega) hsp.1.pos (le_of_lt (hsp.2.2.trans_le hdY))
                  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith)
                · exact le_rfl)
              hp₁P
            rw [ite_eq_left hcond, hdiv_eq] at hsingle
            exact hsingle
          have hlog_Yp1_ge : Real.log (Y : ℝ) / 2 ≤ Real.log ((Y : ℝ) / (p₁ : ℝ)) :=
            log_div_p1_ge_half (by omega) hp₁_spec.1.pos (le_of_lt (hp₁_spec.2.2.trans_le hdY))
          have hlog_Yp1_pos : 0 < Real.log ((Y : ℝ) / (p₁ : ℝ)) := by linarith
          have hp2_lo : (Y : ℝ) / (5 * (p₁ : ℝ)) ≤ (p₂ : ℝ) := by
            have hq2 := (mem_Ioc.mp hqI).2; unfold b boxB at hq2
            have h5 : Y ≤ 5 * (p₁ * p₂) := by omega
            have h5R : (Y : ℝ) ≤ 5 * ((p₁ : ℝ) * (p₂ : ℝ)) := by exact_mod_cast h5
            have hp1_rpos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁_spec.1.pos
            rw [div_le_iff₀ (by positivity)]
            linarith
          have hlp2_ge : 1 - 4 / Real.log (Y : ℝ) ≤ Λ p₂ / Real.log ((Y : ℝ) / (p₁ : ℝ)) := by
            rw [ArithmeticFunction.vonMangoldt_apply_prime hp₂]
            have hp1_rpos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁_spec.1.pos
            have h1 := Real.log_le_log (by positivity) hp2_lo
            rw [show (Y : ℝ) / (5 * (p₁ : ℝ)) = ((Y : ℝ) / (p₁ : ℝ)) / 5 by ring,
              Real.log_div (by positivity) (by norm_num)] at h1
            have h2 : Real.log ((Y : ℝ) / (p₁ : ℝ)) - 2 ≤ Real.log (p₂ : ℝ) := by linarith
            have h3 : 2 / Real.log ((Y : ℝ) / (p₁ : ℝ)) ≤ 4 / Real.log (Y : ℝ) := by
              rw [div_le_div_iff₀ hlog_Yp1_pos hlogY_pos]; linarith
            rw [le_div_iff₀ hlog_Yp1_pos]
            have : (1 - 2 / Real.log ((Y : ℝ) / (p₁ : ℝ))) * Real.log ((Y : ℝ) / (p₁ : ℝ)) =
                Real.log ((Y : ℝ) / (p₁ : ℝ)) - 2 := by field_simp [hlog_Yp1_pos.ne']
            nlinarith
          have hlq_ge : 1 - 1 / Real.log (Y : ℝ) ≤ Λ q / Real.log (Y : ℝ) := by
            rw [ArithmeticFunction.vonMangoldt_apply_prime hqp]
            have hq_lo : (Y : ℝ) / 2 ≤ (q : ℝ) := by
              have := (mem_Ioc.mp hqI).1; unfold a boxA at this
              have : (Y : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (show Y ≤ 2 * q by omega)
              linarith
            have h1 := Real.log_le_log (by positivity) hq_lo
            rw [Real.log_div hY_pos.ne' (by norm_num)] at h1
            rw [le_div_iff₀ hlogY_pos]
            have : (1 - 1 / Real.log (Y : ℝ)) * Real.log (Y : ℝ) = Real.log (Y : ℝ) - 1 := by
              field_simp [hlogY_pos.ne']
            linarith
          have h1nn : 0 ≤ 1 - 1 / Real.log (Y : ℝ) := by
            have : 1 / Real.log (Y : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hlogY_pos.le
            linarith
          have h2nn : 0 ≤ 1 - 4 / Real.log (Y : ℝ) := by
            have : 4 / Real.log (Y : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hlogY_pos.le
            linarith
          have hprod := mul_le_mul hlq_ge (hlp2_ge.trans hf_ge) h2nn (by
            exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlogY_pos.le)
          have hmul_ge : 1 - 5 / Real.log (Y : ℝ) ≤
              (1 - 1 / Real.log (Y : ℝ)) * (1 - 4 / Real.log (Y : ℝ)) := by
            have : (1 - 1 / Real.log (Y : ℝ)) * (1 - 4 / Real.log (Y : ℝ)) =
                1 - 5 / Real.log (Y : ℝ) + 4 / (Real.log (Y : ℝ)) ^ 2 := by ring
            have : 0 ≤ 4 / (Real.log (Y : ℝ)) ^ 2 := by positivity
            linarith
          exact hmul_ge.trans hprod
      _ ≤ ∑ q ∈ Ioc a b, (Λ q / Real.log (Y : ℝ)) * fSemi Y c d P (n - q) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ =>
            mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlogY_pos.le)
              (fSemi_nonneg (by omega) hdY P hP_spec _)
  · -- Upper bound: split into prime `q` vs proper prime power `q`, and prime `p₂` vs proper prime power `p₂`.
    set B := (Icc 1 Y).filter fun k => ¬ k.Prime ∧ Λ k ≠ 0
    have hB_card := card_proper_prime_pows_le (show 2 ≤ Y by omega)
    have hsplit_q : ∑ q ∈ Ioc a b, (Λ q / Real.log (Y : ℝ)) * fSemi Y c d P (n - q) ≤
        (∑ q ∈ (Ioc a b).filter Nat.Prime, fSemi Y c d P (n - q)) +
          4 * (B.card : ℝ) := by
      have hpart : ∑ q ∈ Ioc a b, (Λ q / Real.log (Y : ℝ)) * fSemi Y c d P (n - q) =
          (∑ q ∈ (Ioc a b).filter Nat.Prime, (Λ q / Real.log (Y : ℝ)) * fSemi Y c d P (n - q)) +
          (∑ q ∈ (Ioc a b).filter (fun q => ¬ q.Prime), (Λ q / Real.log (Y : ℝ)) * fSemi Y c d P (n - q)) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hpart]
      refine add_le_add ?_ ?_
      · refine Finset.sum_le_sum fun q hq => ?_
        have hqI := mem_Ioc.mp (mem_filter.mp hq).1
        have hq_le : q ≤ Y := by unfold b boxB at hqI; omega
        have hq_pos : 0 < q := by unfold a boxA at hqI; omega
        have hlam_le1 : Λ q / Real.log (Y : ℝ) ≤ 1 := by
          rw [div_le_one hlogY_pos]
          exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast hq_pos) (by exact_mod_cast hq_le))
        exact mul_le_of_le_one_left (fSemi_nonneg (by omega) hdY P hP_spec _) hlam_le1
      · have hsub_B : ((Ioc a b).filter fun q => ¬ q.Prime ∧ Λ q ≠ 0) ⊆ B := by
          intro q hq
          rcases mem_filter.mp hq with ⟨hqI, hnp, hlam⟩
          have hqM := mem_Ioc.mp hqI
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by unfold a boxA at hqM; omega,
            by unfold b boxB at hqM; omega⟩, hnp, hlam⟩
        have hrew2 : ∑ q ∈ (Ioc a b).filter (fun q => ¬ q.Prime),
              (Λ q / Real.log (Y : ℝ)) * fSemi Y c d P (n - q) =
            ∑ q ∈ (Ioc a b).filter (fun q => ¬ q.Prime ∧ Λ q ≠ 0),
              (Λ q / Real.log (Y : ℝ)) * fSemi Y c d P (n - q) := by
          symm
          refine Finset.sum_subset (fun q hq => by
            rcases mem_filter.mp hq with ⟨h1, h2, _⟩; exact mem_filter.mpr ⟨h1, h2⟩) ?_
          intro q hq hnot
          have hlam : Λ q = 0 := by
            by_contra hne
            exact hnot (mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2, hne⟩)
          simp [hlam]
        rw [hrew2]
        calc ∑ q ∈ (Ioc a b).filter (fun q => ¬ q.Prime ∧ Λ q ≠ 0),
              (Λ q / Real.log (Y : ℝ)) * fSemi Y c d P (n - q)
            ≤ ∑ _q ∈ (Ioc a b).filter (fun q => ¬ q.Prime ∧ Λ q ≠ 0), (4 : ℝ) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hqI := (mem_filter.mp hq).1
              have hqM := mem_Ioc.mp hqI
              have hxM := mem_Ioc.mp (hmem_cd q hqI)
              have hlam1 : Λ q / Real.log (Y : ℝ) ≤ 1 := by
                rw [div_le_one hlogY_pos]
                exact ArithmeticFunction.vonMangoldt_le_log.trans
                  (Real.log_le_log (by exact_mod_cast (show 0 < q by unfold a boxA at hqM; omega))
                    (by exact_mod_cast (show q ≤ Y by unfold b boxB at hqM; omega)))
              have hf4 : fSemi Y c d P (n - q) ≤ 4 :=
                fSemi_le_four (by omega) hdY P hP_spec (by unfold c boxC at hxM; omega)
                  (by unfold d boxD at hxM; omega)
              calc (Λ q / Real.log (Y : ℝ)) * fSemi Y c d P (n - q)
                  ≤ 1 * 4 := mul_le_mul hlam1 hf4 (fSemi_nonneg (by omega) hdY P hP_spec _) zero_le_one
                _ = 4 := one_mul 4
          _ = (((Ioc a b).filter (fun q => ¬ q.Prime ∧ Λ q ≠ 0)).card : ℝ) * 4 := by
              simp [nsmul_eq_mul]
          _ ≤ (B.card : ℝ) * 4 := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub_B) (by norm_num)
          _ = 4 * (B.card : ℝ) := by ring
    -- Now bound `∑_{q ∈ (Ioc a b).filter Prime} fSemi Y c d P (n - q)`
    have hprime_q : ∑ q ∈ (Ioc a b).filter Nat.Prime, fSemi Y c d P (n - q) ≤
        (((Ioc a b).filter fun q => q.Prime ∧ isPred (n - q)).card : ℝ) +
          8 * (Y : ℝ) ^ (3 / 4 : ℝ) * Real.log (Y : ℝ) := by
      -- Split each term of `fSemi` into prime `p₂ = (n - q) / p₁` vs proper prime power `p₂`.
      have hterm_split : ∀ q ∈ (Ioc a b).filter Nat.Prime,
          fSemi Y c d P (n - q) ≤
            (if isPred (n - q) then (1 : ℝ) else 0) +
            ∑ p₁ ∈ P, if p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁ ∧
              ¬ ((n - q) / p₁).Prime ∧ Λ ((n - q) / p₁) ≠ 0 then (2 : ℝ) else 0 := by
        intro q hq
        have hqI := (mem_filter.mp hq).1
        have hxcd := hmem_cd q hqI
        unfold fSemi
        have hsum_split :
            (∑ p₁ ∈ P, if p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁
              then Λ ((n - q) / p₁) / Real.log ((Y : ℝ) / (p₁ : ℝ)) else 0) =
            (∑ p₁ ∈ P, if p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁ ∧
              ((n - q) / p₁).Prime
              then Λ ((n - q) / p₁) / Real.log ((Y : ℝ) / (p₁ : ℝ)) else 0) +
            (∑ p₁ ∈ P, if p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁ ∧
              ¬ ((n - q) / p₁).Prime
              then Λ ((n - q) / p₁) / Real.log ((Y : ℝ) / (p₁ : ℝ)) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          by_cases h1 : p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁
          · by_cases h2 : ((n - q) / p₁).Prime
            · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2.1, h1.2.2, h2⟩, ite_eq_right (fun hc => hc.2.2.2 h2), add_zero]
            · rw [ite_eq_left h1, ite_eq_right (fun hc => h2 hc.2.2.2), ite_eq_left ⟨h1.1, h1.2.1, h1.2.2, h2⟩, zero_add]
          · rw [ite_eq_right h1, ite_eq_right (fun hc => h1 ⟨hc.1, hc.2.1, hc.2.2.1⟩),
              ite_eq_right (fun hc => h1 ⟨hc.1, hc.2.1, hc.2.2.1⟩), add_zero]
        rw [hsum_split]
        refine add_le_add ?_ ?_
        · -- Prime `p₂` sum: at most ONE `p₁ ∈ P` satisfies it, and only if `isPred (n - q)`!
          set S1 := P.filter fun p₁ =>
            p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁ ∧ ((n - q) / p₁).Prime
          rw [← Finset.sum_filter]
          change ∑ p₁ ∈ S1, Λ ((n - q) / p₁) / Real.log ((Y : ℝ) / (p₁ : ℝ)) ≤ _
          by_cases hne : S1.Nonempty
          · obtain ⟨p₁, hp₁⟩ := hne
            rcases mem_filter.mp hp₁ with ⟨hp₁P, hdvd, hgt, hle, hp₂pr⟩
            have hp₁_spec := hP_spec p₁ hp₁P
            have heq : n - q = p₁ * ((n - q) / p₁) := (Nat.mul_div_cancel' hdvd).symm
            have hpred : isPred (n - q) :=
              (hPred_iff (n - q) hxcd).mpr ⟨p₁, hp₁P, (n - q) / p₁, hp₂pr,
                lt_of_le_of_lt (le_max_left _ _) hgt, heq⟩
            rw [ite_eq_left hpred]
            have huniq : S1 = {p₁} := by
              ext r
              simp only [mem_singleton]
              constructor
              · intro hr
                rcases mem_filter.mp hr with ⟨hrP, hrdvd, hrgt, _, hrpr⟩
                have hr_spec := hP_spec r hrP
                have hreq : n - q = r * ((n - q) / r) := (Nat.mul_div_cancel' hrdvd).symm
                exact (unique_semiprime_eq hr_spec.1 hrpr hp₁_spec.1 hp₂pr
                  (lt_of_le_of_lt (le_max_left _ _) hrgt)
                  (lt_of_le_of_lt (le_max_left _ _) hgt) (hreq.symm.trans heq)).1
              · rintro rfl; exact hp₁
            rw [huniq, Finset.sum_singleton]
            have hlog_Yp1_pos : 0 < Real.log ((Y : ℝ) / (p₁ : ℝ)) := by
              have := log_div_p1_ge_half (by omega) hp₁_spec.1.pos (le_of_lt (hp₁_spec.2.2.trans_le hdY))
              linarith
            rw [div_le_one hlog_Yp1_pos]
            have hdiv_le : (((n - q) / p₁ : ℕ) : ℝ) ≤ (Y : ℝ) / (p₁ : ℝ) := by
              rw [le_div_iff₀ (by exact_mod_cast hp₁_spec.1.pos)]
              have h1 : (n - q) / p₁ * p₁ ≤ d := (Nat.le_div_iff_mul_le hp₁_spec.1.pos).mp hle
              exact_mod_cast h1.trans hdY
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast hp₂pr.pos) hdiv_le)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
            split_ifs <;> norm_num
        · -- Proper prime power `p₂` sum: each nonzero term is `≤ 2`.
          refine Finset.sum_le_sum fun p₁ hp₁P => ?_
          have hp₁_spec := hP_spec p₁ hp₁P
          have hhalf := log_div_p1_ge_half (by omega) hp₁_spec.1.pos (le_of_lt (hp₁_spec.2.2.trans_le hdY))
          have hlog_Yp1_pos : 0 < Real.log ((Y : ℝ) / (p₁ : ℝ)) := by linarith
          by_cases h1 : p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁ ∧
              ¬ ((n - q) / p₁).Prime
          · by_cases hlam : Λ ((n - q) / p₁) = 0
            · simp [h1, hlam]
            · simp only [h1, hlam, not_false_eq_true, ne_eq, and_self, ↓reduceIte]
              have hxdiv_pos : 0 < (n - q) / p₁ := by have := h1.2.1; omega
              have hxdiv_le : (((n - q) / p₁ : ℕ) : ℝ) ≤ (Y : ℝ) := by
                exact_mod_cast (Nat.div_le_self (n - q) p₁).trans (by
                  have := (mem_Ioc.mp hxcd).2; omega)
              have hlam_le : Λ ((n - q) / p₁) ≤ Real.log (Y : ℝ) :=
                ArithmeticFunction.vonMangoldt_le_log.trans
                  (Real.log_le_log (by exact_mod_cast hxdiv_pos) hxdiv_le)
              calc Λ ((n - q) / p₁) / Real.log ((Y : ℝ) / (p₁ : ℝ))
                  ≤ Real.log (Y : ℝ) / (Real.log (Y : ℝ) / 2) :=
                    div_le_div₀ hlogY_pos.le hlam_le (by positivity) hhalf
                _ = 2 := by field_simp [hlogY_pos.ne']
          · rw [ite_eq_right h1, ite_eq_right (fun hc => h1 ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩)]
      -- Sum `hterm_split` over `q ∈ (Ioc a b).filter Nat.Prime` and swap the second sum!
      calc ∑ q ∈ (Ioc a b).filter Nat.Prime, fSemi Y c d P (n - q)
          ≤ ∑ q ∈ (Ioc a b).filter Nat.Prime,
              ((if isPred (n - q) then (1 : ℝ) else 0) +
               ∑ p₁ ∈ P, if p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁ ∧
                 ¬ ((n - q) / p₁).Prime ∧ Λ ((n - q) / p₁) ≠ 0 then (2 : ℝ) else 0) :=
            Finset.sum_le_sum hterm_split
        _ = (((Ioc a b).filter fun q => q.Prime ∧ isPred (n - q)).card : ℝ) +
            ∑ p₁ ∈ P, ∑ q ∈ (Ioc a b).filter Nat.Prime,
              (if p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁ ∧
                ¬ ((n - q) / p₁).Prime ∧ Λ ((n - q) / p₁) ≠ 0 then (2 : ℝ) else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_boole, Finset.filter_filter]
        _ ≤ (((Ioc a b).filter fun q => q.Prime ∧ isPred (n - q)).card : ℝ) +
            ∑ p₁ ∈ P, 4 * Real.sqrt ((Y : ℝ) / (p₁ : ℝ)) * Real.log (Y : ℝ) := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun p₁ hp₁P => ?_)
            have hp₁_spec := hP_spec p₁ hp₁P
            have hp1_le_sqrt : p₁ ≤ ⌊Real.sqrt (Y : ℝ)⌋₊ := by
              refine Nat.le_floor ?_
              rw [Real.le_sqrt (Nat.cast_nonneg p₁) hY_pos.le]
              exact_mod_cast (le_of_lt (hp₁_spec.2.2.trans_le hdY))
            set Np := d / p₁
            have hNp_ge2 : 2 ≤ Np := by
              have h1 : p₁ ^ 2 < d := hp₁_spec.2.2
              have h2 : 2 * p₁ ≤ d := by
                have := hp₁_spec.1.two_le; nlinarith
              exact (Nat.le_div_iff_mul_le hp₁_spec.1.pos).mpr h2
            set Bp := (Icc 1 Np).filter fun k => ¬ k.Prime ∧ Λ k ≠ 0
            set Qp := ((Ioc a b).filter Nat.Prime).filter fun q =>
              p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁ ∧
                ¬ ((n - q) / p₁).Prime ∧ Λ ((n - q) / p₁) ≠ 0
            have hinj : Set.InjOn (fun q => (n - q) / p₁) (Qp : Set ℕ) := by
              intro q₁ hq₁ q₂ hq₂ heq
              have h1 := mem_filter.mp hq₁
              have h2 := mem_filter.mp hq₂
              have h1_le : q₁ ≤ n := by have := (mem_Ioc.mp (mem_filter.mp h1.1).1).2; unfold b boxB at this; omega
              have h2_le : q₂ ≤ n := by have := (mem_Ioc.mp (mem_filter.mp h2.1).1).2; unfold b boxB at this; omega
              have hm1 := Nat.mul_div_cancel' h1.2.1
              have hm2 := Nat.mul_div_cancel' h2.2.1
              dsimp only at heq
              have : n - q₁ = n - q₂ := by rw [← hm1, ← hm2, heq]
              omega
            have hcard_le : Qp.card ≤ Bp.card := by
              refine card_le_card_of_injOn (fun q => (n - q) / p₁) ?_ hinj
              intro q hq
              rcases mem_filter.mp hq with ⟨_, _, hgt, hle, hnp, hlam⟩
              have hge1 : 1 ≤ (n - q) / p₁ := by
                have := lt_of_le_of_lt (le_max_left _ _) hgt; omega
              exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hge1, hle⟩, hnp, hlam⟩
            have hBp := card_proper_prime_pows_le hNp_ge2
            have hNp_le : (Np : ℝ) ≤ (Y : ℝ) / (p₁ : ℝ) := by
              rw [le_div_iff₀ (by exact_mod_cast hp₁_spec.1.pos)]
              exact_mod_cast (Nat.div_mul_le_self d p₁).trans hdY
            have hlogNp : Real.log (Np : ℝ) ≤ Real.log (Y : ℝ) :=
              Real.log_le_log (by exact_mod_cast (show 0 < Np by omega))
                (by exact_mod_cast (Nat.div_le_self d p₁).trans hdY)
            have hrew_sum : (∑ q ∈ (Ioc a b).filter Nat.Prime,
                if p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁ ∧
                  ¬ ((n - q) / p₁).Prime ∧ Λ ((n - q) / p₁) ≠ 0 then (2 : ℝ) else 0) =
                2 * (Qp.card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            rw [hrew_sum]
            calc 2 * (Qp.card : ℝ) ≤ 2 * (Bp.card : ℝ) := by gcongr
              _ ≤ 2 * (2 * Real.sqrt (Np : ℝ) * Real.log (Np : ℝ)) := by gcongr
              _ ≤ 2 * (2 * Real.sqrt ((Y : ℝ) / (p₁ : ℝ)) * Real.log (Y : ℝ)) := by
                  have : Real.sqrt (Np : ℝ) ≤ Real.sqrt ((Y : ℝ) / (p₁ : ℝ)) :=
                    Real.sqrt_le_sqrt hNp_le
                  gcongr
              _ = 4 * Real.sqrt ((Y : ℝ) / (p₁ : ℝ)) * Real.log (Y : ℝ) := by ring
        _ ≤ (((Ioc a b).filter fun q => q.Prime ∧ isPred (n - q)).card : ℝ) +
            8 * (Y : ℝ) ^ (3 / 4 : ℝ) * Real.log (Y : ℝ) := by
            refine add_le_add le_rfl ?_
            have hP_sub : P ⊆ Finset.Icc 1 ⌊Real.sqrt (Y : ℝ)⌋₊ := by
              intro p hp
              have hsp := hP_spec p hp
              refine mem_Icc.mpr ⟨hsp.1.pos, Nat.le_floor ?_⟩
              rw [Real.le_sqrt (Nat.cast_nonneg p) hY_pos.le]
              exact_mod_cast (le_of_lt (hsp.2.2.trans_le hdY))
            calc ∑ p₁ ∈ P, 4 * Real.sqrt ((Y : ℝ) / (p₁ : ℝ)) * Real.log (Y : ℝ)
                = 4 * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) *
                    ∑ p₁ ∈ P, (1 : ℝ) / Real.sqrt (p₁ : ℝ) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun p₁ _ => ?_
                  rw [Real.sqrt_div hY_pos.le]; ring
              _ ≤ 4 * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) *
                    ∑ k ∈ Finset.Icc 1 ⌊Real.sqrt (Y : ℝ)⌋₊, (1 : ℝ) / Real.sqrt (k : ℝ) :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun _ _ _ => by positivity))
                    (by positivity)
              _ ≤ 4 * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) *
                    (2 * Real.sqrt (⌊Real.sqrt (Y : ℝ)⌋₊ : ℝ)) := by
                  gcongr; exact sum_inv_sqrt_le _
              _ ≤ 4 * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) *
                    (2 * Real.sqrt (Real.sqrt (Y : ℝ))) := by
                  have hfl : (⌊Real.sqrt (Y : ℝ)⌋₊ : ℝ) ≤ Real.sqrt (Y : ℝ) :=
                    Nat.floor_le (Real.sqrt_nonneg _)
                  gcongr
              _ = 8 * (Y : ℝ) ^ (3 / 4 : ℝ) * Real.log (Y : ℝ) := by
                  have hprod : Real.sqrt (Y : ℝ) * Real.sqrt (Real.sqrt (Y : ℝ)) =
                      (Y : ℝ) ^ (3 / 4 : ℝ) := by
                    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hY_pos.le,
                      ← Real.rpow_add hY_pos]; norm_num
                  calc 4 * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) * (2 * Real.sqrt (Real.sqrt (Y : ℝ)))
                      = 8 * (Real.sqrt (Y : ℝ) * Real.sqrt (Real.sqrt (Y : ℝ))) * Real.log (Y : ℝ) := by ring
                    _ = 8 * (Y : ℝ) ^ (3 / 4 : ℝ) * Real.log (Y : ℝ) := by rw [hprod]
    have hsqrt_le : Real.sqrt (Y : ℝ) ≤ (Y : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Y by omega)) (by norm_num)
    calc ∑ q ∈ Ioc a b, (Λ q / Real.log (Y : ℝ)) * fSemi Y c d P (n - q)
        ≤ (∑ q ∈ (Ioc a b).filter Nat.Prime, fSemi Y c d P (n - q)) + 4 * (B.card : ℝ) := hsplit_q
      _ ≤ (((Ioc a b).filter fun q => q.Prime ∧ isPred (n - q)).card : ℝ) +
            8 * (Y : ℝ) ^ (3 / 4 : ℝ) * Real.log (Y : ℝ) +
            4 * (2 * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ)) := by linarith
      _ ≤ (((Ioc a b).filter fun q => q.Prime ∧ isPred (n - q)).card : ℝ) +
            16 * (Y : ℝ) ^ (3 / 4 : ℝ) * Real.log (Y : ℝ) := by
          have : 4 * (2 * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ)) ≤
              8 * (Y : ℝ) ^ (3 / 4 : ℝ) * Real.log (Y : ℝ) := by
            have := mul_le_mul_of_nonneg_right hsqrt_le hlogY_pos.le
            linarith
          linarith

/-- Specialization of `wConv_fSemi_sandwich` to `Drect` and `Arect`. -/
theorem wConv_fD_sandwich {Y s n : ℕ} (hY : 1025 ≤ Y) (h100s : 100 * s ≤ Y)
    (hnlo : Y ≤ n) (hnhi : n < Y + s) :
    (1 - 5 / Real.log (Y : ℝ)) * (Drect Y s n : ℝ) ≤
      wConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (fD Y (boxC Y) (boxD Y s)) n ∧
    wConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (fD Y (boxC Y) (boxD Y s)) n ≤
      (Drect Y s n : ℝ) + 16 * (Y : ℝ) ^ (3 / 4 : ℝ) * Real.log (Y : ℝ) := by
  refine wConv_fSemi_sandwich hY h100s hnlo hnhi (PsetD Y (boxD Y s)) (isD Y) ?_ ?_
  · intro p hp
    rcases mem_filter.mp hp with ⟨hpI, hpp, hsq⟩
    exact ⟨hpp, gt_cube_iff_floor_lt.mp (mem_Ioc.mp hpI).1, hsq⟩
  · intro x hx
    constructor
    · rintro ⟨p₁, p₂, hp₁, hp₂, hp1Y, hp12, heq⟩
      have hsq : p₁ ^ 2 < boxD Y s := by
        calc p₁ ^ 2 = p₁ * p₁ := by ring
          _ < p₁ * p₂ := Nat.mul_lt_mul_of_pos_left hp12 hp₁.pos
          _ = x := heq.symm
          _ ≤ boxD Y s := (mem_Ioc.mp hx).2
      have hp1_le : p₁ ≤ boxD Y s := by have := hp₁.one_lt.le; nlinarith
      exact ⟨p₁, mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt_cube_iff_floor_lt.mpr hp1Y, hp1_le⟩, hp₁, hsq⟩,
        p₂, hp₂, hp12, heq⟩
    · rintro ⟨p₁, hp₁P, p₂, hp₂, hp12, heq⟩
      rcases mem_filter.mp hp₁P with ⟨hpI, hp₁, _⟩
      exact ⟨p₁, p₂, hp₁, hp₂, gt_cube_iff_floor_lt.mp (mem_Ioc.mp hpI).1, hp12, heq⟩

theorem wConv_fA_sandwich {Y s n : ℕ} (hY : 1025 ≤ Y) (h100s : 100 * s ≤ Y)
    (hnlo : Y ≤ n) (hnhi : n < Y + s) :
    (1 - 5 / Real.log (Y : ℝ)) * (Arect Y s n : ℝ) ≤
      wConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (fA Y (boxC Y) (boxD Y s)) n ∧
    wConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (fA Y (boxC Y) (boxD Y s)) n ≤
      (Arect Y s n : ℝ) + 16 * (Y : ℝ) ^ (3 / 4 : ℝ) * Real.log (Y : ℝ) := by
  refine wConv_fSemi_sandwich hY h100s hnlo hnhi (PsetA Y (boxD Y s)) (isA Y) ?_ ?_
  · intro p hp
    rcases mem_filter.mp hp with ⟨hpI, hpp, _, hsq⟩
    exact ⟨hpp, gt_cube_iff_floor_lt.mp (mem_Ioc.mp hpI).1, hsq⟩
  · intro x hx
    constructor
    · rintro ⟨p₁, p₂, hp₁, hp₂, hp1Y, hp15, hp12, heq⟩
      have hsq : p₁ ^ 2 < boxD Y s := by
        calc p₁ ^ 2 = p₁ * p₁ := by ring
          _ < p₁ * p₂ := Nat.mul_lt_mul_of_pos_left hp12 hp₁.pos
          _ = x := heq.symm
          _ ≤ boxD Y s := (mem_Ioc.mp hx).2
      have hp1_le : p₁ ≤ boxD Y s := by have := hp₁.one_lt.le; nlinarith
      exact ⟨p₁, mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt_cube_iff_floor_lt.mpr hp1Y, hp1_le⟩, hp₁, hp15, hsq⟩,
        p₂, hp₂, hp12, heq⟩
    · rintro ⟨p₁, hp₁P, p₂, hp₂, hp12, heq⟩
      rcases mem_filter.mp hp₁P with ⟨hpI, hp₁, hp15, _⟩
      exact ⟨p₁, p₂, hp₁, hp₂, gt_cube_iff_floor_lt.mp (mem_Ioc.mp hpI).1, hp15, hp12, heq⟩

end
end Fb10
