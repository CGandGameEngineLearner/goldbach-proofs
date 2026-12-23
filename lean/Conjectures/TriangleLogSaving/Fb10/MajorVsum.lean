import Mathlib
import Conjectures.TriangleLogSaving.Fb10.Defs
import Conjectures.TriangleLogSaving.Fb10.GrhPrimes
import Conjectures.TriangleLogSaving.Fb10.Freezing
import Conjectures.TriangleLogSaving.Fb10.MinorArcs

namespace Fb10
noncomputable section

open scoped BigOperators Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open Finset MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory

/-- Exponential sum of `1` on `Ioc u v`. -/
def Vsum (u v : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ Ioc u v, e (β * (k : ℝ))

lemma continuous_Vsum (u v : ℕ) : Continuous (Vsum u v) := by
  unfold Vsum
  exact continuous_finsetSum _ fun _ _ => continuous_e.comp (continuous_id.mul continuous_const)

lemma periodic_Vsum (u v : ℕ) : Function.Periodic (Vsum u v) 1 := by
  intro β; unfold Vsum
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := e_periodic_mul_nat k β
  dsimp only at h
  exact h

/-- `‖e β - 1‖ = 2 * |sin (π * β)|`. -/
lemma norm_e_sub_one (β : ℝ) : ‖e β - 1‖ = 2 * |Real.sin (Real.pi * β)| := by
  have h1 : e β - 1 = e (β / 2) * (e (β / 2) - e (-(β / 2))) := by
    rw [mul_sub, ← e_add, ← e_add]
    have ha : β / 2 + β / 2 = β := by ring
    have hb : β / 2 + -(β / 2) = 0 := by ring
    rw [ha, hb, e_zero]
  have h2 : e (β / 2) - e (-(β / 2)) = 2 * Complex.I * (Real.sin (Real.pi * β) : ℂ) := by
    unfold e
    have harg1 : (2 : ℂ) * (Real.pi : ℂ) * ((β / 2 : ℝ) : ℂ) * Complex.I =
        ((Real.pi * β : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have harg2 : (2 : ℂ) * (Real.pi : ℂ) * ((-(β / 2) : ℝ) : ℂ) * Complex.I =
        -(((Real.pi * β : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [harg1, harg2, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    have hsin : Complex.sin ((Real.pi * β : ℝ) : ℂ) = (Real.sin (Real.pi * β) : ℂ) :=
      (Complex.ofReal_sin (Real.pi * β)).symm
    rw [hsin]
    ring
  rw [h1, norm_mul, norm_e, one_mul, h2, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma norm_e_sub_one_le (β : ℝ) : ‖e β - 1‖ ≤ 2 * Real.pi * |β| := by
  rw [norm_e_sub_one]
  have h1 : |Real.sin (Real.pi * β)| ≤ |Real.pi * β| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at h1
  linarith

lemma norm_e_sub_one_ge {β : ℝ} (hβ : |β| ≤ 1 / 2) : 4 * |β| ≤ ‖e β - 1‖ := by
  rw [norm_e_sub_one]
  have harg_nn : 0 ≤ Real.pi * |β| := mul_nonneg Real.pi_pos.le (abs_nonneg β)
  have harg_le : Real.pi * |β| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin harg_nn harg_le
  have habs_sin : Real.sin (Real.pi * |β|) = |Real.sin (Real.pi * β)| := by
    by_cases h0 : 0 ≤ β
    · rw [abs_of_nonneg h0] at harg_le ⊢
      have hsn : 0 ≤ Real.sin (Real.pi * β) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0) (by linarith [Real.pi_pos])
      exact (abs_of_nonneg hsn).symm
    · push Not at h0
      rw [abs_of_neg h0] at harg_le ⊢
      have hsn : 0 ≤ Real.sin (Real.pi * -β) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (by linarith))
          (by linarith [Real.pi_pos])
      rw [mul_neg, Real.sin_neg] at hsn ⊢
      rw [← abs_neg (Real.sin (Real.pi * β)), abs_of_nonneg hsn]
  rw [← habs_sin]
  have hsimp : 2 / Real.pi * (Real.pi * |β|) = 2 * |β| := by field_simp [Real.pi_pos.ne']
  linarith

/-- Geometric series bound for `Vsum u v β`. -/
lemma norm_Vsum_le_inv {u v : ℕ} (huv : u ≤ v) {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ 1 / 2) :
    ‖Vsum u v β‖ ≤ 1 / (2 * |β|) := by
  have htel : (e β - 1) * Vsum u v β = e (β * ((v + 1 : ℕ) : ℝ)) - e (β * ((u + 1 : ℕ) : ℝ)) := by
    unfold Vsum
    have hind : ∀ m : ℕ, (e β - 1) * ∑ k ∈ Ioc u (u + m), e (β * (k : ℝ)) =
        e (β * ((u + m + 1 : ℕ) : ℝ)) - e (β * ((u + 1 : ℕ) : ℝ)) := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.add_zero, Finset.Ioc_self, Finset.sum_empty, mul_zero, sub_self]
      | succ r ih =>
        have hIoc : Ioc u (u + (r + 1)) = insert (u + r + 1) (Ioc u (u + r)) := by
          ext k; simp only [mem_Ioc, mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp), mul_add, ih]
        have hstep : (e β - 1) * e (β * ((u + r + 1 : ℕ) : ℝ)) =
            e (β * ((u + (r + 1) + 1 : ℕ) : ℝ)) - e (β * ((u + r + 1 : ℕ) : ℝ)) := by
          rw [sub_mul, one_mul, ← e_add]
          congr 2; push_cast; ring
        rw [hstep]; ring
    have hvm : u + (v - u) = v := by omega
    simpa [hvm] using hind (v - u)
  have hnorm_prod : ‖e β - 1‖ * ‖Vsum u v β‖ ≤ 2 := by
    rw [← norm_mul, htel]
    calc ‖e (β * ((v + 1 : ℕ) : ℝ)) - e (β * ((u + 1 : ℕ) : ℝ))‖
        ≤ ‖e (β * ((v + 1 : ℕ) : ℝ))‖ + ‖e (β * ((u + 1 : ℕ) : ℝ))‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_e, norm_e]
      _ = 2 := by norm_num
  have hge := norm_e_sub_one_ge hβ
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ0
  have hmul : (4 * |β|) * ‖Vsum u v β‖ ≤ 2 :=
    (mul_le_mul_of_nonneg_right hge (norm_nonneg _)).trans hnorm_prod
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma norm_Vsum_le_card (u v : ℕ) (β : ℝ) : ‖Vsum u v β‖ ≤ ((v - u : ℕ) : ℝ) := by
  unfold Vsum
  calc ‖∑ k ∈ Ioc u v, e (β * (k : ℝ))‖
      ≤ ∑ k ∈ Ioc u v, ‖e (β * (k : ℝ))‖ := norm_sum_le _ _
    _ = ∑ _k ∈ Ioc u v, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_e _
    _ = ((Ioc u v).card : ℝ) := by simp
    _ = ((v - u : ℕ) : ℝ) := by rw [Nat.card_Ioc]

lemma norm_Vsum_mul_one_add_le {u v Y : ℕ} (huv : u ≤ v) (hvY : v ≤ Y) {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    (1 + 2 * Real.pi * (Y : ℝ) * |β|) * ‖Vsum u v β‖ ≤ 8 * (Y : ℝ) := by
  have hpi : Real.pi < 7 / 2 := by linarith [Real.pi_lt_d2]
  by_cases hY0 : Y = 0
  · subst hY0
    have hv0 : v = 0 := by omega
    have hu0 : u = 0 := by omega
    subst hv0; subst hu0; simp [Vsum, Finset.Ioc_self]
  · have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hY0
    by_cases hsmall : |β| ≤ 1 / (Y : ℝ)
    · have h1 : 1 + 2 * Real.pi * (Y : ℝ) * |β| ≤ 8 := by
        have hYβ : (Y : ℝ) * |β| ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hsmall hY_pos.le
          rwa [mul_one_div_cancel hY_pos.ne'] at this
        nlinarith [Real.pi_pos]
      have h2 : ‖Vsum u v β‖ ≤ (Y : ℝ) :=
        (norm_Vsum_le_card u v β).trans (by exact_mod_cast (Nat.sub_le v u).trans hvY)
      exact mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    · push Not at hsmall
      have hβ0 : β ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hsmall; linarith [div_pos one_pos hY_pos]
      have hβ_pos : 0 < |β| := abs_pos.mpr hβ0
      have hinv := norm_Vsum_le_inv huv hβ0 hβ
      have h1 : 1 / (2 * |β|) ≤ (Y : ℝ) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_lt_iff₀ hY_pos).mp hsmall
        linarith
      calc (1 + 2 * Real.pi * (Y : ℝ) * |β|) * ‖Vsum u v β‖
          ≤ (1 + 2 * Real.pi * (Y : ℝ) * |β|) * (1 / (2 * |β|)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 1 / (2 * |β|) + Real.pi * (Y : ℝ) := by field_simp [hβ_pos.ne']
        _ ≤ (Y : ℝ) / 2 + (7 / 2) * (Y : ℝ) := by nlinarith
        _ ≤ 8 * (Y : ℝ) := by linarith

/-- Complex discrete Abel summation on `Ioc u v`. -/
lemma norm_sum_mul_e_le {u v : ℕ} (huv : u ≤ v) (d : ℕ → ℝ) (β : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hpref : ∀ t, u ≤ t → t ≤ v → |∑ k ∈ Ioc u t, d k| ≤ M) :
    ‖∑ k ∈ Ioc u v, (d k : ℂ) * e (β * (k : ℝ))‖ ≤
      (1 + 2 * Real.pi * ((v - u : ℕ) : ℝ) * |β|) * M := by
  let S : ℕ → ℝ := fun t => ∑ k ∈ Ioc u t, d k
  have htel : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Ioc u (u + m), (d k : ℂ) * e (β * (k : ℝ)) =
        (S (u + m) : ℂ) * e (β * ((u + m : ℕ) : ℝ)) +
          ∑ k ∈ Ico (u + 1) (u + m), (S k : ℂ) *
            (e (β * (k : ℝ)) - e (β * ((k + 1 : ℕ) : ℝ))) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases hr : r = 0
      · subst hr
        have hIoc : Ioc u (u + 1) = {u + 1} := by
          ext k; simp only [mem_Ioc, mem_singleton]; omega
        simp [hIoc, S]
      · have hr1 : 1 ≤ r := by omega
        have hIoc : Ioc u (u + (r + 1)) = insert (u + r + 1) (Ioc u (u + r)) := by
          ext k; simp only [mem_Ioc, mem_insert]; omega
        have hIco : Ico (u + 1) (u + (r + 1)) = insert (u + r) (Ico (u + 1) (u + r)) := by
          ext k; simp only [mem_Ico, mem_insert]; omega
        have hnot1 : u + r + 1 ∉ Ioc u (u + r) := by simp
        have hnot2 : u + r ∉ Ico (u + 1) (u + r) := by simp
        have hS_step : S (u + (r + 1)) = S (u + r) + d (u + r + 1) := by
          dsimp only [S]
          rw [hIoc, Finset.sum_insert hnot1, add_comm]
        rw [hIoc, Finset.sum_insert hnot1, ih hr1, hIco, Finset.sum_insert hnot2,
          hS_step, show u + (r + 1) = u + r + 1 by omega]
        push_cast; ring
  by_cases hEq : u = v
  · subst hEq; simp only [Ioc_self, sum_empty, norm_zero]; positivity
  · set m := v - u
    have hm : 1 ≤ m := by omega
    have hum : u + m = v := by omega
    rw [← hum, htel m hm]
    have hdiff_norm : ∀ k : ℕ, ‖e (β * (k : ℝ)) - e (β * ((k + 1 : ℕ) : ℝ))‖ ≤ 2 * Real.pi * |β| := by
      intro k
      have h1 : e (β * (k : ℝ)) - e (β * ((k + 1 : ℕ) : ℝ)) =
          -(e (β * (k : ℝ)) * (e β - 1)) := by
        rw [mul_sub, mul_one, ← e_add]
        have : β * (k : ℝ) + β = β * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [this]; ring
      rw [h1, norm_neg, norm_mul, norm_e, one_mul]
      exact norm_e_sub_one_le β
    have h1 : ‖(S (u + m) : ℂ) * e (β * ((u + m : ℕ) : ℝ))‖ ≤ M := by
      rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hpref _ (by omega) (by omega)
    have h2 : ‖∑ k ∈ Ico (u + 1) (u + m), (S k : ℂ) *
        (e (β * (k : ℝ)) - e (β * ((k + 1 : ℕ) : ℝ)))‖ ≤
        ((m - 1 : ℕ) : ℝ) * (M * (2 * Real.pi * |β|)) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Ico (u + 1) (u + m),
            ‖(S k : ℂ) * (e (β * (k : ℝ)) - e (β * ((k + 1 : ℕ) : ℝ)))‖
          ≤ ∑ _k ∈ Ico (u + 1) (u + m), M * (2 * Real.pi * |β|) := by
            refine Finset.sum_le_sum fun k hk => ?_
            obtain ⟨hk1, hk2⟩ := mem_Ico.mp hk
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hpref k (by omega) (by omega)) (hdiff_norm k) (norm_nonneg _) hM
        _ = ((Ico (u + 1) (u + m)).card : ℝ) * (M * (2 * Real.pi * |β|)) := by simp [nsmul_eq_mul]
        _ = ((m - 1 : ℕ) : ℝ) * (M * (2 * Real.pi * |β|)) := by
            rw [Nat.card_Ico]; congr 2; omega
    have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    calc ‖(S (u + m) : ℂ) * e (β * ((u + m : ℕ) : ℝ)) +
            ∑ k ∈ Ico (u + 1) (u + m), (S k : ℂ) *
              (e (β * (k : ℝ)) - e (β * ((k + 1 : ℕ) : ℝ)))‖
        ≤ M + ((m - 1 : ℕ) : ℝ) * (M * (2 * Real.pi * |β|)) :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ M + (m : ℝ) * (M * (2 * Real.pi * |β|)) := by
          have : 0 ≤ M * (2 * Real.pi * |β|) := by positivity
          nlinarith
      _ = (1 + 2 * Real.pi * (m : ℝ) * |β|) * M := by ring

set_option maxHeartbeats 600000 in
/-- GRH major-arc approximation for `SLam u v (a₀ / q₀ + β)`. -/
lemma norm_SLam_major_err {C : ℝ} (hC : 0 < C)
    (hAP : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q), Λ k) -
        (X : ℝ) / (q.totient : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {q₀ a₀ u v : ℕ} (hq : 1 ≤ q₀) (ha : Nat.Coprime a₀ q₀) (huv : u ≤ v) (hv : 2 ≤ v)
    (β : ℝ) :
    ‖SLam u v ((a₀ : ℝ) / (q₀ : ℝ) + β) -
      ((μ q₀ : ℂ) / (q₀.totient : ℂ)) * Vsum u v β‖ ≤
      (2 * C + 4) * (q₀ : ℝ) * (1 + 2 * Real.pi * (v : ℝ) * |β|) *
        Real.sqrt (v : ℝ) * (Real.log (2 * (q₀ : ℝ) * (v : ℝ))) ^ 2 := by
  have hq_pos : 0 < q₀ := by omega
  have hqR_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq_pos
  have hvR_ge2 : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hLge1 : 1 ≤ Real.log (2 * (q₀ : ℝ) * (v : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 2 * (q₀ : ℝ) * (v : ℝ) := by
      have : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq
      nlinarith
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
    exact hlog4.trans (Real.log_le_log (by norm_num) h4)
  -- Split `SLam` into coprime and non-coprime parts.
  have hSLam_split : SLam u v ((a₀ : ℝ) / (q₀ : ℝ) + β) =
      (∑ r ∈ coprimeResidues q₀, e ((a₀ : ℝ) * (r : ℝ) / (q₀ : ℝ)) *
        ∑ k ∈ Ioc u v, ((if k % q₀ = r then Λ k else 0) : ℂ) * e (β * (k : ℝ))) +
      (∑ k ∈ (Ioc u v).filter (fun k => ¬ Nat.Coprime k q₀),
        (Λ k : ℂ) * e (((a₀ : ℝ) / (q₀ : ℝ) + β) * (k : ℝ))) := by
    unfold SLam
    rw [← Finset.sum_filter_add_sum_filter_not (Ioc u v) (fun k => Nat.Coprime k q₀)]
    congr 1
    have hpart : ∑ k ∈ (Ioc u v).filter (fun k => Nat.Coprime k q₀),
          (Λ k : ℂ) * e (((a₀ : ℝ) / (q₀ : ℝ) + β) * (k : ℝ)) =
        ∑ k ∈ Ioc u v, ∑ r ∈ coprimeResidues q₀,
          (if k % q₀ = r then (Λ k : ℂ) * e (((a₀ : ℝ) / (q₀ : ℝ) + β) * (k : ℝ)) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hcop : Nat.Coprime k q₀
      · rw [ite_eq_left hcop]
        have hmem : k % q₀ ∈ coprimeResidues q₀ := by
          unfold coprimeResidues
          refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt k hq_pos), ?_⟩
          rw [Nat.Coprime, ← Nat.gcd_rec]
          exact hcop.symm
        rw [Finset.sum_eq_single (k % q₀)]
        · simp
        · intro r _ hne; rw [ite_eq_right hne.symm]
        · intro hnot; exact False.elim (hnot hmem)
      · rw [ite_eq_right hcop]
        symm
        refine Finset.sum_eq_zero fun r hr => ?_
        have hne : k % q₀ ≠ r := by
          intro heq
          apply hcop
          have hrcop : Nat.Coprime r q₀ := (mem_filter.mp hr).2
          rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, heq]
          exact hrcop
        rw [ite_eq_right hne]
    rw [hpart, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hmod : k % q₀ = r
    · simp only [hmod, ↓reduceIte]
      have hk_eq : (k : ℝ) = (q₀ : ℝ) * ((k / q₀ : ℕ) : ℝ) + (r : ℝ) := by
        have hnat : k = q₀ * (k / q₀) + r := by
          rw [← hmod]; exact (Nat.div_add_mod k q₀).symm
        exact_mod_cast hnat
      have he_eq : e (((a₀ : ℝ) / (q₀ : ℝ) + β) * (k : ℝ)) =
          e ((a₀ : ℝ) * (r : ℝ) / (q₀ : ℝ)) * e (β * (k : ℝ)) := by
        rw [add_mul, e_add]
        congr 1
        have hdiv : (a₀ : ℝ) / (q₀ : ℝ) * (k : ℝ) =
            (a₀ : ℝ) * (r : ℝ) / (q₀ : ℝ) + ((a₀ * (k / q₀) : ℕ) : ℝ) := by
          rw [hk_eq, Nat.cast_mul]; field_simp [hqR_pos.ne']; ring
        rw [hdiv, e_add_natCast]
      rw [he_eq]; ring
    · simp [hmod]
  -- Rewrite main term using `ramanujanSum_coprime`!
  have hmain_eq : ((μ q₀ : ℂ) / (q₀.totient : ℂ)) * Vsum u v β =
      ∑ r ∈ coprimeResidues q₀, e ((a₀ : ℝ) * (r : ℝ) / (q₀ : ℝ)) *
        ∑ k ∈ Ioc u v, (((1 : ℝ) / (q₀.totient : ℝ) : ℝ) : ℂ) * e (β * (k : ℝ)) := by
    have hram : ∑ r ∈ coprimeResidues q₀, e ((a₀ : ℝ) * (r : ℝ) / (q₀ : ℝ)) = (μ q₀ : ℂ) := by
      have h1 := ramanujanSum_coprime hq (n := (a₀ : ℤ)) (by simpa using ha)
      unfold ramanujanSum at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1; push_cast; ring
    rw [← Finset.sum_mul, hram]
    unfold Vsum
    rw [← Finset.mul_sum]
    push_cast; ring
  rw [hSLam_split, hmain_eq]
  have hsub_eq :
      (∑ r ∈ coprimeResidues q₀, e ((a₀ : ℝ) * (r : ℝ) / (q₀ : ℝ)) *
        ∑ k ∈ Ioc u v, ((if k % q₀ = r then Λ k else 0) : ℂ) * e (β * (k : ℝ))) +
      (∑ k ∈ (Ioc u v).filter (fun k => ¬ Nat.Coprime k q₀),
        (Λ k : ℂ) * e (((a₀ : ℝ) / (q₀ : ℝ) + β) * (k : ℝ))) -
      (∑ r ∈ coprimeResidues q₀, e ((a₀ : ℝ) * (r : ℝ) / (q₀ : ℝ)) *
        ∑ k ∈ Ioc u v, (((1 : ℝ) / (q₀.totient : ℝ) : ℝ) : ℂ) * e (β * (k : ℝ))) =
      (∑ r ∈ coprimeResidues q₀, e ((a₀ : ℝ) * (r : ℝ) / (q₀ : ℝ)) *
        ∑ k ∈ Ioc u v, (((if k % q₀ = r then Λ k else 0) - 1 / (q₀.totient : ℝ) : ℝ) : ℂ) *
          e (β * (k : ℝ))) +
      (∑ k ∈ (Ioc u v).filter (fun k => ¬ Nat.Coprime k q₀),
        (Λ k : ℂ) * e (((a₀ : ℝ) / (q₀ : ℝ) + β) * (k : ℝ))) := by
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hmod : k % q₀ = r
    · simp [hmod]; ring
    · simp [hmod]
  rw [hsub_eq]
  set M := (2 * C + 2) * Real.sqrt (v : ℝ) * (Real.log (2 * (q₀ : ℝ) * (v : ℝ))) ^ 2
  have hM_nn : 0 ≤ M := by positivity
  have hcop_bd :
      ‖∑ r ∈ coprimeResidues q₀, e ((a₀ : ℝ) * (r : ℝ) / (q₀ : ℝ)) *
        ∑ k ∈ Ioc u v, (((if k % q₀ = r then Λ k else 0) - 1 / (q₀.totient : ℝ) : ℝ) : ℂ) *
          e (β * (k : ℝ))‖ ≤
        (q₀ : ℝ) * (1 + 2 * Real.pi * (v : ℝ) * |β|) * M := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ coprimeResidues q₀,
          ‖e ((a₀ : ℝ) * (r : ℝ) / (q₀ : ℝ)) *
            ∑ k ∈ Ioc u v, (((if k % q₀ = r then Λ k else 0) - 1 / (q₀.totient : ℝ) : ℝ) : ℂ) *
              e (β * (k : ℝ))‖
        ≤ ∑ _r ∈ coprimeResidues q₀, (1 + 2 * Real.pi * (v : ℝ) * |β|) * M := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [norm_mul, norm_e, one_mul]
          have hrcop : Nat.Coprime r q₀ := (mem_filter.mp hr).2
          have hrmod : r % q₀ = r := Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr).1)
          have hpref : ∀ t, u ≤ t → t ≤ v →
              |∑ k ∈ Ioc u t, ((if k % q₀ = r then Λ k else 0) - 1 / (q₀.totient : ℝ))| ≤ M := by
            intro t ht1 ht2
            have hrew : ∑ k ∈ Ioc u t, ((if k % q₀ = r then Λ k else 0) - 1 / (q₀.totient : ℝ)) =
                (∑ k ∈ (Ioc u t).filter (fun k => k % q₀ = r % q₀), Λ k) -
                  ((t - u : ℕ) : ℝ) / (q₀.totient : ℝ) := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hrmod, Finset.sum_const,
                Nat.card_Ioc, nsmul_eq_mul, mul_one_div]
            rw [hrew]
            by_cases ht_ge2 : 2 ≤ t
            · have h1 := grh_ap_Ioc_error hC hAP hq_pos hrcop ht1 ht_ge2
              have hsq : Real.sqrt (t : ℝ) ≤ Real.sqrt (v : ℝ) :=
                Real.sqrt_le_sqrt (by exact_mod_cast ht2)
              have hlog : Real.log (2 * (q₀ : ℝ) * (t : ℝ)) ≤ Real.log (2 * (q₀ : ℝ) * (v : ℝ)) :=
                Real.log_le_log (by positivity) (by gcongr)
              have hlog_nn : 0 ≤ Real.log (2 * (q₀ : ℝ) * (t : ℝ)) :=
                Real.log_nonneg (by
                  have : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq
                  have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge2
                  nlinarith)
              exact h1.trans (by dsimp [M]; gcongr)
            · have ht_le1 : t ≤ 1 := by omega
              have hsum0 : ∑ k ∈ (Ioc u t).filter (fun k => k % q₀ = r % q₀), Λ k = 0 := by
                refine Finset.sum_eq_zero fun k hk => ?_
                have hk1 : k ≤ 1 := (mem_Ioc.mp (mem_filter.mp hk).1).2.trans ht_le1
                interval_cases k <;> simp
              rw [hsum0, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
              have htu : t - u ≤ 1 := by omega
              have htot : (1 : ℝ) ≤ (q₀.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pos
              have hdiv1 : ((t - u : ℕ) : ℝ) / (q₀.totient : ℝ) ≤ 1 := by
                calc ((t - u : ℕ) : ℝ) / (q₀.totient : ℝ) ≤ 1 / 1 :=
                      div_le_div₀ zero_le_one (by exact_mod_cast htu) zero_lt_one htot
                  _ = 1 := by norm_num
              have hsq1 : 1 ≤ Real.sqrt (v : ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
              have hLsq1 : 1 ≤ (Real.log (2 * (q₀ : ℝ) * (v : ℝ))) ^ 2 := by nlinarith
              have hM_ge1 : 1 ≤ M := by
                dsimp [M]; nlinarith [one_le_mul_of_one_le_of_one_le hsq1 hLsq1]
              linarith
          have habel := norm_sum_mul_e_le huv
            (fun k => (if k % q₀ = r then Λ k else 0) - 1 / (q₀.totient : ℝ)) β hM_nn hpref
          have hvu_le : ((v - u : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast Nat.sub_le v u
          exact habel.trans (mul_le_mul_of_nonneg_right (by
            have : 0 ≤ 2 * Real.pi * |β| := by positivity
            nlinarith) hM_nn)
      _ = ((coprimeResidues q₀).card : ℝ) * ((1 + 2 * Real.pi * (v : ℝ) * |β|) * M) := by
          simp [nsmul_eq_mul]
      _ ≤ (q₀ : ℝ) * ((1 + 2 * Real.pi * (v : ℝ) * |β|) * M) := by
          gcongr
          have : (coprimeResidues q₀).card ≤ q₀ :=
            (card_filter_le _ _).trans (by rw [Finset.card_range])
          exact_mod_cast this
      _ = (q₀ : ℝ) * (1 + 2 * Real.pi * (v : ℝ) * |β|) * M := by ring
  have hnoncop_bd :
      ‖∑ k ∈ (Ioc u v).filter (fun k => ¬ Nat.Coprime k q₀),
        (Λ k : ℂ) * e (((a₀ : ℝ) / (q₀ : ℝ) + β) * (k : ℝ))‖ ≤
        2 * (q₀ : ℝ) * (1 + 2 * Real.pi * (v : ℝ) * |β|) *
          Real.sqrt (v : ℝ) * (Real.log (2 * (q₀ : ℝ) * (v : ℝ))) ^ 2 := by
    have h1 : ‖∑ k ∈ (Ioc u v).filter (fun k => ¬ Nat.Coprime k q₀),
        (Λ k : ℂ) * e (((a₀ : ℝ) / (q₀ : ℝ) + β) * (k : ℝ))‖ ≤
        2 * (q₀ : ℝ) * (Real.log (v : ℝ)) ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ (Ioc u v).filter (fun k => ¬ Nat.Coprime k q₀),
            ‖(Λ k : ℂ) * e (((a₀ : ℝ) / (q₀ : ℝ) + β) * (k : ℝ))‖
          = ∑ k ∈ (Ioc u v).filter (fun k => ¬ Nat.Coprime k q₀), Λ k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, norm_e, mul_one, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        _ ≤ 2 * (q₀ : ℝ) * (Real.log (v : ℝ)) ^ 2 := sum_vonMangoldt_noncoprime_le hq hv
    have hlog_le : Real.log (v : ℝ) ≤ Real.log (2 * (q₀ : ℝ) * (v : ℝ)) :=
      Real.log_le_log (by positivity) (by
        have : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq
        nlinarith)
    have hlog_nn : 0 ≤ Real.log (v : ℝ) := Real.log_nonneg (by linarith)
    have hlog2 : (Real.log (v : ℝ)) ^ 2 ≤ (Real.log (2 * (q₀ : ℝ) * (v : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    have hfac1 : 1 ≤ 1 + 2 * Real.pi * (v : ℝ) * |β| := by
      have : 0 ≤ 2 * Real.pi * (v : ℝ) * |β| := by positivity
      linarith
    have hsq1 : 1 ≤ Real.sqrt (v : ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    have hprod1 : 1 ≤ (1 + 2 * Real.pi * (v : ℝ) * |β|) * Real.sqrt (v : ℝ) :=
      one_le_mul_of_one_le_of_one_le hfac1 hsq1
    calc _ ≤ 2 * (q₀ : ℝ) * (Real.log (v : ℝ)) ^ 2 := h1
      _ ≤ 2 * (q₀ : ℝ) * (Real.log (2 * (q₀ : ℝ) * (v : ℝ))) ^ 2 := by gcongr
      _ ≤ 2 * (q₀ : ℝ) * ((1 + 2 * Real.pi * (v : ℝ) * |β|) * Real.sqrt (v : ℝ)) *
            (Real.log (2 * (q₀ : ℝ) * (v : ℝ))) ^ 2 := by
          have : 0 ≤ 2 * (q₀ : ℝ) * (Real.log (2 * (q₀ : ℝ) * (v : ℝ))) ^ 2 := by positivity
          nlinarith
      _ = 2 * (q₀ : ℝ) * (1 + 2 * Real.pi * (v : ℝ) * |β|) *
            Real.sqrt (v : ℝ) * (Real.log (2 * (q₀ : ℝ) * (v : ℝ))) ^ 2 := by ring
  calc _ ≤ (q₀ : ℝ) * (1 + 2 * Real.pi * (v : ℝ) * |β|) * M +
            2 * (q₀ : ℝ) * (1 + 2 * Real.pi * (v : ℝ) * |β|) *
              Real.sqrt (v : ℝ) * (Real.log (2 * (q₀ : ℝ) * (v : ℝ))) ^ 2 :=
        (norm_add_le _ _).trans (add_le_add hcop_bd hnoncop_bd)
    _ = (2 * C + 4) * (q₀ : ℝ) * (1 + 2 * Real.pi * (v : ℝ) * |β|) *
          Real.sqrt (v : ℝ) * (Real.log (2 * (q₀ : ℝ) * (v : ℝ))) ^ 2 := by dsimp [M]; ring

end
end Fb10
