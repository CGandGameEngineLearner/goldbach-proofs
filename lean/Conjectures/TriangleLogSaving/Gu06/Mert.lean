import Mathlib
import Conjectures.Goldbach.RoughTwoResidueProgressionUpperSieve
import Conjectures.TriangleLogSaving.Gu01

-- The telescoping correction and squarefree moment estimates below are adapted
-- from kamyururi's Gu01. The related Two.rankin sieve is by zcxiaobao.
namespace RoughH
open Finset
open scoped Classical
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337
noncomputable section
private def costCorr (p : ℕ) : ℝ := (p:ℝ)^2 / ((p:ℝ)^2-1)

private lemma costCorr_one (p : ℕ) (h : 2 ≤ p) : 1 ≤ costCorr p := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast h
  unfold costCorr
  rw [one_le_div (by nlinarith)]
  linarith

private lemma costTel (y : ℕ) (hy : 1 ≤ y) :
    (∏ p ∈ Icc 2 y, costCorr p) = 2*(y:ℝ)/((y:ℝ)+1) := by
  induction y,hy using Nat.le_induction with
  | base => norm_num [show Icc 2 1 = ∅ by decide]
  | succ y hy ih =>
    rw [prod_Icc_succ_top (by omega), ih, costCorr, Nat.cast_succ]
    have h : (1:ℝ) ≤ y := by exact_mod_cast hy
    have h₁ : 0 < (y:ℝ)+1 := by linarith
    have h₂ : 0 < (y:ℝ)+1+1 := by linarith
    have h₃ : 0 < ((y:ℝ)+1)^2 - 1 := by nlinarith
    field_simp
    ring

private lemma costCorr_le (y : ℕ) (hy : 2 ≤ y) : (∏ p ∈ y.primesLE, costCorr p) ≤ 2 := by
  have sub : y.primesLE ⊆ Icc 2 y := by
    intro p hp
    obtain ⟨h,pP⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨pP.two_le,h⟩
  calc
    _ ≤ ∏ p ∈ Icc 2 y, costCorr p := prod_le_prod_of_subset_of_one_le₀ sub
      (fun p hp => zero_le_one.trans (costCorr_one p (mem_Icc.mp (sub hp)).1))
      (fun p hp _ => costCorr_one p (mem_Icc.mp hp).1)
    _ ≤ 2 := by
      rw [costTel y (by omega), div_le_iff₀ (by positivity)]
      linarith

private lemma costSquarefree (y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹)) ≤ 2*(1+4*Real.log y) := by
  let Q := y.primesLE.powerset
  let idx := fun t : Finset ℕ => ∏ p ∈ t, p
  let W := fun t : Finset ℕ => ((idx t):ℝ)⁻¹
  let M := ∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹)
  have prime (t : Finset ℕ) (ht : t ∈ Q) (p : ℕ) (hp : p ∈ t) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_powerset.mp ht hp)
  have idxpos (t : Finset ℕ) (ht : t ∈ Q) : 0 < idx t :=
    prod_pos fun p hp => (prime t ht p hp).pos
  have Wpos (t : Finset ℕ) : 0 ≤ W t := by unfold W; positivity
  have Wprod (t : Finset ℕ) : W t = ∏ p ∈ t, (p:ℝ)⁻¹ := by
    unfold W idx
    rw [Nat.cast_prod, prod_inv_distrib]
  have total : (∑ t ∈ Q, W t) = M :=
    (sum_congr rfl fun t _ => Wprod t).trans (prod_one_add _).symm
  have Mpos : 0 ≤ M := total ▸ sum_nonneg (fun t _ => Wpos t)
  have avg : (∑ p ∈ y.primesLE, (p:ℝ)⁻¹ / (1+(p:ℝ)⁻¹) * Real.log p) ≤ 2*Real.log y := by
    apply le_trans _ (CentralSelberg.weighted_harmonic y (by omega))
    apply sum_le_sum
    intro p hp
    have h : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
    rw [div_eq_mul_inv (Real.log p), mul_comm (Real.log p)]
    exact mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))) (Real.log_nonneg h)
  have moment : (∑ t ∈ Q, W t * Real.log (idx t)) ≤ M * (2*Real.log y) := by
    calc
      _ = ∑ t ∈ Q, (∏ p ∈ t, (p:ℝ)⁻¹)*(∑ p ∈ t, Real.log p) := by
        refine sum_congr rfl fun t ht => ?_
        rw [Wprod, show Real.log (idx t) = ∑ p ∈ t, Real.log p by
          unfold idx
          rw [Nat.cast_prod,Real.log_prod]
          intro p hp
          exact_mod_cast (prime t ht p hp).ne_zero]
      _ = M * (∑ p ∈ y.primesLE, (p:ℝ)⁻¹/(1+(p:ℝ)⁻¹) * Real.log p) :=
        CentralSelberg.powerset_moment y.primesLE (fun p => (p:ℝ)⁻¹)
          (fun p => Real.log (p:ℝ)) (by intros; positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left avg Mpos
  let T := Q.filter fun t => idx t ≤ y^4
  have hhead : (∑ t ∈ T, W t) ≤ 1+4*Real.log y := by
    have inj : Set.InjOn idx T := by
      intro t ht u hu e
      have ft : (idx t).primeFactors = t := Nat.primeFactors_prod (prime t (mem_filter.mp ht).1)
      have fu : (idx u).primeFactors = u := Nat.primeFactors_prod (prime u (mem_filter.mp hu).1)
      exact ft.symm.trans ((congrArg Nat.primeFactors e).trans fu)
    have sub : T.image idx ⊆ Icc 1 (y^4) := by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
      obtain ⟨hQ,hz⟩ := mem_filter.mp ht
      exact mem_Icc.mpr ⟨idxpos t hQ,hz⟩
    calc
      _ = ∑ a ∈ T.image idx, (a:ℝ)⁻¹ := (sum_image inj).symm
      _ ≤ ∑ a ∈ Icc 1 (y^4), (a:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
      _ = (harmonic (y^4) : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
      _ ≤ 1+4*Real.log y := by
        apply (harmonic_le_one_add_log (y^4)).trans_eq
        rw [show ((y^4:ℕ):ℝ) = (y:ℝ)^4 by norm_cast,Real.log_pow,Nat.cast_ofNat]
  have tail (t : Finset ℕ) (ht : t ∈ Q) :
      (if idx t ≤ y^4 then 0 else W t) * (4*Real.log y) ≤ W t * Real.log (idx t) := by
    split
    · rw [zero_mul]
      exact mul_nonneg (Wpos _) (Real.log_nonneg (by exact_mod_cast idxpos t ht))
    · rename_i hb
      apply mul_le_mul_of_nonneg_left _ (Wpos _)
      have h := Real.log_le_log (by positivity : (0:ℝ) < ((y^4:ℕ):ℝ))
        (by exact_mod_cast (le_of_not_ge hb : y^4 ≤ idx t) : ((y^4:ℕ):ℝ) ≤ idx t)
      simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using h
  have diff : (∑ t ∈ Q, if idx t ≤ y^4 then 0 else W t) = M - ∑ t ∈ T, W t := by
    unfold T
    rw [← total,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    split <;> simp
  have hh := (sum_le_sum tail).trans moment
  rw [← sum_mul,diff] at hh
  have ly : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy)
  have keep : M ≤ 2 * ∑ t ∈ T, W t := by
    apply le_of_mul_le_mul_right _ ly
    linarith only [hh]
  exact keep.trans (mul_le_mul_of_nonneg_left hhead (by norm_num))

private lemma localBounds (p r : ℕ) (hp : 2 ≤ p) (hr : r ≤ 3) (u : ℝ)
    (hu : 0 ≤ u ∧ u*p ≤ r ∧ u*p ≤ (p:ℝ)-1) :
    0 ≤ 1-u ∧ 1 ≤ ((1+(p:ℝ)⁻¹)^r * costCorr p^36)*(1-u) ∧
      1+2*u ≤ (1+(p:ℝ)⁻¹)^(2*r) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0:ℝ) < p := by linarith
  have hr' : (r:ℝ) ≤ 3 := by exact_mod_cast hr
  have bound : 1/4 ≤ 1-u := by
    by_contra! hb
    nlinarith [hu.2.1, hu.2.2, mul_pos (show 0 < 4*u-3 by linarith)
      (show 0 < (p:ℝ) by positivity)]
  have ur : u ≤ r*(p:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    exact hu.2.1
  have rt : (r:ℝ)*(p:ℝ)⁻¹ ≤ 3*(p:ℝ)⁻¹ := by gcongr
  have hp0 : -2 ≤ (p:ℝ)⁻¹ := by linarith [inv_pos.mpr hpos]
  refine ⟨by linarith, ?_, ?_⟩
  · have hc : 1+36*((p:ℝ)⁻¹)^2 ≤ costCorr p^36 := by
      have c : 1 + ((p:ℝ)⁻¹)^2 ≤ costCorr p := by
        unfold costCorr
        rw [le_div_iff₀ (by nlinarith)]
        field_simp
        nlinarith
      have b := one_add_mul_le_pow (show -2 ≤ ((p:ℝ)⁻¹)^2 by nlinarith) 36
      norm_num only [Nat.cast_ofNat] at b
      exact b.trans (pow_le_pow_left₀ (by positivity) c _)
    have e : u*u ≤ 9*((p:ℝ)⁻¹)^2 := by
      nlinarith [pow_le_pow_left₀ hu.1 (ur.trans rt) 2]
    have a := ur.trans (by linarith [one_add_mul_le_pow hp0 r] :
      (r:ℝ)*(p:ℝ)⁻¹ ≤ (1+(p:ℝ)⁻¹)^r-1)
    calc
      1 ≤ (1+u+36*((p:ℝ)⁻¹)^2)*(1-u) := by
        nlinarith only [e, mul_nonneg (sq_nonneg ((p:ℝ)⁻¹)) (sub_nonneg.mpr bound)]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        nlinarith only [a,hc,mul_nonneg hu.1 (sq_nonneg ((p:ℝ)⁻¹)),
          mul_le_mul (show 1+u ≤ (1+(p:ℝ)⁻¹)^r by linarith) hc (by positivity) (by positivity)]
  · apply le_trans _ (one_add_mul_le_pow hp0 (2*r))
    push_cast
    linarith

theorem mertens : ∃ C : ℝ, 1 ≤ C ∧ ∀ y : ℕ, 2 ≤ y → ∀ r : ℕ, 1 ≤ r → r ≤ 3 →
    ∀ μ : ℕ → ℝ, (∀ p ∈ y.primesLE, 0 ≤ μ p ∧ μ p*p ≤ r ∧ μ p*p ≤ (p:ℝ)-1) →
    1 ≤ C*(Real.log y)^r*(∏ p ∈ y.primesLE, (1-μ p)) ∧
    (∏ p ∈ y.primesLE, (1+2*μ p)) ≤ C*(Real.log y)^(2*r) := by
  refine ⟨12^6 * 2^36, by norm_num, ?_⟩
  intro y hy r _ hr μ hm
  have hl : 1/2 ≤ Real.log y := by
    have e := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ y by exact_mod_cast hy)
    linarith [Real.log_two_gt_d9]
  have hlog : 0 ≤ Real.log y := by linarith
  have base (n : ℕ) (hn : n ≤ 6) :
      (∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹))^n ≤ 12^6 * (Real.log y)^n := by
    calc
      _ ≤ (12 * Real.log y)^n := pow_le_pow_left₀
        (prod_nonneg fun _ _ => by positivity) ((costSquarefree y hy).trans (by linarith)) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
  have loc (p : ℕ) (hp : p ∈ y.primesLE) :=
    localBounds p r (Nat.prime_of_mem_primesLE hp).two_le hr (μ p) (hm p hp)
  constructor
  · have step := one_le_prod₀ (s := y.primesLE) (fun p hp => (loc p hp).2.1)
    rw [prod_mul_distrib, prod_mul_distrib, prod_pow, prod_pow] at step
    refine step.trans (mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun p hp => (loc p hp).1))
    rw [mul_right_comm (12^6 : ℝ)]
    exact mul_le_mul (base r (by omega))
      (pow_le_pow_left₀ (prod_nonneg fun p hp => zero_le_one.trans
        (costCorr_one p (Nat.prime_of_mem_primesLE hp).two_le)) (costCorr_le y hy) _)
      (by positivity) (by positivity)
  · calc
      _ ≤ ∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹)^(2*r) := prod_le_prod₀
        (fun p hp => by have := (hm p hp).1; positivity) (fun p hp => (loc p hp).2.2)
      _ ≤ 12^6 * (Real.log y)^(2*r) := by rw [prod_pow]; exact base _ (by omega)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end
end RoughH
