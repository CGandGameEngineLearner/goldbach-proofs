import Mathlib

open Finset

theorem Conjectures.Goldbach.RoughNonuniformEtaSubpolynomialSchedule : (by
  classical
  exact
    (∀ J : ℕ, 2 ≤ J →
      (∀ j : ℕ, 2 ≤ j → j < J →
        1 / (4 * (j : ℝ)) + 1 / (20 * (j : ℝ) ^ 2) < 1 / (2 * ((j + 1 : ℕ) : ℝ))) ∧
      (2 * ((2 * J - 1 : ℕ) : ℝ) * (1 / (4 * (J : ℝ)) + 1 / (20 * (J : ℝ) ^ 2)) < 1)) ∧
    (∀ (J : ℕ) (I S : Finset ℕ) (R₂ M_H E_rem : ℕ → ℝ)
      (E_shell : Fin J → ℕ → ℝ) (p : Fin J → ℕ) (B_shell : Fin J → ℝ)
      (H c B₂ : ℝ),
      1 ≤ J → S ⊆ I → 0 < H → 0 < c → 0 ≤ B₂ →
      (∀ t : Fin J, 2 ≤ p t) →
      (∀ t : Fin J, 0 ≤ B_shell t) →
      (∀ m ∈ I, R₂ m = M_H m + E_rem m + ∑ t : Fin J, E_shell t m) →
      (∀ m ∈ I, c * H ≤ M_H m) →
      (∑ m ∈ I, (E_rem m) ^ 2 ≤ B₂) →
      (∀ t : Fin J, ∑ m ∈ I, |E_shell t m| ^ (p t) ≤ B_shell t) →
      (((I.filter (fun m => R₂ m ≤ 0)).card : ℝ) ≤
          (4 / (c * H) ^ 2) * B₂ +
            ∑ t : Fin J, ((2 * (J : ℝ)) / (c * H)) ^ (p t) * B_shell t) ∧
      (|∑ m ∈ S, ∑ t : Fin J, E_shell t m| ≤
          ∑ t : Fin J,
            (B_shell t) ^ (1 / (p t : ℝ)) *
              ((S.card : ℝ) ^ (1 - 1 / (p t : ℝ)))) ∧
      ((∑ t : Fin J,
            (B_shell t) ^ (1 / (p t : ℝ)) *
              ((S.card : ℝ) ^ (1 - 1 / (p t : ℝ)))) +
          |∑ m ∈ S, E_rem m| < ∑ m ∈ S, M_H m →
        ∃ m ∈ S, 0 < R₂ m))) := by
  constructor
  · intro J hJ
    constructor
    · intro j hj _
      push_cast
      have t : (2:ℝ) ≤ j := by exact_mod_cast hj
      field_simp
      nlinarith
    have t : (2:ℝ) ≤ J := by exact_mod_cast hJ
    rw [Nat.cast_sub (by omega : 1 ≤ 2*J)]
    push_cast
    field_simp
    nlinarith
  intro J I S R M E F p B H c D jpos sub hH hc hd hp hb law main rem shell
  have j : 0 < (J:ℝ) := by exact_mod_cast jpos
  have localBound (t : Fin J) :
      |∑ m ∈ S, F t m| ≤ (B t) ^ (1 / (p t : ℝ)) * (S.card:ℝ)^(1-1/(p t:ℝ)) := by
    have u : 1 ≤ (p t:ℝ) := by exact_mod_cast (show 1 ≤ p t by have := hp t;omega)
    have a := Real.inner_le_weight_mul_Lp_of_nonneg S u (fun _ => 1)
      (fun m => |F t m|) (fun _ => zero_le_one) (fun _ => abs_nonneg _)
    simp only [one_mul,sum_const,nsmul_eq_mul,mul_one,Real.rpow_natCast] at a
    rw [one_div,mul_comm]
    refine (abs_sum_le_sum_abs _ _).trans (a.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact Real.rpow_le_rpow (by positivity)
      ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans (shell t))
      (by positivity)
  have total := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) fun t _ => localBound t)
  rw [sum_comm] at total
  refine ⟨?_,total,?_⟩
  · let a := c*H
    let U := I.filter (fun m => R m ≤ 0)
    let f := fun m => 4/a^2 * E m ^ 2
    let g := fun t m => (2*(J:ℝ)/a)^(p t)*|F t m|^(p t)
    have ap : 0 < a := mul_pos hc hH
    have gp (t m) : 0 ≤ g t m := by unfold g;positivity
    have dom (m) (hm : m ∈ U) : 1 ≤ f m + ∑ t, g t m := by
      obtain ⟨mem,lo⟩ := mem_filter.mp hm
      have ma : a ≤ M m := main m mem
      have fp : 0 ≤ f m := by unfold f;positivity
      by_cases big : a ≤ 2*|E m|
      · apply le_add_of_le_of_nonneg _ (sum_nonneg fun t _ => gp t m)
        unfold f
        rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
        nlinarith [pow_le_pow_left₀ ap.le big 2,sq_abs (E m)]
      by_cases top : ∃ t, a ≤ 2*J*|F t m|
      · obtain ⟨t,lg⟩ := top
        apply le_add_of_nonneg_of_le fp
        apply le_trans _ (single_le_sum (f:=fun i => g i m) (fun i _ => gp i m) (mem_univ t))
        unfold g
        rw [←mul_pow,div_mul_eq_mul_div]
        exact one_le_pow₀ ((one_le_div ap).mpr lg)
      push Not at top
      have u : ∑ t, |F t m| ≤ a/2 := by
        calc
          _ ≤ ∑ _t : Fin J, a/(2*J) := sum_le_sum fun t _ =>
            (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm];exact (top t).le)
          _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin];field_simp
      have v := neg_le_abs (∑ t, F t m)
      linarith only [big,ma,law m mem,lo,u,neg_le_abs (E m),v,
        abs_sum_le_sum_abs (fun t => F t m) univ]
    calc
      _ = ∑ _m ∈ U, (1:ℝ) := by simp [U]
      _ ≤ ∑ m ∈ U, (f m+∑ t, g t m) := sum_le_sum dom
      _ ≤ ∑ m ∈ I, (f m+∑ t, g t m) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun m _ _ => add_nonneg (by unfold f;positivity) (sum_nonneg fun t _ => gp t m)
      _ ≤ _ := by
        rw [sum_add_distrib,sum_comm (s:=I)]
        apply add_le_add
        · unfold f
          rw [←mul_sum]
          exact mul_le_mul_of_nonneg_left rem (by positivity)
        refine sum_le_sum fun t _ => ?_
        unfold g
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (shell t) (by positivity)
  intro small
  by_contra! fail
  have h := sum_nonpos (s:=S) fail
  rw [sum_congr rfl (fun m hm => law m (sub hm)),sum_add_distrib,sum_add_distrib] at h
  linarith only [small,h,total,neg_le_abs (∑ m ∈ S, E m),neg_le_abs (∑ m ∈ S, ∑ t, F t m)]
