import Conjectures.Erdos.P388.Part015
import Conjectures.Erdos.P388.Part026
import Conjectures.Erdos.P388.Part027

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.EndpointInteger
section FileEndpointInteger
section
noncomputable section
open scoped BigOperators Topology
open Filter OAI OAI.Problem337

namespace Consecutive.Endpoint

theorem reciprocal_terminal_range_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U Z x : ℝ) (N : ℕ) (hs : List ℝ),
      2 ≤ U → hs.length + 2 = k →
      (∀ h ∈ hs, 1 ≤ h ∧ h ≤ U ^ (1 / (10 * (k : ℝ)))) →
      U ^ (-(3 : ℝ) / 2) ≤ |Z| * U ^ (-((k : ℝ) + 1)) →
      |Z| * U ^ (-((k : ℝ) + 1)) ≤ U ^ (-(1 : ℝ) / 2) →
      U ≤ x → x + N + hs.sum ≤ 3 * U → (N : ℝ) ≤ 3 * U →
      ‖∑ j ∈ Finset.range N,
        ExponentialSum.phase (forwardDifference hs (fun y => Z / y) ((j : ℝ) + x))‖ ≤
        C * U ^ ((4 : ℝ) / 5) := by
  let a : ℝ := (k.factorial : ℝ) / (3 : ℝ) ^ (k + 1)
  let A : ℝ := (3 : ℝ) ^ (k + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨(6 * A + 15) * (3 * (a ^ ((1 : ℝ) / 2) + a ^ (-(1 : ℝ) / 2) + 1)),
    by positivity, ?_⟩
  intro U Z x N hs hU hlen hhs hlo hhi hx hend hN
  have hU0 : 0 < U := by linarith
  have hhs0 : ∀ h ∈ hs, 0 ≤ h := fun h hh => by linarith [(hhs h hh).1]
  have hhspos : ∀ h ∈ hs, 0 < h := fun h hh => by linarith [(hhs h hh).1]
  let Λ := |Z| * U ^ (-((k : ℝ) + 1)) * hs.prod
  obtain ⟨hΛlo, hΛhi⟩ := reciprocal_phase_shift_scale (by linarith : 1 < U)
    (show 1 ≤ k by omega) hlo hhi hs (by omega) hhs
  have hΛpos : 0 < Λ := (Real.rpow_pos_of_pos hU0 _).trans_le hΛlo
  let lam := a * Λ
  have hlam : 0 < lam := mul_pos ha hΛpos
  have hbounds (y : ℝ) (hy : y ∈ Set.Icc x (x + N)) :
      lam ≤ |iteratedDeriv 2 (forwardDifference hs (fun z => Z / z)) y| ∧
      |iteratedDeriv 2 (forwardDifference hs (fun z => Z / z)) y| ≤ A * lam := by
    have hb := reciprocal_second_derivative_comparison_general hs hhspos Z 3 hU0
      (hx.trans hy.1) (show y + hs.sum ≤ 3 * U by linarith [hy.2])
    dsimp only at hb
    rw [hlen] at hb
    change a * Λ ≤ _ ∧ _ ≤ (k.factorial : ℝ) * Λ at hb
    have heq : A * lam = (k.factorial : ℝ) * Λ := by
      dsimp [A, lam, a]
      field_simp
    rwa [heq]
  have hh := ExponentialSum.second_derivative_test
    (forwardDifference hs (fun y => Z / y))
    (iteratedDeriv 1 (forwardDifference hs (fun y => Z / y)))
    (iteratedDeriv 2 (forwardDifference hs (fun y => Z / y)))
    x N lam A hlam hA.le
    (fun y hy => (reciprocal_forwardDifference_second_derivative_data hs hhs0 Z
      (hU0.trans_le (hx.trans hy.1))).1)
    (fun y hy => (reciprocal_forwardDifference_second_derivative_data hs hhs0 Z
      (hU0.trans_le (hx.trans hy.1))).2)
    hbounds
  have hb := reciprocal_terminal_sqrt_budget (by linarith : 1 ≤ U) ha hN
    (mul_le_mul_of_nonneg_left hΛlo ha.le)
    (mul_le_mul_of_nonneg_left hΛhi ha.le)
  exact hh.trans (by
    calc
      (6 * A + 15) * ((N : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) ≤
          (6 * A + 15) * (3 * (a ^ ((1 : ℝ) / 2) + a ^ (-(1 : ℝ) / 2) + 1) * U ^ ((4 : ℝ) / 5)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring)

theorem reciprocal_terminal_interval_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U Z : ℝ) (L R : ℤ) (hs : List ℤ),
      2 ≤ U → hs.length = k - 2 →
      (∀ h ∈ hs, 0 < h ∧ h < (Nat.floor (U ^ (1 / (10 * (k : ℝ)))) : ℤ)) →
      U ^ (-(3 : ℝ) / 2) ≤ |Z| * U ^ (-((k : ℝ) + 1)) →
      |Z| * U ^ (-((k : ℝ) + 1)) ≤ U ^ (-(1 : ℝ) / 2) →
      U ≤ (L : ℝ) → (R : ℝ) ≤ 2 * U →
      ‖∑ n ∈ Finset.Icc L (R - hs.sum),
        differencingPhase (forwardDifference (hs.map (fun h : ℤ => (h : ℝ)))
          (fun y => Z / y) n)‖ ≤ C * U ^ ((4 : ℝ) / 5) := by
  obtain ⟨C, hC, hbound⟩ := reciprocal_terminal_range_bound k hk
  refine ⟨C, hC, ?_⟩
  intro U Z L R hs hU hlen hhs hlo hhi hL hR
  have hU0 : 0 < U := by linarith
  have hsum : 0 ≤ hs.sum := List.sum_nonneg (fun h hh => (hhs h hh).1.le)
  by_cases hempty : R - hs.sum < L
  · rw [Finset.Icc_eq_empty (not_le_of_gt hempty), Finset.sum_empty, norm_zero]
    positivity
  have hne : L ≤ R - hs.sum := by omega
  let N := (R - hs.sum + 1 - L).toNat
  have hNi : (N : ℤ) = R - hs.sum + 1 - L := Int.toNat_of_nonneg (by omega)
  have hNr := congrArg (fun n : ℤ => (n : ℝ)) hNi
  push_cast at hNr
  have hsumR : ((hs.map (fun h : ℤ => (h : ℝ))).sum) = (hs.sum : ℝ) := by
    simp
  have hspos : (0 : ℝ) ≤ (hs.sum : ℝ) := by exact_mod_cast hsum
  have hh := hbound U Z L N (hs.map (fun h : ℤ => (h : ℝ))) hU
    (by simp only [List.length_map, hlen]; omega)
    (by
      intro h hh
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hh
      constructor
      · exact_mod_cast (show (1 : ℤ) ≤ j by have := (hhs j hj).1; omega)
      · have hh : (j : ℝ) < (Nat.floor (U ^ (1 / (10 * (k : ℝ)))) : ℝ) := by
          exact_mod_cast (hhs j hj).2
        exact hh.le.trans (Nat.floor_le (Real.rpow_nonneg hU0.le _)))
    hlo hhi hL
    (by rw [hsumR]; linarith)
    (by linarith)
  have heq : (∑ n ∈ Finset.Icc L (R - hs.sum),
        differencingPhase (forwardDifference (hs.map (fun h : ℤ => (h : ℝ)))
          (fun y => Z / y) n)) =
      ∑ j ∈ Finset.range N,
        ExponentialSum.phase (forwardDifference (hs.map (fun h : ℤ => (h : ℝ)))
          (fun y => Z / y) ((j : ℝ) + L)) := by
    rw [Int.Icc_eq_finset_map, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply,
      addLeftEmbedding_apply, Int.cast_add, Int.cast_natCast]
    rw [add_comm]
    rfl
  rwa [heq]

theorem reciprocal_terminal_bound_eventually (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ U : ℝ in Filter.atTop, ∀ Z : ℝ,
      U ^ (-(3 : ℝ) / 2) ≤ |Z| * U ^ (-((k : ℝ) + 1)) →
      |Z| * U ^ (-((k : ℝ) + 1)) ≤ U ^ (-(1 : ℝ) / 2) →
      ∀ L R : ℤ, U ≤ (L : ℝ) → (R : ℝ) ≤ 2 * U →
      ∀ hs : List ℤ, hs.length = k - 2 →
      (∀ h ∈ hs, 0 < h ∧ h < (Nat.floor (U ^ (1 / (10 * (k : ℝ)))) : ℤ)) →
      ‖∑ n ∈ Finset.Icc L (R - hs.sum),
        differencingPhase (forwardDifference (hs.map (fun h : ℤ => (h : ℝ)))
          (fun y => Z / y) n)‖ ≤ C * U ^ ((4 : ℝ) / 5) := by
  obtain ⟨C, hC, hbound⟩ := reciprocal_terminal_interval_bound k hk
  refine ⟨C, hC, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with U hU
  intro Z hlo hhi L R hL hR hs hlen hhs
  exact hbound U Z L R hs hU hlen hhs hlo hhi hL hR

theorem reciprocal_phase_order {U Z B : ℝ} (hU : 1 < U) (_hB : 4 ≤ B)
    (hlower : U ^ ((3:ℝ)/2) ≤ |Z|) (hupper : |Z| ≤ U ^ B) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ Nat.ceil B + 1 ∧
      U ^ (-(3 : ℝ) / 2) ≤ |Z| * U ^ (-((k : ℝ) + 1)) ∧
      |Z| * U ^ (-((k : ℝ) + 1)) ≤ U ^ (-(1 : ℝ) / 2) := by
  have hU0 : 0 < U := by linarith
  have hlogU : 0 < Real.log U := Real.log_pos hU
  have hZ0 : 0 < |Z| := (Real.rpow_pos_of_pos hU0 _).trans_le hlower
  let a : ℝ := Real.log |Z| / Real.log U
  have ha4 : (3:ℝ)/2 ≤ a := by
    apply (le_div_iff₀ hlogU).2
    have h := Real.log_le_log (Real.rpow_pos_of_pos hU0 _) hlower
    simpa only [Real.log_rpow hU0] using h
  have haB : a ≤ B := by
    apply (div_le_iff₀ hlogU).2
    have h := Real.log_le_log hZ0 hupper
    rwa [Real.log_rpow hU0] at h
  let k : ℕ := Nat.floor (a + 1 / 2)
  have ha0 : 0 ≤ a + 1 / 2 := by linarith
  have hklo : (k : ℝ) ≤ a + 1 / 2 := Nat.floor_le ha0
  have hkhi : a + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk2 : 2 ≤ k := (Nat.le_floor_iff ha0).2 (by norm_num; linarith)
  have hkB : k ≤ Nat.ceil B + 1 := by
    have hceil := Nat.le_ceil B
    have h : (k : ℝ) ≤ (Nat.ceil B : ℝ) + 1 := by linarith
    exact_mod_cast h
  have hZa : |Z| = U ^ a := by
    rw [Real.rpow_def_of_pos hU0]
    have heq : Real.log U * a = Real.log |Z| := by
      dsimp [a]
      field_simp
    rw [heq, Real.exp_log hZ0]
  refine ⟨k, hk2, hkB, ?_, ?_⟩ <;>
    rw [hZa, ← Real.rpow_add hU0]
  · exact Real.rpow_le_rpow_of_exponent_le hU.le (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le hU.le (by linarith)

theorem reciprocal_phase_uniform_of_terminal
    (hterminal : ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ U : ℝ in atTop, ReciprocalTerminalPowerBound k C U)
    (B : ℝ) (hB : 4 ≤ B) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
      ∀ᶠ U : ℝ in atTop, ∀ (Z : ℝ) (L R : ℤ),
        U ^ ((3:ℝ)/2) ≤ |Z| → |Z| ≤ U ^ B →
        U ≤ (L : ℝ) → (R : ℝ) ≤ 2 * U →
        ‖∑ n ∈ Finset.Icc L R, differencingPhase (Z / (n : ℝ))‖ ≤
          A * U ^ (1 - δ) := by
  let F : ℕ → ℝ → (ℝ × ℤ × ℤ) → ℝ := fun _ _ z =>
    ‖∑ n ∈ Finset.Icc z.2.1 z.2.2, differencingPhase (z.1 / (n : ℝ))‖
  let P : ℕ → ℝ → (ℝ × ℤ × ℤ) → Prop := fun k U z =>
    U ^ (-(3 : ℝ) / 2) ≤ |z.1| * U ^ (-((k : ℝ) + 1)) ∧
    |z.1| * U ^ (-((k : ℝ) + 1)) ≤ U ^ (-(1 : ℝ) / 2) ∧
    U ≤ (z.2.1 : ℝ) ∧ (z.2.2 : ℝ) ≤ 2 * U
  have horders : ∀ k : ℕ, 2 ≤ k → k ≤ Nat.ceil B + 1 →
      ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∃ T : ℝ,
        ∀ U : ℝ, T ≤ U → ∀ z : ℝ × ℤ × ℤ,
          P k U z → F k U z ≤ A * U ^ (1 - δ) := by
    intro k hk _
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hktwo : (2 : ℝ) ≤ k := by exact_mod_cast hk
    let α : ℝ := 1 / (10 * (k : ℝ))
    have hα : 0 < α := by dsimp [α]; positivity
    have hαsmall : α < (1 : ℝ) / 5 := by
      dsimp [α]
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 10 * k)).2
      nlinarith
    obtain ⟨C, hC, hterm⟩ := hterminal k hk
    have hb := reciprocal_interval_budget_eventually (k - 2) α C hα hαsmall hC
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hterm.and hb)
    refine ⟨36, α / (2 : ℝ) ^ (k - 2), by norm_num, by positivity, T, ?_⟩
    intro U hU z hz
    obtain ⟨ht, hb⟩ := hT U hU
    exact hb z.2.1 z.2.2 hz.2.2.1 hz.2.2.2 (fun x => z.1 / x)
      (ht z.1 hz.1 hz.2.1 z.2.1 z.2.2 hz.2.2.1 hz.2.2.2)
  obtain ⟨A, δ, hA, hδ, T, _, hbound⟩ :=
    finite_uniform_rpow_saving (Finset.Icc 2 (Nat.ceil B + 1)) F P 1
      (fun k hk => horders k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
  refine ⟨A, δ, hA, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop T, eventually_gt_atTop (1 : ℝ)] with U hU hUone
  intro Z L R hlo hhi hL hR
  obtain ⟨k, hk, hkB, hklo, hkhi⟩ := reciprocal_phase_order hUone hB hlo hhi
  exact hbound k (Finset.mem_Icc.mpr ⟨hk,hkB⟩) U hU (Z, L, R) ⟨hklo, hkhi, hL, hR⟩

theorem integerLaw : IntegerLaw := by
  intro C hC
  obtain ⟨A, δ, hA, hd, ht⟩ :=
    reciprocal_phase_uniform_of_terminal reciprocal_terminal_bound_eventually C hC
  refine ⟨A, δ, hA, hd, ?_⟩
  filter_upwards [ht] with U hU
  intro Z L R hlo hhi hL hR
  have e : (∑ n ∈ Finset.Icc L R, phase (Z / (n : ℝ))) =
      ∑ n ∈ Finset.Icc (L:ℤ) R, differencingPhase (Z / (n : ℝ)) := by
    refine Finset.sum_bij' (fun n _ => (n:ℤ)) (fun n _ => n.toNat) ?_ ?_ ?_ ?_ ?_
    · simp
    · simp only [Finset.mem_Icc]; intros; omega
    · simp
    · simp only [Finset.mem_Icc]; intros; omega
    · intro n _
      rw [Int.cast_natCast]; rfl
  rw [e]
  exact hU Z L R hlo hhi (by exact_mod_cast hL) (by exact_mod_cast hR)

end Consecutive.Endpoint

end
end
end FileEndpointInteger
