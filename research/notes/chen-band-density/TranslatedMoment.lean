import BlockDensity
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Uniform translated moments for the singular factor in the four-form Chen sieve.
On an interval (T,T+H] the count of multiples of d is at most H/d+1.
For d ≤ T+H, the contribution of the rounding error is bounded using dᵋ ≤ (T+H)ᵋ.
This gives a length-scale bound on all windows of fixed polynomial length. -/

namespace Conjectures.Cuts.ChenSingularFactor

open Finset

private theorem translated_multiples (T H d : ℕ) :
    ((Ioc T (T+H)).filter (d ∣ ·)).card ≤ H / d + 1 := by
  have hu := Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le T) (Nat.le_add_right T H)
  have hd : Disjoint ((Ioc 0 T).filter (d ∣ ·)) ((Ioc T (T + H)).filter (d ∣ ·)) :=
    (Ioc_disjoint_Ioc_of_le (le_refl T)).mono (filter_subset ..) (filter_subset ..)
  have he := congrArg (fun S : Finset ℕ => (S.filter (d ∣ ·)).card) hu
  simp only [filter_union, card_union_of_disjoint hd, Nat.Ioc_filter_dvd_card_eq_div] at he
  have hh := Nat.add_div_le_div_add_div_add_one T H d
  omega

private theorem translated_divisor_budget (T H d : ℕ) (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (((Ioc T (T+H)).filter (d ∣ ·)).card : ℝ) ≤
      ((H : ℝ) + ((T + H : ℕ) : ℝ)^ε) / (d : ℝ)^ε := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hden := Real.rpow_pos_of_pos hdR ε
  by_cases hlarge : T + H < d
  · have he : (Ioc T (T + H)).filter (d ∣ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      have ⟨hmem, hdk⟩ := mem_filter.mp hk
      have ⟨hl, hu⟩ := mem_Ioc.mp hmem
      exact (Nat.not_le_of_gt hlarge) ((Nat.le_of_dvd (by omega) hdk).trans hu)
    rw [he, card_empty, Nat.cast_zero]
    positivity
  · have hsmall : (d : ℝ)^ε ≤ ((T+H : ℕ) : ℝ)^ε :=
      Real.rpow_le_rpow hdR.le (by exact_mod_cast (Nat.le_of_not_gt hlarge)) hε.le
    have hexp : (d : ℝ)^ε ≤ (d : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd : (1 : ℝ) ≤ d) hε1
    have hcount := translated_multiples T H d
    calc
      _ ≤ ((H/d : ℕ) : ℝ) + 1 := by exact_mod_cast hcount
      _ ≤ (H : ℝ) / d + 1 := by gcongr; exact Nat.cast_div_le
      _ ≤ (H : ℝ) / (d : ℝ)^ε + ((T+H : ℕ) : ℝ)^ε / (d : ℝ)^ε :=
        add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg H) hden hexp)
          ((one_le_div hden).mpr hsmall)
      _ = _ := (add_div ..).symm

private theorem translated_euler (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (T H : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∑ k ∈ Ioc T (T+H), (factor P k)^6 ≤
      ((H : ℝ) + ((T+H : ℕ) : ℝ)^ε) * ∏ p ∈ P, (1 + excess p / (p : ℝ)^ε) := by
  classical
  let M := (H : ℝ) + ((T + H : ℕ) : ℝ) ^ ε
  change _ ≤ M * _
  have hrewrite (k : ℕ) : (factor P k)^6 =
      ∏ p ∈ P, (1 + if p ∣ k then excess p else 0) := by
    rw [factor, ← prod_pow, prod_filter]
    apply prod_congr rfl
    intro p _
    by_cases hd : p ∣ k <;> simp [hd, excess]
  simp_rw [hrewrite, prod_one_add]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro S hS
  have hsub := mem_powerset.mp hS
  let d := ∏ p ∈ S, p
  have hd : 0 < d := prod_pos fun p hp => (hP p (hsub hp)).pos
  have hdiv (k : ℕ) : (∀ p ∈ S, p ∣ k) ↔ d ∣ k :=
    ⟨prod_primes_dvd _ (fun p hp => (hP _ (hsub hp)).prime),
      fun h p hp => (dvd_prod_of_mem id hp).trans h⟩
  simp_rw [prod_ite_zero, hdiv]
  rw [← sum_filter, sum_const, nsmul_eq_mul, prod_div_distrib,
    Real.finsetProd_rpow S (fun p : ℕ => (p : ℝ)) (fun p _ => Nat.cast_nonneg p) ε,
    ← Nat.cast_prod]
  exact (mul_le_mul_of_nonneg_right (translated_divisor_budget T H d hd hε hε1)
    (prod_nonneg fun p _ => excess_nonneg p)).trans_eq (by dsimp only [M,d]; ring)

private theorem translated_euler_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Finset ℕ, (∀ p ∈ P, 3 < p) →
      (∏ p ∈ P, (1 + excess p / (p : ℝ)^ε)) ≤ C := by
  let major := fun n : ℕ => 13650 * (1 / (n : ℝ)^(1+ε))
  have hs : Summable major :=
    (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1+ε)).mul_left 13650
  refine ⟨Real.exp (∑' n, major n), Real.exp_pos _, fun P hP => ?_⟩
  apply (Real.prod_one_add_le_exp_sum P (fun p => div_nonneg (excess_nonneg p) (by positivity))).trans
  apply Real.exp_le_exp.mpr
  refine (sum_le_sum fun p hp => ?_).trans (hs.sum_le_tsum _ (fun n _ => by dsimp [major]; positivity))
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by have := hP p hp; omega)
  have ha := excess_div_le p (hP p hp)
  have hb : excess p ≤ 13650 / (p : ℝ) := by
    have := (div_le_iff₀ hp0).mp ha
    convert this using 1
    field_simp
  dsimp only [major]
  rw [Real.rpow_add hp0, Real.rpow_one]
  exact (div_le_div_of_nonneg_right hb (by positivity)).trans_eq (by ring)

/-- The full sixth moment over a translated interval, with a power error of any
exponent between zero (exclusive) and one (inclusive). -/
theorem full_sixth_moment_translated {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ T H : ℕ, ∑ k ∈ Ioc T (T+H), fullFactor k^6 ≤
      C * ((H : ℝ) + ((T+H : ℕ) : ℝ)^ε) := by
  obtain ⟨C,hC,h⟩ := translated_euler_bound hε
  refine ⟨C,hC,fun T H => ?_⟩
  let P := (range (T+H+1)).filter (fun p => Nat.Prime p ∧ 3 < p)
  have hP : ∀ p ∈ P, Nat.Prime p ∧ 3 < p := fun p hp => (mem_filter.mp hp).2
  have heq (k : ℕ) (hk : k ∈ Ioc T (T+H)) : fullFactor k = factor P k := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hk
    have hd (p : ℕ) (h : p ∣ k) : p < T+H+1 :=
      Nat.lt_succ_of_le ((Nat.le_of_dvd (by omega) h).trans hu)
    unfold fullFactor factor
    congr 1
    ext p
    simp only [P, mem_filter, mem_range, Nat.mem_primeFactors]
    grind
  calc
    _ = ∑ k ∈ Ioc T (T+H), (factor P k)^6 := sum_congr rfl fun k hk => by rw [heq k hk]
    _ ≤ _ := translated_euler P (fun p hp => (hP p hp).1) T H hε hε1
    _ ≤ _ := (mul_le_mul_of_nonneg_left (h P (fun p hp => (hP p hp).2)) (by positivity)).trans_eq (mul_comm ..)

/-- Translated second moment for the three shifted factors. The constant is
uniform in the left endpoint T and the length H. -/
theorem shifted_product_second_moment_translated {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ T H : ℕ,
      ∑ n ∈ Ioc T (T+H), (fullFactor n * fullFactor (n+2) * fullFactor (n+4))^2 ≤
        C * ((H : ℝ) + ((T+H+4 : ℕ) : ℝ)^ε) := by
  obtain ⟨C,hC,h⟩ := full_sixth_moment_translated hε hε1
  refine ⟨C,hC,fun T H => ?_⟩
  have hshift (s : ℕ) (hs : s ≤ 4) :
      ∑ n ∈ Ioc T (T+H), fullFactor (n+s)^6 ≤ C * ((H : ℝ) + ((T+H+4 : ℕ) : ℝ)^ε) := by
    refine le_trans ?_ ((h (T+s) H).trans ?_)
    · apply sum_le_sum_of_injOn (· + s) (fun _ _ _ _ => Nat.add_right_cancel)
      · intro m hm
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro n _; exact le_rfl
      · intro m _ _; positivity
    · have hcast : ((T+s+H : ℕ) : ℝ) ≤ ((T+H+4 : ℕ) : ℝ) := by
        exact_mod_cast (show T+s+H ≤ T+H+4 by omega)
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hcast hε.le)) hC.le
  have hthree := sum_le_sum (s := Ioc T (T+H)) fun n _ =>
    three_factor_amgm (fullFactor n) (fullFactor (n+2)) (fullFactor (n+4))
  simp only [← mul_sum, sum_add_distrib] at hthree
  have hz := hshift 0 (by decide)
  simp only [Nat.add_zero] at hz
  linarith only [hthree, hz, hshift 2 (by decide), hshift 4 (by decide)]

#print axioms shifted_product_second_moment_translated

end Conjectures.Cuts.ChenSingularFactor

namespace GoldbachResearch.ChenDensity

open Finset Conjectures.Cuts.ChenSingularFactor

/-- A long block with enough mass on a translated polynomial-length interval
gives a positive proportion of popular sums in that very interval. -/
theorem popular_on_translated_window {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ (A B D : Finset ℕ) (U T H : ℕ) (a : ℝ),
      3^4000 ≤ U → 0 < H → 0 < a → ((T+H+4 : ℕ) : ℝ)^ε ≤ H →
      A ⊆ Icc 1 U → roughBlock U A → roughBlock U B →
      D ⊆ Ioc T (T+H) → (∀ n ∈ D, n % 6 = 4) →
      (∀ x ∈ A, ∀ y ∈ B, x + y ∈ D) →
      a * H * ((U : ℝ) / (Real.log U)^4) ≤ (A.card : ℝ) * B.card →
      a^2 / (4*b) * H ≤
        ((D.filter (fun n => a * ((U : ℝ) / (Real.log U)^4) / 2 <
          (representations A B n : ℝ))).card : ℝ) := by
  obtain ⟨C,hC,hm⟩ := shifted_product_second_moment_translated hε hε1
  refine ⟨(163*8000^4)^2 * (2*C), by positivity, ?_⟩
  intro A B D U T H a hU hH ha hscale hA hra hrb hD h6 hadd hmass
  apply popular_of_factor_moment A B D U H a (2*C) hU hH ha (by positivity) hA hra hrb
    ((card_le_card hD).trans_eq (by simp)) h6 hadd hmass
  refine (sum_le_sum_of_subset_of_nonneg hD fun n _ _ => sq_nonneg _).trans ((hm T H).trans ?_)
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hscale) hC.le).trans_eq (by ring)

#print axioms popular_on_translated_window

end GoldbachResearch.ChenDensity
