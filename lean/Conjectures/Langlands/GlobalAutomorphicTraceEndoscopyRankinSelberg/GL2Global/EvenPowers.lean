
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.EulerLog
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A finite power-sum obstruction to a zero at the antipodal point.
Compact simultaneous recurrence replaces any appeal to a bound on root weights. -/
noncomputable section
namespace LanglandsAutomorphic.GL2Global
open Filter Topology
open scoped ComplexConjugate

variable {J : Type*} [Fintype J]

theorem return_times (u : J → Circle) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, 0 < ((u i : ℂ) ^ n).re := by
  obtain ⟨v, k, hk, hv⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => fun i => u i ^ n)
  have h (i : J) : ∀ᶠ j in atTop, 0 < ((u i : ℂ) ^ (k (j+1) - k j)).re := by
    have hi : Tendsto (fun j => (u i : ℂ) ^ k j) atTop (𝓝 (v i : ℂ)) := by
      exact (continuous_subtype_val.tendsto (v i)).comp (tendsto_pi_nhds.mp hv i)
    have ht := ((hi.comp (tendsto_add_atTop_nat 1)).div hi (Circle.coe_ne_zero (v i)))
    rw [div_self (Circle.coe_ne_zero (v i))] at ht
    have hr := (Complex.continuous_re.tendsto _).comp ht
    filter_upwards [hr.eventually (lt_mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp))]
      with j hj
    rw [pow_sub₀ _ (Circle.coe_ne_zero _) (hk.monotone (Nat.le_succ j)), ← div_eq_mul_inv]
    exact hj
  obtain ⟨j, hj⟩ := (eventually_all.mpr h).exists
  exact ⟨_, Nat.sub_pos_of_lt (hk (Nat.lt_succ_self j)), hj⟩

theorem simultaneous_positive (r : J → ℂ) (h : ∀ i, r i ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, 0 < (r i ^ (2*n)).re := by
  let u (i : J) : Circle := ⟨r i / ‖r i‖, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (h i))]⟩
  obtain ⟨n, hn, he⟩ := return_times (fun i => u i ^ 2)
  refine ⟨n, hn, fun i => ?_⟩
  have hi := he i
  rw [Circle.coe_pow, ← pow_mul] at hi
  change 0 < ((r i / (‖r i‖ : ℂ)) ^ (2*n)).re at hi
  rw [div_pow, ← Complex.ofReal_pow, Complex.div_ofReal_re] at hi
  exact (div_pos_iff_of_pos_right (pow_pos (norm_pos_iff.mpr (h i)) _)).mp hi

/-- If both negative extremal roots occur, all remaining roots have nonpositive
even power sums. The return-time lemma rules out a nonempty remainder, and a
single strict moment rules out an empty remainder. -/
theorem no_antipode (D : ℝ) (hD : 1 < D) (r : J → ℂ) (hn : ∀ i, r i ≠ 0)
    (pair : ∀ i, 1 < ‖r i‖ → ∃ j, r i * conj (r j) = D)
    (upper : ∀ n : ℕ, 0 < n → (∑ i, (r i ^ (2*n)).re) ≤ 1 + D^(2*n))
    (strict : ∃ n : ℕ, 0 < n ∧ (∑ i, (r i ^ (2*n)).re) < 1 + D^(2*n)) :
    ∀ i, r i ≠ -(D : ℂ) := by
  classical
  intro i hi
  have hpos : 0 < D := lt_trans zero_lt_one hD
  obtain ⟨j, hj⟩ := pair i (by rw [hi, norm_neg, Complex.norm_real, Real.norm_of_nonneg hpos.le]; exact hD)
  have hj' : r j = -1 := by
    rw [hi] at hj
    have he : conj (r j) = -1 := mul_left_cancel₀ (hn i) (by rw [hi, hj]; ring)
    simpa using congrArg (starRingEnd ℂ) he
  have hji : j ≠ i := by
    intro e
    rw [e, hi] at hj'
    exact hD.ne (by exact_mod_cast (neg_injective hj').symm)
  let s := (Finset.univ.erase i).erase j
  have split (n : ℕ) : (∑ k, (r k ^ (2*n)).re) =
      (∑ k ∈ s, (r k ^ (2*n)).re) + 1 + D^(2*n) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩), hj', hi]
    simp only [s, pow_mul, neg_sq, one_pow, Complex.one_re, ← Complex.ofReal_pow, Complex.ofReal_re]
  obtain ⟨m, hm, hlt⟩ := strict
  rw [split m] at hlt
  have hs : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hlt
    linarith
  obtain ⟨n, hn', hret⟩ := simultaneous_positive r hn
  have ht := upper n hn'
  rw [split n] at ht
  have hu : 0 < ∑ k ∈ s, (r k ^ (2*n)).re := Finset.sum_pos (fun k _ => hret k) hs
  linarith

theorem two_powers (a : Roots) (ha : a 0 ≠ 0) (m : ℕ) :
    tracePower a m ≠ 0 ∨ tracePower a (2*m) ≠ 0 := by
  by_cases h : tracePower a m = 0
  · right
    simp only [tracePower, Fin.sum_univ_two] at h ⊢
    have e : a 1 ^ m = -(a 0 ^ m) := eq_neg_of_add_eq_zero_right h
    rw [Nat.mul_comm 2 m, pow_mul, pow_mul, e, neg_sq, ← two_mul]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (pow_ne_zero _ ha))
  · exact Or.inl h

end LanglandsAutomorphic.GL2Global
