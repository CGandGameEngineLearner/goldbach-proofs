import B23ShoulderAssembly

namespace B23ShoulderStepIntersection

open Finset B23ShoulderSigned B23ShoulderRecords B23ShoulderAssembly
open scoped BigOperators Classical

noncomputable section

def lowPrefixWeight (U q H b : ℕ) : ℝ :=
  -(∑ d ∈ b.divisors.filter (fun d => d ≤ U ∧ d*q ≤ H), μ d)

def highPrefixWeight (U q H b : ℕ) : ℝ :=
  -(∑ d ∈ b.divisors.filter (fun d => d ≤ U ∧ H < d*q), μ d)

theorem prefix_split {U q H b : ℕ} (hb : b ≠ 1) :
    shortWeight U b = lowPrefixWeight U q H b + highPrefixWeight U q H b := by
  rw [shortWeight_eq_neg_prefix _ _ hb, lowPrefixWeight, highPrefixWeight]
  unfold μ
  have h := sum_filter_add_sum_filter_not (b.divisors.filter (fun d => d ≤ U))
    (fun d => d*q ≤ H) (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ))
  rw [filter_filter, filter_filter] at h
  simp only [not_le] at h
  linarith only [h]

theorem lowPrefixWeight_eq_original {U q H b : ℕ} (hb : b ≠ 1) (h : U*q ≤ H) :
    lowPrefixWeight U q H b = shortWeight U b := by
  rw [lowPrefixWeight, shortWeight_eq_neg_prefix _ _ hb]
  unfold μ
  congr 2
  ext d
  simp only [mem_filter]
  exact ⟨fun hd => ⟨hd.1,hd.2.1⟩,
    fun hd => ⟨hd.1,hd.2,(Nat.mul_le_mul_right q hd.2).trans h⟩⟩

theorem lowPrefixWeight_eq_moving {U q H b : ℕ} (hq : 0 < q) :
    lowPrefixWeight U q H b = -(∑ d ∈ b.divisors.filter
      (fun d => d ≤ min U (H/q)), μ d) := by
  unfold lowPrefixWeight
  congr 2
  ext d
  simp only [mem_filter, le_min_iff, Nat.le_div_iff_mul_le hq]

theorem supported_right_prime_cap {b q n Q : ℕ} (hsupp : b*q ≤ n) (hQ : Q < q) :
    b*(Q+1) ≤ n :=
  (Nat.mul_le_mul_left b (Nat.succ_le_of_lt hQ)).trans hsupp

/-- On any pair pool, the automatic low-step slice keeps the signed original
right weight. The pool may already carry the two unmarked indicators. -/
theorem automatic_slice_eq_original (P : Finset (Row × Row)) (n H Q : ℕ)
    (hQ : cutoff n * Q ≤ H) (hb : ∀ r ∈ P, r.2.1 ≠ 1) :
    (∑ r ∈ P.filter (fun r => r.2.2 ≤ Q), pairWeight n r) =
      ∑ r ∈ P.filter (fun r => r.2.2 ≤ Q),
        rowWeight (cutoff n) r.1 *
          ((lowPrefixWeight (cutoff n) r.2.2 H r.2.1 *
            ArithmeticFunction.vonMangoldt r.2.2 : ℝ) : ℂ) := by
  apply sum_congr rfl
  intro r hr
  obtain ⟨hr,hq⟩ := mem_filter.mp hr
  rw [lowPrefixWeight_eq_original (hb r hr) ((Nat.mul_le_mul_left _ hq).trans hQ)]
  rfl

end
end B23ShoulderStepIntersection
