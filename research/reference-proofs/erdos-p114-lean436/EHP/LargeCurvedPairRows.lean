module

public import EHP.LargeCurvedPairBounds

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EHP

/-- Summing in the signed residue offset bounds each full row, uniformly in
the row index. Zero entries need not be assigned distinct offsets. -/
theorem high_pair_rows_of_offset_bound (n : ℕ) (s A : ℝ) (hs₀ : 0≤s) (hA : 0≤A)
    (hentry : ∀ j k : ℕ, 2≤j → 2≤k → ∀ m : ℤ, (k:ℤ)-(j:ℤ)=m*(n:ℤ) →
      highPairKernel n (n:ℝ)⁻¹ s j k ≤ A*curvedRowWeight m) :
    (∀ j, Summable (fun k => highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2))) ∧
    (∀ j, (∑' k, highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2)) ≤ A*(41/9)) := by
  classical
  have hmajor := curvedRowWeight_hasSum.mul_left A
  have hrow (j : ℕ) : Summable (fun k => highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2)) ∧
      (∑' k, highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2)) ≤ A*(41/9) := by
    let f (k : ℕ) := highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2)
    let m (k : ℕ) := ((k:ℤ)-(j:ℤ))/(n:ℤ)
    have hoff (k : ℕ) (hk : f k ≠ 0) : (k:ℤ)-(j:ℤ) = m k*(n:ℤ) := by
      have hc : ((j+2:ℕ):ZMod n)=((k+2:ℕ):ZMod n) := by
        by_contra h
        exact hk (by simp only [f,highPairKernel,h,false_and,ite_false])
      have hc₀ : (j:ZMod n)=(k:ZMod n) := by push_cast at hc; exact add_right_cancel hc
      have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub (j:ℤ) (k:ℤ) n).mp
        (by simpa only [Int.cast_natCast] using hc₀)
      exact (Int.ediv_mul_cancel hdiv).symm
    have hsum (S : Finset ℕ) : ∑ k∈S, f k ≤ A*(41/9) := by
      let T := S.filter (fun k => f k≠0)
      have he : ∑ k∈S,f k = ∑ k∈T,f k := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k hk hnT
        by_contra h
        exact hnT (Finset.mem_filter.mpr ⟨hk,h⟩)
      have hm (k : ℕ) (hk : k∈T) := hoff k (Finset.mem_filter.mp hk).2
      rw [he]
      calc
        _ ≤ ∑ k∈T, A*curvedRowWeight (m k) := by
          apply Finset.sum_le_sum
          intro k hk
          apply hentry (j+2) (k+2) (by omega) (by omega) (m k)
          push_cast
          linarith only [hm k hk]
        _ = ∑ t∈T.image m, A*curvedRowWeight t := by
          symm
          apply Finset.sum_image
          intro k hk l hl hkl
          have e := hm k hk
          rw [hkl, ← hm l hl] at e
          omega
        _ ≤ ∑' t, A*curvedRowWeight t :=
          hmajor.summable.sum_le_tsum _ (fun t _ => by unfold curvedRowWeight; positivity)
        _ = A*(41/9) := hmajor.tsum_eq
    have h := summable_of_sum_le (fun k => highPairKernel_nonneg n _ s hs₀ (j+2) (k+2)) hsum
    exact ⟨h,h.tsum_le_of_sum_le hsum⟩
  exact ⟨fun j => (hrow j).1, fun j => (hrow j).2⟩

theorem large_high_pair_rows (n : ℕ) (hn : 2≤n) (s : ℝ) (hs : 5/2≤s) :
    (∀ j, Summable (fun k => highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2))) ∧
    (∀ j, (∑' k, highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2)) ≤ 10*(n:ℝ)) := by
  have h := high_pair_rows_of_offset_bound n s (2*n) (by linarith) (by positivity)
    (fun j k _ _ m hm => highPairKernel_le_row_weight n j k hn s hs m hm)
  exact ⟨h.1,fun j => (h.2 j).trans (by linarith [Nat.cast_nonneg (α:=ℝ) n])⟩

end EHP
