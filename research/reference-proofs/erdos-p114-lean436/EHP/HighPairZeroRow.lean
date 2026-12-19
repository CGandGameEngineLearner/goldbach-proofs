module

public import EHP.CurvedPairMatrix

@[expose] public section

noncomputable section

open scoped BigOperators

namespace EHP

theorem highPairKernel_zero_row_support (n k : ℕ) (x s : ℝ)
    (hx : 0 < x) (hnx : (n : ℝ)*x = 1)
    (h : highPairKernel n x s 0 k ≠ 0) : ∃ q : ℕ, k = n*(q+2) := by
  unfold highPairKernel at h
  split_ifs at h with hc
  · have hdiv : n ∣ k := (ZMod.natCast_eq_zero_iff k n).mp (by simpa using hc.1.symm)
    obtain ⟨q, rfl⟩ := hdiv
    have he : ((0 : ℝ)+(n*q : ℕ)-1)*x = (q : ℝ)-x := by
      push_cast
      linear_combination (q : ℝ)*hnx
    simp only [Nat.cast_zero] at hc
    rw [he] at hc
    have hqR : (1 : ℝ) < q := by linarith [hc.2]
    have hq : 2 ≤ q := by exact_mod_cast hqR
    exact ⟨q-2, by rw [Nat.sub_add_cancel hq]⟩
  · exact (h rfl).elim

theorem highPairKernel_zero_row_multiple (n q : ℕ) (x s : ℝ)
    (hx : x < 1) (hnx : (n : ℝ)*x = 1) :
    highPairKernel n x s 0 (n*(q+2)) = curvedLinearWeight x s q := by
  have hnxq : (n*(q+2) : ℕ)*x = (q : ℝ)+2 := by
    push_cast
    linear_combination ((q : ℝ)+2)*hnx
  have he : ((0 : ℝ)+(n*(q+2) : ℕ)-1)*x = (q : ℝ)+2-x := by
    nlinarith only [hnxq]
  have hm : |((0 : ℝ)-(n*(q+2) : ℕ))*x| = (q : ℝ)+2 := by
    rw [zero_sub, neg_mul, abs_neg, hnxq, abs_of_nonneg (by positivity)]
  have hp : -((0 : ℝ)+(n*(q+2) : ℕ))*x = -((q : ℝ)+2) := by
    nlinarith only [hnxq]
  have hc : ((0 : ℕ) : ZMod n) = ((n*(q+2) : ℕ) : ZMod n) := by simp
  have hv : 1 < ((0 : ℝ)+(n*(q+2) : ℕ)-1)*x := by
    rw [he]
    have hq := Nat.cast_nonneg (α := ℝ) q
    linarith
  unfold highPairKernel
  simp only [Nat.cast_zero] at hc ⊢
  rw [ite_eq_left ⟨hc, hv⟩, he, hm, hp]
  rfl

/-- The zero row contains exactly the high multiples of n; this
reindexing includes a proof that every omitted coefficient is zero. -/
theorem high_pair_zero_row_sum (n : ℕ) (hn : 0 < n) (x s : ℝ) (a : ℕ → ℂ)
    (ha0 : a 0 = 1) (hx : 0 < x) (hx1 : x < 1) (hnx : (n : ℝ)*x = 1)
    (hw : Summable (fun q => ‖a (n*(q+2))‖*curvedLinearWeight x s q)) :
    Summable (fun k => highPairKernel n x s 0 k*‖a 0‖*‖a k‖) ∧
      (∑' k, highPairKernel n x s 0 k*‖a 0‖*‖a k‖) =
        ∑' q, ‖a (n*(q+2))‖*curvedLinearWeight x s q := by
  let f : ℕ → ℕ := fun q => n*(q+2)
  let w : ℕ → ℝ := fun k => highPairKernel n x s 0 k*‖a 0‖*‖a k‖
  have hf : Function.Injective f := by
    intro q r h
    have hh : q+2 = r+2 := mul_left_cancel₀ hn.ne' h
    omega
  have hzero (k : ℕ) (hk : k ∉ Set.range f) : w k = 0 := by
    have hK : highPairKernel n x s 0 k = 0 := by
      by_contra hK
      obtain ⟨q, hq⟩ := highPairKernel_zero_row_support n k x s hx hnx hK
      exact hk ⟨q, hq.symm⟩
    simp only [w, hK, zero_mul]
  have he (q : ℕ) : w (f q) = ‖a (n*(q+2))‖*curvedLinearWeight x s q := by
    simp only [w, f, highPairKernel_zero_row_multiple n q x s hx1 hnx,
      ha0, norm_one, mul_one, mul_comm]
  have hh : HasSum (w ∘ f) (∑' q, ‖a (n*(q+2))‖*curvedLinearWeight x s q) := by
    change HasSum (fun q => w (f q)) _
    simpa only [he] using hw.hasSum
  have hs : HasSum w (∑' q, ‖a (n*(q+2))‖*curvedLinearWeight x s q) :=
    (hf.hasSum_iff hzero).mp hh
  exact ⟨hs.summable, hs.tsum_eq⟩

end EHP
