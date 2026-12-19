module

public import EHP.DilatedRootProduct

@[expose] public section
noncomputable section
open Complex Polynomial Finset

namespace EHP

/-- On the exterior of a disk, a nonvanishing comparison polynomial can
replace the leading monomial in the coefficient test for root location. -/
theorem root_radius_of_reverse_comparison (P : ℂ[X]) (d : ℕ) (hd : P.natDegree≤d)
    (scale : ℂ) (b : ℕ → ℂ) (e : ℕ → ℝ) (r K : ℝ) (hr : 0<r)
    (hc : ∀ i, i≤d → ‖b i-P.coeff (d-i)/scale‖≤e i)
    (hmodel : ∀ z : ℂ, r≤‖z‖ → K≤‖∑ i∈range (d+1), b i/z^i‖)
    (herr : (∑ i∈range (d+1), e i/r^i)<K) (z : ℂ) (hz : P.eval z=0) :
    ‖z‖<r := by
  by_contra! hout
  have hz₀ : z≠0 := norm_pos_iff.mp (hr.trans_le hout)
  have hsum : (∑ i∈range (d+1), (P.coeff (d-i)/scale)/z^i)=0 := by
    calc
      _ = (∑ i∈range (d+1), P.coeff (d-i)/z^i)/scale := by
        rw [sum_div]
        apply sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [←eval_div_power_eq_reverse_sum P d hd z hz₀,hz,zero_div,zero_div]
  have hmod := hmodel z hout
  have heq : (∑ i∈range (d+1), (b i-P.coeff (d-i)/scale)/z^i)=∑ i∈range (d+1), b i/z^i := by
    simp only [sub_div,sum_sub_distrib,hsum,sub_zero]
  rw [←heq] at hmod
  apply herr.not_ge
  apply hmod.trans ((norm_sum_le _ _).trans _)
  apply sum_le_sum
  intro i hi
  have hi' : i≤d := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hbound := hc i hi'
  rw [norm_div,norm_pow]
  apply (div_le_div_of_nonneg_right hbound (pow_nonneg (norm_nonneg _) _)).trans
  exact div_le_div_of_nonneg_left ((norm_nonneg _).trans hbound) (pow_pos hr _)
    (pow_le_pow_left₀ hr.le hout _)

/-- A model with m+1 reversed coefficients is padded with zeros when it
is compared with the n coefficients of the original derivative. -/
theorem sum_supported_prefix {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m n : ℕ) (hm : m<n) :
    (∑ i∈range n, if i≤m then f i else 0)=∑ i∈range (m+1), f i := by
  rw [←sum_filter]
  have hs : (range n).filter (fun i => i≤m)=range (m+1) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [hs]

end EHP
