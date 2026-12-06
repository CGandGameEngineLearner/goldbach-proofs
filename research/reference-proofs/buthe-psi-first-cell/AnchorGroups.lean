import AnchorIdentity

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ButheAnchor

def mertens (n : ℕ) : ℤ := ∑ i ∈ Ioc 0 n, μ i

theorem mertens_convolution {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ Ioc 0 n, mertens (n/d)) = 1 := by
  rw [show (∑ d ∈ Ioc 0 n, mertens (n/d)) =
      ∑ m ∈ Ioc 0 n, ∑ v ∈ m.divisorsAntidiagonal, μ v.2 from
      (hyperbola n (fun _ k => μ k)).symm]
  have term {m : ℕ} (hm : m ∈ Ioc 0 n) :
      (∑ v ∈ m.divisorsAntidiagonal, μ v.2) = (1 : ArithmeticFunction ℤ) m := by
    rw [← coe_zeta_mul_moebius,ArithmeticFunction.mul_apply]
    apply sum_congr rfl
    intro v hv
    have prod := (Nat.mem_divisorsAntidiagonal.mp hv).1
    have h : v.1 ≠ 0 := by
      intro e
      rw [e,zero_mul] at prod
      exact (mem_Ioc.mp hm).1.ne prod
    simp [ArithmeticFunction.natCoe_apply,zeta_apply_ne h]
  rw [sum_congr rfl (fun m hm => term hm)]
  simp [ArithmeticFunction.one_apply,hn.ne']

/-- The recurrence used by the large-quotient Mertens calculation. -/
theorem mertens_step {n : ℕ} (hn : 0 < n) :
    mertens n = 1 - ∑ d ∈ Ioc 1 n, mertens (n/d) := by
  have h := mertens_convolution hn
  rw [← sum_Ioc_consecutive (fun d => mertens (n/d)) (by decide : 0≤1) hn] at h
  simp at h
  omega

theorem constant_quotient {n l r q d : ℕ} (hl : n/(l+1)=q) (hr : n/r=q)
    (hd : d ∈ Ioc l r) : n/d=q := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hd
  have h1 : n/d ≤ n/(l+1) := Nat.div_le_div_left lo (by omega)
  have h2 : n/r ≤ n/d := Nat.div_le_div_left hi (by omega)
  omega

/-- Endpoint checks suffice for an entire equal-quotient block in the anchor sum. -/
theorem log_block {n l r q : ℕ} (hlr : l ≤ r) (hl : n/(l+1)=q) (hr : n/r=q) :
    (∑ d ∈ Ioc l r, (μ d : ℝ)*Real.log (n/d).factorial) =
       ((mertens r-mertens l : ℤ):ℝ)*Real.log q.factorial := by
  have h : (∑ d ∈ Ioc l r, μ d) = mertens r-mertens l := by
    unfold mertens
    rw [← sum_Ioc_consecutive (fun d => μ d) (Nat.zero_le l) hlr]
    ring
  rw [← h, Int.cast_sum, sum_mul]
  exact sum_congr rfl fun d hd => by rw [constant_quotient hl hr hd]

end ButheAnchor
