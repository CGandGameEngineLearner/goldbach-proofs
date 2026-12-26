import Conjectures.Goldbach.SurplusAffineHingeMove.HBundleQ
import Conjectures.Goldbach.SurplusAffineHingeMove.HPeelLabel
namespace NianAffineMove
open Finset HS
open scoped Classical
noncomputable section

theorem bundled (S : HSieveLaw) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N g : ℕ) (δ : ℝ) (b : Bool) (h a : ℝ),
    2 ≤ N → Even N → 1 ≤ g →
    (∑ m ∈ support N g, firstBill N m b h) ≤
      C*oddEuler N*oddEuler g*((N:ℝ)/g)/(Real.log N)^2 * firstBundle N b h ∧
    (∑ m ∈ support N g, pairBill N m δ b h a) ≤
      C*oddEuler N*oddEuler g*((N:ℝ)/g)/(Real.log N)^2 * pairBundle N δ b h a := by
  obtain ⟨C,hC,hb⟩ := bill_limit S
  refine ⟨C,hC,?_⟩
  intro N g δ b h a hN he hg
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  constructor
  · change _ ≤ price C N g * firstBundle N b h
    unfold firstBill firstBundle
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun w hw => ?_
    rw [fibre,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Peel.front_nn hL w b h)
    have hv (q : ℕ) (hq : q ∈ fronts N) : q.Prime ∧ 1 ≤ 8*((1:ℕ):ℝ)*u N q := by
      obtain ⟨_,hp,hq'⟩ := mem_filter.mp hq
      refine ⟨hp,?_⟩
      push_cast
      linarith
    simpa only [Nat.cast_one,one_pow,one_mul] using
      hb N g w 1 (fronts N) hN he hg (mem_Icc.mp hw).1 le_rfl hv
  · change _ ≤ price C N g * pairBundle N δ b h a
    unfold pairBill pairBundle
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun s hs => ?_
    rw [← mul_assoc,mul_sum,sum_comm]
    refine sum_le_sum fun v hv => ?_
    rw [← mul_assoc,mul_sum,sum_comm]
    refine sum_le_sum fun w hw => ?_
    rw [← mul_assoc,mul_sum,sum_comm]
    refine sum_le_sum fun p hp => ?_
    rw [fibre,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _
      (show 0 ≤ pairCharge N v w p b h a from add_nonneg (swing_nonneg _ _ _ _) (swing_nonneg _ _ _ _))
    have hs' := (mem_Icc.mp hs).1
    have hv' := (mem_Icc.mp (mem_filter.mp hv).1).1
    have hw' := (mem_Icc.mp (mem_filter.mp hw).1).1
    have hp' := (mem_Icc.mp (mem_filter.mp hp).1).1
    have hvq (q : ℕ) (hq : q ∈ primesAt N s) : q.Prime ∧ 1 ≤ 8*(s:ℝ)*u N q := by
      obtain ⟨_,hqP,hu⟩ := mem_filter.mp hq
      exact ⟨hqP,by linarith⟩
    refine (hb N g (p*v*w) s (primesAt N s) hN he hg
      (Nat.mul_pos (Nat.mul_pos hp' hv') hw') hs' hvq).trans ?_
    have hm : oddEuler (p*v*w) ≤ oddEuler p * oddEuler v * oddEuler w :=
      (oddEuler_mul _ _).trans
        (mul_le_mul_of_nonneg_right (oddEuler_mul p v) (oddEuler_positive w).le)
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm
        (Nat.cast_nonneg (α:=ℝ) (p*v*w))) (sq_nonneg (s:ℝ))) (price_nn hC N g)).trans_eq ?_
    simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
    ring

end
end NianAffineMove
