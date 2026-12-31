import Conjectures.EdgePublic.TothConditionalHistoryPath.KCouple

namespace Path765
open RefreshPath Finset
open TothMixing (PN)
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

lemma preInit {k : ℕ} (hk : 16 ≤ k) (η u : ℝ) (n : ℕ) (x : ℕ → ℝ)
    (hx : RefreshPath.State x) (π : Equiv.Perm (Fin k)) :
    preD (k+2*n) x (scl η (PN k π)) ≤ distK k u x π + |η-u| + 2*(n:ℝ)/k := by
  have hk0 : 0 < k := by omega
  have hy := TothMixing.PN_state hk0 π
  have h : ranksK k π = PN k π := Usha411.stickSorted hk0 π
  rw [preD,sum_range_add]
  refine add_le_add ?_ ?_
  · have he (i : ℕ) : |x i - scl η (PN k π) i| ≤
        |x i - u * ranksK k π i| + |η-u| * PN k π i := by
      apply (abs_sub_le _ (u * ranksK k π i) _).trans
      rw [h,scl,← sub_mul,abs_mul,abs_sub_comm u η,abs_of_nonneg (hy.2.1 i)]
    refine (sum_le_sum (s:=range k) (fun i _ => he i)).trans ?_
    rw [sum_add_distrib,← mul_sum]
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _)
      (sum_bound hy.2.1 hy.2.2 _))
  · refine le_trans (b := ∑ _i ∈ range (2*n), 1/(k:ℝ)) ?_ ?_
    · refine sum_le_sum fun i _ => ?_
      rw [scl,pn_vanish π _ (by omega),mul_zero,sub_zero,abs_of_nonneg (hx.2.1 _)]
      exact tiny hk0 hx (by omega)
    rw [sum_const, card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)

end Path765
