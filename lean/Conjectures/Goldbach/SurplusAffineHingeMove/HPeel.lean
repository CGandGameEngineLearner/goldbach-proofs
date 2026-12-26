import Conjectures.Goldbach.SurplusAffineHingeMove.HPeelPacket
namespace NianAffineMove
noncomputable section
open Finset
open scoped Classical

namespace Peel
variable {N m q : ℕ} {δ h a : ℝ}

lemma Valid.front (V : Valid N m δ) (b : Bool)
    (hq : q ∈ m.primeFactors) (hmax : ∀ p ∈ m.primeFactors, p ≤ q)
    (hr : 1/4 ≤ wt N m.primeFactors) (hc : m.primeFactors.card ≤ 2)
    (hh : |h| ≤ 1) (hz : a ≤ wt N m.primeFactors) :
    swing b h (right N m.primeFactors) a ≤ firstBill N m b h := by
  have htop : wt N m.primeFactors ≤ 2 * u N q := by
    calc
      _ ≤ ∑ _p ∈ m.primeFactors, u N q := sum_le_sum (fun p hp =>
        u_mono V.log_pos (V.factors hp).1 (hmax p hp))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (u_nn V.log_pos _)
  have hf : q ∈ fronts N := mem_filter.mpr ⟨mem_Icc.mpr (V.factors hq),
    Nat.prime_of_mem_primeFactors hq,by linarith⟩
  have hd := Nat.dvd_of_mem_primeFactors hq
  let w := m/q
  have hw : w ∣ m := Nat.div_dvd_of_dvd hd
  have hsub := Nat.primeFactors_mono hw (Nat.ne_of_gt V.hm)
  refine le_trans ?_ (front_le_bill V.log_pos (V.dvd_range hw) hf (Nat.mul_div_cancel' hd) b h)
  rw [reverse_reflect]
  have hi := low_bound V.log_pos hc hsub (fun _ hp => V.factors hp)
    (show -4 ≤ wt N m.primeFactors - a by linarith)
    (show |-h| ≤ 1 by rwa [abs_neg]) b
  simpa only [firstCharge,gain,abs_neg] using hi

lemma Valid.pair (V : Valid N m δ) (b : Bool)
    (hq : q ∈ m.primeFactors) (hmax : ∀ p ∈ m.primeFactors, p ≤ q)
    (hc : 3 ≤ m.primeFactors.card) (hd : 0 < δ)
    (ha : δ/2 ≤ a) (ha' : δ/2 ≤ a+h)
    (hz : a + δ/2 ≤ wt N m.primeFactors) (hz' : a+h + δ/2 ≤ wt N m.primeFactors) :
    swing b h (right N m.primeFactors) a ≤ pairBill N m δ b h a := by
  let P := m.primeFactors.erase q
  have hn : q ∉ P := notMem_erase _ _
  have hp : 2 ≤ P.card := by unfold P; rw [card_erase_of_mem hq]; omega
  have he : insert q P = m.primeFactors := insert_erase hq
  have hstep := swing_chain N b hn hp
    (show 0 ≤ a by linarith) (show 0 ≤ a+h by linarith)
    (by rw [he]; linarith) (by rw [he]; linarith)
  rw [he] at hstep
  rw [bill_labels]
  refine hstep.trans (add_le_add ?_ ?_)
  · refine projected_sum P (labels N m δ) _ _ (fun l => l.2.2.2.1)
      (fun _ _ => swing_nonneg _ _ _ _) ?_
    intro p hpm hf
    have hlow := active_lower V.log_pos ha ha' hf
    obtain ⟨s,v,w,hw,_,hG,_⟩ := V.packet hq hpm (hmax p (mem_erase.mp hpm).2) hlow
    refine ⟨_,hw,rfl,?_⟩
    simp only [fwd,hG,P,le_refl]
  · refine projected_sum P (labels N m δ) _ _ (fun l => l.2.2.2.2)
      (fun _ _ => swing_nonneg _ _ _ _) ?_
    intro p hpm hf
    have hlow := active_lower V.log_pos (show δ/2 ≤ wt N m.primeFactors - a by linarith)
      (by linarith) hf
    obtain ⟨s,v,w,_,hw,hG,H⟩ := V.packet hq hpm (hmax p (mem_erase.mp hpm).2) hlow
    refine ⟨_,hw,rfl,?_⟩
    have ht : wt N m.primeFactors - a - u N p =
        u N (rad v) + u N (rad w) - a + u N q := by linarith
    simp only [rev,hG,ht,P,le_refl]

end Peel
open Peel

theorem peel {N m : ℕ} {δ h a : ℝ} (b : Bool)
    (hn : 100 ≤ Real.log N) (hm : 1 ≤ m) (hmn : m ≤ N)
    (hd : 0 < δ) (hh : |h| ≤ 1) (hgood : ¬exc N δ m)
    (hr : 1/4 ≤ u N (rad m))
    (ha : δ/2 ≤ a) (ha' : δ/2 ≤ a+h)
    (hz : a + δ/2 ≤ u N (rad m)) (hz' : (a+h) + δ/2 ≤ u N (rad m)) :
    swing b h (H N m) a ≤ firstBill N m b h + pairBill N m δ b h a := by
  have V : Valid N m δ := ⟨hn,hm,hmn,hgood⟩
  rw [weight_rad] at hr hz hz'
  rw [right_eq _ hm]
  obtain ⟨q,hq,hmax⟩ := top_exists hr
  rcases le_or_gt m.primeFactors.card 2 with hc|hc
  · exact (V.front b hq hmax hr hc hh (by linarith)).trans
      (le_add_of_nonneg_right (pair_nn _ _ _ _ _ _))
  · exact (V.pair b hq hmax hc hd ha ha' hz hz').trans
      (le_add_of_nonneg_left (bill_nn V.log_pos _ _ _))

end
end NianAffineMove
