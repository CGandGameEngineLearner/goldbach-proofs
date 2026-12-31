import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Sift
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Wide
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Size

-- Uses our GR05 comparison weights on the interval of the current problem.
open Finset Filter Real
open scoped Classical
noncomputable section
namespace AsymG
open Crown
namespace MassAux

private lemma shifted (n D : ℕ) :
    sifted n (AsymG.lo n) (hiB n-D) {0,(D:ℤ)} =
      (J n D).filter (fun x => clean n x ∧ clean n (x+D)) := by
  ext x
  rw [sifted, mem_filter, mem_filter]
  apply and_congr_right
  intro _
  simp [clean, -Nat.cast_add, ← Int.natCast_add, Int.natCast_dvd_natCast]

private lemma identitySum (n D : ℕ) :
    (∑ x ∈ J n D, Crown.compare n D x) =
      cash n * (sifted n (AsymG.lo n) (hiB n-D) {0,(D:ℤ)}).card -
        ∑ x ∈ move n D, log x := by
  rw [shifted, ← nsmul_eq_mul', ← sum_const, move, sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [Crown.compare, ← Int.natCast_add, Int.toNat_natCast, rough, pw]
  split_ifs <;> simp_all

private lemma freqZero (n D : ℕ)
    (h : ‖∑ x ∈ J n D, (Crown.compare n D x:ℂ)*wave 0 x‖ * level n ^ 30 ≤ n) :
    |cash n * (sifted n (AsymG.lo n) (hiB n-D) {0,(D:ℤ)}).card -
        ∑ x ∈ move n D, log x| * level n ^ 30 ≤ n := by
  rw [← identitySum]
  simpa only [wave, zero_mul, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] using h

private lemma err {n : ℕ} (r : Room n) {x : ℝ} {m : ℕ}
    (hm : 10 ≤ m) (hx : |x| * level n ^ m ≤ n) : x ≤ z n 100 := by
  rw [r.zz, le_div_iff₀ (pow_pos r.tp _)]
  have h : T n ^ 100 ≤ level n ^ m := by
    rw [level,r.logeq,← pow_mul]
    exact pow_le_pow_right₀ r.t1 (by omega)
  exact (mul_le_mul (le_abs_self _) h (pow_nonneg r.tp.le _) (abs_nonneg _)).trans hx

theorem count : ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 8*D ≤ n →
    cash n * dens n {0,(D:ℤ)} * ((J n D).card:ℝ) ≤
      ((move n D).card:ℝ) * level n + 2 * z n 100 := by
  filter_upwards [room,bank,wide] with n r g w
  obtain ⟨k,g⟩ := g
  intro D hd
  have hl : n ≤ 2 * AsymG.lo n := by unfold AsymG.lo; omega
  have hu : hiB n-D ≤ n := by unfold hiB; omega
  have h := err r (by decide : 10 ≤ 30) (freqZero n D
    (w D (by rw [abs_of_nonneg (by positivity)]; omega) _ _ hl hu 0))
  have hs := sift g (AsymG.lo n) (hiB n-D) hu {0,(D:ℤ)}
    (card_le_two.trans (by decide))
  let X := ((J n D).card:ℝ) * dens n {0,(D:ℤ)} -
    (sifted n (AsymG.lo n) (hiB n-D) {0,(D:ℤ)}).card
  have hX : |X| * level n ^ 20 ≤ n := by unfold X J; rw [abs_sub_comm]; exact hs
  have he : cash n * X ≤ z n 100 := by
    apply err r (by decide : 10 ≤ 19)
    rw [abs_mul, abs_of_pos g.price.1, mul_comm (cash n), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g.price.2
      (pow_nonneg g.lp.le _)) (abs_nonneg X)).trans (by rw [← pow_succ']; exact hX)
  have hp : (∑ x ∈ move n D, log x) ≤ ((move n D).card:ℝ) * level n := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨hi,hp,_⟩ := mem_filter.mp hx
    exact log_le_log (by exact_mod_cast hp.pos)
      (by exact_mod_cast (mem_Icc.mp hi).2.trans hu)
  unfold X at he
  linarith only [h,he,hp]

end MassAux
end AsymG
