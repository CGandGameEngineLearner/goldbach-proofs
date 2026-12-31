import Conjectures.TriangleLogSaving.Eg05.LiftWave
import Conjectures.TriangleLogSaving.Eg05.Spectrum

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05.Fourier

variable {L Q k : ℕ} [NeZero L] [NeZero k] {u v : ZMod L} {a : Core}

def twist (a : Core) (u v : ZMod L) := -((a.2 : ZMod L)*u + (a.1 : ZMod L)*v)
def factor (a : Core) (u v : ZMod L) := amplitude u * amplitude v * amplitude (twist a u v)
def arithmetic (a : Core) (u v : ZMod L) := meanWave u * meanWave v * meanWave (twist a u v)

omit [NeZero L] in
lemma twist_symm (a : Core) (u v : ZMod L) : twist a u v = twist a.swap v u := by
  simp only [twist,Prod.fst_swap,Prod.snd_swap,add_comm]

lemma twist_bound (a : Core) (hu : addOrderOf u ≤ Q) (hv : addOrderOf v ≤ Q) :
    addOrderOf (twist a u v) ≤ Q^2 := by
  rw [twist,addOrderOf_neg,← sub_neg_eq_add]
  have hd := order_diff (u:=((a.2:ZMod L)*u)) (v:=-((a.1:ZMod L)*v))
    (order_scale a.2) (show addOrderOf (-((a.1:ZMod L)*v)) ∣ addOrderOf v by
      rw [addOrderOf_neg]; exact order_scale a.1)
  exact (Nat.le_of_dvd (Nat.mul_pos (addOrderOf_pos _) (addOrderOf_pos _)) hd).trans
    ((Nat.mul_le_mul hu hv).trans_eq (sq Q).symm)

lemma factor_pos (a : Core) (u v : ZMod L) : 0 < factor a u v :=
  mul_pos (mul_pos (amp_pos _) (amp_pos _)) (amp_pos _)

lemma norm_arithmetic (a : Core) (u v : ZMod L) : ‖arithmetic a u v‖ ≤ factor a u v := by
  rw [arithmetic,norm_mul,norm_mul,factor]
  exact mul_le_mul (mul_le_mul (norm_meanWave _) (norm_meanWave _) (norm_nonneg _) (amp_pos _).le)
    (norm_meanWave _) (norm_nonneg _) (mul_pos (amp_pos _) (amp_pos _)).le

lemma reduce_twist (a : Core) (u v : ZMod L) (r s : ZMod k) :
    reduce (twist a (cover u r) (cover v s)) = twist a u v := by
  simp only [twist,reduce,map_neg,map_add,map_mul,map_natCast]
  rw [← reduce,← reduce,reduce_cover,reduce_cover]

lemma twist_amp (a : Core) (u v : ZMod L) (r s : ZMod k) :
    amplitude (twist a (cover u r) (cover v s)) ≤ amplitude (twist a u v) := by
  have hd := reduce_order_dvd (twist a (cover u r) (cover v s))
  rw [reduce_twist] at hd
  exact amp_monotone hd

lemma factor_cover (hk : k.Prime) (a : Core) (u v : ZMod L) :
    ∑ r : ZMod k, ∑ s : ZMod k, factor a (cover u r) (cover v s) ≤ 9*factor a u v := by
  have hp := amp_pos (twist a u v)
  apply le_trans (sum_le_sum fun r _ => sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (twist_amp a u v r s) (mul_pos (amp_pos (cover u r)) (amp_pos (cover v s))).le)
  simp only [← sum_mul,← mul_sum]
  have hu := amp_cover hk u
  have hv := amp_cover hk v
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hu hv (sum_nonneg fun _ _ => (amp_pos _).le)
    ((sum_nonneg fun _ _ => (amp_pos _).le).trans hu)) hp.le)
  apply le_of_eq
  unfold factor
  ring

def AmpBudget (C : ℝ) := ∀ (L : ℕ) [NeZero L] (Q : ℕ),
  ∑ t ∈ centers L Q, amplitude t ^ 3 ≤ C

variable {C : ℝ}

lemma twists_sum (h : AmpBudget C) (a : Core)
    (hc : ∀ m, 0 < m → m ≤ Q → m.Coprime a.1) (hu : u ∈ centers L Q) :
    ∑ v ∈ centers L Q, amplitude (twist a u v)^3 ≤ C := by
  have hi : Set.InjOn (twist a u) ↑(centers L Q) := by
    intro v hv w hw he
    have hd := order_diff (u:=v) (v:=w) (dvd_refl _) (dvd_refl _)
    have hg := ((hc _ (addOrderOf_pos _) ((mem_centers _).mp hv)).mul_left
      (hc _ (addOrderOf_pos _) ((mem_centers _).mp hw))).of_dvd_left hd
    apply sub_eq_zero.mp
    apply order_cancel hg
    rw [mul_sub,sub_eq_zero]
    exact add_left_cancel (neg_injective he)
  have hs : (centers L Q).image (twist a u) ⊆ centers L (Q^2) := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    exact (mem_centers _).mpr (twist_bound a ((mem_centers _).mp hu) ((mem_centers _).mp hv))
  rw [← sum_image hi (f:=fun t => amplitude t ^ 3)]
  exact (sum_le_sum_of_subset_of_nonneg hs
    (fun t _ _ => (pow_pos (amp_pos t) 3).le)).trans (h L _)

private lemma mixed_third {a b c : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : c ≤ a) (hy : c ≤ b) : (a*b*c)^2 ≤ a^3 * b^3 := by
  rw [mul_pow,sq c]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hx hy hc ha) (by positivity)).trans_eq (by ring)

private lemma three_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a*b*c)^2 ≤ a^3*b^3+a^3*c^3+b^3*c^3 := by
  rcases le_total a b with hab|hba
  · rcases le_total c a with hca|hac
    · exact (mixed_third ha hb hc hca (hca.trans hab)).trans
        ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    · rw [mul_comm a b,mul_right_comm]
      exact (mixed_third hb hc ha hab hac).trans (le_add_of_nonneg_left (by positivity))
  · rcases le_total c b with hcb|hbc
    · exact (mixed_third ha hb hc (hcb.trans hba) hcb).trans
        ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    · rw [mul_right_comm]
      exact (mixed_third ha hc hb hba hbc).trans
        ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

lemma singular_sum (h : AmpBudget C)
    (ha : ∀ m, 0 < m → m ≤ Q → m.Coprime a.1)
    (hb : ∀ m, 0 < m → m ≤ Q → m.Coprime a.2) :
    ∑ u ∈ centers L Q, ∑ v ∈ centers L Q, factor a u v ^ 2 ≤ 3*C^2 := by
  let S := centers L Q
  have hx : 0 ≤ ∑ u ∈ S, amplitude u ^ 3 := sum_nonneg fun _ _ => (pow_pos (amp_pos _) _).le
  have hc : 0 ≤ C := hx.trans (h _ _)
  have H (b : Core) (hb : ∀ m, 0 < m → m ≤ Q → m.Coprime b.1) :
      (∑ u ∈ S, ∑ v ∈ S, amplitude u^3 * amplitude (twist b u v)^3) ≤ C*C := by
    simp only [← mul_sum]
    refine le_trans (sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
      (twists_sum h b hb hu) (pow_pos (amp_pos u) _).le) ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (h _ _) hc
  apply le_trans (sum_le_sum fun u _ => sum_le_sum fun v _ =>
    three_bound (amp_pos u).le (amp_pos v).le (amp_pos (twist a u v)).le)
  simp only [sum_add_distrib]
  have h1 : (∑ u ∈ S, ∑ v ∈ S, amplitude u^3*amplitude v^3) ≤ C*C := by
    simp only [← mul_sum,← sum_mul]
    exact mul_le_mul (h L Q) (h L Q) hx hc
  have h2 := H a ha
  have h3 := H a.swap hb
  rw [sum_comm] at h3
  simp_rw [← twist_symm a] at h3
  exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)

end EG05.Fourier
end
