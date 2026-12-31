import Conjectures.TriangleLogSaving.Eg05.LastAxis

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M P W A F D E L k : ℕ} [NeZero k] [NeZero L] {B : Oct Segment}
  {a : Core} {z : ℤ × ℤ}

def raw (B : Oct Segment) (a : Core) (k : ℕ) (f : Mark) (t : Tone L) :=
  ∑ p ∈ B.box.pieces, ((load p * f k (plant (a,p)) : ℝ):ℂ) * pulse t (plant (a,p))

def stick (p : ℕ × Core) : ℝ := mass p.1 * mass2 p.2

lemma stick_nonneg (p : ℕ × Core) : 0 ≤ stick p := mul_nonneg (mass_nonneg _) (mass2_nonneg _)

lemma slab_pillars (B : Oct Segment) (t : Tone L) :
    slab B t = ∑ p ∈ pillars B, stick p *
      ∑ g ∈ B.g.base, flatBlock B (fromPillar p g) t := by
  rw [slab,blocks,pillars,sum_product,sum_product]
  rw [sum_product (t:=B.box.right.base)]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [mul_sum] <;> rfl

lemma raw_pillars (B : Oct Segment) (a : Core) (k : ℕ) (t : Tone L) :
    raw B a k plain t = ∑ p ∈ pillars B, (stick p:ℂ) * thread B a p t := by
  rw [raw,Oct.pieces,Band.terms,Band.terms,sum_product,sum_product,Band.base,sum_product]
  rw [pillars,sum_product]
  refine sum_congr rfl fun d _ => ?_
  conv_lhs =>
    enter [2,g,2,f]
    rw [sum_product]
  rw [← sum_turn B.box.right.base B.box.left.G B.box.left.F]
  refine sum_congr rfl fun y _ => ?_
  simp only [thread,startBlock,mul_sum]
  refine sum_congr rfl fun g _ => sum_congr rfl fun f _ => sum_congr rfl fun c _ => ?_
  simp only [load,mass3,mass2,mass,stick,plain,mul_one,Complex.ofReal_mul,wt]
  simp only [cell,fromPillar]
  ring

lemma Shape.stick_le (h : Shape B M W A F D E) (r : Level M P W) :
    ∑ p ∈ pillars B, stick p ≤ (P:ℝ)^303 := by
  have he : (∑ p ∈ pillars B, stick p) = (∑ d ∈ B.d.primes, mass d) *
      ((∑ e ∈ B.e.primes, mass e)*(∑ y ∈ B.h.primes, mass y)) := by
    simp only [pillars,Oct.right,Oct.box,Oct.map,Band.base,stick,mass2,sum_product,
      ← mul_sum,← sum_mul]
  rw [he]
  have ht {I : Segment} {R : ℕ} (hi : Lane I M W R) :
      ∑ i ∈ I.primes, mass i ≤ (P:ℝ)^101 := by
    have hh := (hi.total r).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi.le) (by norm_num))
    rw [r.eq] at hh
    exact hh.trans (r.grow (by decide) (by norm_num))
  apply le_trans (mul_le_mul (ht h.d) (mul_le_mul (ht h.e) (ht h.h)
    (sum_nonneg fun _ _ => mass_nonneg _) (by positivity))
    (mul_nonneg (sum_nonneg fun _ _ => mass_nonneg _) (sum_nonneg fun _ _ => mass_nonneg _))
    (by positivity))
  exact le_of_eq (by ring)

lemma Shape.raw_bound (h : Shape B M W A F D E) (r : Level M P W)
    (ha : a ∈ B.box.nodes) (hz : z ∈ offsets M W L)
    {u v : ZMod (k*L)} {Q : ℕ} (hu : addOrderOf u ≤ Q) (hv : addOrderOf v ≤ Q)
    (hq : Q^2 ≤ P) :
    ‖raw B a k plain (totalTone u v z)‖ ≤
      factor a u v * slab B (castTone (k*L) z) + (P:ℝ)^570 := by
  rw [raw_pillars,slab_pillars]
  apply (norm_sum_le _ _).trans
  have hv' (p) (hp : p ∈ pillars B) :
      ‖(stick p:ℂ) * thread B a p (totalTone u v z)‖ ≤
      factor a u v * (stick p *
        ∑ g ∈ B.g.base, flatBlock B (fromPillar p g) (castTone (k*L) z)) +
      stick p*(P:ℝ)^267 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (stick_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (h.thread_norm r ha hp hz hu hv hq)
      (stick_nonneg p)).trans_eq (by ring)
  apply (sum_le_sum hv').trans
  rw [sum_add_distrib,← mul_sum,← sum_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (h.stick_le r)
    (by positivity)).trans_eq (by ring))

lemma signal_raw (B : Oct Segment) (ha : a ∈ B.box.nodes) (f : Mark) (k : ℕ) (t : Tone L) :
    signal B.box f k a t =
      ∑ p ∈ B.box.pieces, ((load p * f k (plant (a,p)) : ℝ):ℂ) *
        (if Divides k (plant (a,p)) then phi k (plant (a,p)) t else 0) := by
  rw [signal,rays,Oct.eligible,sum_filter,sum_filter,B.box.sum_points,
    sum_eq_single_of_mem a ha]
  · refine sum_congr rfl fun p _ => ?_
    change (if Divides k (plant (a,p)) then
      (if a = a then ((load p * f k (plant (a,p)):ℝ):ℂ)*phi k (plant (a,p)) t else 0) else 0) = _
    simp only [ite_true,mul_ite,mul_zero]
  · intro b hb hn
    apply sum_eq_zero
    intro p _
    rw [ite_eq_right (show stem (plant (b,p)) ≠ a from hn),ite_self]

lemma pulse_cover (u v : ZMod L) (z : ℤ × ℤ) (x : Seed) :
    (∑ r : ZMod k, ∑ s : ZMod k, pulse (totalTone (cover u r) (cover v s) z) x) / (k:ℂ)^2 =
      if Divides k x then phi k x (totalTone u v z) else 0 := by
  simp only [pulse,totalTone,← mul_sum,← sum_mul]
  rw [sq,← div_mul_div_comm,cover_average,cover_average]
  by_cases hp : (k:ℤ) ∣ (lift x).P
  · by_cases hq : (k:ℤ) ∣ (lift x).Q
    · have he : -(lift x).Q/(k:ℤ) = -((lift x).Q/k) := by
        rw [← Int.mul_ediv_cancel' hq] at *
        simp [← mul_neg,Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne k : (k:ℤ) ≠ 0)]
      rw [ite_eq_left hp,ite_eq_left (dvd_neg.mpr hq),ite_eq_left (show Divides k x from ⟨hp,hq⟩),he] <;> rfl
    · simp only [Divides,hq,dvd_neg,and_false,ite_false,mul_zero]
  · simp only [Divides,hp,false_and,ite_false,zero_mul]

lemma signal_cover (B : Oct Segment) (ha : a ∈ B.box.nodes) (f : Mark)
    (u v : ZMod L) (z : ℤ × ℤ) :
    signal B.box f k a (totalTone u v z) =
      (∑ r : ZMod k, ∑ s : ZMod k, raw B a k f
        (totalTone (cover u r) (cover v s) z))/(k:ℂ)^2 := by
  rw [signal_raw B ha,show (∑ r : ZMod k, ∑ s : ZMod k,
    raw B a k f (totalTone (cover u r) (cover v s) z)) = _ from rfl]
  unfold raw
  conv_rhs =>
    enter [1,2,r]
    rw [sum_comm]
  rw [sum_comm (t:=B.box.pieces),Finset.sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [← pulse_cover (k:=k)]
  simp only [← mul_sum,mul_div_assoc]

end EG05
end
