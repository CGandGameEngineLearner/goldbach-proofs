import Conjectures.TriangleLogSaving.Eg05.Peel

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M P W A F D E L k : ℕ} [NeZero k] [NeZero L] {B : Oct Segment}
  {a : Core} {p : ℕ × Core} {z : ℤ × ℤ}

def pillars (B : Oct Segment) := B.d.primes ×ˢ B.box.right.base
def fromPillar (p : ℕ × Core) (g : ℕ) : Twin := ((p.1,g),p.2)
def baseWave (p : ℕ × Core) (θ : ZMod L) := wave θ (restJ (fromPillar p 0))
def thread (B : Oct Segment) (a : Core) (p : ℕ × Core) (t : Tone L) :=
  ∑ g ∈ B.g.primes, wt g * startBlock B a (fromPillar p g) t
def sliceMid (B : Oct Segment) (a : Core) (p : ℕ × Core) (t : Tone L) (θ : ZMod L) :=
  ∑ g ∈ B.g.primes, wt g * wave θ (blockJ (fromPillar p g)) * midBlock B a (fromPillar p g) t
def sliceFlat (B : Oct Segment) (a : Core) (p : ℕ × Core) (t : Tone L) :=
  ∑ g ∈ B.g.base, midBlock B a (fromPillar p g) t

lemma norm_baseWave (p : ℕ × Core) (θ : ZMod L) : ‖baseWave p θ‖ = 1 := norm_wave _ _

lemma rest_wave (p : ℕ × Core) (θ : ZMod L) (g : ℕ) :
    wave θ (blockJ (fromPillar p g)) = baseWave p θ * wave ((p.1:ZMod L)*θ) g := by
  rw [baseWave,← Int.cast_natCast p.1,scale_wave,← wave_add]
  apply congrArg (wave θ)
  simp only [restJ,blockJ,fromPillar,prod2,Nat.cast_mul]
  ring

lemma sum_turn {α β γ : Type*} {R : Type*} [AddCommMonoid R]
    (S : Finset α) (T : Finset β) (U : Finset γ) (f : α → β → γ → R) :
    (∑ x ∈ S, ∑ y ∈ T, ∑ z ∈ U, f x y z) = ∑ y ∈ T, ∑ z ∈ U, ∑ x ∈ S, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma last_axis_rewrite (B : Oct Segment) (a : Core) (p : ℕ × Core)
    (t : Tone L) (θ : ZMod L) :
    sliceMid B a p t θ - baseWave p θ * meanWave θ * sliceFlat B a p t =
      ∑ f ∈ B.f.base, ∑ c ∈ B.c.base, baseWave p θ *
        (primeWave B.g ((p.1:ZMod L)*θ) (fun g => pulse t (cell a (fromPillar p g) f c)) -
          meanWave θ * ∑ g ∈ B.g.base, pulse t (cell a (fromPillar p g) f c)) := by
  simp only [sliceMid,sliceFlat,midBlock,mul_sum]
  rw [sum_turn B.g.primes,sum_turn B.g.base,← sum_sub_distrib]
  refine sum_congr rfl fun f _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sub,primeWave,mul_sum,mul_sum]
  refine congrArg₂ (· - ·) (sum_congr rfl fun g _ => ?_) (sum_congr rfl fun g _ => ?_)
  · rw [rest_wave]; ring
  · ring

namespace Shape

variable (h : Shape B M W A F D E) (r : Level M P W)
include h r

lemma last_axis (ha : a ∈ B.box.nodes) (hp : p ∈ pillars B) (hz : z ∈ offsets M W L)
    {θ : ZMod (k*L)} (ht : addOrderOf θ ≤ P) :
    ‖sliceMid B a p (castTone (k*L) z) θ - baseWave p θ * meanWave θ *
      sliceFlat B a p (castTone (k*L) z)‖ ≤ (P:ℝ)^263 := by
  obtain ⟨ha,hb⟩ := mem_product.mp ha
  have hd := h.d.sized (mem_product.mp hp).1
  have hc := r.cop_prime (addOrderOf_pos _) ht hd
  rw [last_axis_rewrite]
  apply le_trans (b:=∑ _ ∈ B.f.base, ∑ _ ∈ B.c.base, (P:ℝ)^63)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun f hf => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
    have hs := slow_g (a:=a) c p.2 (h.a.sized ha).hi.le (h.b.sized hb).hi.le hd.hi.le
      (h.f.toProper.hi hf)
    have h0 := r.progress.prime_wave r.p2 h.g.toProper ((ord_scale_coprime θ hc).le.trans ht)
      (h.g.tiny r) (r.smooth_pulse (k:=k) hz hs)
    rw [mean_scale θ hc] at h0
    rw [norm_mul,norm_baseWave,one_mul]
    exact h0
  · rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    have hf : (B.f.base.card:ℝ) ≤ (P:ℝ)^100 :=
      (Nat.cast_le.mpr h.f.toProper.base_size).trans_eq r.eq
    have hc : (B.c.base.card:ℝ) ≤ (P:ℝ)^100 :=
      (Nat.cast_le.mpr h.c.toProper.base_size).trans_eq r.eq
    exact (mul_le_mul hf (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity) (by positivity)).trans_eq (by ring)

lemma thread_err (hp : p ∈ pillars B) (hz : z ∈ offsets M W L)
    {u v : ZMod (k*L)} (hu : addOrderOf u ≤ P) (hv : addOrderOf v ≤ P) :
    ‖thread B a p (totalTone u v z) - meanWave u * meanWave v *
      sliceMid B a p (castTone (k*L) z) (Fourier.twist a u v)‖ ≤ (P:ℝ)^266 := by
  rw [thread,sliceMid,mul_sum,← sum_sub_distrib]
  apply le_trans (b:=∑ g ∈ B.g.primes, ‖wt g‖*(P:ℝ)^165)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun g hg => ?_)
    have hi : fromPillar p g ∈ B.box.left.base ×ˢ B.box.right.base :=
      mem_product.mpr ⟨mem_product.mpr ⟨(mem_product.mp hp).1,hg⟩,(mem_product.mp hp).2⟩
    have hf := h.peel (a:=a) r hi hz hu hv
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hf (norm_nonneg (wt g)))
    rw [← norm_mul]
    apply congrArg (fun z : ℂ => ‖z‖)
    ring
  · rw [← sum_mul]
    have hh := (h.g.norm_total r).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr h.g.le) (by norm_num))
    rw [r.eq] at hh
    exact (mul_le_mul_of_nonneg_right (hh.trans (r.grow (show 100 < 101 by decide)
      (by norm_num))) (by positivity)).trans_eq (by ring)

lemma thread_norm (ha : a ∈ B.box.nodes) (hp : p ∈ pillars B) (hz : z ∈ offsets M W L)
    {u v : ZMod (k*L)} {Q : ℕ} (hu : addOrderOf u ≤ Q) (hv : addOrderOf v ≤ Q)
    (hq : Q^2 ≤ P) :
    ‖thread B a p (totalTone u v z)‖ ≤
      factor a u v * (∑ g ∈ B.g.base, flatBlock B (fromPillar p g) (castTone (k*L) z)) +
      (P:ℝ)^267 := by
  let θ := Fourier.twist a u v
  let z' := castTone (k*L) z
  let c := meanWave u * meanWave v
  let b := baseWave p θ * meanWave θ
  have hq' : Q ≤ P := (Nat.le_self_pow (by decide) Q).trans hq
  have h1 := h.thread_err (a:=a) r hp hz (hu.trans hq') (hv.trans hq')
  have h2 := h.last_axis r ha hp hz ((twist_bound a hu hv).trans hq)
  have hc : ‖c‖ ≤ 1 := by
    rw [show c = _ from rfl,norm_mul]
    exact (mul_le_mul ((norm_meanWave u).trans (amp_le_one _))
      ((norm_meanWave v).trans (amp_le_one _)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h3 : ‖c * sliceMid B a p z' θ - c * (b * sliceFlat B a p z')‖ ≤ (P:ℝ)^263 := by
    rw [← mul_sub,norm_mul]
    exact (mul_le_mul hc h2 (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have h4 : ‖c * (b * sliceFlat B a p z')‖ ≤
      factor a u v * ∑ g ∈ B.g.base, flatBlock B (fromPillar p g) z' := by
    rw [← mul_assoc,norm_mul]
    have hcb : ‖c*b‖ ≤ factor a u v := by
      unfold b
      rw [norm_mul,norm_mul (baseWave _ _),norm_baseWave,one_mul,← norm_mul]
      exact norm_arithmetic _ _ _
    apply mul_le_mul hcb _ (norm_nonneg _) (factor_pos _ _ _).le
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun g _ => mid_norm _ _ _ _)
  have he := norm_sub_le_norm_sub_add_norm_sub (thread B a p (totalTone u v z))
    (c * sliceMid B a p z' θ) (c * (b * sliceFlat B a p z'))
  apply (norm_le_norm_sub_add _ _).trans ((add_le_add (he.trans (add_le_add h1 h3)) h4).trans ?_)
  rw [add_comm]
  apply add_le_add le_rfl
  exact (add_le_add le_rfl (r.powP (show 263 ≤ 266 by decide))).trans
    (by rw [← two_mul]; exact r.grow (by decide) (by norm_num))

end Shape
end EG05
end
