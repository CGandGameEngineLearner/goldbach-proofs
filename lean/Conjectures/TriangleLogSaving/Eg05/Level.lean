import Conjectures.TriangleLogSaving.Eg05.PrimeWave
import Conjectures.TriangleLogSaving.Eg05.Singular

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

structure Level (M P W : ℕ) : Prop extends Scale M W where
  sized : M = P^100
  deep : W^1000000 ≤ P
  progress : Progress M P

structure Lane (I : Segment) (M W A : ℕ) : Prop extends Proper I M where
  start : A ≤ I.lo
  stop : I.hi ≤ 2*A
  low : M < W*A
  high : I.hi < M
  length : A ≤ 100000 * I.base.card

structure Shape (B : Oct Segment) (M W A F D E : ℕ) : Prop where
  a : Lane B.a M W A
  b : Lane B.b M W F
  c : Lane B.c M W A
  d : Lane B.d M W D
  e : Lane B.e M W E
  f : Lane B.f M W F
  g : Lane B.g M W E
  h : Lane B.h M W D

def Oct.box (B : Oct Segment) : Box := B.map Segment.primes
def Oct.flat (B : Oct Segment) : Box := B.map Segment.base

variable {M P W A F D E L k : ℕ} [NeZero L] {I : Segment} {B : Oct Segment}

namespace Level

variable (r : Level M P W)
include r

lemma pow_le {i : ℕ} (h : i ≤ 1000000) : W^i ≤ P :=
  (Nat.pow_le_pow_right r.pos h).trans r.deep
lemma wp : W ≤ P := (Nat.le_self_pow (by decide) W).trans r.deep
lemma wideP : 100 ≤ P := r.wide.trans r.wp
lemma ppos : 0 < P := r.pos.trans_le r.wp
lemma p2 : 2 ≤ P := by have := r.wideP; omega
lemma pm : P ≤ M := (Nat.le_self_pow (by decide) P).trans_eq r.sized.symm
lemma Ppos : 0 < (P:ℝ) := by exact_mod_cast r.ppos
lemma eq : (M:ℝ) = (P:ℝ)^100 := by exact_mod_cast r.sized
lemma Wle : (W:ℝ) ≤ P := by exact_mod_cast r.wp
lemma powP {i j : ℕ} (h : i ≤ j) : (P:ℝ)^i ≤ P^j :=
  pow_le_pow_right₀ (by exact_mod_cast r.ppos) h
lemma grow {i j : ℕ} {c : ℝ} (h : i < j) (hc : c ≤ 100) :
    c*(P:ℝ)^i ≤ P^j :=
  (mul_le_mul_of_nonneg_right (hc.trans (by exact_mod_cast r.wideP)) (by positivity)).trans
    ((pow_succ' _ _).symm.le.trans (r.powP h))
lemma small (h : M < W*A) : P^99 < A := by
  apply Nat.lt_of_mul_lt_mul_left (a:=W)
  have hp := Nat.mul_le_mul_right (P^99) r.wp
  rw [← pow_succ'] at hp
  exact (hp.trans_eq r.sized.symm).trans_lt h

lemma q_bound (hk : k ≤ W) : (k*W^101000)^2 ≤ P := by
  apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hk) 2)
  exact le_trans (le_of_eq (by ring)) (r.pow_le (show 202002 ≤ 1000000 by decide))

lemma short_bound (hk : k ≤ W) : k*W^101000 ≤ P :=
  (Nat.le_self_pow (by decide) _).trans (r.q_bound hk)

lemma front_card (l : Room M L) :
    ((front M W L).card:ℝ) * M^3 ≤ L*(P:ℝ) := by
  have hu : width M W 3 210000 ≤ L := (Nat.div_le_self _ _).trans
    ((Nat.pow_le_pow_right r.mpos (by decide : 3 ≤ 6)).trans l.big.le)
  have hc := arc_card (Q:=W^101000) (r.toScale.pos_width (by decide) (by decide)) hu
  have hf := Nat.mul_le_mul_right (W^210000) hc
  rw [mul_assoc,r.toScale.exact_width (by decide) (by decide)] at hf
  have hh : 3*(W:ℝ)^412000 ≤ P :=
    (r.toSpan.absorb (show 412000 < 412001 by decide) (by norm_num : (3:ℝ) ≤ 100)).trans
      (by exact_mod_cast r.pow_le (by decide))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  have he : (front M W L).card * M^3 ≤ L*(3*W^412000) := hf.trans_eq (by ring)
  exact_mod_cast he

lemma offset_budget :
    (M:ℝ)*(2*(8*(↑(4*M^2:ℕ):ℝ) / width M W 3 210000)) ≤ P := by
  have hp := r.toScale.pos_width (e:=3) (j:=210000) (by decide) (by decide)
  have he : (width M W 3 210000:ℝ)*W^210000 = (M:ℝ)^3 :=
    by exact_mod_cast r.toScale.exact_width (e:=3) (j:=210000) (by decide) (by decide)
  have hh : 64*(W:ℝ)^210000 ≤ P :=
    (r.toSpan.absorb (show 210000 < 210001 by decide) (by norm_num : (64:ℝ) ≤ 100)).trans
      (by exact_mod_cast r.pow_le (by decide))
  apply le_trans _ hh
  apply le_of_eq
  rw [← mul_div_assoc,← mul_div_assoc,div_eq_iff (by positivity)]
  push_cast
  convert congrArg (fun x => 64*x) he.symm using 1 <;> ring

end Level

namespace Lane

variable (h : Lane I M W A)
include h
lemma pos : 0 < A := Nat.pos_of_mul_pos_left (Nat.zero_le M |>.trans_lt h.low)
lemma le : A ≤ M := h.start.trans (h.order.trans h.upper)
lemma card : I.base.card ≤ 2*A := by rw [I.base_card]; exact (Nat.sub_le _ _).trans h.stop
lemma low_mem {p} (hp : p ∈ I.base) : A < p := h.start.trans_lt (mem_Ioc.mp hp).1
lemma high_mem {p} (hp : p ∈ I.base) : p < M := (mem_Ioc.mp hp).2.trans_lt h.high
lemma sized {p} (hp : p ∈ I.primes) : Sized M W p :=
  ⟨(mem_filter.mp hp).2,h.low.trans_le (Nat.mul_le_mul_left _ (h.low_mem (mem_filter.mp hp).1).le),
    h.high_mem (mem_filter.mp hp).1⟩

lemma tiny (r : Level M P W) : P ≤ I.lo :=
  ((Nat.le_self_pow (by decide) _).trans (r.small h.low).le).trans h.start

lemma prime_sum (r : Level M P W) :
    |(∑ p ∈ I.primes, mass p) - (I.base.card:ℝ)| ≤ (P:ℝ)^60 := by
  simpa [Segment.classSet,Nat.mod_one] using r.progress I h.toProper 1 1 (by decide) r.mpos (by decide)

lemma total (r : Level M P W) : ∑ p ∈ I.primes, mass p ≤ 3*(A:ℝ) := by
  have hc : (I.base.card:ℝ) ≤ 2*A := by exact_mod_cast h.card
  have he : (P:ℝ)^60 ≤ A := (r.powP (show 60 ≤ 99 by decide)).trans
    (by exact_mod_cast (r.small h.low).le)
  linarith only [hc,he,(abs_le.mp (h.prime_sum r)).2]

lemma norm_total (r : Level M P W) : ∑ p ∈ I.primes, ‖wt p‖ ≤ 3*(A:ℝ) := by
  refine le_trans (le_of_eq (sum_congr rfl fun p _ => ?_)) (h.total r)
  exact (Complex.norm_real (mass p)).trans ((Real.norm_eq_abs _).trans
    (abs_of_nonneg (mass_nonneg p)))

end Lane
end EG05
end
