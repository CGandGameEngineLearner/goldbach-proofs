import Conjectures.TriangleLogSaving.Eg05.Pulse

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M P W A F D E L k X : ℕ} [NeZero k] [NeZero L] {B : Oct Segment}
  {I : Segment} {a : Core} {p : Twin} {z : ℤ × ℤ}

def highWave (I : Segment) (X : ℕ) (t : ZMod L) :=
  ∑ p ∈ I.primes, wt p * wave ((X:ZMod L)*t) p

def startBlock (B : Oct Segment) (a : Core) (p : Twin) (t : Tone L) :=
  ∑ f ∈ B.f.primes, ∑ c ∈ B.c.primes, wt f * wt c * pulse t (cell a p f c)
def midBlock (B : Oct Segment) (a : Core) (p : Twin) (t : Tone L) :=
  ∑ f ∈ B.f.base, ∑ c ∈ B.c.base, pulse t (cell a p f c)

lemma start_eq (B : Oct Segment) (a : Core) (p : Twin) (t : Tone L) :
    startBlock B a p t =
      highWave B.f (prod2 p.1) t.1 * highWave B.c (prod2 p.2) t.2 *
        wave (Fourier.twist a t.1 t.2) (blockJ p) := by
  rw [startBlock,highWave,highWave,sum_mul,sum_mul]
  apply sum_congr rfl
  intro f _
  rw [mul_sum,sum_mul]
  exact sum_congr rfl fun c _ => by rw [pulse_cell t.1 t.2]; ring

lemma mid_eq (B : Oct Segment) (a : Core) (p : Twin) (t : Tone L) :
    midBlock B a p t =
      flatWave B.f (prod2 p.1) t.1 * flatWave B.c (prod2 p.2) t.2 *
        wave (Fourier.twist a t.1 t.2) (blockJ p) := by
  rw [midBlock,flatWave,flatWave,sum_mul,sum_mul]
  apply sum_congr rfl
  intro f _
  rw [mul_sum,sum_mul]
  exact sum_congr rfl fun c _ => pulse_cell t.1 t.2 _ _ _ _

lemma mid_norm (B : Oct Segment) (a : Core) (p : Twin) (t : Tone L) :
    ‖midBlock B a p t‖ = flatBlock B p t := by
  rw [mid_eq,norm_mul,norm_wave,mul_one,norm_mul] <;> rfl

lemma wave_derivative {t : ZMod L} (h : (M:ℝ)*‖wave t 1 - 1‖ ≤ P) :
    Smooth M P (fun n => wave t n) := by
  refine ⟨fun n => (norm_wave _ _).le,?_⟩
  intro n
  rw [Nat.cast_succ,wave_add,← mul_sub_one,norm_mul,norm_wave,one_mul]
  exact h

namespace Level

variable (r : Level M P W)
include r

lemma smooth_flat {z : ℤ} (hz : z ∈ shifts M W L) (hu : X ≤ M^2) :
    Smooth M P (fun n => wave ((X:ZMod (k*L))*castShift (k*L) z) n) := by
  apply wave_derivative
  have he := (r.shift_size hz).trans (Nat.le_mul_of_pos_left _ (NeZero.pos k))
  have hx : (X:ℤ).natAbs ≤ 4*M^2 :=
    by rw [Int.natAbs_natCast]; exact hu.trans (Nat.le_mul_of_pos_left _ (by decide))
  rw [← Int.cast_natCast X,scale_wave,mul_one]
  apply le_trans _ r.offset_budget
  rw [two_mul]
  have hv := wave_slow he r.shift_pos hx
  exact mul_le_mul_of_nonneg_left (hv.trans (le_add_of_nonneg_right (by positivity))) (by positivity)

lemma ap_flat {z : ℤ} (hz : z ∈ shifts M W L) (hu : X ≤ M^2)
    (h : Lane I M W A) {t : ZMod (k*L)} (ht : addOrderOf t ≤ P)
    (hc : (addOrderOf t).Coprime X) :
    ‖highWave I X (t+(z:ZMod (k*L))) - meanWave t * flatWave I X (castShift (k*L) z)‖ ≤
      (P:ℝ)^63 := by
  have h0 := r.progress.prime_wave r.p2 h.toProper ((ord_scale_coprime _ hc).le.trans ht)
    (h.tiny r) (r.smooth_flat (k:=k) hz hu)
  rw [mean_scale _ hc] at h0
  simpa only [highWave,flatWave,castShift,primeWave,mul_add,add_wave,mul_assoc] using h0

lemma high_norm (h : Lane I M W A) (X : ℕ) (t : ZMod L) :
    ‖highWave I X t‖ ≤ (P:ℝ)^101 := by
  have hc : (A:ℝ) ≤ M := by exact_mod_cast h.le
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,norm_wave,mul_one]
  exact (h.norm_total r).trans ((mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 3)).trans
    (by rw [r.eq]; exact r.grow (by decide) (by norm_num)))

lemma mean_flat_norm (h : Lane I M W A) (X : ℕ) (t z : ZMod L) :
    ‖meanWave t * flatWave I X z‖ ≤ (P:ℝ)^101 := by
  rw [norm_mul]
  have hu := (norm_meanWave t).trans (amp_le_one _)
  apply le_trans (mul_le_mul hu (flat_norm _ _ _) (norm_nonneg _) (by norm_num))
  rw [one_mul]
  exact (by exact_mod_cast h.toProper.base_size : (I.base.card:ℝ) ≤ M).trans
    (r.eq.le.trans (r.powP (by decide)))

lemma cop_prime {q x : ℕ} (hq : 0 < q) (ht : q ≤ P) (hs : Sized M W x) : q.Coprime x := by
  have hh := r.small hs.lo
  have he := (Nat.le_self_pow (by decide : 99 ≠ 0) P).trans_lt hh
  exact (hs.prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq (ht.trans_lt he))).symm

end Level

lemma prod_error {a b c d : ℂ} {X Y : ℝ} (hab : ‖a-b‖ ≤ X) (hcd : ‖c-d‖ ≤ X)
    (hb : ‖b‖ ≤ Y) (hc : ‖c‖ ≤ Y) :
    ‖a*c-b*d‖ ≤ 2*(X*Y) := by
  rw [show a*c-b*d = (a-b)*c + b*(c-d) by ring, two_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,mul_comm ‖b‖]
  exact add_le_add (mul_le_mul hab hc (norm_nonneg _) ((norm_nonneg _).trans hab))
    (mul_le_mul hcd hb (norm_nonneg _) ((norm_nonneg _).trans hcd))

lemma Shape.peel (h : Shape B M W A F D E) (r : Level M P W)
    (hp : p ∈ B.box.left.base ×ˢ B.box.right.base) (hz : z ∈ offsets M W L)
    {u v : ZMod (k*L)} (hu : addOrderOf u ≤ P) (hv : addOrderOf v ≤ P) :
    ‖startBlock B a p (totalTone u v z) -
      (meanWave u*meanWave v) * (wave (Fourier.twist a u v) (blockJ p) *
        midBlock B a p (castTone (k*L) z))‖ ≤ (P:ℝ)^165 := by
  obtain ⟨hp1,hp2⟩ := mem_product.mp hp
  obtain ⟨hd,hg⟩ := mem_product.mp hp1
  obtain ⟨he,hh⟩ := mem_product.mp hp2
  have hx := h.d.sized hd
  have hy := h.g.sized hg
  have hx' := h.e.sized he
  have hy' := h.h.sized hh
  have hc := (r.cop_prime (addOrderOf_pos _) hu hx).mul_right (r.cop_prime (addOrderOf_pos _) hu hy)
  have hc' := (r.cop_prime (addOrderOf_pos _) hv hx').mul_right (r.cop_prime (addOrderOf_pos _) hv hy')
  have h1 : prod2 p.1 ≤ M^2 := (Nat.mul_le_mul hx.hi.le hy.hi.le).trans_eq (sq _).symm
  have h2 : prod2 p.2 ≤ M^2 := (Nat.mul_le_mul hx'.hi.le hy'.hi.le).trans_eq (sq _).symm
  obtain ⟨hz1,hz2⟩ := mem_product.mp hz
  have ha := r.ap_flat hz1 h1 h.f hu hc
  have hb := r.ap_flat hz2 h2 h.c hv hc'
  let T := totalTone u v z
  let Z := castTone (k*L) z
  let phase := wave (Fourier.twist a T.1 T.2) (blockJ p)
  have hs : phase = wave (Fourier.twist a u v) (blockJ p) *
      wave (Fourier.twist a Z.1 Z.2) (blockJ p) := by
    unfold phase
    rw [← add_wave]
    apply congrArg (fun t => wave t (blockJ p))
    simp only [T,Z,totalTone,castTone,castShift,Fourier.twist]
    ring
  let UH := highWave B.f (prod2 p.1) T.1
  let VH := highWave B.c (prod2 p.2) T.2
  let UL := meanWave u * flatWave B.f (prod2 p.1) Z.1
  let VL := meanWave v * flatWave B.c (prod2 p.2) Z.2
  have h3 : ‖UH*VH-UL*VL‖ ≤ (P:ℝ)^165 := by
    apply le_trans (prod_error ha hb (r.mean_flat_norm h.f _ _ _) (r.high_norm h.c _ _))
    rw [← pow_add]
    exact r.grow (by decide) (by norm_num)
  have h4 : ‖(UH*VH-UL*VL)*phase‖ ≤ (P:ℝ)^165 := by rw [norm_mul,norm_wave,mul_one]; exact h3
  refine le_trans (le_of_eq ?_) h4
  apply congrArg (fun z : ℂ => ‖z‖)
  rw [start_eq,mid_eq]
  change UH*VH*phase - _ = _
  rw [hs]
  unfold UL VL Z
  ring

end EG05
end
