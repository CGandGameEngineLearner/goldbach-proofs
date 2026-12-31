import Conjectures.TriangleLogSaving.Eg05.Gate

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M P W F L k t Q : ℕ} [NeZero L] [NeZero k] {I : Segment}
  {T : Finset ℕ} {v : ℕ → ℂ} {u : ZMod L} {A B : ℤ} {z : ℤ × ℤ}

def gated (I : Segment) (T : Finset ℕ) (A B : ℤ) (v : ℕ → ℂ) :=
  ∑ p ∈ I.primes, wt p * (gate T A B p:ℂ) * v p
def ungated (I : Segment) (v : ℕ → ℂ) := ∑ p ∈ I.primes, wt p * v p

lemma Sieve.gate_wave (s : Sieve T P) (r : Level M P W) (h : Lane I M W F)
    (hu : addOrderOf u ≤ P) (hv : Smooth M P v) (ht : t ∈ T) :
    ‖(∑ p ∈ I.primes, wt p * (gateTerm t A B p:ℂ) * (wave u p * v p)) -
      ((1/(t.totient:ℝ):ℝ):ℂ) * primeWave I u v‖ ≤ (P:ℝ)^64 := by
  by_cases hh : UnitAt t A ∧ UnitAt t B
  · obtain ⟨b,hb,he⟩ := unit_class (s.pos ht) hh.1 hh.2
    have hm : P*t ≤ M := by
      rw [r.sized]
      exact (Nat.mul_le_mul_left _ (s.short _ ht)).trans ((pow_succ' _ _).symm.le.trans
        (Nat.pow_le_pow_right r.ppos (by decide)))
    have hc := s.coprime ht r.p2 (addOrderOf_pos _) hu
    have h0 := r.progress.prime_class r.p2 h.toProper hu (h.tiny r) hv (s.pos ht) hm hc hb
    rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,one_div,inv_mul_eq_div]
    refine le_trans (le_of_eq ?_) h0
    refine congrArg (fun x => ‖x - primeWave I u v / t.totient‖) (sum_congr rfl fun p _ => ?_)
    simp only [gateTerm,ite_eq_left hh,he]
    split_ifs <;> simp [mul_assoc]
  · have he : (∑ p ∈ I.primes, wt p * (gateTerm t A B p:ℂ) * (wave u p * v p)) =
        ((1/(t.totient:ℝ):ℝ):ℂ) * primeWave I u v := by
      rw [primeWave,mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [gateTerm,ite_eq_right hh]; ring
    rw [he,sub_self,norm_zero]
    positivity

lemma Sieve.gated_wave (s : Sieve T P) (r : Level M P W) (h : Lane I M W F)
    (hu : addOrderOf u ≤ P) (hv : Smooth M P v) :
    ‖gated I T A B (fun n => wave u n * v n) -
      (rho T:ℂ) * ungated I (fun n => wave u n * v n)‖ ≤ (P:ℝ)^90 := by
  have he : ungated I (fun n => wave u n * v n) = primeWave I u v := by
    simp only [ungated,primeWave,mul_assoc]
  rw [he,gated,rho,Complex.ofReal_sum,sum_mul]
  simp only [gate,Complex.ofReal_sum,mul_sum,sum_mul]
  rw [sum_comm,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun t ht => s.gate_wave (A:=A) (B:=B) r h hu hv ht).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast s.card : (T.card:ℝ) ≤ P^26)
    (by positivity)).trans_eq (by ring)

def Affine (f : ℕ → ℤ) := ∀ n, f n = f 0 + (n:ℤ) * (f 1 - f 0)
def LinearCell (x : ℕ → Seed) :=
  Affine (fun n => (lift (x n)).P) ∧ Affine (fun n => (lift (x n)).Q)

lemma affine_pulse {x : ℕ → Seed} (hx : LinearCell x)
    {u v : ZMod L} (hu : addOrderOf u ≤ Q) (hv : addOrderOf v ≤ Q) :
    ∃ t : ZMod L, addOrderOf t ≤ Q^2 ∧ ∀ n : ℕ,
      pulse (u,v) (x n) = pulse (u,v) (x 0) * wave t n := by
  let s := (lift (x 1)).P - (lift (x 0)).P
  let r := (lift (x 1)).Q - (lift (x 0)).Q
  have ha (a : ℤ) (t : ZMod L) : addOrderOf ((a:ZMod L)*t) ∣ addOrderOf t := by
    rw [order_test,mul_left_comm,order_test.mp (dvd_refl _),mul_zero]
  refine ⟨(s:ZMod L)*u - (r:ZMod L)*v,?_,?_⟩
  · exact (Nat.le_of_dvd (Nat.mul_pos (addOrderOf_pos _) (addOrderOf_pos _))
      (order_diff (ha s u) (ha r v))).trans ((Nat.mul_le_mul hu hv).trans_eq (sq _).symm)
  intro n
  have h1 : (lift (x n)).P = (lift (x 0)).P + n*s := hx.1 n
  have h2 : -(lift (x n)).Q = -(lift (x 0)).Q + n*(-r) := by
    have he : (lift (x n)).Q = (lift (x 0)).Q + n*r := hx.2 n
    rw [he]; ring
  simp only [pulse,h1,h2,wave_add]
  rw [sub_eq_add_neg,← neg_mul,← Int.cast_neg,add_wave,scale_wave,scale_wave,
    mul_comm s,mul_comm (-r)]
  ring

lemma Sieve.gated_pulse (s : Sieve T P) (r : Level M P W) (h : Lane I M W F)
    {u v : ZMod (k*L)} (hu : addOrderOf u ≤ Q) (hv : addOrderOf v ≤ Q) (hq : Q^2 ≤ P)
    (hz : z ∈ offsets M W L) {x : ℕ → Seed} (hx : LinearCell x) (hs : SlowCell M x) :
    ‖gated I T A B (fun n => pulse (totalTone u v z) (x n)) -
      (rho T:ℂ) * ungated I (fun n => pulse (totalTone u v z) (x n))‖ ≤ (P:ℝ)^90 := by
  obtain ⟨t,ht,he⟩ := affine_pulse hx hu hv
  let w := fun n => pulse (castTone (k*L) z) (x n)
  let W := fun n : ℕ => wave t n * w n
  let c := pulse (u,v) (x 0)
  have hc (n) : pulse (totalTone u v z) (x n) = c * W n := by
    rw [pulse_part,he,mul_assoc]
  have hh :
      gated I T A B (fun n => pulse (totalTone u v z) (x n)) -
      (rho T:ℂ) * ungated I (fun n => pulse (totalTone u v z) (x n)) =
      c * (gated I T A B W - (rho T:ℂ) * ungated I W) := by
    rw [gated,ungated,gated,ungated,mul_sub,mul_sum,mul_sum,mul_sum,mul_sum]
    refine congrArg₂ (· - ·) (sum_congr rfl fun n _ => ?_) (sum_congr rfl fun n _ => ?_)
    all_goals rw [hc]; ring
  rw [hh,norm_mul,pulse_norm,one_mul]
  exact s.gated_wave r h (ht.trans hq) (r.smooth_pulse hz hs)

lemma linear_f (a : Core) (p : Twin) (c : ℕ) : LinearCell (fun f => cell a p f c) := by
  simp only [LinearCell,Affine,lift,cell,plant,Oct.map,Oct.P,Oct.Q,Oct.J,Oct.X,Oct.Y,
    Nat.cast_one,Nat.cast_zero]
  constructor <;> intro <;> ring
lemma linear_c (a : Core) (p : Twin) (f : ℕ) : LinearCell (fun c => cell a p f c) := by
  simp only [LinearCell,Affine,lift,cell,plant,Oct.map,Oct.P,Oct.Q,Oct.J,Oct.X,Oct.Y,
    Nat.cast_one,Nat.cast_zero]
  constructor <;> intro <;> ring
lemma linear_g (a : Core) (d f c : ℕ) (y : Core) : LinearCell (fun g => cell a ((d,g),y) f c) := by
  simp only [LinearCell,Affine,lift,cell,plant,Oct.map,Oct.P,Oct.Q,Oct.J,Oct.X,Oct.Y,
    Nat.cast_one,Nat.cast_zero]
  constructor <;> intro <;> ring
lemma linear_h (a : Core) (e f c : ℕ) (x : Core) : LinearCell (fun h => cell a (x,(e,h)) f c) := by
  simp only [LinearCell,Affine,lift,cell,plant,Oct.map,Oct.P,Oct.Q,Oct.J,Oct.X,Oct.Y,
    Nat.cast_one,Nat.cast_zero]
  constructor <;> intro <;> ring

end EG05
end
