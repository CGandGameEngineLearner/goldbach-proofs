import Conjectures.TriangleLogSaving.Eg05.Slab

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M P W A F D E L k : ℕ} [NeZero L] [NeZero k] {B : Oct Segment}
  {a : Core} {p : Twin} {z : ℤ × ℤ}

def cell (a : Core) (p : Twin) (f c : ℕ) : Seed :=
  plant (a,((p.1,f),(p.2,c)))
def pulse (t : Tone L) (x : Seed) :=
  wave t.1 (lift x).P * wave t.2 (-(lift x).Q)
def complexWave (x : Seed) (u v : ZMod L) :=
  (u:ZMod L) * ((lift x).P:ZMod L) - v * ((lift x).Q:ZMod L)
def totalTone (u v : ZMod L) (z : ℤ × ℤ) : Tone L :=
  (u+(z.1:ZMod L),v+(z.2:ZMod L))

lemma pulse_norm (t : Tone L) (x : Seed) : ‖pulse t x‖ = 1 := by
  simp [pulse]

lemma pulse_part (u v : ZMod L) (z : ℤ × ℤ) (x : Seed) :
    pulse (totalTone u v z) x = pulse (u,v) x * pulse (castTone L z) x := by
  simp only [pulse,totalTone,castTone,castShift,add_wave]
  ring

lemma pulse_cell (u v : ZMod L) (a : Core) (p : Twin) (f c : ℕ) :
    pulse (u,v) (cell a p f c) =
      wave ((prod2 p.1:ZMod L)*u) f * wave ((prod2 p.2:ZMod L)*v) c *
      wave (Fourier.twist a u v) (blockJ p) := by
  have h1 : (lift (cell a p f c)).P = (prod2 p.1:ℤ)*f + (-(a.2:ℤ))*blockJ p := by
    simp only [cell,lift,Oct.map,plant,Oct.P,Oct.J,Oct.X,Oct.Y,blockJ,prod2,Nat.cast_mul]
    ring
  have h2 : -(lift (cell a p f c)).Q = (prod2 p.2:ℤ)*c + (-(a.1:ℤ))*blockJ p := by
    simp only [cell,lift,Oct.map,plant,Oct.Q,Oct.J,Oct.X,Oct.Y,blockJ,prod2,Nat.cast_mul]
    ring
  rw [pulse,h1,h2,wave_add,wave_add]
  rw [← scale_wave,← scale_wave u (-(a.2:ℤ)),← scale_wave v (prod2 p.2),← scale_wave v (-(a.1:ℤ))]
  simp only [Fourier.twist,neg_add_rev,neg_mul,Int.cast_neg,Int.cast_natCast,add_wave]
  ring

lemma wave_delta {X : ℕ} {A B z : ℤ} (hb : (A-B).natAbs ≤ X)
    (hN : 0 < bandWidth M W) (hz : z.natAbs * bandWidth M W ≤ L) :
    ‖wave (z:ZMod L) A - wave (z:ZMod L) B‖ ≤ 8*(X:ℝ)/bandWidth M W := by
  have he : wave (z:ZMod L) A - wave (z:ZMod L) B =
      wave (z:ZMod L) B * (wave (z:ZMod L) (A-B)-1) := by
    rw [mul_sub,mul_one,← wave_add,add_sub_cancel]
  rw [he,norm_mul,norm_wave,one_mul]
  exact wave_slow hz hN hb

lemma norm_prod_diff {a b c d : ℂ} (ha : ‖a‖ = 1) (hd : ‖d‖ = 1) :
    ‖a*b-c*d‖ ≤ ‖a-c‖ + ‖b-d‖ := by
  rw [show a*b-c*d = (a-c)*d + a*(b-d) by ring]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul,ha,hd,mul_one,one_mul])

def SlowCell (M : ℕ) (f : ℕ → Seed) :=
  (∀ n, ((lift (f (n+1))).P - (lift (f n)).P).natAbs ≤ 4*M^2) ∧
  (∀ n, ((lift (f (n+1))).Q - (lift (f n)).Q).natAbs ≤ 4*M^2)

lemma Level.smooth_pulse (r : Level M P W) (hz : z ∈ offsets M W L)
    {f : ℕ → Seed} (hs : SlowCell M f) :
    Smooth M P (fun n => pulse (castTone (k*L) z) (f n)) := by
  constructor
  · exact fun n => (pulse_norm _ _).le
  intro n
  obtain ⟨hu,hv⟩ := mem_product.mp hz
  have hl := Nat.le_mul_of_pos_left L (NeZero.pos k)
  have h2 : (-(lift (f (n+1))).Q - -(lift (f n)).Q).natAbs ≤ 4*M^2 := by
    rw [neg_sub_neg,← Int.natAbs_neg,neg_sub]
    exact hs.2 n
  have h1 := wave_delta (hs.1 n) r.shift_pos ((r.shift_size hu).trans hl)
  have h3 := wave_delta h2 r.shift_pos ((r.shift_size hv).trans hl)
  apply le_trans _ r.offset_budget
  rw [two_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_prod_diff (norm_wave _ _) (norm_wave _ _)).trans (add_le_add h1 h3)

def coreOf (d g : ℕ) (y : Core) : Twin := ((d,g),y)

lemma slow_f (a : Core) (c : ℕ) (h : prod2 p.1 ≤ M^2) :
    SlowCell M (fun f => cell a p f c) := by
  simp only [SlowCell,lift,cell,plant,Oct.map,Oct.P,Oct.Q,Oct.J,Oct.X,Oct.Y,Nat.cast_succ]
  constructor
  · intro n
    ring_nf
    simpa only [prod2,sq,Int.natAbs_mul,Int.natAbs_natCast,mul_comm] using
      h.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
  · intro n
    simp

lemma slow_c (a : Core) (f : ℕ) (h : prod2 p.2 ≤ M^2) :
    SlowCell M (fun c => cell a p f c) := by
  simp only [SlowCell,lift,cell,plant,Oct.map,Oct.P,Oct.Q,Oct.J,Oct.X,Oct.Y,Nat.cast_succ]
  constructor
  · intro n
    simp
  · intro n
    ring_nf
    simpa only [prod2,sq,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast,mul_comm] using
      h.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))

lemma small_product {x y : ℤ} (hx : x.natAbs ≤ M) (hy : y.natAbs ≤ M) :
    (x*y).natAbs ≤ 4*M^2 := by
  rw [Int.natAbs_mul]
  exact (Nat.mul_le_mul hx hy).trans ((sq M).symm.le.trans
    (Nat.le_mul_of_pos_left _ (by decide)))

lemma slow_g {f d : ℕ} (c : ℕ) (y : Core) (ha : a.1 ≤ M) (hb : a.2 ≤ M)
    (hd : d ≤ M) (hf : f ≤ M) :
    SlowCell M (fun g => cell a ((d,g),y) f c) := by
  simp only [SlowCell,lift,cell,plant,Oct.map,Oct.P,Oct.Q,Oct.J,Oct.X,Oct.Y,Nat.cast_succ]
  constructor
  · intro n
    apply le_trans (le_of_eq (congrArg Int.natAbs ?_))
      (small_product (show ((f:ℤ)-a.2).natAbs ≤ M by omega) (show (d:ℤ).natAbs ≤ M by omega))
    ring
  · intro n
    apply le_trans (le_of_eq (congrArg Int.natAbs ?_))
      (small_product (show (a.1:ℤ).natAbs ≤ M by omega) (show (d:ℤ).natAbs ≤ M by omega))
    ring

lemma slow_h {c e : ℕ} (f : ℕ) (x : Core) (ha : a.1 ≤ M) (hb : a.2 ≤ M)
    (he : e ≤ M) (hc : c ≤ M) :
    SlowCell M (fun h => cell a (x,(e,h)) f c) := by
  simp only [SlowCell,lift,cell,plant,Oct.map,Oct.P,Oct.Q,Oct.J,Oct.X,Oct.Y,Nat.cast_succ]
  constructor
  · intro n
    apply le_trans (le_of_eq (congrArg Int.natAbs ?_))
      (small_product (show (-(a.2:ℤ)).natAbs ≤ M by omega) (show (e:ℤ).natAbs ≤ M by omega))
    ring
  · intro n
    apply le_trans (le_of_eq (congrArg Int.natAbs ?_))
      (small_product (show ((a.1:ℤ)-c).natAbs ≤ M by omega) (show (e:ℤ).natAbs ≤ M by omega))
    ring

end EG05
end
