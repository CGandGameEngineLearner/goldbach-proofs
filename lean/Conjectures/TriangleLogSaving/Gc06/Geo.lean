import Conjectures.TriangleLogSaving.Gc06.Scores

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
namespace TileC
open GreenTao Finset Real
open scoped Classical
noncomputable section

def bend (w N : ℕ) (s : ZMod N) := gtW w * (N+s.val+1)
def jump (w N : ℕ) (d : ZMod N) := gtW w * d.val
def site (w N : ℕ) (a : Bool) (x : ZMod N) := gtW w*x.val + heads w a

def chart (l M H L : ℕ) : Prop :=
  M ≤ H ∧ 100*H ≤ 103*M ∧ 0 < L ∧ 100*l*L ≤ M ∧ 10 ∣ H ∧ 10 ∣ L

def viable (l M H L : ℕ) (a : Bool) (P Q T J : Finset ℤ) (x : ℕ) : Prop :=
  H+9*l*L ≤ 2*x ∧ 100*x ≤ 52*M ∧
  (x:ℤ) % 5 = (if a then 4 else 1) ∧
  (∀ i ∈ P, ((x:ℤ)+i*L).toNat.Prime) ∧
  (∀ i ∈ Q, ((H:ℤ)-x+i*L).toNat.Prime) ∧
  (∀ i ∈ J, ¬ ((H:ℤ)-x+i*L).toNat.Prime) ∧
  ∀ i ∈ T, √(log (23*M:ℝ)) < log ((x:ℤ)+i*L).toNat.minFac

private theorem slide {l w N : ℕ} [NeZero N] (hn : 200 ≤ N)
    (hw : 0 < gtW w) (a : Bool) (x d : ZMod N)
    (hx : 50*N ≤ 100*x.val) (hx' : 100*x.val ≤ 51*N)
    (hd : 1000*l*d.val ≤ N) (i : ℤ) (hi : i ∈ window l) :
    ((site w N a x:ℤ)+i*jump w N d).toNat = site w N a (x+i*d) ∧
    N ≤ 4*site w N a (x+i*d) := by
  obtain ⟨hil,hiu⟩ := mem_Icc.mp hi
  have h1 := mul_le_mul_of_nonneg_right hil (Int.natCast_nonneg d.val)
  have h2 := mul_le_mul_of_nonneg_right hiu (Int.natCast_nonneg d.val)
  rw [neg_mul] at h1
  have hd' : 1000*((l:ℤ)*d.val) ≤ (N:ℤ) := by rw [← mul_assoc]; exact_mod_cast hd
  let y : ℤ := x.val+i*d.val
  have hlow : (N:ℤ) ≤ 4*y := by unfold y; omega
  have hy : 0 ≤ y := by omega
  have hy' : y.toNat < N := by unfold y; omega
  have he : x+i*d = (y.toNat : ZMod N) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hy]
    simp [y]
  rw [he]
  unfold site jump
  rw [ZMod.val_natCast_of_lt hy']
  constructor
  · refine (congrArg Int.toNat (show _ = (↑(gtW w*y.toNat + heads w a) : ℤ) from ?_)).trans (Int.toNat_natCast _)
    push_cast
    rw [Int.toNat_of_nonneg hy]
    unfold y
    ring
  · have hle := Nat.le_mul_of_pos_left y.toNat hw
    omega

private theorem ten {w : ℕ} (hw : 5 ≤ w) : 10 ∣ gtW w := by
  have h2 : 2 ∣ gtW w := (TZPS.prime_dvd_primorial_iff (by decide : Nat.Prime 2)).mpr (by omega)
  have h5 : 5 ∣ gtW w := (TZPS.prime_dvd_primorial_iff (by decide : Nat.Prime 5)).mpr (by omega)
  omega

private theorem geometry {l w N : ℕ} [NeZero N] (hl : 1 ≤ l) (hw : 5 ≤ w) (hn : 200 ≤ N)
    {s d x : ZMod N} (a : Bool) (hs : loc l x (s-x) d)
    (_hx : 50*N ≤ 100*x.val) (hx' : 100*x.val ≤ 51*N)
    (hz : 50*N ≤ 100*(s-x).val) (hz' : 100*(s-x).val ≤ 51*N) :
    1000*l*d.val ≤ N ∧
    chart l (gtW w*N) (bend w N s) (jump w N d) ∧
    (bend w N s:ℤ)-site w N a x = site w N (!a) (s-x) ∧
    bend w N s+9*l*jump w N d ≤ 2*site w N a x ∧
    100*site w N a x ≤ 52*(gtW w*N) ∧
    (site w N a x:ℤ) % 5 = (if a then 4 else 1) := by
  obtain ⟨hd,hdx,hdn⟩ := hs
  have he := ZMod.val_add_of_lt (a := x-(s-x)) (b := s-x) (by omega)
  rw [sub_add_cancel] at he
  have hsum := ZMod.val_add_val_of_le (a := s-x) (b := x) (by omega)
  rw [sub_add_cancel] at hsum
  have hld : 1 ≤ l*d.val := Nat.mul_pos hl hd
  have hstep : 1000*l*d.val ≤ N := by simp only [mul_assoc] at hdx ⊢; omega
  have hw0 : 0 < gtW w := TZPS.primorial_pos w
  have ht := ten hw
  have ha : heads w a + heads w (!a) = gtW w := by cases a <;> simp [heads] <;> omega
  refine ⟨hstep,?_,?_,?_,?_,?_⟩
  · unfold bend jump
    refine ⟨Nat.mul_le_mul_left _ (by omega),?_,Nat.mul_pos hw0 hd,?_,
      dvd_mul_of_dvd_left ht _,dvd_mul_of_dvd_left ht _⟩
    · nlinarith only [Nat.mul_le_mul_left (gtW w) (show 100*(N+s.val+1) ≤ 103*N by omega)]
    · nlinarith only [Nat.mul_le_mul_left (gtW w) (show 100*l*d.val ≤ N by simp only [mul_assoc] at hstep ⊢; omega)]
  · rw [sub_eq_iff_eq_add]
    norm_cast
    unfold bend site
    nlinarith only [ha, congrArg (fun t => gtW w*t) hsum]
  · unfold bend jump site
    have v : N+s.val+1+9*l*d.val ≤ 2*x.val := by
      simp only [mul_assoc] at hdx ⊢
      omega
    nlinarith only [Nat.mul_le_mul_left (gtW w) v, Nat.zero_le (heads w a)]
  · unfold site
    nlinarith only [Nat.mul_le_mul_left (gtW w) (show 100*x.val+100 ≤ 52*N by omega),
      show heads w a ≤ gtW w by omega]
  · have h5 : 5 ∣ gtW w := by omega
    have hx5 := dvd_mul_of_dvd_left h5 x.val
    unfold site
    cases a <;> simp only [heads, Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem roughSite {w N : ℕ} (hwN : 23*gtW w ≤ N) (hn : 200 ≤ N)
    (a : Bool) (z : ZMod N) (hz : N ≤ 4*site w N a z)
    (hp : passP (gtW w) (cutY N) (heads w a) z.val) :
    √(log (23*((gtW w*N:ℕ):ℝ))) < log (site w N a z).minFac := by
  let p := (site w N a z).minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ gtW w*z.val + heads w a := Nat.minFac_dvd _
  have nw : ¬ p ∣ gtW w := by
    intro h
    have hh : p ∣ heads w a := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left h z.val)).mpr pd
    apply pp.not_dvd_one
    cases a
    · exact hh
    · have hpw : 0 < gtW w := TZPS.primorial_pos w
      change p ∣ gtW w - 1 at hh
      simpa only [Nat.sub_sub_self hpw] using Nat.dvd_sub h hh
  have hb : cutY N < p := lt_of_not_ge fun h =>
    hp p (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h,pp⟩, nw⟩) pd
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hl := log_nonneg hn'
  have hm : 23*((gtW w*N:ℕ):ℝ) ≤ (N:ℝ)^2 := by
    exact_mod_cast (show 23*(gtW w*N) ≤ N^2 by rw [← mul_assoc, sq]; exact Nat.mul_le_mul_right N hwN)
  have hw0 : 0 < gtW w := TZPS.primorial_pos w
  have hg := log_le_log (by positivity) hm
  rw [log_pow] at hg
  have hu : √(log (23*((gtW w*N:ℕ):ℝ))) ≤ 2*√(log N) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt hl]
      push_cast at hg ⊢
      linarith
  exact hu.trans_lt <| (Real.lt_log_iff_exp_lt (by exact_mod_cast pp.pos : (0:ℝ) < p)).mpr <|
    (Nat.floor_lt (by positivity : 0 ≤ exp (2*√(log N))) |>.mp hb)

theorem geo {l w N : ℕ} [NeZero N] (hl : 1 ≤ l) (hw : 5 ≤ w) (hn : 200 ≤ N)
    (hwN : 23*gtW w ≤ N) (hr : 4*gtR (dim l) N < N) {s d x : ZMod N} {a : Bool} {P Q T J : Finset ℤ}
    (hp : P ⊆ window l) (hq : Q ⊆ window l) (ht : T ⊆ window l) (hj : J ⊆ window l)
    (p0 : 0 ∈ P) (q0 : 0 ∈ Q) (hs : Scores l w N a P Q T J s d x) :
    chart l (gtW w*N) (bend w N s) (jump w N d) ∧
    viable l (gtW w*N) (bend w N s) (jump w N d) a P Q T J (site w N a x) := by
  have hx := hs.2.1 0 p0
  have hz := hs.2.2.1 0 q0
  simp only [Int.cast_zero, zero_mul, add_zero] at hx hz
  obtain ⟨hd,hc,he,h1,h2,h3⟩ := geometry hl hw hn a hs.1 hx.1 hx.2.1 hz.1 hz.2.1
  have hw0 : 0 < gtW w := TZPS.primorial_pos w
  refine ⟨hc,h1,h2,h3,?_,?_,?_,?_⟩
  · intro i hi
    rw [(slide hn hw0 a x d hx.1 hx.2.1 hd i (hp hi)).1]
    exact (hs.2.1 i hi).2.2.1
  · intro i hi
    rw [he,(slide hn hw0 (!a) (s-x) d hz.1 hz.2.1 hd i (hq hi)).1]
    exact (hs.2.2.1 i hi).2.2.1
  · intro i hi
    obtain ⟨eq,high⟩ := slide hn hw0 (!a) (s-x) d hz.1 hz.2.1 hd i (hj hi)
    rw [he,eq]
    intro hjp
    apply hs.2.2.2.1 i hi
    refine ⟨hjp,?_⟩
    unfold site at high
    omega
  · intro i hi
    obtain ⟨eq,high⟩ := slide hn hw0 a x d hx.1 hx.2.1 hd i (ht hi)
    rw [eq]
    exact roughSite hwN hn a _ high (hs.2.2.2.2 i hi)

end
end TileC
