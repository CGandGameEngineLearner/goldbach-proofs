import Conjectures.TriangleLogSaving.Dc06.Base

-- Adapted from our earlier DB12 estimates using DC05 geometry.
open Finset Real
noncomputable section
namespace Spill
open Lanes Wdg
variable {m b r C J K Z N D : ℕ} {X V d δ u : ℝ}

private theorem rateRange (g : Env m K Z N D X V d δ u) :
    (log Z)^3/64 ≤ rate X V d ∧ rate X V d ≤ (log Z)^3 := by
  have hv := g.wide
  have hd := g.gap
  have hx : d ≤ X := by rw [← g.prod]; nlinarith
  have hn : 8*(N:ℝ) ≤ 9*Z := by exact_mod_cast g.zn
  have hz : X ≤ (Z:ℝ) := by linarith [g.half]
  have vl : log Z / 4 ≤ log V := by
    have hl := log_le_log (show (0:ℝ) < Z by linarith)
      (g.big.trans (pow_le_pow_left₀ (by linarith) (show V/2 ≤ V by linarith) 4))
    rw [log_pow] at hl
    norm_num at hl
    linarith
  have dl := log_le_log g.vp (show V ≤ d by linarith)
  have xl := log_le_log (show 0 < d by linarith) hx
  have zl := log_le_log (show 0 < X by linarith) hz
  have h := g.large
  unfold rate
  rw [show log Z ^ 3 / 64 = log Z/4*(log Z/4)*(log Z/4) by ring,
    show log Z ^ 3 = log Z*log Z*log Z by ring]
  have hvl : 0 ≤ log V := by linarith
  have hdl : 0 ≤ log d := by linarith
  constructor <;> gcongr <;> linarith

private theorem floorRoom (g : Env m K Z N D X V d δ u)
    (hC : C ≤ K) :
    (C:ℝ)*rate X V d ≤ u*(sg N*X)*δ^2 := by
  have hk : m ≤ m^2 := by simpa using Nat.pow_le_pow_right (show 0 < m by have := g.mp; omega) (show 1 ≤ 2 by decide)
  have hm : (m:ℝ) ≤ log Z := le_trans
    (by exact_mod_cast (show m ≤ K by have := g.scale; omega) : (m:ℝ) ≤ K) g.l
  have hl : 100 ≤ log Z := g.large
  have hu := g.eps
  have hp : 0 < log Z := by linarith
  have hi := g.inv.trans (mul_le_mul_of_nonneg_right hm hu.le)
  have hx : (log Z)^16 ≤ X := by
    rw [show 16 = 8*2 by decide, pow_mul, sq, ← g.prod]
    exact mul_le_mul g.room (g.room.trans (by linarith [g.gap,g.wide])) (by positivity) g.vp.le
  have hxx : 144*(log Z)^9 ≤ sg N*X := by
    have hw : 144 ≤ (log Z)^7 := by
      have := pow_le_pow_left₀ (by norm_num) hl 7
      norm_num at this
      linarith
    calc
      _ ≤ (log Z)^7 * (log Z)^9 := by gcongr
      _ = (log Z)^16 := by ring
      _ ≤ X := hx
      _ ≤ _ := le_mul_of_one_le_left ((by positivity : 0 ≤ log Z ^ 16).trans hx) g.one
  have hy := pow_le_pow_left₀ (by norm_num) g.lower 2
  calc
    _ ≤ log Z * (log Z)^3 := mul_le_mul_of_nonneg_left (rateRange g).2
        (Nat.cast_nonneg C) |>.trans (mul_le_mul_of_nonneg_right
          ((show (C:ℝ) ≤ K by exact_mod_cast hC).trans g.l) (by positivity))
    _ ≤ (log Z)^4 * (log Z*u) * (12*(log Z)^2*δ)^2 := by
      rw [show log Z * log Z ^ 3 = log Z ^ 4 by ring]
      exact (le_mul_of_one_le_right (by positivity) hi).trans
        (le_mul_of_one_le_right (by positivity) (by simpa using hy))
    _ = u*(144*(log Z)^9)*δ^2 := by ring
    _ ≤ _ := by gcongr

private theorem massBound (g : Env m K Z N D X V d δ u)
    (hp : (N:ℝ) ≤ 10^9*(gold N).card*(log Z)^2)
    (gs : sg N ≤ 100*log Z) :
    sg N*X*(δ^2/4) ≤ (gold N).card*rate X V d := by
  have hm : (10^6:ℝ) ≤ m := by exact_mod_cast g.mp
  have hd := (mul_le_mul_of_nonneg_right hm g.pos).trans g.tinyD
  have hl : 0 < log Z := by linarith [g.large]
  have ht := g.pos
  have hx : 0 ≤ X := by linarith [g.half, Nat.cast_nonneg (α := ℝ) N]
  calc
    _ ≤ 100*log Z*(10^9*(gold N).card*(log Z)^2)*((1/10^8)^2/4) := by
      have hδ : δ ≤ 1/10^8 := by linarith
      have hX : X ≤ 10^9*(gold N).card*(log Z)^2 := by linarith [g.half]
      gcongr
    _ ≤ (gold N).card*((log Z)^3/64) := by
      linarith only [show 0 ≤ ((gold N).card:ℝ)*(log Z)^3 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left (rateRange g).1 (by positivity)

variable {M : ℕ → ℕ → ℕ} {L R : ℕ → ℕ × ℕ} {x y : ℕ → ℕ}

private theorem areaBound (g : Env m K Z N D X V d δ u) (f : Plan b r m C J M L R x y)
    (hm : 100*(b:ℝ)*r ≤ m*u) :
    (1-60*u)*δ^2/4 ≤ C*((1-40*u)*(A m δ*B m δ)) ∧
    C*((1-40*u)*(A m δ*B m δ)) ≤ δ^2/4 := by
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by have := g.mp; omega)
  have hd : δ ≤ u := le_of_mul_le_mul_left (g.tinyD.trans (by linarith [g.inv])) mp
  have hu := g.eps
  have hs := g.sm
  let z := 2*(C:ℝ)/(m:ℝ)^2
  have hz : z ≤ 1 := by
    unfold z
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast f.upper
  have hz' : 1-u ≤ z := by
    unfold z
    rw [le_div_iff₀ (by positivity)]
    have hf : (m:ℝ)^2 ≤ 2*C + 50*(b:ℝ)*r*m := by exact_mod_cast f.full
    linarith only [hf, mul_le_mul_of_nonneg_right hm mp.le, show 0 ≤ (m:ℝ)^2*u by positivity]
  have ha : 0 ≤ 1-40*u := by linarith
  have hb : 0 ≤ 1-2*δ := by linarith
  have hc : 0 ≤ 1-u := by linarith
  have hab : 1-44*u ≤ (1-40*u)*(1-2*δ)^2 := by
    have hsq : 1-4*u ≤ (1-2*δ)^2 := by nlinarith
    exact le_trans (by nlinarith) (mul_le_mul_of_nonneg_left hsq ha)
  have hlo : 1-60*u ≤ (1-40*u)*(1-2*δ)^2*z := by
    refine le_trans ?_ (mul_le_mul hab hz' hc (mul_nonneg ha (sq_nonneg _)))
    nlinarith
  have hhi : (1-40*u)*(1-2*δ)^2*z ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hz (mul_nonneg ha (sq_nonneg _))).trans ?_
    rw [mul_one]
    exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith : 1-40*u ≤ 1)).trans (by nlinarith [g.pos])
  rw [show C*((1-40*u)*(A m δ*B m δ)) =
      (1-40*u)*(1-2*δ)^2*z*δ^2/4 by
    unfold B A w z
    field_simp
    ring]
  constructor <;> gcongr
  exact mul_le_of_le_one_left (sq_nonneg _) hhi

theorem sums (g : Env m K Z N D X V d δ u) (f : Plan b r m C J M L R x y)
    (hm : 100*(b:ℝ)*r ≤ m*u)
    (hp : (N:ℝ) ≤ 10^9*(gold N).card*(log Z)^2)
    (gs : sg N ≤ 100*log Z)
    (he : |((ends N D).card:ℝ)*rate X V d - sg N*X*(δ^2/2)| ≤ 2*u*sg N*X*δ^2) :
    let t := C*load m N X V d δ u
    let E := (ends N D).card
    0 < E ∧ 0 < t ∧ t ≤ (gold N).card ∧
    |2*(t:ℝ)/(E:ℝ) - 1| ≤ 200*u := by
  intro t E
  have hl : 0 < log Z := by linarith [g.large]
  have hr : 0 < rate X V d := lt_of_lt_of_le (by positivity) (rateRange g).1
  have hs : 0 < sg N := by linarith [g.one]
  have hx : 0 < X := by rw [← g.prod]; nlinarith [g.wide,g.gap]
  have hd : 0 < δ := lt_of_le_of_ne g.pos (by rintro rfl; have := g.lower; norm_num at this)
  have hu := g.eps
  have hsm := g.sm
  have hC : C ≤ K := by have := f.upper; have := g.scale; omega
  obtain ⟨ha,hb⟩ := areaBound g f hm
  let q := (1-40*u)*qty m N X δ
  have hq : 0 ≤ q := by
    have h1 : 0 ≤ 1-40*u := by linarith
    have h2 : δ ≤ u := le_of_mul_le_mul_left (g.tinyD.trans (by linarith [g.inv]))
      (show (0:ℝ) < m by exact_mod_cast (show 0 < m by have := g.mp; omega))
    have h3 : 0 ≤ 1-2*δ := by linarith
    unfold q qty B A w
    positivity
  have te : (t:ℝ) = C*(⌊q/rate X V d⌋₊:ℝ) := Nat.cast_mul _ _
  have hi : (t:ℝ)*rate X V d ≤ C*q := by
    rw [te, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mp
      (Nat.floor_le (div_nonneg hq hr.le))) (Nat.cast_nonneg _)
  have lo : (C:ℝ)*q ≤ ((t:ℝ)+C)*rate X V d := by
    rw [te, ← mul_add_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_lt_iff₀ hr).mp
      (Nat.lt_floor_add_one (q/rate X V d))).le (Nat.cast_nonneg _)
  unfold q qty at hi lo
  have big : (1-64*u)*(sg N*X*δ^2)/4 ≤ (t:ℝ)*rate X V d := by
    linarith only [lo, floorRoom g hC, mul_le_mul_of_nonneg_left ha (mul_pos hs hx).le]
  have small : (t:ℝ)*rate X V d ≤ sg N*X*(δ^2/4) := by
    linarith only [hi, mul_le_mul_of_nonneg_left hb (mul_pos hs hx).le]
  obtain ⟨el,eu⟩ := abs_le.mp he
  have low : sg N*X*δ^2/3 ≤ (E:ℝ)*rate X V d := by
    unfold E
    linarith only [el, mul_le_mul_of_nonneg_right hsm (show 0 ≤ sg N*X*δ^2 by positivity),
      show 0 ≤ sg N*X*δ^2 by positivity]
  have ep : 0 < (E:ℝ) := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) low) hr.le
  refine ⟨by exact_mod_cast ep, ?_, ?_, ?_⟩
  · have hc : 0 < 1-64*u := by linarith
    have ht : 0 < (t:ℝ) := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) big) hr.le
    exact_mod_cast ht
  · exact_mod_cast le_of_mul_le_mul_right (small.trans (massBound g hp gs)) hr
  · change -(2*u*sg N*X*δ^2) ≤ (E:ℝ)*rate X V d - sg N*X*(δ^2/2) at el
    change (E:ℝ)*rate X V d - sg N*X*(δ^2/2) ≤ _ at eu
    have room := mul_le_mul_of_nonneg_left low hu.le
    have nn : 0 ≤ u*(sg N*X*δ^2) := by positivity
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ ep, div_le_iff₀ ep]
    constructor <;> apply le_of_mul_le_mul_right _ hr <;>
      linarith only [el,eu,room,nn,big,small]

end Spill
