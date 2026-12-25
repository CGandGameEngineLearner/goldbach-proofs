import Mathlib
import Conjectures.Bsd.UpperSsBudgetsDeliverLong.Residual

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
SPDX-License-Identifier: Apache-2.0
Assembly/Cost.
-/

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology
open Conjectures.Bsd.SeedTests.Window MeasureTheory

theorem power_exp {X : ℝ} (hx : 1 ≤ X) (n : ℕ) {r : ℝ} (hn : n ≤ r) :
    X^n ≤ exp (r*X) := by
  calc
    _ ≤ exp X ^ n := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp X]) n
    _ ≤ _ := by
      rw [← exp_nat_mul]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn (by linarith))

theorem jitter_high (X : ℝ) : jitter X ≤ 1 / exp (100*X) := by
  unfold jitter
  rw [one_div]
  apply inv_anti₀ (exp_pos _)
  have := Nat.le_ceil (exp (100*X))
  linarith [exp_pos (100*X)]

theorem jitter_low {X : ℝ} (hx : 1 ≤ X) : 1 ≤ jitter X * exp (110*X) := by
  have h : 1 ≤ exp (100*X) := one_le_exp (by linarith)
  have e := add_one_le_exp (10*X)
  rw [show 110*X = 10*X + 100*X by ring,exp_add]
  unfold jitter
  have hc := Nat.ceil_lt_add_one (exp_pos (100*X)).le
  have hc0 : (0:ℝ) < 2 * (⌈exp (100*X)⌉₊ : ℝ) := by
    have := Nat.le_ceil (exp (100*X))
    linarith
  rw [inv_mul_eq_div, le_div_iff₀ hc0, one_mul]
  have h11 : 11 ≤ exp (10*X) := by linarith
  have h2 : 11 * exp (100*X) ≤ exp (10*X) * exp (100*X) :=
    mul_le_mul_of_nonneg_right h11 (exp_pos _).le
  linarith

namespace Scene

variable (S : Scene)

theorem period_low : 1 ≤ S.P.period * exp (12*S.X) := by
  rw [show 12*S.X = 10*S.X + 2*S.X by ring, exp_add]
  have h1 := add_one_le_exp (10*S.X)
  have h2 := S.big
  have h3 := S.count
  have h4 := S.P.n_real
  have h5 : 10 * exp (2*S.X) ≤ exp (10*S.X) * exp (2*S.X) :=
    mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
  unfold Palette.period width
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

theorem tax_base (N : ℕ) (hN : (N:ℝ) ≤ S.X^13) :
    2 * N ≤ jitter S.X * S.P.period * exp (136*S.X) := by
  calc
    _ ≤ exp S.X * exp (13*S.X) := by
      have a1 : (N:ℝ) ≤ exp (13*S.X) :=
        hN.trans (power_exp S.big 13 (r:=13) (by norm_num))
      have a2 : 2 ≤ exp S.X := by linarith [add_one_le_exp S.X, S.big]
      exact mul_le_mul a2 a1 (Nat.cast_nonneg _) (exp_pos _).le
    _ ≤ (exp S.X * exp (13*S.X)) * ((jitter S.X * exp (110*S.X)) *
          (S.P.period * exp (12*S.X))) := by
      exact le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le (jitter_low S.big) S.period_low)
    _ = _ := by
      rw [show 136*S.X = (S.X+13*S.X)+(110*S.X+12*S.X) by ring,exp_add,exp_add,exp_add]
      ring

theorem tax (d : Recipe) (hj : d.η = jitter S.X) (hN : (d.N:ℝ) ≤ S.X^13)
    (q : Strip) (hq : q.ℓ ≤ S.P.period) :
    q.ℓ * q.taxLog d ≤ S.P.period * (137*S.X) := by
  have hp := q.pos
  have hw := S.P.period_pos
  have he := exp_pos (136*S.X)
  have hNc := d.casts
  have hη := d.jitter
  have h : q.taxLog d ≤ 136*S.X + log (S.P.period/q.ℓ) := by
    apply exp_le_exp.mp
    rw [exp_add,exp_log (div_pos hw hp), Strip.taxLog,
      exp_log (div_pos (by linarith) (mul_pos hη hp))]
    rw [div_le_iff₀ (mul_pos hη hp)]
    have h := S.tax_base _ hN
    rw [← hj] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  have hl := log_le_sub_one_of_pos (div_pos hw hp)
  have h2 : q.taxLog d ≤ 136*S.X + (S.P.period/q.ℓ - 1) := by linarith
  have h3 : q.ℓ * q.taxLog d ≤ q.ℓ * (136*S.X + (S.P.period/q.ℓ - 1)) :=
    mul_le_mul_of_nonneg_left h2 hp.le
  have h4 : q.ℓ * (136*S.X + (S.P.period/q.ℓ - 1)) = 136*S.X*q.ℓ + S.P.period - q.ℓ := by
    field_simp
    ring
  have hx := S.big
  have h5 : S.X*q.ℓ ≤ S.X*S.P.period := mul_le_mul_of_nonneg_left hq (by linarith)
  have h6 : S.P.period ≤ S.X*S.P.period := le_mul_of_one_le_left hw.le hx
  nlinarith

def target (d : Recipe) := if d.rank then 20 else exp (100*S.X)

theorem target_lb (d : Recipe) : 1 ≤ S.target d := by
  unfold target
  split
  · norm_num
  · exact one_le_exp (by linarith [S.big])

structure Regime (d : Recipe) : Prop where
  hj : d.η = jitter S.X
  rounds : (d.N:ℝ) ≤ S.X^13
  rank : d.rank = true → S.X^12 ≤ d.N ∧ ∀ a, 2*S.X^4 ≤ S.P.c a

namespace Regime
variable {S : Scene} {d : Recipe} (g : Regime S d)
include g

theorem budget_pace : S.X^12 ≤ d.N * S.target d := by
  have hN := d.casts
  unfold target
  split
  next h => linarith [(g.rank h).1]
  · have h1 := power_exp S.big 12 (r:=100) (by norm_num)
    have h2 : 1 * exp (100*S.X) ≤ d.N * exp (100*S.X) :=
      mul_le_mul_of_nonneg_right hN (exp_pos _).le
    linarith

theorem tail (q : Strip) (a : ℝ) (hC : S.P.c a ≤ q.C) :
    q.tail ≤ S.target d / S.X^8 := by
  have hx := S.big
  have hq := q.clip
  have hX8 : 0 < S.X^8 := by positivity
  unfold Strip.tail target
  split
  next he =>
    have hc : 2*S.X^4 ≤ q.C := ((g.rank he).2 a).trans hC
    have hX4 : 1 ≤ S.X^4 := one_le_pow₀ hx
    have h : S.X^8 ≤ (1+q.C)^2 := by
      have h4 : S.X^8 = (S.X^4)^2 := by ring
      rw [h4]
      have h5 : (2*S.X^4)^2 ≤ (1+q.C)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hX8]
    nlinarith
  · refine le_trans (b := 1) ?_ ?_
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    · rw [le_div_iff₀ hX8, one_mul]
      exact power_exp S.big 8 (r:=100) (by norm_num)

theorem fee : d.fee ≤ S.target d ^ 2 / exp (100*S.X) := by
  have hx := S.big
  have he : 1 ≤ exp (100*S.X) := one_le_exp (by linarith)
  unfold Recipe.fee target
  by_cases h : d.rank = true
  · rw [if_pos h, if_pos h, g.hj]
    have j1 := jitter_high S.X
    have j2 := jitter_pos S.X
    have hj1 : jitter S.X ≤ 1 := j1.trans (by rw [div_le_one (exp_pos _)]; exact he)
    calc jitter S.X ^ 2 ≤ jitter S.X := by nlinarith
      _ ≤ 1 / exp (100*S.X) := j1
      _ ≤ 20^2 / exp (100*S.X) := div_le_div_of_nonneg_right (by norm_num) (exp_pos _).le
  · rw [if_neg h, if_neg h, sq, mul_div_assoc, div_self (exp_pos _).ne', mul_one]
    exact he

theorem coeff (q : Strip) (hb : q.b ≤ bank S.X * 2) (a) (hc : S.P.c a ≤ q.C) :
    q.b * (q.b/d.N + q.tail + √d.η) ≤ 10^12 * (S.target d / S.X^4) := by
  have hx := S.big
  have ht := S.target_lb d
  have hX : 0 < S.X := by linarith
  have hX8 : 0 < S.X^8 := by positivity
  have hX4 : 0 < S.X^4 := by positivity
  have hN := d.casts
  have hη : √d.η ≤ S.target d / S.X^8 := by
    rw [g.hj]
    refine le_trans (b := 1/S.X^8) ?_ (div_le_div_of_nonneg_right ht hX8.le)
    rw [sqrt_le_iff]
    refine ⟨by positivity,(jitter_high _).trans ?_⟩
    rw [div_pow,one_pow,←pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (power_exp hx _ (by norm_num))
  have hN' : q.b/d.N ≤ 2 * 10^5 * (S.target d / S.X^8) := by
    have hb' : q.b ≤ 2 * 10^5 * S.X^4 := by unfold bank at hb; linarith
    rw [div_le_iff₀ (by linarith)]
    have e1 : 2 * 10^5 * (S.target d / S.X^8) * d.N = 2 * 10^5 * (d.N * S.target d) / S.X^8 := by
      ring
    rw [e1, le_div_iff₀ hX8]
    have e2 : q.b * S.X^8 ≤ 2 * 10^5 * S.X^4 * S.X^8 :=
      mul_le_mul_of_nonneg_right hb' hX8.le
    have e3 : 2 * 10^5 * S.X^4 * S.X^8 = 2 * 10^5 * S.X^12 := by ring
    linarith [g.budget_pace]
  have htl := g.tail q a hc
  have hT8 : 0 ≤ S.target d / S.X^8 := div_nonneg (by linarith) hX8.le
  have hbq := q.bank_one
  have hsum : q.b/d.N + q.tail + √d.η ≤ 3 * 10^5 * (S.target d / S.X^8) := by linarith
  calc
    _ ≤ (bank S.X * 2) * (3 * 10^5 * (S.target d / S.X^8)) := by
      exact mul_le_mul_of_nonneg_left hsum (by linarith) |>.trans
        (mul_le_mul_of_nonneg_right hb (by positivity))
    _ = 6 * 10^10 * (S.target d / S.X^4) := by
      unfold bank
      field_simp
      ring
    _ ≤ _ := by
      have : 0 ≤ S.target d / S.X^4 := div_nonneg (by linarith) hX4.le
      linarith

theorem unit (q : Strip) (hl : q.ℓ ≤ S.P.period) (hb : q.b ≤ bank S.X * 2)
    (m : ℝ) (hm : q.m ≤ m * 2) (a) (hc : S.P.c a ≤ q.C) :
    q.cost d ≤
      S.P.period * (10^14 * d.N * S.X^9 * m^2 + 2 * 10^12 * (S.target d / S.X^4) * m)
        + S.target d ^ 2 / exp (100*S.X) := by
  rw [Strip.cost,mul_add S.P.period]
  have hp := S.P.period_pos
  have hx := S.big
  have ht := S.target_lb d
  have hq := q.weight
  have bm := q.bank_one
  refine add_le_add ?_ g.fee
  refine add_le_add ?_ ?_
  · suffices h : q.diag d ≤ S.P.period * (10^14 * S.X^9 * m^2) by
      exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)
    have pb := bank_nonneg S.X
    have h0 : 0 ≤ q.b := by linarith
    have h1 : 0 ≤ S.X := by linarith
    have hm0 : 0 ≤ m := by linarith
    calc
      _ = (q.b*q.m)^2 * (q.ℓ * q.taxLog d) := by rw [Strip.diag]; ring
      _ ≤ (q.b*q.m)^2 * (S.P.period * (137*S.X)) := by
        exact mul_le_mul_of_nonneg_left (S.tax d g.hj g.rounds q hl) (sq_nonneg _)
      _ ≤ ((bank S.X * 2)*(m*2))^2 * (S.P.period * (137*S.X)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul hb hm hq.le (by positivity)) 2
      _ = 2192 * 10^10 * (S.P.period * (S.X^9*m^2)) := by unfold bank; ring
      _ ≤ _ := by
        have : 0 ≤ S.P.period * (S.X^9*m^2) := by positivity
        nlinarith
  · rw [Strip.lin,mul_assoc (q.ℓ*q.m)]
    have hc0 := g.coeff q hb a hc
    have hX4 : 0 ≤ S.target d / S.X^4 := div_nonneg (by linarith) (by positivity)
    calc
      _ ≤ (q.ℓ*q.m) * (10^12 * (S.target d / S.X^4)) :=
          mul_le_mul_of_nonneg_left hc0 (mul_pos q.pos hq).le
      _ ≤ (S.P.period*(m*2)) * (10^12 * (S.target d / S.X^4)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hl hm hq.le hp.le) (by positivity)
      _ = _ := by ring

theorem cell (C : Cell) (t m) (hm : C.m ≤ m) :
    ∑ u, (C.strip S t u).cost d ≤
      (10^14 * d.N * S.X^9 * m^2 + 2 * 10^12 * (S.target d / S.X^4) * m)
        + exp (3*S.X) * (S.target d ^ 2 / exp (100*S.X)) := by
  refine (Finset.sum_le_sum (fun u _ => g.unit (C.strip S t u)
    (C.strip_short ..) (C.strip_bank ..) m (le_trans (C.strip_amp ..) (by linarith))
    C.a.2 (C.strip_C ..))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_add]
  have hn : Fintype.card (C.Tiles S) ≤ S.P.n + 1 := Tile.card
  have hn' : (Fintype.card (C.Tiles S) : ℝ) ≤ S.P.n + 1 := by exact_mod_cast hn
  have hx := S.big
  apply add_le_add
  · rw [← mul_assoc]
    have hm' : 0 ≤ m := by linarith [C.pos]
    have ht : 0 ≤ S.target d := by linarith [S.target_lb d]
    have hx' : 0 ≤ S.X := by linarith
    have hnn : 0 ≤ 10^14 * (d.N:ℝ) * S.X^9 * m^2 + 2 * 10^12 * (S.target d / S.X^4) * m := by
      refine add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (pow_nonneg hx' 9)) (sq_nonneg m))
        (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg ht (pow_nonneg hx' 4))) hm')
    refine mul_le_of_le_one_left hnn ?_
    have hper := S.P.period_pos
    have h1 := mul_le_mul_of_nonneg_right hn' hper.le
    have h2 := Tile.nper S.P
    have h3 := S.P.period_le
    have hw : width = 1/10 := rfl
    nlinarith
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show 3*S.X = S.X + 2*S.X by ring,exp_add]
    have h1 := add_one_le_exp S.X
    have h2 := S.count
    have h3 : 1 ≤ exp (2*S.X) := one_le_exp (by linarith)
    have h4 : 2 * exp (2*S.X) ≤ exp S.X * exp (2*S.X) :=
      mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    linarith

end Regime
end Scene

namespace Picture

variable {I : Type} [Fintype I] {A : Set Nat.Primes} (P : Picture I A)

theorem fee_count (hu : P.U ≤ P.S.X ^ 27) :
    Fintype.card I * (exp (3*P.S.X) * (P.M ^ 2 / exp (100*P.S.X))) ≤ P.M ^ 2 / P.S.X^4 := by
  have hx := P.S.big
  have hn : (Fintype.card I : ℝ) ≤ exp (28*P.S.X) := by
    rw [show 28*P.S.X = 27*P.S.X + P.S.X by ring,exp_add]
    have h1 := P.count
    have h2 := power_exp hx 27 (r:=27) (by norm_num)
    have h3 := add_one_le_exp P.S.X
    have h4 := one_le_pow₀ (n:=27) hx
    have h5 : max P.U 0 ≤ P.S.X^27 := max_le hu (by linarith)
    have h6 : 1 ≤ exp (27*P.S.X) := one_le_exp (by linarith)
    have h7 : 2 * exp (27*P.S.X) ≤ exp (27*P.S.X) * exp P.S.X := by
      have := mul_le_mul_of_nonneg_left (show 2 ≤ exp P.S.X by linarith) (exp_pos (27*P.S.X)).le
      linarith
    linarith
  have he : (Fintype.card I * exp (3*P.S.X)) * P.S.X^4 ≤ exp (100*P.S.X) := by
    rw [show 100*P.S.X = (28*P.S.X+3*P.S.X) + 69*P.S.X by ring,exp_add,exp_add]
    have hX4 := power_exp hx 4 (r:=69) (by norm_num)
    have hc : 0 ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right hn (exp_pos (3*P.S.X)).le
    exact mul_le_mul this hX4 (by positivity) (by positivity)
  rw [← mul_assoc]
  have hE := exp_pos (100*P.S.X)
  have hX0 : 0 < P.S.X := by linarith
  have hX4 : 0 < P.S.X^4 := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ hE hX4]
  nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg P.M)]

def reserve : ℝ := P.d.N * P.S.X^9 * P.Q + P.M^2 / P.S.X^4

theorem reserve_nonneg1 : 0 ≤ (P.d.N:ℝ) * P.S.X^9 * P.Q := by
  have hx := P.S.big
  have := P.Q_nonneg
  have : 0 ≤ P.S.X^9 := pow_nonneg (by linarith) 9
  positivity

theorem reserve_nonneg2 : 0 ≤ P.M^2 / P.S.X^4 := by positivity

theorem reserve_terms :
    0 ≤ P.reserve ∧ P.d.N * P.S.X^9 * P.Q ≤ P.reserve ∧
      P.M^2 / P.S.X^4 ≤ P.reserve := by
  have h1 := P.reserve_nonneg1
  have h2 := P.reserve_nonneg2
  unfold reserve
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem cost_le (g : P.S.Regime P.d) (hu : P.U ≤ P.S.X ^ 27)
    (hm : P.M = P.S.target P.d) :
    P.plan.cost ≤ 10^15 * P.reserve := by
  change ∑ j, (P.plan.slot j).cost P.d ≤ _
  rw [P.sum_slot (fun q => q.cost P.d)]
  have he (C : Cell) : (C.echo P.e).m ≤ C.m :=
    mul_le_of_le_one_right C.pos.le
      (exp_le_one_iff.mpr (by linarith [P.e.large,logp_pos P.e.p]))
  refine (Finset.sum_le_sum fun i _ => add_le_add
    (g.cell (P.C i) P.t (P.C i).m le_rfl) (g.cell ((P.C i).echo P.e) P.t (P.C i).m (he _))).trans ?_
  rw [← hm]
  have hf := P.fee_count hu
  have h1 := P.reserve_nonneg1
  have h2 := P.reserve_nonneg2
  calc _ = 2*(10^14*P.d.N*P.S.X^9*P.Q) + 4*10^12*(P.M/P.S.X^4*P.M)
        + 2*(Fintype.card I * (exp (3*P.S.X) * (P.M^2/exp (100*P.S.X)))) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Picture.Q, Picture.M]
        ring
    _ ≤ _ := by
      have hM : P.M/P.S.X^4*P.M = P.M^2/P.S.X^4 := by ring
      rw [hM]
      unfold reserve
      nlinarith

end Picture
end OAI.NumberTheory.RankCircuits.Assembly
