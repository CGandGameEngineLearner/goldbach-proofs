import Mathlib
import Conjectures.Bsd.UpperSsBudgetShort.Residual

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
SPDX-License-Identifier: Apache-2.0
Assembly/Cost and Assembly/Account, with ordinary tactics.
-/

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology
open Conjectures.Bsd.SeedTests.Window MeasureTheory

theorem power_exp {X : ℝ} (hx : 1 ≤ X) (n : ℕ) {r : ℝ} (hn : n ≤ r) :
    X^n ≤ exp (r*X) := by
  have hx0 : 0 ≤ X := by linarith
  calc
    _ ≤ exp X ^ n := by
      apply pow_le_pow_left₀ hx0
      linarith [add_one_le_exp X]
    _ ≤ _ := by
      rw [← exp_nat_mul]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn hx0)

theorem jitter_high (X : ℝ) : jitter X ≤ 1 / exp (100*X) := by
  have he := exp_pos (100*X)
  have hc : exp (100*X) ≤ (⌈exp (100*X)⌉₊ : ℝ) := Nat.le_ceil _
  unfold jitter
  rw [one_div]
  apply inv_anti₀ he
  linarith

theorem jitter_low {X : ℝ} (hx : 1 ≤ X) : 1 ≤ jitter X * exp (110*X) := by
  have h : 1 ≤ exp (100*X) := one_le_exp (by linarith)
  have e := add_one_le_exp (10*X)
  rw [show 110*X = 10*X + 100*X by ring,exp_add]
  unfold jitter
  have hc : (⌈exp (100*X)⌉₊ : ℝ) < exp (100*X) + 1 := Nat.ceil_lt_add_one (by linarith)
  have hc0 : exp (100*X) ≤ (⌈exp (100*X)⌉₊ : ℝ) := Nat.le_ceil _
  have hpos : (0:ℝ) < 2 * ⌈exp (100*X)⌉₊ := by linarith
  have h11 : 11 ≤ exp (10*X) := by linarith
  have k := mul_le_mul_of_nonneg_right h11 (by linarith : (0:ℝ) ≤ exp (100*X))
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  linarith

namespace Scene

variable (S : Scene)

theorem period_low : 1 ≤ S.P.period * exp (12*S.X) := by
  rw [show 12*S.X = 10*S.X + 2*S.X by ring, exp_add]
  have hn := S.P.n_real
  have hc : (S.P.n : ℝ) ≤ exp (2*S.X) := S.count
  have hp : 1/10 ≤ S.P.period * exp (2*S.X) := by
    unfold Palette.period width
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  have h10 : 10 ≤ exp (10*S.X) := by linarith [add_one_le_exp (10*S.X), S.big]
  have := mul_le_mul h10 hp (by norm_num) (by linarith)
  linarith

theorem tax_base (N : ℕ) (hN : N ≤ S.X^13) :
    2 * N ≤ jitter S.X * S.P.period * exp (136*S.X) := by
  calc
    _ ≤ exp S.X * exp (13*S.X) := by
      have p := power_exp S.big 13 (r:=13) (by norm_num)
      have e1 : 2 ≤ exp S.X := by linarith [add_one_le_exp S.X, S.big]
      have := mul_le_mul_of_nonneg_right e1 (exp_pos (13*S.X)).le
      linarith
    _ ≤ (exp S.X * exp (13*S.X)) * ((jitter S.X * exp (110*S.X)) *
          (S.P.period * exp (12*S.X))) := by
      exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (jitter_low S.big) S.period_low)
    _ = _ := by
      rw [show 136*S.X = (S.X+13*S.X)+(110*S.X+12*S.X) by ring,exp_add,exp_add,exp_add]
      ring

theorem tax (d : Recipe) (hj : d.η = jitter S.X) (hN : d.N ≤ S.X^13)
    (q : Strip) (hq : q.ℓ ≤ S.P.period) :
    q.ℓ * q.taxLog d ≤ S.P.period * (137*S.X) := by
  have hp := q.pos
  have hw := S.P.period_pos
  have he := exp_pos (136*S.X)
  have h : q.taxLog d ≤ 136*S.X + log (S.P.period/q.ℓ) := by
    apply exp_le_exp.mp
    rw [exp_add,exp_log (div_pos hw hp), Strip.taxLog,
      exp_log (div_pos (by linarith [d.casts]) (mul_pos d.jitter hp))]
    rw [div_le_iff₀ (mul_pos d.jitter hp)]
    have h := S.tax_base _ hN
    rw [← hj] at h
    refine h.trans (le_of_eq ?_)
    first
    | (field_simp; done)
    | (field_simp; ring)
  have hl := log_le_sub_one_of_pos (show 0 < S.P.period/q.ℓ from div_pos hw hp)
  have h3 : q.ℓ * (S.P.period / q.ℓ) = S.P.period := by field_simp
  have h2 : q.ℓ * q.taxLog d ≤ 136*S.X*q.ℓ + S.P.period - q.ℓ := by
    have := mul_le_mul_of_nonneg_left (show q.taxLog d ≤ 136*S.X + (S.P.period/q.ℓ - 1) by linarith) hp.le
    rw [mul_add, mul_sub, h3, mul_one] at this
    linarith
  have hx := S.big
  nlinarith [mul_le_mul_of_nonneg_left hq (show (0:ℝ) ≤ 136*S.X by linarith),
    mul_le_mul_of_nonneg_left S.big hw.le]

def target (d : Recipe) := if d.rank then 20 else exp (100*S.X)

theorem target_lb (d : Recipe) : 1 ≤ S.target d := by
  unfold target
  split
  · norm_num
  · exact one_le_exp (by linarith [S.big])

structure Regime (d : Recipe) : Prop where
  hj : d.η = jitter S.X
  rounds : d.N ≤ S.X^13
  rank : d.rank = true → S.X^12 ≤ d.N ∧ ∀ a, 2*S.X^4 ≤ S.P.c a

namespace Regime
variable {S : Scene} {d : Recipe} (g : Regime S d)
include g

theorem budget_pace : S.X^12 ≤ d.N * S.target d := by
  unfold target
  split
  next h => linarith [(g.rank h).1]
  · have := mul_le_mul_of_nonneg_right d.casts (exp_pos (100*S.X)).le
    linarith [power_exp S.big 12 (r:=100) (by norm_num)]

theorem tail (q : Strip) (a : ℝ) (hC : S.P.c a ≤ q.C) :
    q.tail ≤ S.target d / S.X^8 := by
  have hx := S.big
  have hq := q.clip
  have hx0 : 0 < S.X := by linarith
  have hx8 : 0 < S.X^8 := by positivity
  unfold Strip.tail target
  split
  next he =>
    have h : S.X^8 ≤ (1+q.C)^2 := by
      have h4 := (g.rank he).2 a
      have h5 : 2*S.X^4 ≤ 1 + q.C := by linarith
      have h6 := mul_le_mul h5 h5 (by positivity) (by linarith)
      nlinarith [pow_two_nonneg (S.X^4)]
    calc ((1+q.C)^2)⁻¹ ≤ (S.X^8)⁻¹ := inv_anti₀ hx8 h
      _ ≤ 20 / S.X^8 := by
        rw [div_eq_mul_inv]
        have := inv_pos.mpr hx8
        linarith
  · refine le_trans (b := 1) ?_ ?_
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    · rw [le_div_iff₀ hx8, one_mul]
      exact power_exp S.big 8 (r:=100) (by norm_num)

theorem fee : d.fee ≤ S.target d ^ 2 / exp (100*S.X) := by
  have hx := S.big
  have he : 1 ≤ exp (100*S.X) := one_le_exp (by linarith)
  have hE := exp_pos (100*S.X)
  unfold Recipe.fee target
  split
  · rw [g.hj]
    have j1 := jitter_high S.X
    have j0 := jitter_pos S.X
    have : jitter S.X ≤ 1 := j1.trans (by rw [div_le_one hE]; exact he)
    calc jitter S.X ^2 ≤ jitter S.X := by nlinarith
      _ ≤ 1 / exp (100*S.X) := j1
      _ ≤ 20^2 / exp (100*S.X) := by
        rw [div_le_div_iff₀ hE hE]
        nlinarith
  · rw [le_div_iff₀ hE]
    nlinarith

theorem coeff (q : Strip) (hb : q.b ≤ bank S.X * 2) (a) (hc : S.P.c a ≤ q.C) :
    q.b * (q.b/d.N + q.tail + √d.η) ≤ 10^12 * (S.target d / S.X^4) := by
  have hx := S.big
  have hx0 : 0 < S.X := by linarith
  have hx8 : 0 < S.X^8 := by positivity
  have hx4 : 0 < S.X^4 := by positivity
  have ht := S.target_lb d
  have ht8 : 0 ≤ S.target d / S.X^8 := div_nonneg (by linarith) hx8.le
  have ht4 : 0 ≤ S.target d / S.X^4 := div_nonneg (by linarith) hx4.le
  have hη : √d.η ≤ S.target d / S.X^8 := by
    rw [g.hj]
    refine le_trans (b := 1/S.X^8) ?_ ?_
    · have hj := jitter_high S.X
      have h16 : S.X^(8*2) ≤ exp (100*S.X) := power_exp hx _ (by norm_num)
      have hsq : jitter S.X ≤ (1/S.X^8)^2 := by
        rw [div_pow, one_pow, ← pow_mul]
        exact hj.trans (one_div_le_one_div_of_le (by positivity) h16)
      calc √(jitter S.X) ≤ √((1/S.X^8)^2) := Real.sqrt_le_sqrt hsq
        _ = 1/S.X^8 := Real.sqrt_sq (by positivity)
    · rw [div_le_div_iff₀ hx8 hx8]
      nlinarith
  have hN : q.b/d.N ≤ 2 * 10^5 * (S.target d / S.X^8) := by
    have hb' : q.b ≤ 2 * 10^5 * S.X^4 := by unfold bank at hb; linarith
    have hNpos : (0:ℝ) < d.N := by linarith [d.casts]
    rw [div_le_iff₀ hNpos]
    have hbp := g.budget_pace
    have : S.X^4 ≤ S.target d / S.X^8 * d.N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hx8]
      nlinarith
    nlinarith
  have hT := g.tail q a hc
  calc
    _ ≤ (bank S.X * 2) * (3 * 10^5 * (S.target d / S.X^8)) := by
      have k1 : q.b/d.N + q.tail + √d.η ≤ 3 * 10^5 * (S.target d / S.X^8) := by linarith
      exact mul_le_mul_of_nonneg_left k1 (by linarith [q.bank_one]) |>.trans
        (mul_le_mul_of_nonneg_right hb (by linarith))
    _ = 6*10^10 * (S.target d / S.X^4) := by
      unfold bank
      first
      | (field_simp; done)
      | (field_simp; ring)
    _ ≤ _ := by linarith

theorem unit (q : Strip) (hl : q.ℓ ≤ S.P.period) (hb : q.b ≤ bank S.X * 2)
    (m : ℝ) (hm : q.m ≤ m * 2) (a) (hc : S.P.c a ≤ q.C) :
    q.cost d ≤
      S.P.period * (10^14 * d.N * S.X^9 * m^2 + 2 * 10^12 * (S.target d / S.X^4) * m)
        + S.target d ^ 2 / exp (100*S.X) := by
  rw [Strip.cost,mul_add S.P.period]
  have hp := S.P.period_pos
  have hx := S.big
  have hx0 : 0 ≤ S.X := by linarith
  have hx4 : 0 < S.X^4 := by positivity
  have ht := S.target_lb d
  have hq := q.weight
  have bm := q.bank_one
  refine add_le_add ?_ g.fee
  refine add_le_add ?_ ?_
  · have hd : q.diag d ≤ S.P.period * (10^14 * S.X^9 * m^2) := by
      calc
        _ = (q.b*q.m)^2 * (q.ℓ * q.taxLog d) := by rw [Strip.diag]; ring
        _ ≤ (q.b*q.m)^2 * (S.P.period * (137*S.X)) := by
          exact mul_le_mul_of_nonneg_left (S.tax d g.hj g.rounds q hl) (sq_nonneg _)
        _ ≤ ((bank S.X * 2)*(m*2))^2 * (S.P.period * (137*S.X)) := by
          have pb := bank_nonneg S.X
          have h : 0 ≤ q.b := by linarith
          have hbm : q.b*q.m ≤ (bank S.X * 2)*(m*2) := mul_le_mul hb hm hq.le (by linarith)
          have hbm0 : 0 ≤ q.b*q.m := mul_nonneg h hq.le
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_left₀ hbm0 hbm 2
        _ ≤ _ := by
          unfold bank
          have : 0 ≤ S.P.period * (S.X^9*m^2) := by positivity
          nlinarith [this]
    have hN : (0:ℝ) ≤ d.N := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hd hN]
  · rw [Strip.lin,mul_assoc (q.ℓ*q.m)]
    calc
      _ ≤ (q.ℓ*q.m) * (10^12 * (S.target d / S.X^4)) :=
          mul_le_mul_of_nonneg_left (g.coeff q hb a hc) (mul_nonneg q.pos.le hq.le)
      _ ≤ (S.P.period*(m*2)) * (10^12 * (S.target d / S.X^4)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hl hm hq.le hp.le)
            (mul_nonneg (by norm_num) (div_nonneg (by linarith) hx4.le))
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
  refine add_le_add ?_ ?_
  · rw [← mul_assoc]
    have hm' : 0 ≤ m := by linarith [C.pos]
    have ht : 0 ≤ S.target d := by linarith [S.target_lb d]
    have hx' : 0 < S.X := by linarith
    have hnp := Tile.nper S.P
    have hpl := S.P.period_le
    have hpp := S.P.period_pos
    have hw : (width:ℝ) = 1/10 := rfl
    have k := mul_le_mul_of_nonneg_right hn' hpp.le
    exact mul_le_of_le_one_left (by positivity) (by nlinarith)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show 3*S.X = S.X + 2*S.X by ring,exp_add]
    have h1 : (S.P.n : ℝ) ≤ exp (2*S.X) := S.count
    have h2 : 2 ≤ exp S.X := by linarith [add_one_le_exp S.X]
    have h3 : 1 ≤ exp (2*S.X) := one_le_exp (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ exp (2*S.X))]

end Regime
end Scene

namespace Picture

variable {I : Type} [Fintype I] {A : Set Nat.Primes} (P : Picture I A)

theorem fee_count (hu : P.U ≤ P.S.X ^ 27) :
    Fintype.card I * (exp (3*P.S.X) * (P.M ^ 2 / exp (100*P.S.X))) ≤ P.M ^ 2 / P.S.X^4 := by
  have hx := P.S.big
  have hn : (Fintype.card I : ℝ) ≤ exp (28*P.S.X) := by
    rw [show 28*P.S.X = 27*P.S.X + P.S.X by ring,exp_add]
    have c := P.count
    have p27 := power_exp hx 27 (r:=27) (by norm_num)
    have e1 : 2 ≤ exp P.S.X := by linarith [add_one_le_exp P.S.X]
    have e27 : 1 ≤ exp (27*P.S.X) := one_le_exp (by linarith)
    have hm : max P.U 0 ≤ exp (27*P.S.X) := max_le (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right e1 (by linarith : (0:ℝ) ≤ exp (27*P.S.X))]
  have he : (Fintype.card I * exp (3*P.S.X)) * P.S.X^4 ≤ exp (100*P.S.X) := by
    rw [show 100*P.S.X = (28*P.S.X+3*P.S.X) + 69*P.S.X by ring,exp_add,exp_add]
    have h69 : P.S.X^4 ≤ exp (69*P.S.X) := power_exp hx _ (by norm_num)
    have k1 := mul_le_mul_of_nonneg_right hn (exp_pos (3*P.S.X)).le
    exact mul_le_mul k1 h69 (by positivity) (by positivity)
  rw [← mul_assoc]
  have hE := exp_pos (100*P.S.X)
  have hX4 : 0 < P.S.X^4 := pow_pos (by linarith) 4
  rw [mul_div_assoc', div_le_div_iff₀ hE hX4]
  nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg P.M)]

def reserve : ℝ := P.d.N * P.S.X^9 * P.Q + P.M^2 / P.S.X^4

theorem reserve_terms :
    0 ≤ P.reserve ∧ P.d.N * P.S.X^9 * P.Q ≤ P.reserve ∧
      P.M^2 / P.S.X^4 ≤ P.reserve := by
  unfold reserve
  have hx0 : 0 ≤ P.S.X := by linarith [P.S.big]
  have hq := P.Q_nonneg
  have a : 0 ≤ (P.d.N:ℝ) * P.S.X^9 * P.Q := by positivity
  have b : 0 ≤ P.M^2 / P.S.X^4 := by positivity
  refine ⟨by linarith, by linarith, by linarith⟩

theorem sum_quad (a c K : ℝ) :
    ∑ i : I, 2*(a*(P.C i).m^2 + c*(P.C i).m + K) =
      2*a*P.Q + 2*c*P.M + 2*(Fintype.card I)*K := by
  have : ∀ i : I, 2*(a*(P.C i).m^2 + c*(P.C i).m + K) =
      (2*a)*(P.C i).m^2 + (2*c)*(P.C i).m + 2*K := fun i => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Q, M]
  ring

theorem cost_le (g : P.S.Regime P.d) (hu : P.U ≤ P.S.X ^ 27)
    (hm : P.M = P.S.target P.d) :
    P.plan.cost ≤ 10^15 * P.reserve := by
  change ∑ j, (P.plan.slot j).cost P.d ≤ _
  rw [P.sum_slot (fun q => q.cost P.d)]
  have he (C : Cell) : (C.echo P.e).m ≤ C.m :=
    mul_le_of_le_one_right C.pos.le (exp_le_one_iff.mpr (by linarith [P.e.large,logp_pos P.e.p]))
  refine (Finset.sum_le_sum fun i _ => add_le_add
    (g.cell _ _ _ le_rfl) (g.cell _ _ _ (he _))).trans ?_
  rw [← hm]
  calc _ = ∑ i : I, 2*((10^14 * P.d.N * P.S.X^9)*(P.C i).m^2 + (2*10^12*(P.M/P.S.X^4))*(P.C i).m
        + exp (3*P.S.X) * (P.M^2/exp (100*P.S.X))) := Finset.sum_congr rfl fun i _ => by ring
    _ = _ := P.sum_quad _ _ _
    _ ≤ _ := by
      have hf := P.fee_count hu
      have hx0 : 0 ≤ P.S.X := by linarith [P.S.big]
      have hq := P.Q_nonneg
      have hA : 0 ≤ (P.d.N:ℝ) * P.S.X^9 * P.Q := by positivity
      have hB : 0 ≤ P.M^2 / P.S.X^4 := by positivity
      have e : P.M / P.S.X^4 * P.M = P.M^2 / P.S.X^4 := by ring
      unfold reserve
      linarith

end Picture

def Return.Accurate (e : Return) (d : Recipe) (θ : Nat.Primes → ℝ) (X U : ℝ) : Prop :=
  exp (-e.gap) ≤ 2 / exp (U/2+12*X) ∧ e.error d θ ≤ 2 / exp (U/2+12*X)

theorem Return.error_nonneg (e : Return) (d : Recipe) (θ) : 0 ≤ e.error d θ := by
  unfold Return.error
  have : 0 ≤ (1-e.ζ)/2 := by rcases e.sign with h|h <;> rw [h] <;> norm_num
  exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg this d.jitter.le)

structure Scenario {r} (G : Gear r) (K : ℝ) (S : Scene) (d : Recipe) (U D c : ℝ) : Prop where
  regime : S.Regime d
  length : U ≤ S.X^27
  diagonal : d.N * S.X^10 ≤ D
  target_nonneg : 0 ≤ c
  rank : d.rank = true → G.charge - 4*G.g ≤ -2*c
  test : d.rank = false → c = 0
  large : 10^20 * (K + G.charge + G.g) ≤ S.X

namespace Picture

variable {I : Type} [Fintype I] {A : Set Nat.Primes} (P : Picture I A)
variable {θ : Nat.Primes → ℝ} {r : ℝ} {G : Gear r} {K D c : ℝ}

theorem area_pay {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2 / exp (P.U/2+12*P.S.X)) :
    a * P.area ≤ 2*10^10 * P.reserve := by
  have hx := P.S.big
  have hx' : 0 < P.S.X := by linarith
  calc
    _ ≤ (2 / exp (P.U/2+12*P.S.X)) *
          (bank P.S.X ^2 * exp (P.U/2) * P.M^2) :=
        mul_le_mul_of_nonneg_left P.area_le ha |>.trans
          (mul_le_mul_of_nonneg_right hb (by positivity))
    _ = 2*10^10 * (P.S.X^8 * P.M^2 / exp (12*P.S.X)) := by
      unfold bank
      rw [exp_add]
      first
      | (field_simp; done)
      | (field_simp; ring)
    _ ≤ 2*10^10 * (P.M^2/P.S.X^4) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [div_le_div_iff₀ (exp_pos _) (pow_pos hx' 4)]
      have p := power_exp hx 12 (r:=12) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left p (sq_nonneg P.M)]
    _ ≤ _ := by linarith [P.reserve_terms.2.2]

theorem stake_pay : P.stake ≤ 10^10 * P.reserve := by
  have h : bank P.S.X ^2 ≤ 10^10 * (P.d.N * P.S.X^9) := by
    unfold bank
    have hn := P.d.casts
    have hx := P.S.big
    have h8 : P.S.X^8 ≤ P.S.X^9 := pow_le_pow_right₀ hx (by norm_num)
    have h9 : 0 ≤ P.S.X^9 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hn h9]
  nlinarith [P.stake_le, P.reserve_terms.2.1, mul_le_mul_of_nonneg_right h P.Q_nonneg]

theorem round_small (g : P.S.Regime P.d)
    (hm : P.M = P.S.target P.d) :
    1 / P.d.N ≤ P.reserve := by
  have h : P.S.X^4 ≤ P.d.N * P.M^2 := by
    refine (pow_le_pow_right₀ P.S.big (show 4 ≤ 12 by decide)).trans (g.budget_pace.trans ?_)
    rw [← hm]
    have hM1 : 1 ≤ P.M := by rw [hm]; exact P.S.target_lb P.d
    have : P.M ≤ P.M^2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  refine le_trans ?_ P.reserve_terms.2.2
  have hN : (0:ℝ) < P.d.N := by linarith [P.d.casts]
  have hX : 0 < P.S.X^4 := pow_pos (by linarith [P.S.big]) 4
  rw [div_le_div_iff₀ hN hX]
  linarith

theorem core (hr : 0 < r) (s : Scenario G K P.S P.d P.U D c)
    (hm : P.M = P.S.target P.d) :
    G.charge * (1 + 30 / P.d.N) - P.plan.debit G + width^2 * c * P.M^2 / 2 ≤
      (31*G.charge + 4*G.g) * P.reserve := by
  have hg := G.hg
  have hch := G.charge_nonneg hr
  have he := P.round_small s.regime hm
  have hn := P.d.casts
  rw [Layout.debit, show P.plan.d = P.d by rfl]
  cases hx : P.d.rank
  · simp only [Bool.false_eq_true, ↓reduceIte, s.test hx]
    have h : (P.d.N : ℝ) = 1 := by exact_mod_cast P.d.test hx
    rw [h] at he ⊢
    have h1 : 1 ≤ P.reserve := by simpa using he
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 31*G.charge + 4*G.g)]
  · rw [if_pos rfl]
    have ht : P.M = 20 := by simp [hm,Scene.target,hx]
    have hmass : 2 ≤ P.plan.mass := by
      rw [P.mass,ht]
      have hw : (width:ℝ) = 1/10 := rfl
      rw [hw]
      nlinarith [exp_pos (-P.e.gap/2)]
    rw [ht]
    have hN : 0 < (P.d.N:ℝ) := by linarith
    have hu0 : 0 ≤ 1/(P.d.N:ℝ) := by positivity
    have hu1 : 1/(P.d.N:ℝ) ≤ 1 := by rw [div_le_one hN]; exact hn
    have hsr := s.rank hx
    have e1 : (30:ℝ)/P.d.N = 30*(1/P.d.N) := by ring
    have e2 : (2:ℝ)/P.d.N = 2*(1/P.d.N) := by ring
    rw [e1, e2]
    have hw : (width:ℝ) = 1/10 := rfl
    rw [hw]
    have k1 : (2 - 2*(1/(P.d.N:ℝ)))*G.g*2 ≤ (2 - 2*(1/(P.d.N:ℝ)))*G.g*P.plan.mass :=
      mul_le_mul_of_nonneg_left hmass (mul_nonneg (by linarith) hg.le)
    have k2 : (30*G.charge + 4*G.g)*(1/(P.d.N:ℝ)) ≤ (30*G.charge + 4*G.g)*P.reserve :=
      mul_le_mul_of_nonneg_left he (by linarith)
    have k3 : 0 ≤ G.charge * P.reserve := mul_nonneg hch (le_trans hu0 he)
    linarith [k1, k2, k3]

open Classical

variable {R : Tracks A θ} {χ : Color}

theorem account_raw (hr : 0 < r) (s : Scenario G K P.S P.d P.U D c)
    (hm : P.M = P.S.target P.d) (ha : P.e.Accurate P.d θ P.S.X P.U)
    (hk : 1 ≤ K) (b : P.plan.Bound G R χ K) :
    (∑ i, ∑ j, if i=j then 0 else P.pair R χ i j) + width^2 * c * P.M^2 ≤
      P.S.X/100 * P.reserve := by
  have hr₀ := P.reserve_terms.1
  have zb := P.z_bound
  have snn := P.stake_nonneg
  have ann := P.area_nonneg
  have hs : (2+P.z) * P.stake ≤ 3*10^10 * P.reserve := by
    nlinarith [P.stake_pay, mul_le_mul_of_nonneg_right zb.2 snn]
  have hz : P.z * P.area ≤ 2*10^10 * P.reserve := P.area_pay zb.1 ha.1
  have loss : P.e.error P.d θ * P.plan.cover ≤ 8*10^10 * P.reserve := by
    rw [P.cover]
    have ea := P.area_pay (P.e.error_nonneg P.d θ) ha.2
    have enn := P.e.error_nonneg P.d θ
    linarith [mul_le_mul_of_nonneg_left zb.2 (mul_nonneg enn ann)]
  have hcost : P.plan.cost + P.plan.ret.error P.plan.d θ * P.plan.cover ≤
      (10^15+8*10^10) * P.reserve := by
    rw [show P.plan.ret = P.e by rfl, show P.plan.d = P.d by rfl]
    linarith [P.cost_le s.regime s.length hm]
  have hb : P.plan.reward R χ - P.plan.cover + width^2 * c * P.M^2 / 2 ≤
      (31*G.charge + 4*G.g) * P.reserve + K * ((10^15 + 8*10^10)*P.reserve) := by
    unfold Layout.Bound at b
    have h := P.core hr s hm
    rw [show P.d = P.plan.d by rfl] at h
    have k := mul_le_mul_of_nonneg_left hcost (by linarith : (0:ℝ) ≤ K)
    linarith
  have r1 := mul_le_mul_of_nonneg_right s.large hr₀
  have r2 := mul_le_mul_of_nonneg_right hk hr₀
  have r3 := mul_nonneg (G.charge_nonneg hr) hr₀
  have r4 := mul_nonneg G.hg.le hr₀
  have res := P.residual R χ
  linarith [hb, hs, hz, r1, r2, r3, r4, res]

theorem spend (s : Scenario G K P.S P.d P.U D c) :
    P.S.X/100 * P.reserve - (width^2*c - P.S.X⁻¹/4) * P.Q - P.S.X⁻¹/4 * P.M^2 ≤ D * P.Q := by
  have hx := P.S.big
  have hq := P.Q_nonneg
  have hx' : 0 < P.S.X := by linarith
  have h₁ : P.S.X/100 * (P.M^2/P.S.X^4) ≤ P.S.X⁻¹/4 * P.M^2 := by
    have q1 : P.S.X⁻¹/4*P.M^2 = P.M^2/(4*P.S.X) := by
      first
      | (field_simp; done)
      | (field_simp; ring)
    have q2 : P.S.X/100*(P.M^2/P.S.X^4) = P.M^2/(100*P.S.X^3) := by
      first
      | (field_simp; done)
      | (field_simp; ring)
    rw [q1, q2]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : P.S.X ≤ P.S.X^3 := by
      nlinarith [one_le_pow₀ (n:=2) hx, mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) hx) hx'.le]
    nlinarith [mul_le_mul_of_nonneg_left (show 4*P.S.X ≤ 100*P.S.X^3 by linarith) (sq_nonneg P.M)]
  have hc : P.d.N * P.S.X^10/100 - (width^2*c-P.S.X⁻¹/4) ≤ D := by
    have a := one_le_mul_of_one_le_of_one_le P.d.casts (one_le_pow₀ (n:=10) hx)
    have b := inv_le_one_of_one_le₀ hx
    have := s.diagonal
    have := s.target_nonneg
    have : 0 ≤ width^2 * c := by positivity
    have : 0 ≤ P.S.X⁻¹ := by positivity
    linarith
  unfold reserve
  linarith [mul_le_mul_of_nonneg_right hc hq]

theorem account (hr : 0 < r) (s : Scenario G K P.S P.d P.U D c)
    (hm : P.M = P.S.target P.d) (ha : P.e.Accurate P.d θ P.S.X P.U)
    (hk : 1 ≤ K) (b : Budget G R χ K) (color : P.d.rank = true → χ = clear) :
    (∑ i, ∑ j, if i=j then 0 else P.pair R χ i j +
        (P.C i).m * (P.C j).m * (width^2*c - P.S.X⁻¹/4))
    ≤ D * P.Q := by
  have e (i j : I) :
      (if i=j then 0 else P.pair R χ i j + (P.C i).m * (P.C j).m * (width^2*c - P.S.X⁻¹/4)) =
        (if i=j then 0 else P.pair R χ i j) + (P.C i).m*(P.C j).m*(width^2*c - P.S.X⁻¹/4) -
          (if i=j then (P.C i).m^2*(width^2*c - P.S.X⁻¹/4) else 0) := by
    by_cases h : i = j
    · subst h; rw [if_pos rfl, if_pos rfl, if_pos rfl]; ring
    · simp only [if_neg h]; ring
  have s1 : ∑ i, ∑ j, (P.C i).m*(P.C j).m*(width^2*c - P.S.X⁻¹/4) =
      P.M^2 * (width^2*c - P.S.X⁻¹/4) := by
    have hM2 : P.M^2 = ∑ i, ∑ j, (P.C i).m*(P.C j).m := by rw [sq, M, Finset.sum_mul_sum]
    rw [hM2, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
  have s2 : ∑ i, (P.C i).m^2*(width^2*c - P.S.X⁻¹/4) = P.Q * (width^2*c - P.S.X⁻¹/4) := by
    rw [Q, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e i j]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [s1, s2]
  have h1 := P.account_raw hr s hm ha hk (b P.plan P.legal color)
  have h2 := P.spend s
  linarith [h1, h2]

end Picture
end OAI.NumberTheory.RankCircuits.Assembly
