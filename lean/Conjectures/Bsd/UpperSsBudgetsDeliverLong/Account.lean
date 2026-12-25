import Mathlib
import Conjectures.Bsd.UpperSsBudgetsDeliverLong.Cost

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
SPDX-License-Identifier: Apache-2.0
Assembly/Account.
-/

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology
open Conjectures.Bsd.SeedTests.Window MeasureTheory

def Return.Accurate (e : Return) (d : Recipe) (θ : Nat.Primes → ℝ) (X U : ℝ) : Prop :=
  exp (-e.gap) ≤ 2 / exp (U/2+12*X) ∧ e.error d θ ≤ 2 / exp (U/2+12*X)

theorem Return.error_nonneg (e : Return) (d : Recipe) (θ : Nat.Primes → ℝ) :
    0 ≤ e.error d θ := by
  unfold Return.error
  have h2 : 0 ≤ (1-e.ζ)/2*d.η := by
    have := d.jitter
    rcases e.sign with h|h <;> rw [h] <;> nlinarith
  exact add_nonneg (Real.sqrt_nonneg _) h2

structure Scenario {r : ℝ} (G : Gear r) (K : ℝ) (S : Scene) (d : Recipe) (U D c : ℝ) : Prop where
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

omit [Fintype I] in
theorem L_nonneg (i : I) : 0 ≤ P.L i := by
  unfold L Cell.moment
  have := (P.C i).pos
  have := (P.C i).factor_nonneg P.S (-1/2)
  positivity

omit [Fintype I] in
theorem H_nonneg (i : I) : 0 ≤ P.H i := by
  unfold H Cell.moment
  have := (P.C i).pos
  have := (P.C i).factor_nonneg P.S (1/2)
  positivity

theorem area_nonneg : 0 ≤ P.area :=
  mul_nonneg (Finset.sum_nonneg fun i _ => P.L_nonneg i)
    (Finset.sum_nonneg fun i _ => P.H_nonneg i)

theorem stake_nonneg : 0 ≤ P.stake :=
  Finset.sum_nonneg fun i _ => mul_nonneg (P.L_nonneg i) (P.H_nonneg i)

theorem area_pay {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2 / exp (P.U/2+12*P.S.X)) :
    a * P.area ≤ 2*10^10 * P.reserve := by
  have hx := P.S.big
  have hx' : 0 < P.S.X := by linarith
  have hX4 : 0 < P.S.X^4 := by positivity
  calc
    _ ≤ (2 / exp (P.U/2+12*P.S.X)) *
          (bank P.S.X ^2 * exp (P.U/2) * P.M^2) :=
        mul_le_mul_of_nonneg_left P.area_le ha |>.trans
          (mul_le_mul_of_nonneg_right hb (by positivity))
    _ ≤ 2*10^10 * (P.M^2/P.S.X^4) := by
      have key : (2 / exp (P.U/2+12*P.S.X)) * (bank P.S.X ^2 * exp (P.U/2) * P.M^2)
          = 2*10^10*P.S.X^8*P.M^2 / exp (12*P.S.X) := by
        unfold bank
        rw [exp_add]
        field_simp
      rw [key, div_le_iff₀ (exp_pos _)]
      have hpow := power_exp hx 12 (r:=12) (by norm_num)
      have e2 : 2*10^10*(P.M^2/P.S.X^4)*P.S.X^12 = 2*10^10*P.S.X^8*P.M^2 := by
        field_simp
      calc 2*10^10*P.S.X^8*P.M^2 = 2*10^10*(P.M^2/P.S.X^4)*P.S.X^12 := e2.symm
        _ ≤ 2*10^10*(P.M^2/P.S.X^4)*exp (12*P.S.X) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ _ := by linarith [P.reserve_terms.2.2]

theorem stake_pay : P.stake ≤ 10^10 * P.reserve := by
  have hx := P.S.big
  have hN := P.d.casts
  have h : bank P.S.X ^2 ≤ 10^10 * (P.d.N * P.S.X^9) := by
    unfold bank
    have h1 : P.S.X^8 ≤ P.S.X^9 := pow_le_pow_right₀ hx (by norm_num)
    have h2 : P.S.X^9 ≤ P.d.N * P.S.X^9 :=
      le_mul_of_one_le_left (pow_nonneg (by linarith) 9) hN
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right h P.Q_nonneg
  have h4 := P.stake_le
  have h5 := P.reserve_terms
  nlinarith

theorem round_small (g : P.S.Regime P.d)
    (hm : P.M = P.S.target P.d) :
    1 / P.d.N ≤ P.reserve := by
  have ht := P.S.target_lb P.d
  have hN := P.d.casts
  have hx := P.S.big
  have h : P.S.X^4 ≤ P.d.N * P.M^2 := by
    refine (pow_le_pow_right₀ P.S.big (show 4 ≤ 12 by decide)).trans
      (g.budget_pace.trans ?_)
    rw [hm]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith
  refine le_trans ?_ P.reserve_terms.2.2
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

theorem core (hr : 0 < r) (s : Scenario G K P.S P.d P.U D c)
    (hm : P.M = P.S.target P.d) :
    G.charge * (1 + 30 / P.d.N) - P.plan.debit G + width^2 * c * P.M^2 / 2 ≤
      (31*G.charge + 4*G.g) * P.reserve := by
  have hg := G.hg
  have hch := G.charge_nonneg hr
  have he := P.round_small s.regime hm
  have hn := P.d.casts
  have hr0 := P.reserve_terms.1
  rw [Layout.debit, show P.plan.d = P.d by rfl]
  cases hx : P.d.rank
  · rw [if_neg (by simp), s.test hx]
    have h : (P.d.N : ℝ) = 1 := by exact_mod_cast P.d.test hx
    rw [h] at he ⊢
    have h1 := mul_le_mul_of_nonneg_left he (by linarith : (0:ℝ) ≤ 31*G.charge)
    have h2 := mul_nonneg hg.le hr0
    norm_num at h1 ⊢
    nlinarith
  · rw [if_pos rfl]
    have ht : P.M = 20 := by simp [hm,Scene.target,hx]
    have hmass : 2 ≤ P.plan.mass := by
      rw [P.mass,ht]
      have := exp_pos (-P.e.gap/2)
      unfold width
      nlinarith
    rw [ht]
    have hsr := s.rank hx
    have hw : (width:ℝ)^2 = 1/100 := by norm_num [width]
    rw [hw]
    have hu0 : 0 < 1 / (P.d.N:ℝ) := by positivity
    have hu1 : 1 / (P.d.N:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn
    rw [show (30:ℝ)/P.d.N = 30*(1/P.d.N) by ring, show (2:ℝ)/P.d.N = 2*(1/P.d.N) by ring]
    set u := 1 / (P.d.N:ℝ)
    have k1 := mul_le_mul_of_nonneg_left hmass (mul_nonneg hg.le (sub_nonneg.mpr hu1))
    have k2 := mul_le_mul_of_nonneg_left he (by linarith : (0:ℝ) ≤ 31*G.charge+4*G.g)
    have k3 := mul_nonneg hch hu0.le
    nlinarith

open Classical

variable {R : Tracks A θ} {χ : Color}

theorem account_raw (hr : 0 < r) (s : Scenario G K P.S P.d P.U D c)
    (hm : P.M = P.S.target P.d) (ha : P.e.Accurate P.d θ P.S.X P.U)
    (hk : 1 ≤ K) (b : P.plan.Bound G R χ K) :
    (∑ i, ∑ j, if i=j then 0 else P.pair R χ i j) + width^2 * c * P.M^2 ≤
      P.S.X/100 * P.reserve := by
  have hr₀ := P.reserve_terms.1
  have hzb := P.z_bound
  have hs : (2+P.z) * P.stake ≤ 3*10^10 * P.reserve := by
    have h1 := P.stake_pay
    have h2 := P.stake_nonneg
    have h3 : (2+P.z) * P.stake ≤ 3 * P.stake :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    linarith
  have hz := P.area_pay hzb.1 ha.1
  have loss : P.e.error P.d θ * P.plan.cover ≤ 8*10^10 * P.reserve := by
    rw [P.cover]
    have h1 := P.area_pay (P.e.error_nonneg ..) ha.2
    have h2 := mul_nonneg (P.e.error_nonneg P.d θ) P.area_nonneg
    have h3 : P.e.error P.d θ * (2 * (1 + P.z) * P.area) = 2 * (1+P.z) * (P.e.error P.d θ * P.area) := by
      ring
    rw [h3]
    have h4 : 2 * (1+P.z) * (P.e.error P.d θ * P.area) ≤ 4 * (P.e.error P.d θ * P.area) :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    linarith
  have hcost : P.plan.cost + P.plan.ret.error P.plan.d θ * P.plan.cover ≤
      (10^15+8*10^10) * P.reserve := by
    rw [show P.plan.ret = P.e by rfl, show P.plan.d = P.d by rfl]
    linarith [P.cost_le s.regime s.length hm]
  have hb : P.plan.reward R χ - P.plan.cover + width^2 * c * P.M^2 / 2 ≤
      (31*G.charge + 4*G.g) * P.reserve + K * ((10^15 + 8*10^10)*P.reserve) := by
    unfold Layout.Bound at b
    have h := P.core hr s hm
    rw [show P.d = P.plan.d by rfl] at h
    have h2 := mul_le_mul_of_nonneg_left hcost (by linarith : (0:ℝ) ≤ K)
    linarith
  have hres := P.residual R χ
  have hg := G.hg
  have hch := G.charge_nonneg hr
  have hl := s.large
  have hcoef : 2*(31*G.charge + 4*G.g) + 2*K*(10^15 + 8*10^10) + 10^11 ≤ P.S.X/100 := by
    linarith
  have hfin := mul_le_mul_of_nonneg_right hcoef hr₀
  linarith

theorem spend (s : Scenario G K P.S P.d P.U D c) :
    P.S.X/100 * P.reserve - (width^2*c - P.S.X⁻¹/4) * P.Q - P.S.X⁻¹/4 * P.M^2 ≤ D * P.Q := by
  have hx := P.S.big
  have hq := P.Q_nonneg
  have hx' : 0 < P.S.X := by linarith
  have h₁ : P.S.X/100 * (P.M^2/P.S.X^4) ≤ P.S.X⁻¹/4 * P.M^2 := by
    have e1 : P.S.X/100 * (P.M^2/P.S.X^4) = (P.S.X⁻¹/4 * P.M^2) * (1/(25*P.S.X^2)) := by
      field_simp
      ring
    rw [e1]
    have hM : 0 ≤ P.S.X⁻¹/4 * P.M^2 := by positivity
    have h2 : 1/(25*P.S.X^2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    exact mul_le_of_le_one_right hM h2
  have hc : P.d.N * P.S.X^10/100 - (width^2*c-P.S.X⁻¹/4) ≤ D := by
    have h1 := s.target_nonneg
    have h2 := s.diagonal
    have h3 := one_le_mul_of_one_le_of_one_le P.d.casts (one_le_pow₀ (n:=10) hx)
    have h4 := inv_le_one_of_one_le₀ hx
    have h5 : 0 ≤ width^2*c := by positivity
    have h6 : 0 ≤ P.S.X⁻¹ := by positivity
    nlinarith
  unfold reserve
  have e2 : P.S.X/100 * (P.d.N * P.S.X^9 * P.Q + P.M^2 / P.S.X^4)
      = (P.d.N * P.S.X^10/100) * P.Q + P.S.X/100 * (P.M^2/P.S.X^4) := by ring
  rw [e2]
  nlinarith [mul_le_mul_of_nonneg_right hc hq]

theorem account (hr : 0 < r) (s : Scenario G K P.S P.d P.U D c)
    (hm : P.M = P.S.target P.d) (ha : P.e.Accurate P.d θ P.S.X P.U)
    (hk : 1 ≤ K) (b : Budget G R χ K) (color : P.d.rank = true → χ = clear) :
    (∑ i, ∑ j, if i=j then 0 else P.pair R χ i j +
        (P.C i).m * (P.C j).m * (width^2*c - P.S.X⁻¹/4))
    ≤ D * P.Q := by
  have e (i j) :
      (if i=j then 0 else P.pair R χ i j + (P.C i).m * (P.C j).m * (width^2*c-P.S.X⁻¹/4)) =
        (if i=j then 0 else P.pair R χ i j) + (P.C i).m*(P.C j).m*(width^2*c-P.S.X⁻¹/4) -
          (if i=j then (P.C i).m^2*(width^2*c-P.S.X⁻¹/4) else 0) := by
    split
    next h => subst j; ring
    · ring
  simp_rw [e]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte,← Finset.sum_mul,← Finset.mul_sum]
  have h1 := P.account_raw hr s hm ha hk (b P.plan P.legal color)
  have h2 := P.spend s
  try unfold Picture.M at h1
  try unfold Picture.M at h2
  try unfold Picture.Q at h2
  try unfold Picture.Q
  linarith

end Picture
end OAI.NumberTheory.RankCircuits.Assembly
