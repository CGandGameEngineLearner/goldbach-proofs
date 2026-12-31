import Conjectures.TriangleLogSaving.Gq10.BCut
import Conjectures.TriangleLogSaving.Gr05.Price

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Capitalize and GR05 Price based on kamyururi's Gu01 and Gf05.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace DenseQ
open Crown EngineD

theorem margin : ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (r p : ℕ), r ≤ 130 → p ≤ 130 → b ≤ rate N ^ p * root N ^ p ∧
      b*cash N ^ r ≤ root N ^ r := by
  obtain ⟨a,ha,h⟩ := price
  let d := min (a/2) 1
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d^130, by positivity, ?_⟩
  have ht : Tendsto level atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h,ht.eventually_ge_atTop 1] with N h hl
  intro r p hrp hpp
  have hp : 0 < level N := zero_lt_one.trans_le hl
  have hr : 0 < root N := sqrt_pos.mpr hp
  have he : root N ^ 2 = level N := sq_sqrt hp.le
  have hrate : a/2 ≤ rate N * root N := by
    rw [rate,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_right h.1 hr.le]
  have hcash := (le_div_iff₀ ha).mp h.2.1
  have hpos := (mul_pos ha hr).trans_le h.1
  have hpow : ∀ i : ℕ, i ≤ 130 → d^130 ≤ d^i :=
    fun _ hi => pow_le_pow_of_le_one hd.le (min_le_right _ _) hi
  constructor
  · rw [← mul_pow]
    exact (hpow p hpp).trans (pow_le_pow_left₀ hd.le ((min_le_left _ _).trans hrate) _)
  · refine (mul_le_mul_of_nonneg_right (hpow r hrp) (pow_nonneg hpos.le _)).trans ?_
    rw [← mul_pow, mul_comm d]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (half_le_self ha.le)) hpos.le).trans hcash) _

theorem netBoth {I J : Type} [Fintype I] {gate : (I → ℕ) → Prop} {N T M : ℕ} (hn : 15 ≤ N)
    (R P : Finset J) (f : J → (I → ℕ) → ℤ) (h : frame N T R f)
    (hs : P ⊆ R) (hp : P.card ≤ 130) :
    (((grid I T M).filter (wins gate N R P f)).card:ℝ) ≤ 2^130 * net gate N T M R P f ∧
      net gate N T M R P f ≤ (((grid I T M).filter (wins gate N R P f)).card:ℝ) := by
  refine ⟨?_, net_count hn h hs⟩
  rw [net,← sum_boole,mul_sum]
  refine sum_le_sum fun z hz => ?_
  have hz1 : z ∈ grid I T 1 := inGrid.mpr fun i => ⟨(inGrid.mp hz i).1, one_dvd _⟩
  have hl : 0 < level N := log_pos (by exact_mod_cast (show 1 < N by omega))
  have ht (i) (hi : i ∈ P) : N ≤ (f i z).toNat := by
    have := (h z hz1 i (hs hi)).1
    omega
  have hw (i) (hi : i ∈ P) (hh : (f i z).toNat.Prime) : 1 ≤ 2 * point N (f i z) := by
    have hh' : level N ≤ log (f i z).toNat :=
      log_le_log (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast ht i hi)
    rw [point,pw,ite_eq_left hh,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  unfold value wins
  by_cases hd : gate z ∧ dry N R f z
  · rw [ite_eq_left hd]
    by_cases ha : ∀ i ∈ P, (f i z).toNat.Prime
    · rw [ite_eq_left ⟨hd,ha⟩]
      have hb := one_le_prod₀ (s := P) (f := fun i => 2 * point N (f i z))
        (fun i hi => hw i hi (ha i hi))
      rw [prod_mul_distrib,prod_const] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hp)
        (prod_nonneg fun i hi => by linarith only [hw i hi (ha i hi)]))
    rw [ite_eq_right (fun hh => ha hh.2)]
    push Not at ha
    obtain ⟨i,hi,hh⟩ := ha
    rw [prod_eq_zero hi (by simp [point,pw,hh]),mul_zero]
  simp [hd]

end DenseQ
