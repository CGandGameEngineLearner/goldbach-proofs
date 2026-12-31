-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Zeros.RiemannZeta.ExceptionalPrimes

noncomputable section
namespace GaussianFoundations.Moduli.Crossings
open Filter Topology MeasureTheory Real Asymptotics Finset
open scoped ContDiff
variable {w w' e : ℕ → ℝ} {f : ℝ → ℝ} {δ x K : ℝ} {n : ℕ}

structure Test (δ : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  nonneg (τ) : 0 ≤ f τ
  pos : 0 < f 0
  near {τ} : f τ ≠ 0 → τ ∈ Set.Icc (-δ) δ

def window (w : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∑' n : ℕ, w n * f (log n - x)

def Plenty (w : ℕ → ℝ) : Prop := ∀ δ > 0, ∃ f K, Test δ f ∧ ∀ᶠ x in atTop, exp x * ∫ τ, exp τ * f τ ≤ window w f x + K * exp (x / 2)

def below (x : ℝ) : Finset ℕ := Ioc 0 ⌊exp x⌋₊

def HasSqrtPartialSums (w : ℕ → ℝ) : Prop := ∃ K, ∀ᶠ x in atTop, ∑ n ∈ below x, w n ≤ K * exp (x / 2)

theorem mem_below : n ∈ below x ↔ 0 < n ∧ log n ≤ x :=
  mem_Ioc.trans (and_congr_right fun p => by rw [Nat.le_floor_iff (exp_nonneg x), log_le_iff_le_exp (by positivity)])

theorem below_mono : Monotone below := fun _ _ l _ m => mem_below.2 ((mem_below.1 m).imp_right l.trans')

namespace Test
variable (h : Test δ f)
include h

theorem compact : HasCompactSupport f := .of_support_subset_isCompact isCompact_Icc fun _ => h.near

theorem exists_le : ∃ M > 0, ∀ τ, f τ ≤ M :=
  (h.compact.exists_bound_of_continuous h.smooth.continuous).imp fun _ k => ⟨h.pos.trans_le (le_of_abs_le (k 0)), fun _ => le_of_abs_le (k _)⟩

theorem integral_pos : 0 < ∫ τ, exp τ * f τ :=
  (continuous_exp.mul h.smooth.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) h.compact.mul_left
    (fun _ => mul_nonneg (exp_nonneg _) (h.nonneg _)) (by simp [h.pos.ne'])

theorem hasSum (z : w 0 = 0 ∨ δ < x) : HasSum (fun n : ℕ => w n * f (log n - x)) (∑ n ∈ below (x + δ), w n * f (log n - x)) :=
  hasSum_sum_of_ne_finset_zero fun n => not_imp_comm.1 fun k => by
    obtain ⟨a, b⟩ := h.near (right_ne_zero_of_mul k)
    refine mem_below.2 ⟨Nat.pos_of_ne_zero ?_, by linarith⟩
    rintro rfl
    exact (z.resolve_left (left_ne_zero_of_mul k)).not_ge (by simpa using a)

theorem window_eq (l : δ < x) (w) : window w f x = ∑ n ∈ below (x + δ), w n * f (log n - x) := (h.hasSum (.inr l)).tsum_eq

end Test

theorem HasSqrtPartialSums.add : HasSqrtPartialSums w → HasSqrtPartialSums w' → HasSqrtPartialSums fun n => w n + w' n
  | ⟨K, h⟩, ⟨K', h'⟩ => ⟨K + K', by filter_upwards [h, h'] with x a b; rw [sum_add_distrib]; linarith⟩

theorem HasSqrtPartialSums.count {S : Set ℕ} (h : HasSqrtPartialSums (S.indicator fun n => log n)) :
    (fun x : ℝ => ({n ∈ S | 0 < n ∧ n ≤ x}.ncard : ℝ)) =O[atTop] fun x => √x / log x := by
  classical
  obtain ⟨K, h⟩ := h
  refine .of_bound (4 * (K + 1)) ?_
  rw [← map_exp_atTop, eventually_map]
  filter_upwards [h, eventually_gt_atTop 0] with x h x₀
  have e : {n ∈ S | 0 < n ∧ n ≤ exp x} = ({n ∈ below x | n ∈ S} : Finset ℕ) := by
    ext n; simp [below, Nat.le_floor_iff (exp_nonneg x), and_comm]
  have a : ∑ n ∈ below x, (if n ∈ S then x / 4 else 0) ≤ ∑ n ∈ below x, (S.indicator (fun n => log n) n + if n ∈ below (x / 4) then x / 4 else 0) :=
    sum_le_sum fun n m => by
      simp only [Set.indicator_apply, mem_below, (mem_below.1 m).1, true_and]
      split_ifs <;> linarith [log_natCast_nonneg n]
  rw [sum_add_distrib, ← sum_filter, sum_ite_mem, inter_eq_right.2 (below_mono (by linarith))] at a
  have b : #(below (x / 4)) * (x / 4) ≤ exp (x / 2) := by
    rw [show x / 2 = x / 4 + x / 4 by ring, exp_add]
    gcongr; exacts [by simpa [below] using Nat.floor_le (exp_nonneg _), by linarith [add_one_le_exp (x / 4)]]
  simp only [sum_const, nsmul_eq_mul] at a
  rw [e, Set.ncard_coe_finset, log_exp, ← exp_half, norm_natCast, norm_of_nonneg (by positivity), ← mul_div_assoc, le_div_iff₀ x₀]
  linarith

namespace Plenty
variable (h : Plenty w)
include h

theorem mono (few : HasSqrtPartialSums e) (p : ∀ n, 0 ≤ e n) (le : ∀ n, w n ≤ w' n + e n) : Plenty w' := fun δ δ₀ => by
  obtain ⟨f, K, t, h⟩ := h δ δ₀
  obtain ⟨M, M₀, top⟩ := t.exists_le
  obtain ⟨C, few⟩ := few
  refine ⟨f, K + C * exp (δ / 2) * M, t, ?_⟩
  filter_upwards [h, eventually_gt_atTop δ, (tendsto_atTop_add_const_right _ δ tendsto_id).eventually few] with x h l few
  have : window w f x ≤ window w' f x + (∑ n ∈ below (x + δ), e n) * M := by
    simp only [t.window_eq l, sum_mul, ← sum_add_distrib]
    exact sum_le_sum fun n _ => by nlinarith [le n, p n, top (log n - x), t.nonneg (log n - x)]
  rw [id, add_div, exp_add] at few
  nlinarith

theorem infinite {P : Set ℕ} (k : ∀ n, w n ≠ 0 → ∃ p ∈ P, p.Prime ∧ ∃ j, n = p ^ j) : P.Infinite := fun fin => by
  lift P to Finset ℕ using fin
  obtain ⟨δ, δ₀, small⟩ := exists_pos_mul_lt one_half_pos (3 * #P + 2 : ℝ)
  obtain ⟨f, K, t, h⟩ := h δ δ₀
  obtain ⟨a, hit⟩ := eventually_atTop.1 <| show ∀ᶠ x in atTop, ∃ p ∈ P, p.Prime ∧ ∃ j : ℕ, j * log p - x ∈ Set.Icc (-δ) δ by
    filter_upwards [h, ((tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)).atTop_mul_const t.integral_pos).eventually_gt_atTop K] with x h l
    obtain ⟨n, ne⟩ : ∃ n : ℕ, w n * f (log n - x) ≠ 0 := by
      by_contra! z
      rw [window, tsum_congr z, tsum_zero, show exp x = exp (x / 2) * exp (x / 2) by rw [← exp_add, add_halves]] at h
      dsimp at l; nlinarith [exp_pos (x / 2)]
    obtain ⟨p, m, hp, j, rfl⟩ := k n (left_ne_zero_of_mul ne)
    exact ⟨p, m, hp, j, by simpa only [Nat.cast_pow, log_pow] using t.near (right_ne_zero_of_mul ne)⟩
  choose p m hp j lo hi using fun i : ℕ => hit (a + 3 * δ * i) (le_add_of_nonneg_right (by positivity))
  have key {i i'} (l : i < i') (l' : i' ≤ #P) : p i ≠ p i' := fun e => by
    have := lo i; have := hi i; have := lo i'; have := hi i'
    have : (i + 1 : ℝ) ≤ i' := mod_cast l
    have : (i' : ℝ) ≤ #P := mod_cast l'
    have : 1 / 2 ≤ log (p i') := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast (hp i').two_le))
    have := i.cast_nonneg (α := ℝ)
    rw [e] at *
    obtain o | o : (j i' : ℝ) ≤ j i ∨ (j i + 1 : ℝ) ≤ j i' := mod_cast le_or_gt (j i') (j i)
    all_goals nlinarith
  obtain ⟨i, l, i', l', ne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := Iic #P) (t := P) (by simp) fun i _ => m i
  exact ne.lt_or_gt.elim (key · (mem_Iic.1 l') e) (key · (mem_Iic.1 l) e.symm)

end Plenty

end GaussianFoundations.Moduli.Crossings
