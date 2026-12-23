import Mathlib
import Conjectures.TriangleLogSaving.Fb10.SingularTail

namespace Fb10
noncomputable section

open scoped BigOperators Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open Finset MeasureTheory Filter
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open LixiangAnalyticNumberTheory.PrimeDistribution

/-- Lower bound on `((Ioc a b).filter fun q => p ∣ n - q).card`. -/
lemma card_Ioc_sub_dvd_ge {a b n p : ℕ} (hab : a ≤ b) (hbn : b ≤ n) (hp : 1 ≤ p) :
    ((b - a : ℕ) : ℝ) / (p : ℝ) - 1 ≤ (((Ioc a b).filter fun q => p ∣ n - q).card : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hcard_ge : (b - a) / p ≤ ((Ioc a b).filter fun q => p ∣ n - q).card := by
    set m0 := (n - b + p - 1) / p
    have hm0_ge : n - b ≤ m0 * p := by
      have hlt : n - b + p - 1 < m0 * p + p := Nat.lt_div_mul_add (a := n - b + p - 1) (b := p) hp
      omega
    have hm0_le : m0 * p ≤ n - b + p - 1 := Nat.div_mul_le_self (n - b + p - 1) p
    have hsub : (Finset.range ((b - a) / p)).image (fun k => n - (m0 + k) * p) ⊆
        (Ioc a b).filter fun q => p ∣ n - q := by
      intro q hq
      rcases mem_image.mp hq with ⟨k, hk, rfl⟩
      have hklt : k < (b - a) / p := mem_range.mp hk
      have hk_mul : (k + 1) * p ≤ b - a := by
        have : k + 1 ≤ (b - a) / p := by omega
        exact (Nat.mul_le_mul_right p this).trans (Nat.div_mul_le_self (b - a) p)
      have h1 : (m0 + k) * p = m0 * p + k * p := add_mul m0 k p
      have h2 : (k + 1) * p = k * p + p := by ring
      have htop : (m0 + k) * p < n - a := by omega
      have hq_mem : n - (m0 + k) * p ∈ Ioc a b := mem_Ioc.mpr ⟨by omega, by omega⟩
      have hdvd : p ∣ n - (n - (m0 + k) * p) := by
        rw [show n - (n - (m0 + k) * p) = (m0 + k) * p by omega]
        exact dvd_mul_left p _
      exact mem_filter.mpr ⟨hq_mem, hdvd⟩
    have hinj : Set.InjOn (fun k => n - (m0 + k) * p)
        ((Finset.range ((b - a) / p)) : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      have h1 : (k₁ + 1) * p ≤ b - a :=
        (Nat.mul_le_mul_right p (by have := mem_range.mp hk₁; omega)).trans (Nat.div_mul_le_self _ _)
      have h2 : (k₂ + 1) * p ≤ b - a :=
        (Nat.mul_le_mul_right p (by have := mem_range.mp hk₂; omega)).trans (Nat.div_mul_le_self _ _)
      have hm1 : (m0 + k₁) * p = m0 * p + k₁ * p := add_mul m0 k₁ p
      have hm2 : (m0 + k₂) * p = m0 * p + k₂ * p := add_mul m0 k₂ p
      have hk1 : (k₁ + 1) * p = k₁ * p + p := by ring
      have hk2 : (k₂ + 1) * p = k₂ * p + p := by ring
      have hle1 : (m0 + k₁) * p ≤ n := by omega
      have hle2 : (m0 + k₂) * p ≤ n := by omega
      have hmul : (m0 + k₁) * p = (m0 + k₂) * p := by omega
      have hadd := Nat.eq_of_mul_eq_mul_right hp hmul
      omega
    calc (b - a) / p = (Finset.range ((b - a) / p)).card := (Finset.card_range _).symm
      _ = ((Finset.range ((b - a) / p)).image (fun k => n - (m0 + k) * p)).card :=
          (card_image_of_injOn hinj).symm
      _ ≤ ((Ioc a b).filter fun q => p ∣ n - q).card := card_le_card hsub
  have hdiv_ge : ((b - a : ℕ) : ℝ) / (p : ℝ) - 1 ≤ (((b - a) / p : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
    have hlt := Nat.lt_div_mul_add (a := b - a) (b := p) hp
    have hle : b - a ≤ ((b - a) / p + 1) * p := by
      linarith [show ((b - a) / p + 1) * p = (b - a) / p * p + p by ring]
    exact_mod_cast hle
  exact hdiv_ge.trans (by exact_mod_cast hcard_ge)

/-- Chebyshev upper bound on prime count in `Ioc L R` (`≤ 20 * R / log R`). -/
lemma card_primes_Ioc_le {L R : ℕ} (hR : 16 ≤ R) :
    (((Finset.Ioc L R).filter Nat.Prime).card : ℝ) ≤ 20 * (R : ℝ) / Real.log (R : ℝ) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  set S := (Finset.Ioc L R).filter Nat.Prime
  set S1 := S.filter fun p => p ≤ ⌊Real.sqrt (R : ℝ)⌋₊
  set S2 := S.filter fun p => ⌊Real.sqrt (R : ℝ)⌋₊ < p
  have hS_split : S.card = S1.card + S2.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
    congr 1; ext p; simp only [mem_union, mem_filter]; constructor
    · intro hp; by_cases h : p ≤ ⌊Real.sqrt (R : ℝ)⌋₊ <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, by omega⟩]
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hS1_le : (S1.card : ℝ) ≤ Real.sqrt (R : ℝ) := by
    have hsub : S1 ⊆ Finset.Icc 1 ⌊Real.sqrt (R : ℝ)⌋₊ := fun p hp => by
      rcases mem_filter.mp hp with ⟨hpS, hple⟩
      exact mem_Icc.mpr ⟨(mem_filter.mp hpS).2.pos, hple⟩
    have hc : S1.card ≤ ⌊Real.sqrt (R : ℝ)⌋₊ :=
      (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hS2_le : (S2.card : ℝ) * (Real.log (R : ℝ) / 2) ≤ Chebyshev.psi (R : ℝ) := by
    rw [Chebyshev.psi]
    have hsub : S2 ⊆ Finset.Ioc 0 ⌊(R : ℝ)⌋₊ := fun p hp => by
      rcases mem_filter.mp hp with ⟨hpS, _⟩
      rcases mem_filter.mp hpS with ⟨hpI, hpp⟩
      rw [Nat.floor_natCast]
      exact mem_Ioc.mpr ⟨hpp.pos, (mem_Ioc.mp hpI).2⟩
    calc (S2.card : ℝ) * (Real.log (R : ℝ) / 2)
        = ∑ _p ∈ S2, (Real.log (R : ℝ) / 2) := by simp [nsmul_eq_mul]
      _ ≤ ∑ p ∈ S2, Λ p := by
          refine Finset.sum_le_sum fun p hp => ?_
          rcases mem_filter.mp hp with ⟨hpS, hpgt⟩
          have hpp := (mem_filter.mp hpS).2
          rw [ArithmeticFunction.vonMangoldt_apply_prime hpp]
          have hp_gt_sq : Real.sqrt (R : ℝ) < (p : ℝ) := (Nat.floor_lt (Real.sqrt_nonneg _)).mp hpgt
          have hlog := Real.log_le_log (Real.sqrt_pos.mpr hR_pos) hp_gt_sq.le
          rwa [Real.log_sqrt hR_pos.le] at hlog
      _ ≤ ∑ p ∈ Finset.Ioc 0 ⌊(R : ℝ)⌋₊, Λ p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hpsi : Chebyshev.psi (R : ℝ) ≤ (Real.log 4 + 4) * (R : ℝ) :=
    Chebyshev.psi_le_const_mul_self hR_pos.le
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have hS2_final : (S2.card : ℝ) ≤ 12 * (R : ℝ) / Real.log (R : ℝ) := by
    have h1 : (S2.card : ℝ) * (Real.log (R : ℝ) / 2) ≤ 6 * (R : ℝ) := by nlinarith
    rw [le_div_iff₀ hlogR_pos]; linarith
  have hsq_le : Real.sqrt (R : ℝ) ≤ 8 * (R : ℝ) / Real.log (R : ℝ) := by
    rw [le_div_iff₀ hlogR_pos]
    have hlog_le : Real.log (R : ℝ) ≤ 2 * Real.sqrt (R : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hR_pos)
      rw [Real.log_sqrt hR_pos.le] at h1; linarith
    calc Real.sqrt (R : ℝ) * Real.log (R : ℝ)
        ≤ Real.sqrt (R : ℝ) * (2 * Real.sqrt (R : ℝ)) := by gcongr
      _ = 2 * (Real.sqrt (R : ℝ) ^ 2) := by ring
      _ = 2 * (R : ℝ) := by rw [Real.sq_sqrt hR_pos.le]
      _ ≤ 8 * (R : ℝ) := by linarith
  have hcast : (S.card : ℝ) = (S1.card : ℝ) + (S2.card : ℝ) := by exact_mod_cast hS_split
  have hsum20 : 8 * (R : ℝ) / Real.log (R : ℝ) + 12 * (R : ℝ) / Real.log (R : ℝ) =
      20 * (R : ℝ) / Real.log (R : ℝ) := by ring
  linarith

/-- Smooth convolution evaluation for `gG` on `[Y, Y + s)`. -/
theorem smoothConv_gG_approx {Y s n : ℕ} (hY : 1025 ≤ Y) (h100s : 100 * s ≤ Y)
    (hnlo : Y ≤ n) (hnhi : n < Y + s) :
    |smoothConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (gG Y) n -
      (1 / 4 : ℝ) * scale Y| ≤ ((s : ℝ) + 4) / (Real.log (Y : ℝ)) ^ 2 := by
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  unfold smoothConv gG scale
  have hmem : ∀ q ∈ Ioc (boxA Y s) (boxB Y), n - q ∈ Ioc (boxC Y) (boxD Y s) := fun q hq =>
    (mem_box_implies_win h100s hY hnlo hnhi hq).2.2
  have hsum : (∑ q ∈ Ioc (boxA Y s) (boxB Y),
      if n - q ∈ Ioc (boxC Y) (boxD Y s) then (1 : ℝ) / Real.log (Y : ℝ) else 0) =
      ((boxB Y - boxA Y s : ℕ) : ℝ) / Real.log (Y : ℝ) := by
    rw [Finset.sum_congr rfl (fun q hq => ite_eq_left (hmem q hq)), Finset.sum_const, Nat.card_Ioc,
      nsmul_eq_mul, mul_one_div]
  rw [hsum]
  have hba_diff : |((boxB Y - boxA Y s : ℕ) : ℝ) - (Y : ℝ) / 4| ≤ (s : ℝ) + 4 := by
    have h1 : 4 * (boxB Y - boxA Y s) ≤ Y + 4 * s + 16 := by unfold boxA boxB; omega
    have h2 : Y ≤ 4 * (boxB Y - boxA Y s) + 4 * s + 16 := by unfold boxA boxB; omega
    have h1R : 4 * ((boxB Y - boxA Y s : ℕ) : ℝ) ≤ (Y : ℝ) + 4 * (s : ℝ) + 16 := by exact_mod_cast h1
    have h2R : (Y : ℝ) ≤ 4 * ((boxB Y - boxA Y s : ℕ) : ℝ) + 4 * (s : ℝ) + 16 := by exact_mod_cast h2
    rw [abs_le]; constructor <;> linarith
  have hrew : (1 / Real.log (Y : ℝ)) * (((boxB Y - boxA Y s : ℕ) : ℝ) / Real.log (Y : ℝ)) -
      (1 / 4 : ℝ) * ((Y : ℝ) / (Real.log (Y : ℝ)) ^ 2) =
      (((boxB Y - boxA Y s : ℕ) : ℝ) - (Y : ℝ) / 4) / (Real.log (Y : ℝ)) ^ 2 := by ring
  rw [hrew, abs_div, abs_of_pos (sq_pos_of_pos hlogY_pos)]
  exact div_le_div_of_nonneg_right hba_diff (sq_nonneg _)

/-- Smooth convolution evaluation for `gSemi Y c d P` (shared between `D` and `A`). -/
lemma smoothConv_gSemi_approx {Y s n : ℕ} (hY : 1025 ≤ Y) (h100s : 100 * s ≤ Y)
    (hnlo : Y ≤ n) (hnhi : n < Y + s)
    (P P0 : Finset ℕ)
    (hP_spec : ∀ p ∈ P, p.Prime ∧ Y < p ^ 3 ∧ p ^ 2 < boxD Y s)
    (hP0_sub : P0 ⊆ P)
    (hP0_sq : ∀ p ∈ P0, p ^ 2 ≤ boxC Y)
    (hP_diff_lo : ∀ p ∈ P \ P0, boxC Y < p ^ 2) :
    |smoothConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (gSemi Y (boxC Y) (boxD Y s) P) n -
      ((boxB Y - boxA Y s : ℕ) : ℝ) / Real.log (Y : ℝ) *
        ∑ p₁ ∈ P0, (1 : ℝ) / ((p₁ : ℝ) * Real.log ((Y : ℝ) / (p₁ : ℝ)))| ≤
      600 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 3 + 2 * Real.sqrt (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 := by
  set a := boxA Y s
  set b := boxB Y
  set c := boxC Y
  set d := boxD Y s
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hdY : d ≤ Y := by unfold d boxD; omega
  have hab : a ≤ b := by unfold a b boxA boxB; omega
  have hbn : b ≤ n := by unfold b boxB; omega
  have hmem : ∀ q ∈ Ioc a b, n - q ∈ Ioc c d := fun q hq =>
    (mem_box_implies_win h100s hY hnlo hnhi hq).2.2
  have hswap : smoothConv Y a b c d (gSemi Y c d P) n =
      (1 / Real.log (Y : ℝ)) * ∑ p₁ ∈ P, (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) *
        (((Ioc a b).filter fun q =>
          p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁).card : ℝ) := by
    unfold smoothConv gSemi
    congr 1
    rw [Finset.sum_congr rfl (fun q hq => ite_eq_left (hmem q hq)), Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap]
  have hsplit_P : ∑ p₁ ∈ P, (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) *
        (((Ioc a b).filter fun q =>
          p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁).card : ℝ) =
      (∑ p₁ ∈ P0, (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) *
        (((Ioc a b).filter fun q => p₁ ∣ n - q).card : ℝ)) +
      (∑ p₁ ∈ P \ P0, (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) *
        (((Ioc a b).filter fun q =>
          p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁).card : ℝ)) := by
    rw [← Finset.sum_sdiff hP0_sub, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    refine congrArg (fun S : Finset ℕ => (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) * (S.card : ℝ)) ?_
    ext q
    simp only [mem_filter]
    constructor
    · rintro ⟨hqI, hdvd, _, _⟩; exact ⟨hqI, hdvd⟩
    · rintro ⟨hqI, hdvd⟩
      have hsp := hP_spec p₁ (hP0_sub hp₁)
      have hsq := hP0_sq p₁ hp₁
      have hxcd := mem_Ioc.mp (hmem q hqI)
      have hdiv_gt : c / p₁ < (n - q) / p₁ := by
        rw [Nat.div_lt_iff_lt_mul hsp.1.pos, Nat.div_mul_cancel hdvd]; exact hxcd.1
      have hdiv_le : (n - q) / p₁ ≤ d / p₁ := Nat.div_le_div_right hxcd.2
      have hmax : max p₁ (c / p₁) = c / p₁ :=
        max_eq_right ((Nat.le_div_iff_mul_le hsp.1.pos).mpr (by simpa [sq] using hsq))
      exact ⟨hqI, hdvd, by rw [hmax]; exact hdiv_gt, hdiv_le⟩
  rw [hsplit_P, mul_add]
  have hP0_err : |(1 / Real.log (Y : ℝ)) *
        (∑ p₁ ∈ P0, (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) *
          (((Ioc a b).filter fun q => p₁ ∣ n - q).card : ℝ)) -
      ((b - a : ℕ) : ℝ) / Real.log (Y : ℝ) *
        ∑ p₁ ∈ P0, (1 : ℝ) / ((p₁ : ℝ) * Real.log ((Y : ℝ) / (p₁ : ℝ)))| ≤
      2 * Real.sqrt (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 := by
    have hrew : (1 / Real.log (Y : ℝ)) *
          (∑ p₁ ∈ P0, (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) *
            (((Ioc a b).filter fun q => p₁ ∣ n - q).card : ℝ)) -
        ((b - a : ℕ) : ℝ) / Real.log (Y : ℝ) *
          ∑ p₁ ∈ P0, (1 : ℝ) / ((p₁ : ℝ) * Real.log ((Y : ℝ) / (p₁ : ℝ))) =
        (1 / Real.log (Y : ℝ)) * ∑ p₁ ∈ P0, (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) *
          ((((Ioc a b).filter fun q => p₁ ∣ n - q).card : ℝ) - ((b - a : ℕ) : ℝ) / (p₁ : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p₁ _ => by ring
    rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.log (Y : ℝ))]
    have hP0_card : (P0.card : ℝ) ≤ Real.sqrt (Y : ℝ) := by
      have hsub : P0 ⊆ Finset.Icc 1 ⌊Real.sqrt (Y : ℝ)⌋₊ := fun p hp => by
        have hsp := hP_spec p (hP0_sub hp)
        refine mem_Icc.mpr ⟨hsp.1.pos, Nat.le_floor ?_⟩
        rw [Real.le_sqrt (Nat.cast_nonneg p) hY_pos.le]
        exact_mod_cast (le_of_lt (hsp.2.2.trans_le hdY))
      have hc : P0.card ≤ ⌊Real.sqrt (Y : ℝ)⌋₊ :=
        (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.sqrt_nonneg _))
    have hsum_le : |∑ p₁ ∈ P0, (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) *
        ((((Ioc a b).filter fun q => p₁ ∣ n - q).card : ℝ) - ((b - a : ℕ) : ℝ) / (p₁ : ℝ))| ≤
        2 * Real.sqrt (Y : ℝ) / Real.log (Y : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ p₁ ∈ P0, |(1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) * _|
          ≤ ∑ _p₁ ∈ P0, (2 / Real.log (Y : ℝ)) := by
            refine Finset.sum_le_sum fun p₁ hp₁ => ?_
            have hsp := hP_spec p₁ (hP0_sub hp₁)
            have hhalf := log_div_p1_ge_half (by omega) hsp.1.pos (le_of_lt (hsp.2.2.trans_le hdY))
            have hlog_pos : 0 < Real.log ((Y : ℝ) / (p₁ : ℝ)) := by linarith
            rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.log ((Y : ℝ) / (p₁ : ℝ)))]
            have hdiff1 : |(((Ioc a b).filter fun q => p₁ ∣ n - q).card : ℝ) -
                ((b - a : ℕ) : ℝ) / (p₁ : ℝ)| ≤ 1 := by
              rw [abs_le]
              exact ⟨by linarith [card_Ioc_sub_dvd_ge hab hbn hsp.1.pos],
                by linarith [card_Ioc_sub_dvd_le (a := a) hbn hsp.1.pos]⟩
            calc (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) * |_|
                ≤ (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) * 1 := by gcongr
              _ = 1 / Real.log ((Y : ℝ) / (p₁ : ℝ)) := mul_one _
              _ ≤ 1 / (Real.log (Y : ℝ) / 2) := one_div_le_one_div_of_le (by positivity) hhalf
              _ = 2 / Real.log (Y : ℝ) := by ring
        _ = (P0.card : ℝ) * (2 / Real.log (Y : ℝ)) := by simp [nsmul_eq_mul]
        _ ≤ Real.sqrt (Y : ℝ) * (2 / Real.log (Y : ℝ)) := by gcongr
        _ = 2 * Real.sqrt (Y : ℝ) / Real.log (Y : ℝ) := by ring
    calc (1 / Real.log (Y : ℝ)) * |_| ≤ (1 / Real.log (Y : ℝ)) * (2 * Real.sqrt (Y : ℝ) / Real.log (Y : ℝ)) := by gcongr
      _ = 2 * Real.sqrt (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 := by ring
  have htail_err : |(1 / Real.log (Y : ℝ)) * ∑ p₁ ∈ P \ P0, (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) *
        (((Ioc a b).filter fun q =>
          p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁).card : ℝ)| ≤
      600 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 3 := by
    have hnn : 0 ≤ (1 / Real.log (Y : ℝ)) * ∑ p₁ ∈ P \ P0, (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) *
        (((Ioc a b).filter fun q =>
          p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁).card : ℝ) := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p₁ hp₁ => ?_)
      have hsp := hP_spec p₁ (mem_sdiff.mp hp₁).1
      have hhalf := log_div_p1_ge_half (by omega) hsp.1.pos (le_of_lt (hsp.2.2.trans_le hdY))
      have hlog_pos : 0 < Real.log ((Y : ℝ) / (p₁ : ℝ)) := by linarith
      exact mul_nonneg (by positivity) (Nat.cast_nonneg _)
    rw [abs_of_nonneg hnn]
    set Rsq := ⌊Real.sqrt (Y : ℝ)⌋₊
    have hRsq16 : 16 ≤ Rsq := by
      refine Nat.le_floor ?_
      rw [Real.le_sqrt (by norm_num) hY_pos.le]
      exact_mod_cast (show 256 ≤ Y by omega)
    have hdiff_sub : P \ P0 ⊆ (Finset.Ioc 0 Rsq).filter Nat.Prime := by
      intro p hp
      have hsp := hP_spec p (mem_sdiff.mp hp).1
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hsp.1.pos, Nat.le_floor ?_⟩, hsp.1⟩
      rw [Real.le_sqrt (Nat.cast_nonneg p) hY_pos.le]
      exact_mod_cast (le_of_lt (hsp.2.2.trans_le hdY))
    have hcard_diff : ((P \ P0).card : ℝ) ≤ 60 * Real.sqrt (Y : ℝ) / Real.log (Y : ℝ) := by
      have h1 := (show ((P \ P0).card : ℝ) ≤ (((Ioc 0 Rsq).filter Nat.Prime).card : ℝ) by
        exact_mod_cast card_le_card hdiff_sub).trans (card_primes_Ioc_le hRsq16)
      have hRsq_le : (Rsq : ℝ) ≤ Real.sqrt (Y : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      have hRsq_ge : (Y : ℝ) ^ (1 / 3 : ℝ) ≤ (Rsq : ℝ) := by
        have hsq32 : 32 ≤ Real.sqrt (Y : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hY_pos.le]; exact_mod_cast (show 1024 ≤ Y by omega)
        have hRsq_gt : Real.sqrt (Y : ℝ) / 2 ≤ (Rsq : ℝ) := by
          linarith [Nat.lt_floor_add_one (Real.sqrt (Y : ℝ))]
        have hY16 : 2 ≤ (Y : ℝ) ^ (1 / 6 : ℝ) := by
          have : (2 : ℝ) ^ (6 : ℕ) ≤ (Y : ℝ) := by exact_mod_cast (show 64 ≤ Y by omega)
          have hr := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 6)
          rwa [← Real.rpow_natCast (2 : ℝ) 6, ← Real.rpow_mul (by norm_num),
            show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
        have hmul : 2 * (Y : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt (Y : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          calc 2 * (Y : ℝ) ^ (1 / 3 : ℝ) ≤ (Y : ℝ) ^ (1 / 6 : ℝ) * (Y : ℝ) ^ (1 / 3 : ℝ) := by gcongr
            _ = (Y : ℝ) ^ ((1 / 6 : ℝ) + 1 / 3) := (Real.rpow_add hY_pos _ _).symm
            _ = (Y : ℝ) ^ (1 / 2 : ℝ) := by norm_num
        linarith
      have hlog_Rsq : Real.log (Y : ℝ) / 3 ≤ Real.log (Rsq : ℝ) := by
        have h := Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) hRsq_ge
        rw [Real.log_rpow hY_pos] at h; linarith
      calc ((P \ P0).card : ℝ) ≤ 20 * (Rsq : ℝ) / Real.log (Rsq : ℝ) := h1
        _ ≤ 20 * Real.sqrt (Y : ℝ) / (Real.log (Y : ℝ) / 3) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hlog_Rsq
        _ = 60 * Real.sqrt (Y : ℝ) / Real.log (Y : ℝ) := by ring
    have hterm_le : ∀ p₁ ∈ P \ P0,
        (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) *
          (((Ioc a b).filter fun q =>
            p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁).card : ℝ) ≤
          10 * Real.sqrt (Y : ℝ) / Real.log (Y : ℝ) := by
      intro p₁ hp₁
      have hsp := hP_spec p₁ (mem_sdiff.mp hp₁).1
      have hgt_c : c < p₁ ^ 2 := hP_diff_lo p₁ hp₁
      have hhalf := log_div_p1_ge_half (by omega) hsp.1.pos (le_of_lt (hsp.2.2.trans_le hdY))
      have hlog_pos : 0 < Real.log ((Y : ℝ) / (p₁ : ℝ)) := by linarith
      have hp1_ge : Real.sqrt (Y : ℝ) / 3 ≤ (p₁ : ℝ) := by
        have h9c : Y ≤ 9 * p₁ ^ 2 := by unfold c boxC at hgt_c; omega
        have h9R : (Y : ℝ) ≤ (3 * (p₁ : ℝ)) ^ 2 := by
          have : (Y : ℝ) ≤ 9 * (p₁ : ℝ) ^ 2 := by exact_mod_cast h9c
          linarith [show (3 * (p₁ : ℝ)) ^ 2 = 9 * (p₁ : ℝ) ^ 2 by ring]
        have hsq := Real.sqrt_le_sqrt h9R
        rw [Real.sqrt_sq (by positivity)] at hsq
        linarith
      have hcard_le : (((Ioc a b).filter fun q =>
            p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁).card : ℝ) ≤
          5 * Real.sqrt (Y : ℝ) := by
        have hsub : ((Ioc a b).filter fun q =>
            p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁) ⊆
            ((Ioc a b).filter fun q => p₁ ∣ n - q) := fun q hq => by
          rcases mem_filter.mp hq with ⟨h1, h2, _, _⟩; exact mem_filter.mpr ⟨h1, h2⟩
        have h1 := (Nat.cast_le.mpr (card_le_card hsub)).trans (card_Ioc_sub_dvd_le (a := a) hbn hsp.1.pos)
        have hba : ((b - a : ℕ) : ℝ) ≤ (Y : ℝ) := by
          exact_mod_cast (show b - a ≤ Y by unfold a b boxA boxB; omega)
        have hdiv : ((b - a : ℕ) : ℝ) / (p₁ : ℝ) ≤ 3 * Real.sqrt (Y : ℝ) := by
          calc ((b - a : ℕ) : ℝ) / (p₁ : ℝ) ≤ (Y : ℝ) / (Real.sqrt (Y : ℝ) / 3) :=
                div_le_div₀ hY_pos.le hba (by positivity) hp1_ge
            _ = 3 * ((Y : ℝ) / Real.sqrt (Y : ℝ)) := by ring
            _ = 3 * Real.sqrt (Y : ℝ) := by
                congr 1; rw [div_eq_iff (Real.sqrt_pos.mpr hY_pos).ne', Real.mul_self_sqrt hY_pos.le]
        have hsq1 : 1 ≤ Real.sqrt (Y : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hY_pos.le]; exact_mod_cast (show 1 ≤ Y by omega)
        linarith
      have hinv_le : 1 / Real.log ((Y : ℝ) / (p₁ : ℝ)) ≤ 2 / Real.log (Y : ℝ) := by
        calc 1 / Real.log ((Y : ℝ) / (p₁ : ℝ)) ≤ 1 / (Real.log (Y : ℝ) / 2) :=
              one_div_le_one_div_of_le (by positivity) hhalf
          _ = 2 / Real.log (Y : ℝ) := by ring
      calc (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) * _
          ≤ (2 / Real.log (Y : ℝ)) * (5 * Real.sqrt (Y : ℝ)) :=
            mul_le_mul hinv_le hcard_le (Nat.cast_nonneg _) (by positivity)
        _ = 10 * Real.sqrt (Y : ℝ) / Real.log (Y : ℝ) := by ring
    calc (1 / Real.log (Y : ℝ)) * ∑ p₁ ∈ P \ P0, _
        ≤ (1 / Real.log (Y : ℝ)) * ∑ _p₁ ∈ P \ P0, (10 * Real.sqrt (Y : ℝ) / Real.log (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
      _ = (1 / Real.log (Y : ℝ)) * (((P \ P0).card : ℝ) * (10 * Real.sqrt (Y : ℝ) / Real.log (Y : ℝ))) := by
          simp [nsmul_eq_mul]
      _ ≤ (1 / Real.log (Y : ℝ)) * ((60 * Real.sqrt (Y : ℝ) / Real.log (Y : ℝ)) *
            (10 * Real.sqrt (Y : ℝ) / Real.log (Y : ℝ))) := by gcongr
      _ = 600 * (Real.sqrt (Y : ℝ) ^ 2) / (Real.log (Y : ℝ)) ^ 3 := by ring
      _ = 600 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 3 := by rw [Real.sq_sqrt hY_pos.le]
  have htri := abs_add_le
    ((1 / Real.log (Y : ℝ)) * (∑ p₁ ∈ P0, (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) *
      (((Ioc a b).filter fun q => p₁ ∣ n - q).card : ℝ)) -
      ((b - a : ℕ) : ℝ) / Real.log (Y : ℝ) * ∑ p₁ ∈ P0, (1 : ℝ) / ((p₁ : ℝ) * Real.log ((Y : ℝ) / (p₁ : ℝ))))
    ((1 / Real.log (Y : ℝ)) * ∑ p₁ ∈ P \ P0, (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) *
      (((Ioc a b).filter fun q => p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁).card : ℝ))
  have hrew2 : (1 / Real.log (Y : ℝ)) * (∑ p₁ ∈ P0, (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) *
        (((Ioc a b).filter fun q => p₁ ∣ n - q).card : ℝ)) +
      (1 / Real.log (Y : ℝ)) * (∑ p₁ ∈ P \ P0, (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) *
        (((Ioc a b).filter fun q => p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁).card : ℝ)) -
      ((b - a : ℕ) : ℝ) / Real.log (Y : ℝ) * ∑ p₁ ∈ P0, (1 : ℝ) / ((p₁ : ℝ) * Real.log ((Y : ℝ) / (p₁ : ℝ))) =
      ((1 / Real.log (Y : ℝ)) * (∑ p₁ ∈ P0, (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) *
        (((Ioc a b).filter fun q => p₁ ∣ n - q).card : ℝ)) -
      ((b - a : ℕ) : ℝ) / Real.log (Y : ℝ) * ∑ p₁ ∈ P0, (1 : ℝ) / ((p₁ : ℝ) * Real.log ((Y : ℝ) / (p₁ : ℝ)))) +
      (1 / Real.log (Y : ℝ)) * (∑ p₁ ∈ P \ P0, (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) *
        (((Ioc a b).filter fun q => p₁ ∣ n - q ∧ max p₁ (c / p₁) < (n - q) / p₁ ∧ (n - q) / p₁ ≤ d / p₁).card : ℝ)) := by
    ring
  rw [hrew2]; linarith

end
end Fb10
