import Mathlib
import Conjectures.TriangleLogSaving.Cp01.IntegralBounds

namespace Conjectures.TriangleLogSaving.Cp01

open Filter Topology

/-- Primes `p` with `A < (p : ℝ) ≤ B` (for `0 ≤ A ≤ B`). -/
noncomputable def primesIn (A B : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime

/-- Number of primes `q` such that `n ≤ 4 * (d * q) < 2 * n`. -/
def primeCountI (n d : ℕ) : ℕ :=
  ((Finset.range n).filter (fun q => q.Prime ∧ n ≤ 4 * (d * q) ∧ 2 * (d * q) < n)).card

lemma mem_primesIn {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {p : ℕ} :
    p ∈ primesIn A B ↔ p.Prime ∧ A < (p : ℝ) ∧ (p : ℝ) ≤ B := by
  unfold primesIn
  rw [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt hA, Nat.le_floor_iff hB]
  tauto

lemma primesIn_card_eq {A B : ℝ} (_hA : 0 ≤ A) (hAB : A ≤ B) :
    (primesIn A B).card = Nat.primeCounting ⌊B⌋₊ - Nat.primeCounting ⌊A⌋₊ := by
  have hfl : ⌊A⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono hAB
  have hpc : ∀ m : ℕ, ((Finset.Ioc 0 m).filter Nat.Prime).card = Nat.primeCounting m := by
    intro m
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hpm⟩, hp⟩; exact ⟨Nat.lt_succ_of_le hpm, hp⟩
    · rintro ⟨hpm, hp⟩; exact ⟨⟨hp.pos, Nat.lt_succ_iff.mp hpm⟩, hp⟩
  have hdisj : Disjoint ((Finset.Ioc 0 ⌊A⌋₊).filter Nat.Prime) (primesIn A B) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [primesIn, Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    omega
  have hunion : ((Finset.Ioc 0 ⌊A⌋₊).filter Nat.Prime) ∪ primesIn A B =
      (Finset.Ioc 0 ⌊B⌋₊).filter Nat.Prime := by
    ext p
    simp only [primesIn, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨h0, h1⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h0, h1.trans hfl⟩, hp⟩
      · exact ⟨⟨hp.pos, h2⟩, hp⟩
    · rintro ⟨⟨h0, h2⟩, hp⟩
      by_cases h1 : p ≤ ⌊A⌋₊
      · exact Or.inl ⟨⟨h0, h1⟩, hp⟩
      · exact Or.inr ⟨⟨Nat.lt_of_not_ge h1, h2⟩, hp⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, hpc ⌊B⌋₊, hpc ⌊A⌋₊] at hcard
  omega

lemma primeCountI_approx_primeCounting {n d : ℕ} (hd : 1 ≤ d) :
    |(primeCountI n d : ℝ) -
      ((Nat.primeCounting ⌊(n : ℝ) / (2 * (d : ℝ))⌋₊ : ℝ) -
       (Nat.primeCounting ⌊(n : ℝ) / (4 * (d : ℝ))⌋₊ : ℝ))| ≤ 2 := by
  set y2 : ℝ := (n : ℝ) / (2 * (d : ℝ))
  set y4 : ℝ := (n : ℝ) / (4 * (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy4_nn : 0 ≤ y4 := by positivity
  have hy42 : y4 ≤ y2 := by
    dsimp only [y4, y2]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hy2_nn : 0 ≤ y2 := hy4_nn.trans hy42
  set S := (Finset.range n).filter (fun q => q.Prime ∧ n ≤ 4 * (d * q) ∧ 2 * (d * q) < n)
  set T := primesIn y4 y2
  have hTcard : (T.card : ℝ) = (Nat.primeCounting ⌊y2⌋₊ : ℝ) - (Nat.primeCounting ⌊y4⌋₊ : ℝ) := by
    rw [primesIn_card_eq hy4_nn hy42]
    have hmono : Nat.primeCounting ⌊y4⌋₊ ≤ Nat.primeCounting ⌊y2⌋₊ :=
      Nat.monotone_primeCounting (Nat.floor_mono hy42)
    exact Nat.cast_sub hmono
  have hS_sub : S ⊆ T ∪ {⌊y4⌋₊} := by
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_range] at hq
    rw [Finset.mem_union, Finset.mem_singleton, mem_primesIn hy4_nn hy2_nn]
    have hq_lo : y4 ≤ (q : ℝ) := by
      dsimp only [y4]
      rw [div_le_iff₀ (by positivity)]
      have h1 : (n : ℝ) ≤ 4 * ((d : ℝ) * (q : ℝ)) := by exact_mod_cast hq.2.2.1
      linarith
    have hq_hi : (q : ℝ) < y2 := by
      dsimp only [y2]
      rw [lt_div_iff₀ (by positivity)]
      have h1 : 2 * ((d : ℝ) * (q : ℝ)) < (n : ℝ) := by exact_mod_cast hq.2.2.2
      linarith
    by_cases heq : q = ⌊y4⌋₊
    · exact Or.inr heq
    · left
      refine ⟨hq.2.1, ?_, hq_hi.le⟩
      have hge : ⌊y4⌋₊ ≤ q := Nat.floor_le_of_le hq_lo
      have hgt : ⌊y4⌋₊ < q := lt_of_le_of_ne hge (Ne.symm heq)
      exact (Nat.floor_lt hy4_nn).mp hgt
  have hT_sub : T ⊆ S ∪ {⌊y2⌋₊} := by
    intro q hq
    rw [mem_primesIn hy4_nn hy2_nn] at hq
    rw [Finset.mem_union, Finset.mem_singleton]
    by_cases heq : q = ⌊y2⌋₊
    · exact Or.inr heq
    · left
      simp only [S, Finset.mem_filter, Finset.mem_range]
      have hq_lt : (q : ℝ) < y2 := by
        have hle : q ≤ ⌊y2⌋₊ := (Nat.le_floor_iff hy2_nn).mpr hq.2.2
        have hlt : q < ⌊y2⌋₊ := lt_of_le_of_ne hle heq
        exact lt_of_lt_of_le (Nat.cast_lt.mpr hlt) (Nat.floor_le hy2_nn)
      have h2dq : 2 * (d * q) < n := by
        have h1 : (q : ℝ) * (2 * (d : ℝ)) < (n : ℝ) := (lt_div_iff₀ (by positivity)).mp hq_lt
        have h2 : ((2 * (d * q) : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
        exact_mod_cast h2
      have h4dq : n ≤ 4 * (d * q) := by
        have h1 : (n : ℝ) < (q : ℝ) * (4 * (d : ℝ)) := (div_lt_iff₀ (by positivity)).mp hq.2.1
        have h2 : (n : ℝ) ≤ ((4 * (d * q) : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h2
      have hq_le_dq : q ≤ d * q := Nat.le_mul_of_pos_left q hd
      refine ⟨by omega, hq.1, h4dq, h2dq⟩
  have h1 : S.card ≤ T.card + 1 := (Finset.card_le_card hS_sub).trans (Finset.card_union_le _ _)
  have h2 : T.card ≤ S.card + 1 := (Finset.card_le_card hT_sub).trans (Finset.card_union_le _ _)
  change |(S.card : ℝ) - _| ≤ 2
  rw [← hTcard, abs_le]
  have h1' : (S.card : ℝ) ≤ (T.card : ℝ) + 1 := by exact_mod_cast h1
  have h2' : (T.card : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast h2
  exact ⟨by linarith, by linarith⟩

/-- Direct PNT consequence: for `x` large, `π(x) / (x / log x)` is within `η` of `1`. -/
lemma eventually_primeCounting_bounds {η : ℝ} (hη : 0 < η) :
    ∃ X0 : ℝ, 4 ≤ X0 ∧ ∀ x : ℝ, X0 ≤ x →
      (1 - η) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1 + η) * (x / Real.log x) := by
  have hEq := Nat.isEquivalent_primeCounting
  have hTend : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (nhds 1) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one] at hEq
    · exact hEq
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact (div_pos (by linarith) (Real.log_pos hx)).ne'
  rw [Metric.tendsto_atTop] at hTend
  obtain ⟨X1, hX1⟩ := hTend η hη
  refine ⟨max 4 X1, le_max_left _ _, fun x hx => ?_⟩
  have hx4 : 4 ≤ x := le_trans (le_max_left _ _) hx
  have hxX1 : X1 ≤ x := le_trans (le_max_right _ _) hx
  have hdist := hX1 x hxX1
  rw [Real.dist_eq, abs_lt] at hdist
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hden_pos : 0 < x / Real.log x := div_pos (by linarith) hlog_pos
  have hlo : (1 - η) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    have := (lt_div_iff₀ hden_pos).mp (by linarith [hdist.1] : 1 - η < (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
    linarith
  have hhi : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1 + η) * (x / Real.log x) := by
    have := (div_lt_iff₀ hden_pos).mp (by linarith [hdist.2] : (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) < 1 + η)
    linarith
  exact ⟨hlo, hhi⟩

/-- PNT for `primeCountI n d`: for `y = n / d` large, `primeCountI n d ≈ y / (4 * log y)`. -/
lemma primeCountI_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ Y0 : ℝ, 16 ≤ Y0 ∧ ∀ n d : ℕ, 1 ≤ d → Y0 ≤ (n : ℝ) / (d : ℝ) →
      (1 - ε) * ((n : ℝ) / (4 * (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ)))) ≤ (primeCountI n d : ℝ) ∧
      (primeCountI n d : ℝ) ≤ (1 + ε) * ((n : ℝ) / (4 * (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ)))) := by
  let η : ℝ := min (1 / 8) (ε / 16)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ ε / 16 := min_le_right _ _
  obtain ⟨X0, hX04, hPNT⟩ := eventually_primeCounting_bounds hη_pos
  -- Ensure `log 4 / log y ≤ η` and `2 / (y / (4 * log y)) ≤ ε / 4`:
  let Y1 : ℝ := max (max 16 (4 * X0)) (max (Real.exp (Real.log 4 / η)) (Real.exp (16 / ε)))
  -- Also ensure `y / log y ≥ 16 / ε`, which holds once `y ≥ (32 / ε)^2` since `log y ≤ 2 * √y`:
  let Y0 : ℝ := max Y1 ((64 / ε) ^ 2)
  refine ⟨Y0, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _), ?_⟩
  intro n d hd hy0
  set y : ℝ := (n : ℝ) / (d : ℝ)
  have hy_Y1 : Y1 ≤ y := le_trans (le_max_left _ _) hy0
  have hy16 : 16 ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy_Y1
  have hy4X0 : 4 * X0 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy_Y1
  have hy_exp1 : Real.exp (Real.log 4 / η) ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy_Y1
  have hy_sq : (64 / ε) ^ 2 ≤ y := le_trans (le_max_right _ _) hy0
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_pos : 0 < y := by linarith
  have hlog_y_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_y_ge : Real.log 4 / η ≤ Real.log y := by
    calc Real.log 4 / η = Real.log (Real.exp (Real.log 4 / η)) := (Real.log_exp _).symm
      _ ≤ Real.log y := Real.log_le_log (Real.exp_pos _) hy_exp1
  have hlog4_div : Real.log 4 / Real.log y ≤ η := by
    rw [div_le_iff₀ hlog_y_pos]
    have := (div_le_iff₀ hη_pos).mp hlog_y_ge
    linarith
  have hlog2_le_log4 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hlog_y4_pos : 0 < Real.log (y / 4) := Real.log_pos (by linarith)
  have hlog_y2_pos : 0 < Real.log (y / 2) := Real.log_pos (by linarith)
  have hlog_y4_eq : Real.log (y / 4) = Real.log y - Real.log 4 := Real.log_div hy_pos.ne' (by norm_num)
  have hlog_y2_eq : Real.log (y / 2) = Real.log y - Real.log 2 := Real.log_div hy_pos.ne' (by norm_num)
  have hratio_y4_ge : 1 - η ≤ Real.log (y / 4) / Real.log y := by
    rw [hlog_y4_eq, sub_div, div_self hlog_y_pos.ne']; linarith
  have hratio_y2_ge : 1 - η ≤ Real.log (y / 2) / Real.log y := by
    rw [hlog_y2_eq, sub_div, div_self hlog_y_pos.ne']
    have : Real.log 2 / Real.log y ≤ Real.log 4 / Real.log y := div_le_div_of_nonneg_right hlog2_le_log4 hlog_y_pos.le
    linarith
  have hinv_y2_le : (1 : ℝ) / Real.log (y / 2) ≤ (1 + 2 * η) / Real.log y := by
    have h1 : (1 - η) * Real.log y ≤ Real.log (y / 2) := by
      have := (le_div_iff₀ hlog_y_pos).mp hratio_y2_ge; linarith
    rw [div_le_div_iff₀ hlog_y2_pos hlog_y_pos]
    have hη_eighth : η ≤ 1 / 8 := min_le_left _ _
    nlinarith [h1, hlog_y_pos, hη_pos, hη_eighth]
  have hinv_y4_le : (1 : ℝ) / Real.log (y / 4) ≤ (1 + 2 * η) / Real.log y := by
    have h1 : (1 - η) * Real.log y ≤ Real.log (y / 4) := by
      have := (le_div_iff₀ hlog_y_pos).mp hratio_y4_ge; linarith
    rw [div_le_div_iff₀ hlog_y4_pos hlog_y_pos]
    have hη_eighth : η ≤ 1 / 8 := min_le_left _ _
    nlinarith [h1, hlog_y_pos, hη_pos, hη_eighth]
  have hinv_y2_ge : (1 : ℝ) / Real.log y ≤ (1 : ℝ) / Real.log (y / 2) :=
    div_le_div_of_nonneg_left zero_le_one hlog_y2_pos (by linarith [hlog_y2_eq, hlog2_pos])
  have hinv_y4_ge : (1 : ℝ) / Real.log y ≤ (1 : ℝ) / Real.log (y / 4) :=
    div_le_div_of_nonneg_left zero_le_one hlog_y4_pos (by linarith [hlog_y4_eq, hlog4_pos])
  have hP2 := hPNT (y / 2) (by linarith)
  have hP4 := hPNT (y / 4) (by linarith)
  have hP2_lo : (1 - η) * (y / (2 * Real.log y)) ≤ (Nat.primeCounting ⌊y / 2⌋₊ : ℝ) := by
    have hstep : y / (2 * Real.log y) ≤ (y / 2) / Real.log (y / 2) := by
      rw [div_eq_mul_one_div (y / 2), show y / (2 * Real.log y) = (y / 2) * (1 / Real.log y) by ring]
      exact mul_le_mul_of_nonneg_left hinv_y2_ge (by positivity)
    exact (mul_le_mul_of_nonneg_left hstep (by linarith [min_le_left (1 / 8 : ℝ) (ε / 16)])).trans hP2.1
  have hP2_hi : (Nat.primeCounting ⌊y / 2⌋₊ : ℝ) ≤ (1 + η) * (1 + 2 * η) * (y / (2 * Real.log y)) := by
    have hstep : (y / 2) / Real.log (y / 2) ≤ (1 + 2 * η) * (y / (2 * Real.log y)) := by
      rw [div_eq_mul_one_div (y / 2), show (1 + 2 * η) * (y / (2 * Real.log y)) = (y / 2) * ((1 + 2 * η) / Real.log y) by ring]
      exact mul_le_mul_of_nonneg_left hinv_y2_le (by positivity)
    exact hP2.2.trans ((mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq (by ring))
  have hP4_lo : (1 - η) * (y / (4 * Real.log y)) ≤ (Nat.primeCounting ⌊y / 4⌋₊ : ℝ) := by
    have hstep : y / (4 * Real.log y) ≤ (y / 4) / Real.log (y / 4) := by
      rw [div_eq_mul_one_div (y / 4), show y / (4 * Real.log y) = (y / 4) * (1 / Real.log y) by ring]
      exact mul_le_mul_of_nonneg_left hinv_y4_ge (by positivity)
    exact (mul_le_mul_of_nonneg_left hstep (by linarith [min_le_left (1 / 8 : ℝ) (ε / 16)])).trans hP4.1
  have hP4_hi : (Nat.primeCounting ⌊y / 4⌋₊ : ℝ) ≤ (1 + η) * (1 + 2 * η) * (y / (4 * Real.log y)) := by
    have hstep : (y / 4) / Real.log (y / 4) ≤ (1 + 2 * η) * (y / (4 * Real.log y)) := by
      rw [div_eq_mul_one_div (y / 4), show (1 + 2 * η) * (y / (4 * Real.log y)) = (y / 4) * ((1 + 2 * η) / Real.log y) by ring]
      exact mul_le_mul_of_nonneg_left hinv_y4_le (by positivity)
    exact hP4.2.trans ((mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq (by ring))
  have h2_small : (2 : ℝ) ≤ (ε / 4) * (y / (4 * Real.log y)) := by
    have hsq_y : 64 / ε ≤ Real.sqrt y := by
      have h1 := Real.sqrt_le_sqrt hy_sq
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hlog_le : Real.log y ≤ 2 * Real.sqrt y := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy_pos)
      have h2 : Real.log (Real.sqrt y) = Real.log y / 2 := Real.log_sqrt hy_pos.le
      linarith
    have hdiv : 32 / ε ≤ y / Real.log y := by
      rw [le_div_iff₀ hlog_y_pos]
      have hsq_eq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
      have hmul : (32 / ε) * (2 * Real.sqrt y) ≤ Real.sqrt y * Real.sqrt y := by
        have hpos_s : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
        calc (32 / ε) * (2 * Real.sqrt y) = (64 / ε) * Real.sqrt y := by ring
          _ ≤ Real.sqrt y * Real.sqrt y := mul_le_mul_of_nonneg_right hsq_y hpos_s
      have hle2 : (32 / ε) * Real.log y ≤ (32 / ε) * (2 * Real.sqrt y) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ ε / 16)
    have hL : (ε / 16) * (32 / ε) = 2 := by field_simp [hε.ne']; ring
    have hR : (ε / 16) * (y / Real.log y) = (ε / 4) * (y / (4 * Real.log y)) := by ring
    linarith
  have happrox := primeCountI_approx_primeCounting (n := n) hd
  have hy2_eq : (n : ℝ) / (2 * (d : ℝ)) = y / 2 := by dsimp only [y]; ring
  have hy4_eq : (n : ℝ) / (4 * (d : ℝ)) = y / 4 := by dsimp only [y]; ring
  have hmain_eq : (n : ℝ) / (4 * (d : ℝ) * Real.log ((n : ℝ) / (d : ℝ))) = y / (4 * Real.log y) := by
    dsimp only [y]; field_simp [hd_pos.ne', hlog_y_pos.ne']
  rw [hy2_eq, hy4_eq, abs_le] at happrox
  rw [hmain_eq]
  set M : ℝ := y / (4 * Real.log y)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hP2_lo' : (1 - η) * (2 * M) ≤ (Nat.primeCounting ⌊y / 2⌋₊ : ℝ) := by
    simpa [M, show 2 * (y / (4 * Real.log y)) = y / (2 * Real.log y) by ring] using hP2_lo
  have hP2_hi' : (Nat.primeCounting ⌊y / 2⌋₊ : ℝ) ≤ (1 + η) * (1 + 2 * η) * (2 * M) := by
    simpa [M, show 2 * (y / (4 * Real.log y)) = y / (2 * Real.log y) by ring] using hP2_hi
  have hη_eighth : η ≤ 1 / 8 := min_le_left _ _
  have hcoeff_lo : 1 - ε ≤ 2 * (1 - η) - (1 + η) * (1 + 2 * η) - ε / 4 := by
    nlinarith only [hη_pos, hη_eighth, hη_le, hε]
  have hcoeff_hi : 2 * (1 + η) * (1 + 2 * η) - (1 - η) + ε / 4 ≤ 1 + ε := by
    nlinarith only [hη_pos, hη_eighth, hη_le, hε]
  have hP4_hi' : (Nat.primeCounting ⌊y / 4⌋₊ : ℝ) ≤ (1 + η) * (1 + 2 * η) * M := hP4_hi
  have hP4_lo' : (1 - η) * M ≤ (Nat.primeCounting ⌊y / 4⌋₊ : ℝ) := hP4_lo
  have h2_small' : (2 : ℝ) ≤ (ε / 4) * M := h2_small
  exact ⟨by nlinarith only [happrox.1, hP2_lo', hP4_hi', h2_small', hcoeff_lo, hM_pos],
    by nlinarith only [happrox.2, hP2_hi', hP4_lo', h2_small', hcoeff_hi, hM_pos]⟩

/-- Elementary harmonic sum comparison `log((b+1)/a) ≤ ∑_{k=a}^b 1/k ≤ log(b/(a-1))`. -/
private lemma harmonic_Icc_bounds {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) ≤ ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ∧
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ≤ Real.log ((b : ℝ) / ((a - 1 : ℕ) : ℝ)) := by
  have hstep : ∀ k : ℕ, 2 ≤ k →
      Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ (1 : ℝ) / (k : ℝ) ∧
      (1 : ℝ) / (k : ℝ) ≤ Real.log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkm_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkm_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : 1 ≤ k := by omega
      exact Nat.cast_sub this
    constructor
    · have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hk_pos)
      have heq : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = (1 : ℝ) / (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']; ring
      linarith
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hkm_pos hk_pos)
      have hneg : -Real.log (((k - 1 : ℕ) : ℝ) / (k : ℝ)) = Real.log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      have heq : 1 - ((k - 1 : ℕ) : ℝ) / (k : ℝ) = (1 : ℝ) / (k : ℝ) := by
        rw [hkm_eq]; field_simp [hk_pos.ne']; ring
      linarith
  induction b with
  | zero => omega
  | succ m ih =>
    by_cases hm : a ≤ m
    · obtain ⟨hlo, hhi⟩ := ih hm
      rw [Finset.sum_Icc_succ_top (by omega : a ≤ m + 1)]
      obtain ⟨hs1, hs2⟩ := hstep (m + 1) (by omega)
      have h1 : Real.log (((m + 1 : ℕ) : ℝ) / (a : ℝ)) +
          Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
          Real.log (((m + 2 : ℕ) : ℝ) / (a : ℝ)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp [(Nat.cast_pos.mpr (by omega : 0 < m + 1)).ne',
          (Nat.cast_pos.mpr (by omega : 0 < a)).ne']
      have h2 : Real.log ((m : ℝ) / ((a - 1 : ℕ) : ℝ)) +
          Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) =
          Real.log (((m + 1 : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ)) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have ham_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [← Real.log_mul (div_pos hm_pos ham_pos).ne' (div_pos (by positivity) hm_pos).ne']
        congr 1; field_simp [hm_pos.ne', ham_pos.ne']
      have hsub_eq : m + 1 - 1 = m := by omega
      rw [hsub_eq] at hs2
      exact ⟨by linarith, by linarith⟩
    · have hEq : m + 1 = a := by omega
      subst hEq
      rw [Finset.Icc_self, Finset.sum_singleton]
      exact hstep (m + 1) ha

/-- Helper: `log (⌊β * log n / d⌋ / (⌊α * log n / d⌋ + s)) → log (β / α)` for `s ∈ {1, -1}`. -/
private lemma log_floor_ratio_tendsto {α β d : ℝ} (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d) :
    Tendsto (fun n : ℕ =>
      Real.log (((⌊β * Real.log (n : ℝ) / d⌋₊ : ℕ) : ℝ) /
        ((⌊α * Real.log (n : ℝ) / d⌋₊ + 1 : ℕ) : ℝ))) atTop (nhds (Real.log (β / α))) ∧
    Tendsto (fun n : ℕ =>
      Real.log (((⌊β * Real.log (n : ℝ) / d⌋₊ : ℕ) : ℝ) /
        ((⌊α * Real.log (n : ℝ) / d⌋₊ - 1 : ℕ) : ℝ))) atTop (nhds (Real.log (β / α))) := by
  have hlogn_tend : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => Real.log (n : ℝ) / d) atTop atTop :=
    hlogn_tend.atTop_div_const hd
  have hfl_tend : ∀ {c : ℝ}, 0 < c →
      Tendsto (fun n : ℕ => ((⌊c * Real.log (n : ℝ) / d⌋₊ : ℕ) : ℝ) / (Real.log (n : ℝ) / d))
        atTop (nhds c) := by
    intro c hc
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop hu :
        Tendsto (fun n : ℕ => (1 : ℝ) / (Real.log (n : ℝ) / d)) atTop (nhds 0)))
    filter_upwards [hu.eventually_gt_atTop 1] with n hn
    rw [Real.norm_eq_abs, abs_le]
    have hu_pos : 0 < Real.log (n : ℝ) / d := by linarith
    have hlogn_ne : Real.log (n : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_div] at hu_pos; linarith
    have hfl1 := Nat.floor_le (by positivity : 0 ≤ c * Real.log (n : ℝ) / d)
    have hfl2 := Nat.lt_floor_add_one (c * Real.log (n : ℝ) / d)
    have hrew : c * Real.log (n : ℝ) / d = c * (Real.log (n : ℝ) / d) := by ring
    constructor
    · rw [le_sub_iff_add_le, show -((1 : ℝ) / (Real.log (n : ℝ) / d)) + c =
          (c * (Real.log (n : ℝ) / d) - 1) / (Real.log (n : ℝ) / d) by field_simp [hu_pos.ne', hlogn_ne, hd.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith [hfl2, hrew]) hu_pos.le
    · rw [sub_le_iff_le_add, show (1 : ℝ) / (Real.log (n : ℝ) / d) + c =
          (c * (Real.log (n : ℝ) / d) + 1) / (Real.log (n : ℝ) / d) by field_simp [hu_pos.ne', hlogn_ne, hd.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith [hfl1, hrew]) hu_pos.le
  have h1 := hfl_tend hβ
  have h0 := hfl_tend hα
  have hinv0 : Tendsto (fun n : ℕ => (1 : ℝ) / (Real.log (n : ℝ) / d)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hu
  have h2_plus : Tendsto (fun n : ℕ =>
      ((⌊α * Real.log (n : ℝ) / d⌋₊ + 1 : ℕ) : ℝ) / (Real.log (n : ℝ) / d)) atTop (nhds α) := by
    have hsum := h0.add hinv0; rw [add_zero] at hsum
    refine hsum.congr fun n => ?_
    push_cast; rw [add_div]
  have h2_minus : Tendsto (fun n : ℕ =>
      ((⌊α * Real.log (n : ℝ) / d⌋₊ - 1 : ℕ) : ℝ) / (Real.log (n : ℝ) / d)) atTop (nhds α) := by
    have hsub := h0.sub hinv0; rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hu.eventually_gt_atTop (1 / α)] with n hn
    have hge1 : 1 ≤ ⌊α * Real.log (n : ℝ) / d⌋₊ := by
      rw [Nat.one_le_floor_iff]
      have := (div_lt_iff₀ hα).mp hn
      linarith [show α * Real.log (n : ℝ) / d = α * (Real.log (n : ℝ) / d) by ring]
    rw [Nat.cast_sub hge1, Nat.cast_one, sub_div]
  have hdiv_plus : Tendsto (fun n : ℕ =>
      ((⌊β * Real.log (n : ℝ) / d⌋₊ : ℕ) : ℝ) / ((⌊α * Real.log (n : ℝ) / d⌋₊ + 1 : ℕ) : ℝ))
      atTop (nhds (β / α)) := by
    refine (h1.div h2_plus hα.ne').congr' ?_
    filter_upwards [hu.eventually_gt_atTop 1] with n hn
    have hu_ne : Real.log (n : ℝ) / d ≠ 0 := (by linarith : 0 < Real.log (n : ℝ) / d).ne'
    dsimp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ hu_ne _ _
  have hdiv_minus : Tendsto (fun n : ℕ =>
      ((⌊β * Real.log (n : ℝ) / d⌋₊ : ℕ) : ℝ) / ((⌊α * Real.log (n : ℝ) / d⌋₊ - 1 : ℕ) : ℝ))
      atTop (nhds (β / α)) := by
    refine (h1.div h2_minus hα.ne').congr' ?_
    filter_upwards [hu.eventually_gt_atTop 1] with n hn
    have hu_ne : Real.log (n : ℝ) / d ≠ 0 := (by linarith : 0 < Real.log (n : ℝ) / d).ne'
    dsimp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ hu_ne _ _
  exact ⟨(Real.continuousAt_log (div_pos hβ hα).ne').tendsto.comp hdiv_plus,
    (Real.continuousAt_log (div_pos hβ hα).ne').tendsto.comp hdiv_minus⟩

/-- Asymptotics of `∑_{n^α < p ≤ n^β} 1 / p → log (β / α)` from PNT via geometric shells. -/
theorem prime_recip_sum_tendsto {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    Tendsto (fun n : ℕ => ∑ p ∈ primesIn ((n : ℝ) ^ α) ((n : ℝ) ^ β), (1 : ℝ) / (p : ℝ))
      atTop (nhds (Real.log (β / α))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set L : ℝ := Real.log (β / α)
  have hL_pos : 0 < L := Real.log_pos (by rwa [one_lt_div hα])
  let η : ℝ := min (1 / 8) (ε / (16 * (L + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le1 : η ≤ 1 / 8 := min_le_left _ _
  have hη_le2 : η ≤ ε / (16 * (L + 1)) := min_le_right _ _
  let r : ℝ := 1 + η
  have hr1 : 1 < r := by dsimp only [r]; linarith
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
  have hlogr_le : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlogr_ge : (r - 1) / r ≤ Real.log r := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos zero_lt_one (by linarith : 0 < r))
    rw [one_div, Real.log_inv] at h1
    have h2 : (r - 1) / r = 1 - r⁻¹ := by field_simp [(by linarith : r ≠ 0)]
    linarith
  -- Choose PNT accuracy `η'` small relative to `r - 1 = η`:
  let η' : ℝ := η * (r - 1) / 8
  have hη'_pos : 0 < η' := by dsimp only [η', r]; positivity
  obtain ⟨X0, hX04, hPNT⟩ := eventually_primeCounting_bounds hη'_pos
  -- Ensure for `x ≥ X1`: `log r / log x ≤ η'`, so `π(r*x) - π(x)` is within `± η` of `(r-1) * x / log x`:
  let X1 : ℝ := max X0 (Real.exp (Real.log r / η'))
  have hshell : ∀ k : ℕ, 1 ≤ k → X1 ≤ r ^ k →
      (1 - η) / r * ((1 : ℝ) / (k : ℝ)) ≤
        ∑ p ∈ primesIn (r ^ k) (r ^ (k + 1)), (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ primesIn (r ^ k) (r ^ (k + 1)), (1 : ℝ) / (p : ℝ) ≤
        (1 + η) * r * ((1 : ℝ) / (k : ℝ)) := by
    intro k hk hxk
    set x : ℝ := r ^ k
    have hx_pos : 0 < x := pow_pos (by linarith) k
    have hx_X0 : X0 ≤ x := le_trans (le_max_left _ _) hxk
    have hrx_X0 : X0 ≤ r * x := hx_X0.trans (le_mul_of_one_le_left hx_pos.le hr1.le)
    have hlogx_eq : Real.log x = (k : ℝ) * Real.log r := Real.log_pow r k
    have hlogx_pos : 0 < Real.log x := by rw [hlogx_eq]; positivity
    have hlogrx_eq : Real.log (r * x) = Real.log x + Real.log r := by
      rw [Real.log_mul (by linarith) hx_pos.ne']; ring
    have hlogrx_pos : 0 < Real.log (r * x) := by linarith
    have hlogr_div : Real.log r / Real.log x ≤ η' := by
      have h1 : Real.log r / η' ≤ Real.log x := by
        calc Real.log r / η' = Real.log (Real.exp (Real.log r / η')) := (Real.log_exp _).symm
          _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hxk)
      rw [div_le_iff₀ hlogx_pos]
      have := (div_le_iff₀ hη'_pos).mp h1
      linarith
    have hP1 := hPNT x hx_X0
    have hP2 := hPNT (r * x) hrx_X0
    have hcard_eq : ((primesIn x (r * x)).card : ℝ) =
        (Nat.primeCounting ⌊r * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
      rw [primesIn_card_eq hx_pos.le (le_mul_of_one_le_left hx_pos.le hr1.le)]
      exact Nat.cast_sub (Nat.monotone_primeCounting (Nat.floor_mono (le_mul_of_one_le_left hx_pos.le hr1.le)))
    have hrx_pow : r ^ (k + 1) = r * x := by dsimp only [x]; rw [pow_succ']
    have hinv_rx_le : (1 : ℝ) / Real.log (r * x) ≤ (1 : ℝ) / Real.log x :=
      div_le_div_of_nonneg_left zero_le_one hlogx_pos (by linarith)
    have hinv_rx_ge : (1 - η') / Real.log x ≤ (1 : ℝ) / Real.log (r * x) := by
      rw [div_le_div_iff₀ hlogx_pos hlogrx_pos]
      have h1 : Real.log r ≤ η' * Real.log x := (div_le_iff₀ hlogx_pos).mp hlogr_div
      have hη'_small : η' ≤ 1 / 8 := by dsimp only [η', r]; nlinarith
      nlinarith [h1, hlogrx_eq, hlogx_pos]
    have hP2_lo : (1 - η') * (1 - η') * r * (x / Real.log x) ≤ (Nat.primeCounting ⌊r * x⌋₊ : ℝ) := by
      have h1 : (1 - η') * (r * x / Real.log x) ≤ r * x / Real.log (r * x) := by
        calc (1 - η') * (r * x / Real.log x) = (r * x) * ((1 - η') / Real.log x) := by ring
          _ ≤ (r * x) * ((1 : ℝ) / Real.log (r * x)) := mul_le_mul_of_nonneg_left hinv_rx_ge (by positivity)
          _ = r * x / Real.log (r * x) := by ring
      have hη'_small : η' ≤ 1 / 8 := by dsimp only [η', r]; nlinarith only [hη_pos, hη_le1]
      exact ((mul_le_mul_of_nonneg_left h1 (by linarith only [hη'_small])).trans hP2.1).trans_eq' (by ring)
    have hP2_hi : (Nat.primeCounting ⌊r * x⌋₊ : ℝ) ≤ (1 + η') * r * (x / Real.log x) := by
      have h1 : r * x / Real.log (r * x) ≤ r * x / Real.log x := by
        calc r * x / Real.log (r * x) = (r * x) * ((1 : ℝ) / Real.log (r * x)) := by ring
          _ ≤ (r * x) * ((1 : ℝ) / Real.log x) := mul_le_mul_of_nonneg_left hinv_rx_le (by positivity)
          _ = r * x / Real.log x := by ring
      exact hP2.2.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))
    have hcard_lo : (1 - η) * (r - 1) * (x / Real.log x) ≤ ((primesIn x (r * x)).card : ℝ) := by
      rw [hcard_eq]
      have hη'_eq : η' = η * η / 8 := by dsimp only [η', r]; ring
      have hsq : 1 - 2 * η' ≤ (1 - η') * (1 - η') := by nlinarith only [hη'_pos]
      have hcoeff : (1 - η) * (r - 1) ≤ (1 - η') * (1 - η') * r - (1 + η') := by
        have h1 : (1 - 2 * η') * r ≤ (1 - η') * (1 - η') * r := mul_le_mul_of_nonneg_right hsq (by linarith only [hr1])
        have h2 : (1 - η) * (r - 1) ≤ (1 - 2 * η') * r - (1 + η') := by
          rw [hη'_eq]; dsimp only [r]; nlinarith only [hη_pos, hη_le1]
        linarith only [h1, h2]
      have hxlog_pos : 0 < x / Real.log x := div_pos hx_pos hlogx_pos
      nlinarith only [hP2_lo, hP1.2, hcoeff, hxlog_pos]
    have hcard_hi : ((primesIn x (r * x)).card : ℝ) ≤ (1 + η) * (r - 1) * (x / Real.log x) := by
      rw [hcard_eq]
      have hη'_eq : η' = η * η / 8 := by dsimp only [η', r]; ring
      have hcoeff : (1 + η') * r - (1 - η') ≤ (1 + η) * (r - 1) := by
        rw [hη'_eq]; dsimp only [r]; nlinarith only [hη_pos, hη_le1]
      have hxlog_pos : 0 < x / Real.log x := div_pos hx_pos hlogx_pos
      nlinarith only [hP2_hi, hP1.1, hcoeff, hxlog_pos]
    have hsum_lo : ((primesIn x (r * x)).card : ℝ) / (r * x) ≤
        ∑ p ∈ primesIn x (r * x), (1 : ℝ) / (p : ℝ) := by
      have h1 : ∑ p ∈ primesIn x (r * x), (1 : ℝ) / (r * x) ≤
          ∑ p ∈ primesIn x (r * x), (1 : ℝ) / (p : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [mem_primesIn hx_pos.le (by positivity)] at hp
        exact div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr hp.1.pos) hp.2.2
      simpa [div_eq_mul_inv] using h1
    have hsum_hi : ∑ p ∈ primesIn x (r * x), (1 : ℝ) / (p : ℝ) ≤
        ((primesIn x (r * x)).card : ℝ) / x := by
      have h1 : ∑ p ∈ primesIn x (r * x), (1 : ℝ) / (p : ℝ) ≤
          ∑ p ∈ primesIn x (r * x), (1 : ℝ) / x := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [mem_primesIn hx_pos.le (by positivity)] at hp
        exact div_le_div_of_nonneg_left zero_le_one hx_pos hp.2.1.le
      simpa [div_eq_mul_inv] using h1
    rw [hrx_pow]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    constructor
    · calc (1 - η) / r * ((1 : ℝ) / (k : ℝ))
          ≤ (1 - η) * ((r - 1) / (r * Real.log r)) * ((1 : ℝ) / (k : ℝ)) := by
            have hfrac : 1 / r ≤ (r - 1) / (r * Real.log r) := by
              rw [div_le_div_iff₀ (by linarith) (by positivity)]
              nlinarith only [hlogr_le, hr1]
            have h1 := mul_le_mul_of_nonneg_left hfrac (by linarith only [hη_le1] : 0 ≤ 1 - η)
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (1 : ℝ) / (k : ℝ))
            have hrew : (1 - η) / r * ((1 : ℝ) / (k : ℝ)) = (1 - η) * (1 / r) * ((1 : ℝ) / (k : ℝ)) := by ring
            linarith only [h2, hrew]
        _ = (1 - η) * (r - 1) * (x / Real.log x) / (r * x) := by
            rw [hlogx_eq]; field_simp [hx_pos.ne', (by linarith : r ≠ 0), hlogr_pos.ne', hk_pos.ne']
        _ ≤ ((primesIn x (r * x)).card : ℝ) / (r * x) :=
            div_le_div_of_nonneg_right hcard_lo (by positivity)
        _ ≤ ∑ p ∈ primesIn x (r * x), (1 : ℝ) / (p : ℝ) := hsum_lo
    · calc ∑ p ∈ primesIn x (r * x), (1 : ℝ) / (p : ℝ)
          ≤ ((primesIn x (r * x)).card : ℝ) / x := hsum_hi
        _ ≤ (1 + η) * (r - 1) * (x / Real.log x) / x :=
            div_le_div_of_nonneg_right hcard_hi hx_pos.le
        _ = (1 + η) * ((r - 1) / Real.log r) * ((1 : ℝ) / (k : ℝ)) := by
            rw [hlogx_eq]; field_simp [hx_pos.ne', hlogr_pos.ne', hk_pos.ne']
        _ ≤ (1 + η) * r * ((1 : ℝ) / (k : ℝ)) := by
            have hfrac : (r - 1) / Real.log r ≤ r := by
              rw [div_le_iff₀ hlogr_pos]
              have := (div_le_iff₀ (by linarith : 0 < r)).mp hlogr_ge
              linarith
            have := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ 1 + η)
            have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (1 : ℝ) / (k : ℝ))
            linarith
  -- Choose `N0` large so that `r^{k1} ≥ X1`, `k1 ≥ 4`, and `log((k2)/(k1+1))` & `log((k2)/(k1-1))` are within `η` of `L`:
  have hlogn_tend : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨hK_lo_tend, hK_hi_tend⟩ := log_floor_ratio_tendsto hα (lt_trans hα hαβ) hlogr_pos
  have hev : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧
      (max 4 ((Real.log (max 1 X1) + Real.log r) / Real.log r) ≤ α * Real.log (n : ℝ) / Real.log r) ∧
      (3 ≤ (β - α) * Real.log (n : ℝ) / Real.log r) ∧
      L - η ≤ Real.log (((⌊β * Real.log (n : ℝ) / Real.log r⌋₊ : ℕ) : ℝ) /
        ((⌊α * Real.log (n : ℝ) / Real.log r⌋₊ + 1 : ℕ) : ℝ)) ∧
      Real.log (((⌊β * Real.log (n : ℝ) / Real.log r⌋₊ : ℕ) : ℝ) /
        ((⌊α * Real.log (n : ℝ) / Real.log r⌋₊ - 1 : ℕ) : ℝ)) ≤ L + η := by
    have h1 : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
    have h2 : ∀ᶠ n : ℕ in atTop,
        max 4 ((Real.log (max 1 X1) + Real.log r) / Real.log r) ≤ α * Real.log (n : ℝ) / Real.log r := by
      have ht : Tendsto (fun n : ℕ => α * Real.log (n : ℝ) / Real.log r) atTop atTop :=
        (hlogn_tend.const_mul_atTop hα).atTop_div_const hlogr_pos
      exact ht.eventually_ge_atTop _
    have h3 : ∀ᶠ n : ℕ in atTop, 3 ≤ (β - α) * Real.log (n : ℝ) / Real.log r := by
      have ht : Tendsto (fun n : ℕ => (β - α) * Real.log (n : ℝ) / Real.log r) atTop atTop :=
        (hlogn_tend.const_mul_atTop (by linarith)).atTop_div_const hlogr_pos
      exact ht.eventually_ge_atTop 3
    have h4 : ∀ᶠ n : ℕ in atTop,
        L - η ≤ Real.log (((⌊β * Real.log (n : ℝ) / Real.log r⌋₊ : ℕ) : ℝ) /
          ((⌊α * Real.log (n : ℝ) / Real.log r⌋₊ + 1 : ℕ) : ℝ)) :=
      hK_lo_tend.eventually (le_mem_nhds (by linarith : L - η < L))
    have h5 : ∀ᶠ n : ℕ in atTop,
        Real.log (((⌊β * Real.log (n : ℝ) / Real.log r⌋₊ : ℕ) : ℝ) /
          ((⌊α * Real.log (n : ℝ) / Real.log r⌋₊ - 1 : ℕ) : ℝ)) ≤ L + η :=
      hK_hi_tend.eventually (ge_mem_nhds (by linarith : L < L + η))
    filter_upwards [h1, h2, h3, h4, h5] with n hn1 hn2 hn3 hn4 hn5
    exact ⟨hn1, hn2, hn3, hn4, hn5⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨hn2, hk1_big, hgap_big, hlog_lo, hlog_hi⟩ := hN0 n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set k1 := ⌊α * Real.log (n : ℝ) / Real.log r⌋₊
  set k2 := ⌊β * Real.log (n : ℝ) / Real.log r⌋₊
  have hk1_ge4 : 4 ≤ k1 := (Nat.le_floor_iff (by positivity)).mpr (le_trans (le_max_left _ _) hk1_big)
  have hk12 : k1 + 1 ≤ k2 - 1 := by
    have hfl1 := Nat.floor_le (by positivity : 0 ≤ α * Real.log (n : ℝ) / Real.log r)
    have hfl2 := Nat.lt_floor_add_one (β * Real.log (n : ℝ) / Real.log r)
    have hdiff : 3 ≤ β * Real.log (n : ℝ) / Real.log r - α * Real.log (n : ℝ) / Real.log r := by
      linarith [show (β - α) * Real.log (n : ℝ) / Real.log r =
        β * Real.log (n : ℝ) / Real.log r - α * Real.log (n : ℝ) / Real.log r by ring]
    have hcast : (k1 : ℝ) + 2 < (k2 : ℝ) := by linarith
    have : k1 + 2 < k2 := by exact_mod_cast hcast
    omega
  have hrk1_ge_X1 : X1 ≤ r ^ k1 := by
    have hfl := Nat.lt_floor_add_one (α * Real.log (n : ℝ) / Real.log r)
    have hle : (Real.log (max 1 X1) + Real.log r) / Real.log r ≤ (k1 : ℝ) + 1 :=
      (le_trans (le_max_right _ _) hk1_big).trans hfl.le
    have hlog_le : Real.log (max 1 X1) ≤ (k1 : ℝ) * Real.log r := by
      have := (div_le_iff₀ hlogr_pos).mp hle
      linarith
    calc X1 ≤ max 1 X1 := le_max_right _ _
      _ = Real.exp (Real.log (max 1 X1)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((k1 : ℝ) * Real.log r) := Real.exp_le_exp.mpr hlog_le
      _ = r ^ k1 := by rw [← Real.log_pow, Real.exp_log (pow_pos (by linarith) k1)]
  have hrk1_le_na : r ^ k1 ≤ (n : ℝ) ^ α := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ α * Real.log (n : ℝ) / Real.log r)
    have hlog : (k1 : ℝ) * Real.log r ≤ α * Real.log (n : ℝ) := by
      have := (le_div_iff₀ hlogr_pos).mp hfl; linarith
    calc r ^ k1 = Real.exp ((k1 : ℝ) * Real.log r) := by rw [← Real.log_pow, Real.exp_log (pow_pos (by linarith) k1)]
      _ ≤ Real.exp (α * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hlog
      _ = (n : ℝ) ^ α := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  have hna_lt_rk1 : (n : ℝ) ^ α < r ^ (k1 + 1) := by
    have hfl := Nat.lt_floor_add_one (α * Real.log (n : ℝ) / Real.log r)
    have hlog : α * Real.log (n : ℝ) < ((k1 + 1 : ℕ) : ℝ) * Real.log r := by
      push_cast; have := (div_lt_iff₀ hlogr_pos).mp hfl; linarith
    calc (n : ℝ) ^ α = Real.exp (α * Real.log (n : ℝ)) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
      _ < Real.exp (((k1 + 1 : ℕ) : ℝ) * Real.log r) := Real.exp_lt_exp.mpr hlog
      _ = r ^ (k1 + 1) := by rw [← Real.log_pow, Real.exp_log (pow_pos (by linarith) _)]
  have hrk2_le_nb : r ^ k2 ≤ (n : ℝ) ^ β := by
    have hβ_pos : 0 < β := lt_trans hα hαβ
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hfl := Nat.floor_le (by positivity : 0 ≤ β * Real.log (n : ℝ) / Real.log r)
    have hlog : (k2 : ℝ) * Real.log r ≤ β * Real.log (n : ℝ) := by
      have := (le_div_iff₀ hlogr_pos).mp hfl; linarith
    calc r ^ k2 = Real.exp ((k2 : ℝ) * Real.log r) := by rw [← Real.log_pow, Real.exp_log (pow_pos (by linarith) k2)]
      _ ≤ Real.exp (β * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hlog
      _ = (n : ℝ) ^ β := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  have hnb_lt_rk2 : (n : ℝ) ^ β < r ^ (k2 + 1) := by
    have hfl := Nat.lt_floor_add_one (β * Real.log (n : ℝ) / Real.log r)
    have hlog : β * Real.log (n : ℝ) < ((k2 + 1 : ℕ) : ℝ) * Real.log r := by
      push_cast; have := (div_lt_iff₀ hlogr_pos).mp hfl; linarith
    calc (n : ℝ) ^ β = Real.exp (β * Real.log (n : ℝ)) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
      _ < Real.exp (((k2 + 1 : ℕ) : ℝ) * Real.log r) := Real.exp_lt_exp.mpr hlog
      _ = r ^ (k2 + 1) := by rw [← Real.log_pow, Real.exp_log (pow_pos (by linarith) _)]
  -- Disjointness of consecutive geometric shells:
  have hpw : ∀ (S : Finset ℕ), (S : Set ℕ).PairwiseDisjoint (fun k => primesIn (r ^ k) (r ^ (k + 1))) := by
    intro S i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    rw [mem_primesIn (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)] at hpi hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : r ^ (i + 1) ≤ r ^ j := pow_le_pow_right₀ hr1.le hlt
      linarith [hpi.2.2, hpj.2.1]
    · have hle : r ^ (j + 1) ≤ r ^ i := pow_le_pow_right₀ hr1.le hgt
      linarith [hpj.2.2, hpi.2.1]
  have hsub_lo : (Finset.Icc (k1 + 1) (k2 - 1)).biUnion (fun k => primesIn (r ^ k) (r ^ (k + 1))) ⊆
      primesIn ((n : ℝ) ^ α) ((n : ℝ) ^ β) := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨k, hk, hpk⟩
    rw [Finset.mem_Icc] at hk
    rw [mem_primesIn (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)] at hpk
    rw [mem_primesIn (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)]
    have h1 : r ^ (k1 + 1) ≤ r ^ k := pow_le_pow_right₀ hr1.le hk.1
    have h2 : r ^ (k + 1) ≤ r ^ k2 := pow_le_pow_right₀ hr1.le (by omega)
    exact ⟨hpk.1, lt_of_lt_of_le hna_lt_rk1 (h1.trans hpk.2.1.le), hpk.2.2.trans (h2.trans hrk2_le_nb)⟩
  have hsub_hi : primesIn ((n : ℝ) ^ α) ((n : ℝ) ^ β) ⊆
      (Finset.Icc k1 k2).biUnion (fun k => primesIn (r ^ k) (r ^ (k + 1))) := by
    intro p hp
    rw [mem_primesIn (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)] at hp
    rw [Finset.mem_biUnion]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.1.pos
    have h1 : r ^ k1 < (p : ℝ) := lt_of_le_of_lt hrk1_le_na hp.2.1
    have h2 : (p : ℝ) < r ^ (k2 + 1) := lt_of_le_of_lt hp.2.2 hnb_lt_rk2
    -- Take `k = ⌊log p / log r⌋₊` (or `k - 1` if `p = r^k`):
    -- Actually, find the largest `k ≤ k2` with `r^k < p`:
    have hex : ∃ k ∈ Finset.Icc k1 k2, r ^ k < (p : ℝ) ∧ (p : ℝ) ≤ r ^ (k + 1) := by
      have hne : ((Finset.Icc k1 k2).filter (fun k => r ^ k < (p : ℝ))).Nonempty :=
        ⟨k1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, h1⟩⟩
      let k := ((Finset.Icc k1 k2).filter (fun k => r ^ k < (p : ℝ))).max' hne
      have hk_mem := Finset.max'_mem _ hne
      rw [Finset.mem_filter, Finset.mem_Icc] at hk_mem
      refine ⟨k, Finset.mem_Icc.mpr hk_mem.1, hk_mem.2, ?_⟩
      by_cases hkeq : k = k2
      · rw [hkeq]; exact h2.le
      · by_contra hgt
        push Not at hgt
        have hmem_succ : k + 1 ∈ (Finset.Icc k1 k2).filter (fun j => r ^ j < (p : ℝ)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgt⟩
        have hle := Finset.le_max' _ (k + 1) hmem_succ
        omega
    rcases hex with ⟨k, hk, hlo_p, hhi_p⟩
    exact ⟨k, hk, (mem_primesIn (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)).mpr ⟨hp.1, hlo_p, hhi_p⟩⟩
  have hsum_ge : (1 - η) / r * (L - η) ≤ ∑ p ∈ primesIn ((n : ℝ) ^ α) ((n : ℝ) ^ β), (1 : ℝ) / (p : ℝ) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) hsub_lo (fun p _ _ => by positivity)
    rw [Finset.sum_biUnion (hpw _)] at h1
    have h2 : ∑ k ∈ Finset.Icc (k1 + 1) (k2 - 1), (1 - η) / r * ((1 : ℝ) / (k : ℝ)) ≤
        ∑ k ∈ Finset.Icc (k1 + 1) (k2 - 1), ∑ p ∈ primesIn (r ^ k) (r ^ (k + 1)), (1 : ℝ) / (p : ℝ) := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      exact (hshell k (by omega) (hrk1_ge_X1.trans (pow_le_pow_right₀ hr1.le (by omega)))).1
    rw [← Finset.mul_sum] at h2
    have hharm := (harmonic_Icc_bounds (a := k1 + 1) (b := k2 - 1) (by omega) hk12).1
    have hsub1 : k2 - 1 + 1 = k2 := by omega
    rw [hsub1] at hharm
    have h3 : (1 - η) / r * (L - η) ≤ (1 - η) / r * ∑ k ∈ Finset.Icc (k1 + 1) (k2 - 1), (1 : ℝ) / (k : ℝ) :=
      mul_le_mul_of_nonneg_left (hlog_lo.trans hharm) (div_nonneg (by linarith only [hη_le1]) (by linarith only [hr1]))
    exact (h3.trans h2).trans h1
  have hsum_le : ∑ p ∈ primesIn ((n : ℝ) ^ α) ((n : ℝ) ^ β), (1 : ℝ) / (p : ℝ) ≤ (1 + η) * r * (L + η) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) hsub_hi (fun p _ _ => by positivity)
    rw [Finset.sum_biUnion (hpw _)] at h1
    have h2 : ∑ k ∈ Finset.Icc k1 k2, ∑ p ∈ primesIn (r ^ k) (r ^ (k + 1)), (1 : ℝ) / (p : ℝ) ≤
        ∑ k ∈ Finset.Icc k1 k2, (1 + η) * r * ((1 : ℝ) / (k : ℝ)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      exact (hshell k (by omega) (hrk1_ge_X1.trans (pow_le_pow_right₀ hr1.le hk.1))).2
    rw [← Finset.mul_sum] at h2
    have hharm := (harmonic_Icc_bounds (a := k1) (b := k2) (by omega) (by omega)).2
    have h3 : (1 + η) * r * ∑ k ∈ Finset.Icc k1 k2, (1 : ℝ) / (k : ℝ) ≤ (1 + η) * r * (L + η) :=
      mul_le_mul_of_nonneg_left (hharm.trans hlog_hi) (mul_nonneg (by linarith only [hη_pos]) (by linarith only [hr1]))
    exact (h1.trans h2).trans h3
  have hηL : η * (L + 1) ≤ ε / 16 := by
    have := (le_div_iff₀ (by positivity : 0 < 16 * (L + 1))).mp hη_le2
    linarith only [this]
  rw [Real.dist_eq, abs_lt]
  have hlo_lt : L - ε < (1 - η) / r * (L - η) := by
    have h1 : 1 - 2 * η ≤ (1 - η) / r := by
      rw [le_div_iff₀ (by linarith only [hr1] : 0 < r)]
      dsimp only [r]; nlinarith only [hη_pos, hη_le1]
    have h1_le : (1 - η) / r ≤ 1 := (div_le_one (by linarith only [hr1])).mpr (by dsimp only [r]; linarith only [hη_pos])
    by_cases hLη : 0 ≤ L - η
    · have h2 : (1 - 2 * η) * (L - η) ≤ (1 - η) / r * (L - η) := mul_le_mul_of_nonneg_right h1 hLη
      nlinarith only [h2, hη_pos, hη_le1, hηL, hL_pos, hε]
    · have hneg : L - η < 0 := lt_of_not_ge hLη
      have h2 : L - η ≤ (1 - η) / r * (L - η) := by nlinarith only [h1_le, hneg]
      nlinarith only [h2, hη_pos, hηL, hL_pos, hε]
  have hhi_lt : (1 + η) * r * (L + η) < L + ε := by
    have hr_sq : (1 + η) * r ≤ 1 + 3 * η := by dsimp only [r]; nlinarith only [hη_pos, hη_le1]
    have hmul : (1 + η) * r * (L + η) ≤ (1 + 3 * η) * (L + η) := mul_le_mul_of_nonneg_right hr_sq (by linarith only [hL_pos, hη_pos])
    nlinarith only [hmul, hη_pos, hη_le1, hηL, hL_pos, hε]
  exact ⟨by linarith only [hlo_lt, hsum_ge], by linarith only [hhi_lt, hsum_le]⟩

/-- Semiprime count `∑_{n^α < p ≤ n^β} primeCountI n p` divided by `n / (4 log n)` tends to
`log (β / (1 - β)) - log (α / (1 - α))`. -/
theorem semiprime_box_tendsto {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ1 : β < 1) :
    Tendsto (fun n : ℕ =>
      (∑ p ∈ primesIn ((n : ℝ) ^ α) ((n : ℝ) ^ β), (primeCountI n p : ℝ)) /
        ((n : ℝ) / (4 * Real.log (n : ℝ))))
      atTop (nhds (Real.log (β / (1 - β)) - Real.log (α / (1 - α)))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set Ival : ℝ := Real.log (β / (1 - β)) - Real.log (α / (1 - α))
  have hIval_eq : ∫ t in α..β, (1 : ℝ) / (t * (1 - t)) = Ival :=
    integral_inv_a_one_sub_a hα hβ1 hαβ.le
  -- Choose integer M so `(β - α) / (M * α) * (1/(1-β) - 1/(1-α)) < ε / 4`:
  let Cgap : ℝ := ((β - α) / α) * (1 / (1 - β) - 1 / (1 - α))
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max 1 (4 * Cgap / ε))
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
    exact_mod_cast this.le
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let t : ℕ → ℝ := fun j => α + (j : ℝ) * ((β - α) / (M : ℝ))
  have ht0 : t 0 = α := by simp [t]
  have htM : t M = β := by dsimp only [t]; field_simp [hM_pos.ne']; ring
  have ht_mono : ∀ j : ℕ, t j < t (j + 1) := fun j => by
    dsimp only [t]; push_cast
    have : 0 < (β - α) / (M : ℝ) := div_pos (by linarith) hM_pos
    linarith
  have ht_le : ∀ j ≤ M, α ≤ t j ∧ t j ≤ β := fun j hj => by
    dsimp only [t]
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hj_le : (j : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hj
    have hstep : 0 < (β - α) / (M : ℝ) := div_pos (by linarith) hM_pos
    constructor
    · nlinarith
    · have : (j : ℝ) * ((β - α) / (M : ℝ)) ≤ (M : ℝ) * ((β - α) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hj_le hstep.le
      rw [mul_div_cancel₀ _ hM_pos.ne'] at this; linarith
  -- Sum of `log(t(j+1)/t(j)) * (1/(1-t(j)))` ≤ Ival ≤ sum of `log(t(j+1)/t(j)) * (1/(1-t(j+1)))`:
  have hIval_sand :
      ∑ j ∈ Finset.range M, (1 / (1 - t j)) * Real.log (t (j + 1) / t j) ≤ Ival ∧
      Ival ≤ ∑ j ∈ Finset.range M, (1 / (1 - t (j + 1))) * Real.log (t (j + 1) / t j) := by
    have hsplit : Ival = ∑ j ∈ Finset.range M, ∫ x in t j..t (j + 1), (1 : ℝ) / (x * (1 - x)) := by
      have htele : ∀ m ≤ M,
          ∑ j ∈ Finset.range m, ∫ x in t j..t (j + 1), (1 : ℝ) / (x * (1 - x)) =
          Real.log (t m / (1 - t m)) - Real.log (α / (1 - α)) := by
        intro m hm
        induction m with
        | zero => simp [ht0]
        | succ k ih =>
          rw [Finset.sum_range_succ, ih (by omega)]
          have hk0 : 0 < t k := lt_of_lt_of_le hα (ht_le k (by omega)).1
          have hk1 : t (k + 1) < 1 := lt_of_le_of_lt (ht_le (k + 1) hm).2 hβ1
          rw [integral_inv_a_one_sub_a hk0 hk1 (ht_mono k).le]; ring
      rw [htele M le_rfl, htM]
    rw [hsplit]
    have hpiece : ∀ j ∈ Finset.range M,
        (1 / (1 - t j)) * Real.log (t (j + 1) / t j) ≤ ∫ x in t j..t (j + 1), (1 : ℝ) / (x * (1 - x)) ∧
        ∫ x in t j..t (j + 1), (1 : ℝ) / (x * (1 - x)) ≤ (1 / (1 - t (j + 1))) * Real.log (t (j + 1) / t j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hj0 : 0 < t j := lt_of_lt_of_le hα (ht_le j (by omega)).1
      have hj1 : t (j + 1) < 1 := lt_of_le_of_lt (ht_le (j + 1) (by omega)).2 hβ1
      have hlt : t j ≤ t (j + 1) := (ht_mono j).le
      have hint_inv : ∫ x in t j..t (j + 1), (1 : ℝ) / x = Real.log (t (j + 1) / t j) := by
        rw [integral_one_div_of_pos hj0 (lt_of_lt_of_le hj0 hlt)]
      have hcont_inv : ContinuousOn (fun x : ℝ => (1 : ℝ) / x) (Set.uIcc (t j) (t (j + 1))) := by
        rw [Set.uIcc_of_le hlt]
        exact ContinuousOn.div continuousOn_const continuousOn_id fun x hx => by
          show x ≠ 0; linarith [hx.1, hj0]
      have hcont_full : ContinuousOn (fun x : ℝ => (1 : ℝ) / (x * (1 - x))) (Set.uIcc (t j) (t (j + 1))) := by
        rw [Set.uIcc_of_le hlt]
        have hden : Continuous (fun x : ℝ => x * (1 - x)) :=
          continuous_id.mul (continuous_const.sub continuous_id)
        refine ContinuousOn.div continuousOn_const hden.continuousOn fun x hx => ?_
        have hx0 : 0 < x := by linarith [hx.1, hj0]
        have hx1 : 0 < 1 - x := by linarith [hx.2, hj1]
        exact (mul_pos hx0 hx1).ne'
      constructor
      · rw [← hint_inv, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hlt (hcont_inv.const_mul _).intervalIntegrable hcont_full.intervalIntegrable ?_
        intro x hx
        have hx0 : 0 < x := by linarith [hx.1, hj0]
        have hx1 : 0 < 1 - x := by linarith [hx.2, hj1]
        have h1j : 0 < 1 - t j := by linarith [hx.1, hx1]
        have heq : (1 / (1 - t j)) * (1 / x) = 1 / (x * (1 - t j)) := by field_simp [hx0.ne', h1j.ne']
        rw [heq]
        exact div_le_div_of_nonneg_left zero_le_one (mul_pos hx0 hx1) (mul_le_mul_of_nonneg_left (by linarith [hx.1]) hx0.le)
      · rw [← hint_inv, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hlt hcont_full.intervalIntegrable (hcont_inv.const_mul _).intervalIntegrable ?_
        intro x hx
        have hx0 : 0 < x := by linarith [hx.1, hj0]
        have hx1 : 0 < 1 - x := by linarith [hx.2, hj1]
        have h1j1 : 0 < 1 - t (j + 1) := by linarith [hj1]
        have heq : (1 / (1 - t (j + 1))) * (1 / x) = 1 / (x * (1 - t (j + 1))) := by field_simp [hx0.ne', h1j1.ne']
        rw [heq]
        exact div_le_div_of_nonneg_left zero_le_one (mul_pos hx0 h1j1) (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hx0.le)
    exact ⟨Finset.sum_le_sum fun j hj => (hpiece j hj).1, Finset.sum_le_sum fun j hj => (hpiece j hj).2⟩
  have hdiff_small :
      (∑ j ∈ Finset.range M, (1 / (1 - t (j + 1))) * Real.log (t (j + 1) / t j)) -
      (∑ j ∈ Finset.range M, (1 / (1 - t j)) * Real.log (t (j + 1) / t j)) < ε / 4 := by
    rw [← Finset.sum_sub_distrib]
    have hlog_bd : ∀ j ∈ Finset.range M, Real.log (t (j + 1) / t j) ≤ (β - α) / ((M : ℝ) * α) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hj0 : α ≤ t j := (ht_le j (by omega)).1
      have h1 := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hα (ht_le (j + 1) (by omega)).1) (lt_of_lt_of_le hα hj0))
      have hdiff : t (j + 1) / t j - 1 = ((β - α) / (M : ℝ)) / t j := by
        have hstep : t (j + 1) - t j = (β - α) / (M : ℝ) := by dsimp only [t]; push_cast; ring
        have htne : t j ≠ 0 := (lt_of_lt_of_le hα hj0).ne'
        rw [← hstep]; field_simp [htne]
      calc Real.log (t (j + 1) / t j) ≤ ((β - α) / (M : ℝ)) / t j := by linarith
        _ ≤ ((β - α) / (M : ℝ)) / α := div_le_div_of_nonneg_left (by positivity) hα hj0
        _ = (β - α) / ((M : ℝ) * α) := by ring
    have htele : ∑ j ∈ Finset.range M, ((1 / (1 - t (j + 1))) - (1 / (1 - t j))) =
        1 / (1 - β) - 1 / (1 - α) := by
      rw [Finset.sum_range_sub (fun j => 1 / (1 - t j)) M, htM, ht0]
    have hsum_le : ∑ j ∈ Finset.range M,
        ((1 / (1 - t (j + 1))) * Real.log (t (j + 1) / t j) - (1 / (1 - t j)) * Real.log (t (j + 1) / t j)) ≤
        ((β - α) / ((M : ℝ) * α)) * (1 / (1 - β) - 1 / (1 - α)) := by
      rw [← htele, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← sub_mul]
      have hsub_nn : 0 ≤ 1 / (1 - t (j + 1)) - 1 / (1 - t j) := by
        rw [Finset.mem_range] at hj
        have h1 : 0 < 1 - t (j + 1) := by linarith [(ht_le (j + 1) (by omega)).2]
        have := div_le_div_of_nonneg_left zero_le_one h1 (by linarith [ht_mono j] : 1 - t (j + 1) ≤ 1 - t j)
        linarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hlog_bd j hj) hsub_nn
    have hlt_eps : ((β - α) / ((M : ℝ) * α)) * (1 / (1 - β) - 1 / (1 - α)) < ε / 4 := by
      have h1 : 4 * Cgap / ε < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_gt
      have h2 := (div_lt_iff₀ hε).mp h1
      have hrew : ((β - α) / ((M : ℝ) * α)) * (1 / (1 - β) - 1 / (1 - α)) = Cgap / (M : ℝ) := by
        dsimp only [Cgap]; ring
      rw [hrew, div_lt_iff₀ hM_pos]; linarith
    exact lt_of_le_of_lt hsum_le hlt_eps
  -- Now apply `primeCountI_bounds` and `prime_recip_sum_tendsto` on each of the `M` pieces:
  let S_hi : ℝ := ∑ j ∈ Finset.range M, (1 / (1 - t (j + 1))) * Real.log (t (j + 1) / t j)
  have hS_hi_pos : 0 < S_hi := by
    have hIpos : 0 < Ival := by
      dsimp only [Ival]
      have h1 : α / (1 - α) < β / (1 - β) := by
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
      exact sub_pos.mpr (Real.log_lt_log (div_pos hα (by linarith)) h1)
    linarith [hIval_sand.2]
  let δ : ℝ := min (1 / 4) (ε / (16 * (S_hi + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le2 : δ ≤ ε / (16 * (S_hi + 1)) := min_le_right _ _
  obtain ⟨Y0, hY0_16, hPC⟩ := primeCountI_bounds hδ_pos
  have hpiece_ev : ∀ j ∈ Finset.range M, ∀ᶠ n : ℕ in atTop,
      (1 - δ) * Real.log (t (j + 1) / t j) ≤
        ∑ p ∈ primesIn ((n : ℝ) ^ (t j)) ((n : ℝ) ^ (t (j + 1))), (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ primesIn ((n : ℝ) ^ (t j)) ((n : ℝ) ^ (t (j + 1))), (1 : ℝ) / (p : ℝ) ≤
        (1 + δ) * Real.log (t (j + 1) / t j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj0 : 0 < t j := lt_of_lt_of_le hα (ht_le j (by omega)).1
    have hlog_pos : 0 < Real.log (t (j + 1) / t j) := Real.log_pos (by rw [one_lt_div hj0]; exact ht_mono j)
    have htend := prime_recip_sum_tendsto hj0 (ht_mono j)
    filter_upwards [htend.eventually (Metric.ball_mem_nhds _ (mul_pos hδ_pos hlog_pos))] with n hn
    rw [Real.dist_eq, abs_lt] at hn
    exact ⟨by linarith, by linarith⟩
  have hall_ev : ∀ᶠ n : ℕ in atTop,
      (2 ≤ n ∧ Y0 ≤ (n : ℝ) ^ (1 - β)) ∧
      ∀ j ∈ Finset.range M,
        (1 - δ) * Real.log (t (j + 1) / t j) ≤
          ∑ p ∈ primesIn ((n : ℝ) ^ (t j)) ((n : ℝ) ^ (t (j + 1))), (1 : ℝ) / (p : ℝ) ∧
        ∑ p ∈ primesIn ((n : ℝ) ^ (t j)) ((n : ℝ) ^ (t (j + 1))), (1 : ℝ) / (p : ℝ) ≤
          (1 + δ) * Real.log (t (j + 1) / t j) := by
    have hbase : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ Y0 ≤ (n : ℝ) ^ (1 - β) := by
      have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - β)) atTop atTop :=
        (tendsto_rpow_atTop (by linarith : 0 < 1 - β)).comp tendsto_natCast_atTop_atTop
      exact (eventually_ge_atTop 2).and (ht.eventually_ge_atTop Y0)
    exact hbase.and ((Finset.eventually_all (Finset.range M)).mpr hpiece_ev)
  rw [Filter.eventually_atTop] at hall_ev
  obtain ⟨N0, hN0⟩ := hall_ev
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨⟨hn2, hny⟩, hrec⟩ := hN0 n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hscale_pos : 0 < (n : ℝ) / (4 * Real.log (n : ℝ)) := by positivity
  -- Partition `primesIn (n^α) (n^β)` into the `M` disjoint pieces:
  have hpw : ((Finset.range M : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j => primesIn ((n : ℝ) ^ (t j)) ((n : ℝ) ^ (t (j + 1)))) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    rw [mem_primesIn (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)] at hpi hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (n : ℝ) ^ (t (i + 1)) ≤ (n : ℝ) ^ (t j) := by
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_
        dsimp only [t]
        have hij' : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hlt
        have hstep : 0 < (β - α) / (M : ℝ) := div_pos (sub_pos.mpr hαβ) hM_pos
        nlinarith only [hij', hstep]
      linarith only [hpi.2.2, hpj.2.1, hle]
    · have hle : (n : ℝ) ^ (t (j + 1)) ≤ (n : ℝ) ^ (t i) := by
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_
        dsimp only [t]
        have hij' : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hgt
        have hstep : 0 < (β - α) / (M : ℝ) := div_pos (sub_pos.mpr hαβ) hM_pos
        nlinarith only [hij', hstep]
      linarith only [hpj.2.2, hpi.2.1, hle]
  have hunion : (Finset.range M).biUnion (fun j => primesIn ((n : ℝ) ^ (t j)) ((n : ℝ) ^ (t (j + 1)))) =
      primesIn ((n : ℝ) ^ α) ((n : ℝ) ^ β) := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range,
      mem_primesIn (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)]
    constructor
    · rintro ⟨j, hj, hp, hlo, hhi⟩
      have h1 : (n : ℝ) ^ α ≤ (n : ℝ) ^ (t j) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (ht_le j (by omega)).1
      have h2 : (n : ℝ) ^ (t (j + 1)) ≤ (n : ℝ) ^ β :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (ht_le (j + 1) (by omega)).2
      exact ⟨hp, lt_of_le_of_lt h1 hlo, hhi.trans h2⟩
    · rintro ⟨hp, hlo, hhi⟩
      have hex : ∃ j ∈ Finset.range M, (n : ℝ) ^ (t j) < (p : ℝ) ∧ (p : ℝ) ≤ (n : ℝ) ^ (t (j + 1)) := by
        have hne : ((Finset.range M).filter (fun j => (n : ℝ) ^ (t j) < (p : ℝ))).Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [ht0]⟩⟩
        let j := ((Finset.range M).filter (fun j => (n : ℝ) ^ (t j) < (p : ℝ))).max' hne
        have hj_mem := Finset.max'_mem _ hne
        rw [Finset.mem_filter, Finset.mem_range] at hj_mem
        refine ⟨j, Finset.mem_range.mpr hj_mem.1, hj_mem.2, ?_⟩
        by_cases hjeq : j + 1 = M
        · rw [hjeq, htM]; exact hhi
        · by_contra hgt
          push Not at hgt
          have hsucc : j + 1 ∈ (Finset.range M).filter (fun i => (n : ℝ) ^ (t i) < (p : ℝ)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩
          have hle := Finset.le_max' _ (j + 1) hsucc
          omega
      rcases hex with ⟨j, hj, h1, h2⟩
      exact ⟨j, Finset.mem_range.mp hj, hp, h1, h2⟩
  rw [← hunion, Finset.sum_biUnion hpw, Finset.sum_div]
  have hpiece_bd : ∀ j ∈ Finset.range M,
      (1 - δ) ^ 2 * (1 / (1 - t j)) * Real.log (t (j + 1) / t j) ≤
        (∑ p ∈ primesIn ((n : ℝ) ^ (t j)) ((n : ℝ) ^ (t (j + 1))), (primeCountI n p : ℝ)) /
          ((n : ℝ) / (4 * Real.log (n : ℝ))) ∧
      (∑ p ∈ primesIn ((n : ℝ) ^ (t j)) ((n : ℝ) ^ (t (j + 1))), (primeCountI n p : ℝ)) /
          ((n : ℝ) / (4 * Real.log (n : ℝ))) ≤
        (1 + δ) ^ 2 * (1 / (1 - t (j + 1))) * Real.log (t (j + 1) / t j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hpt : ∀ p ∈ primesIn ((n : ℝ) ^ (t j)) ((n : ℝ) ^ (t (j + 1))),
        (1 - δ) * (1 / (1 - t j)) * ((n : ℝ) / (4 * Real.log (n : ℝ))) * ((1 : ℝ) / (p : ℝ)) ≤ (primeCountI n p : ℝ) ∧
        (primeCountI n p : ℝ) ≤
          (1 + δ) * (1 / (1 - t (j + 1))) * ((n : ℝ) / (4 * Real.log (n : ℝ))) * ((1 : ℝ) / (p : ℝ)) := by
      intro p hp
      rw [mem_primesIn (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.1.pos
      have hp_le_nb : (p : ℝ) ≤ (n : ℝ) ^ β :=
        hp.2.2.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (ht_le (j + 1) (by omega)).2)
      have hnp_ge : Y0 ≤ (n : ℝ) / (p : ℝ) := by
        calc Y0 ≤ (n : ℝ) ^ (1 - β) := hny
          _ = (n : ℝ) / (n : ℝ) ^ β := by rw [Real.rpow_sub hn_pos, Real.rpow_one]
          _ ≤ (n : ℝ) / (p : ℝ) := div_le_div_of_nonneg_left hn_pos.le hp_pos hp_le_nb
      have hpc := hPC n p hp.1.one_le hnp_ge
      have hlogp_lo : t j * Real.log (n : ℝ) < Real.log (p : ℝ) := by
        have := Real.log_lt_log (Real.rpow_pos_of_pos hn_pos _) hp.2.1
        rwa [Real.log_rpow hn_pos] at this
      have hlogp_hi : Real.log (p : ℝ) ≤ t (j + 1) * Real.log (n : ℝ) := by
        have := Real.log_le_log hp_pos hp.2.2
        rwa [Real.log_rpow hn_pos] at this
      have hlog_np : Real.log ((n : ℝ) / (p : ℝ)) = Real.log (n : ℝ) - Real.log (p : ℝ) :=
        Real.log_div hn_pos.ne' hp_pos.ne'
      have h1tj1_pos : 0 < 1 - t (j + 1) := by linarith [(ht_le (j + 1) (by omega)).2]
      have h1tj_pos : 0 < 1 - t j := by linarith [(ht_le j (by omega)).2]
      have hlog_np_lo : (1 - t (j + 1)) * Real.log (n : ℝ) ≤ Real.log ((n : ℝ) / (p : ℝ)) := by linarith
      have hlog_np_hi : Real.log ((n : ℝ) / (p : ℝ)) ≤ (1 - t j) * Real.log (n : ℝ) := by linarith
      have hlog_np_pos : 0 < Real.log ((n : ℝ) / (p : ℝ)) := lt_of_lt_of_le (mul_pos h1tj1_pos hlogn_pos) hlog_np_lo
      have h1mδ : 0 ≤ 1 - δ := by linarith only [hδ_le1]
      constructor
      · refine le_trans ?_ hpc.1
        have hinv : 1 / ((1 - t j) * Real.log (n : ℝ)) ≤ 1 / Real.log ((n : ℝ) / (p : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one hlog_np_pos hlog_np_hi
        have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (1 - δ) * ((n : ℝ) / (4 * (p : ℝ))))
        refine le_of_eq_of_le ?_ (hmul.trans_eq ?_)
        · field_simp [hp_pos.ne', hlogn_pos.ne', h1tj_pos.ne']
        · field_simp [hp_pos.ne', hlog_np_pos.ne']
      · refine le_trans hpc.2 ?_
        have hinv : 1 / Real.log ((n : ℝ) / (p : ℝ)) ≤ 1 / ((1 - t (j + 1)) * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one (mul_pos h1tj1_pos hlogn_pos) hlog_np_lo
        have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (1 + δ) * ((n : ℝ) / (4 * (p : ℝ))))
        refine le_of_eq_of_le ?_ (hmul.trans_eq ?_)
        · field_simp [hp_pos.ne', hlog_np_pos.ne']
        · field_simp [hp_pos.ne', hlogn_pos.ne', h1tj1_pos.ne']
    have hsum1 := Finset.sum_le_sum fun p hp => (hpt p hp).1
    have hsum2 := Finset.sum_le_sum fun p hp => (hpt p hp).2
    rw [← Finset.mul_sum] at hsum1 hsum2
    have hrec_j := hrec j (Finset.mem_range.mpr hj)
    have h1tj_pos : 0 < 1 - t j := by linarith [(ht_le j (by omega)).2]
    have h1tj1_pos : 0 < 1 - t (j + 1) := by linarith [(ht_le (j + 1) (by omega)).2]
    have h1mδ : 0 ≤ 1 - δ := by linarith only [hδ_le1]
    constructor
    · rw [le_div_iff₀ hscale_pos]
      have hmul := mul_le_mul_of_nonneg_left hrec_j.1 (by positivity : 0 ≤ (1 - δ) * (1 / (1 - t j)) * ((n : ℝ) / (4 * Real.log (n : ℝ))))
      exact (hmul.trans hsum1).trans_eq' (by ring)
    · rw [div_le_iff₀ hscale_pos]
      have hmul := mul_le_mul_of_nonneg_left hrec_j.2 (by positivity : 0 ≤ (1 + δ) * (1 / (1 - t (j + 1))) * ((n : ℝ) / (4 * Real.log (n : ℝ))))
      exact (hsum2.trans hmul).trans_eq (by ring)
  have htot_lo : (1 - δ) ^ 2 * ∑ j ∈ Finset.range M, (1 / (1 - t j)) * Real.log (t (j + 1) / t j) ≤
      ∑ j ∈ Finset.range M,
        (∑ p ∈ primesIn ((n : ℝ) ^ (t j)) ((n : ℝ) ^ (t (j + 1))), (primeCountI n p : ℝ)) /
          ((n : ℝ) / (4 * Real.log (n : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    simpa [mul_assoc] using (hpiece_bd j hj).1
  have htot_hi : ∑ j ∈ Finset.range M,
        (∑ p ∈ primesIn ((n : ℝ) ^ (t j)) ((n : ℝ) ^ (t (j + 1))), (primeCountI n p : ℝ)) /
          ((n : ℝ) / (4 * Real.log (n : ℝ))) ≤
      (1 + δ) ^ 2 * S_hi := by
    dsimp only [S_hi]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    simpa [mul_assoc] using (hpiece_bd j hj).2
  set S_lo : ℝ := ∑ j ∈ Finset.range M, (1 / (1 - t j)) * Real.log (t (j + 1) / t j)
  have hS_lo_nn : 0 ≤ S_lo := by
    refine Finset.sum_nonneg fun j hj => ?_
    rw [Finset.mem_range] at hj
    have h1 : 0 < 1 - t j := by linarith [(ht_le j (by omega)).2]
    have h2 : 0 ≤ Real.log (t (j + 1) / t j) := Real.log_nonneg (by
      rw [one_le_div (lt_of_lt_of_le hα (ht_le j (by omega)).1)]; exact (ht_mono j).le)
    positivity
  have hSlo_le : S_lo ≤ S_hi := hIval_sand.1.trans hIval_sand.2
  have hδS : δ * (S_hi + 1) ≤ ε / 16 := by
    have := (le_div_iff₀ (by positivity : 0 < 16 * (S_hi + 1))).mp hδ_le2
    linarith only [this]
  rw [Real.dist_eq, abs_lt]
  have h1 : Ival - ε < (1 - δ) ^ 2 * S_lo := by
    have hSlo_ge : Ival - ε / 4 < S_lo := by linarith only [hIval_sand.2, hdiff_small]
    have hsq : 1 - 2 * δ ≤ (1 - δ) ^ 2 := by nlinarith only [hδ_pos]
    have hmul : (1 - 2 * δ) * S_lo ≤ (1 - δ) ^ 2 * S_lo := mul_le_mul_of_nonneg_right hsq hS_lo_nn
    nlinarith only [hSlo_ge, hSlo_le, hS_lo_nn, hS_hi_pos, hδ_pos, hδS, hmul]
  have h2 : (1 + δ) ^ 2 * S_hi < Ival + ε := by
    have hShi_le : S_hi < Ival + ε / 4 := by linarith only [hIval_sand.1, hdiff_small]
    have hsq : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith only [hδ_pos, hδ_le1]
    have hmul : (1 + δ) ^ 2 * S_hi ≤ (1 + 3 * δ) * S_hi := mul_le_mul_of_nonneg_right hsq hS_hi_pos.le
    nlinarith only [hShi_le, hS_hi_pos, hδ_pos, hδS, hmul]
  exact ⟨by linarith only [h1, htot_lo], by linarith only [h2, htot_hi]⟩

/-- 2D prime-triple count in a rectangle `(n^{a1}, n^{a2}] × (n^{b1}, n^{b2}]`. -/
noncomputable def triBox (n : ℕ) (a1 a2 b1 b2 : ℝ) : ℝ :=
  ∑ p ∈ primesIn ((n : ℝ) ^ a1) ((n : ℝ) ^ a2),
    ∑ q ∈ primesIn ((n : ℝ) ^ b1) ((n : ℝ) ^ b2), (primeCountI n (p * q) : ℝ)

lemma triBox_bounds {a1 a2 b1 b2 ε : ℝ} (ha1 : 0 < a1) (ha12 : a1 < a2)
    (hb1 : 0 < b1) (hb12 : b1 < b2) (hsum : a2 + b2 < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 - ε) * (1 / (1 - a1 - b1)) * Real.log (a2 / a1) * Real.log (b2 / b1) ≤
        triBox n a1 a2 b1 b2 / ((n : ℝ) / (4 * Real.log (n : ℝ))) ∧
      triBox n a1 a2 b1 b2 / ((n : ℝ) / (4 * Real.log (n : ℝ))) ≤
        (1 + ε) * (1 / (1 - a2 - b2)) * Real.log (a2 / a1) * Real.log (b2 / b1) := by
  let δ : ℝ := min (1 / 8) (ε / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le1 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_le2 : δ ≤ ε / 8 := min_le_right _ _
  obtain ⟨Y0, _, hPC⟩ := primeCountI_bounds hδ_pos
  have hLa_pos : 0 < Real.log (a2 / a1) := Real.log_pos (by rwa [one_lt_div ha1])
  have hLb_pos : 0 < Real.log (b2 / b1) := Real.log_pos (by rwa [one_lt_div hb1])
  have hPa := (prime_recip_sum_tendsto ha1 ha12).eventually (Metric.ball_mem_nhds _ (mul_pos hδ_pos hLa_pos))
  have hPb := (prime_recip_sum_tendsto hb1 hb12).eventually (Metric.ball_mem_nhds _ (mul_pos hδ_pos hLb_pos))
  have hny : ∀ᶠ n : ℕ in atTop, Y0 ≤ (n : ℝ) ^ (1 - a2 - b2) :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1 - a2 - b2)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop Y0
  filter_upwards [eventually_ge_atTop 2, hny, hPa, hPb] with n hn2 hny_n hPa_n hPb_n
  rw [Real.dist_eq, abs_lt] at hPa_n hPb_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hscale_pos : 0 < (n : ℝ) / (4 * Real.log (n : ℝ)) := by positivity
  have hpt : ∀ p ∈ primesIn ((n : ℝ) ^ a1) ((n : ℝ) ^ a2),
      ∀ q ∈ primesIn ((n : ℝ) ^ b1) ((n : ℝ) ^ b2),
        (1 - δ) * (1 / (1 - a1 - b1)) * ((n : ℝ) / (4 * Real.log (n : ℝ))) * (((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ))) ≤
          (primeCountI n (p * q) : ℝ) ∧
        (primeCountI n (p * q) : ℝ) ≤
          (1 + δ) * (1 / (1 - a2 - b2)) * ((n : ℝ) / (4 * Real.log (n : ℝ))) * (((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ))) := by
    intro p hp q hq
    rw [mem_primesIn (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)] at hp hq
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.1.pos
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.1.pos
    have hpq_pos : (0 : ℝ) < ((p * q : ℕ) : ℝ) := by push_cast; positivity
    have hpq_le : ((p * q : ℕ) : ℝ) ≤ (n : ℝ) ^ (a2 + b2) := by
      push_cast; rw [Real.rpow_add hn_pos]
      exact mul_le_mul hp.2.2 hq.2.2 hq_pos.le (Real.rpow_nonneg hn_pos.le _)
    have hnpq_ge : Y0 ≤ (n : ℝ) / ((p * q : ℕ) : ℝ) := by
      calc Y0 ≤ (n : ℝ) ^ (1 - a2 - b2) := hny_n
        _ = (n : ℝ) / (n : ℝ) ^ (a2 + b2) := by
            rw [show 1 - a2 - b2 = 1 - (a2 + b2) by ring, Real.rpow_sub hn_pos, Real.rpow_one]
        _ ≤ (n : ℝ) / ((p * q : ℕ) : ℝ) := div_le_div_of_nonneg_left hn_pos.le hpq_pos hpq_le
    have hpc := hPC n (p * q) (Nat.mul_pos hp.1.pos hq.1.pos) hnpq_ge
    have hlogp_lo : a1 * Real.log (n : ℝ) < Real.log (p : ℝ) := by
      have := Real.log_lt_log (Real.rpow_pos_of_pos hn_pos _) hp.2.1; rwa [Real.log_rpow hn_pos] at this
    have hlogp_hi : Real.log (p : ℝ) ≤ a2 * Real.log (n : ℝ) := by
      have := Real.log_le_log hp_pos hp.2.2; rwa [Real.log_rpow hn_pos] at this
    have hlogq_lo : b1 * Real.log (n : ℝ) < Real.log (q : ℝ) := by
      have := Real.log_lt_log (Real.rpow_pos_of_pos hn_pos _) hq.2.1; rwa [Real.log_rpow hn_pos] at this
    have hlogq_hi : Real.log (q : ℝ) ≤ b2 * Real.log (n : ℝ) := by
      have := Real.log_le_log hq_pos hq.2.2; rwa [Real.log_rpow hn_pos] at this
    have hlog_npq : Real.log ((n : ℝ) / ((p * q : ℕ) : ℝ)) = Real.log (n : ℝ) - Real.log (p : ℝ) - Real.log (q : ℝ) := by
      rw [Real.log_div hn_pos.ne' hpq_pos.ne', Nat.cast_mul, Real.log_mul hp_pos.ne' hq_pos.ne']; ring
    have h1ab2_pos : 0 < 1 - a2 - b2 := by linarith
    have h1ab1_pos : 0 < 1 - a1 - b1 := by linarith
    have hlog_lo : (1 - a2 - b2) * Real.log (n : ℝ) ≤ Real.log ((n : ℝ) / ((p * q : ℕ) : ℝ)) := by linarith
    have hlog_hi : Real.log ((n : ℝ) / ((p * q : ℕ) : ℝ)) ≤ (1 - a1 - b1) * Real.log (n : ℝ) := by linarith
    have hlog_pos : 0 < Real.log ((n : ℝ) / ((p * q : ℕ) : ℝ)) := lt_of_lt_of_le (mul_pos h1ab2_pos hlogn_pos) hlog_lo
    have h1mδ : 0 ≤ 1 - δ := by linarith only [hδ_le1]
    constructor
    · refine le_trans ?_ hpc.1
      have hinv : 1 / ((1 - a1 - b1) * Real.log (n : ℝ)) ≤ 1 / Real.log ((n : ℝ) / ((p * q : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one hlog_pos hlog_hi
      have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (1 - δ) * ((n : ℝ) / (4 * ((p * q : ℕ) : ℝ))))
      refine le_of_eq_of_le ?_ (hmul.trans_eq ?_)
      · push_cast; field_simp [hp_pos.ne', hq_pos.ne', hlogn_pos.ne', h1ab1_pos.ne']
      · field_simp [hpq_pos.ne', hlog_pos.ne']
    · refine le_trans hpc.2 ?_
      have hinv : 1 / Real.log ((n : ℝ) / ((p * q : ℕ) : ℝ)) ≤ 1 / ((1 - a2 - b2) * Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (mul_pos h1ab2_pos hlogn_pos) hlog_lo
      have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (1 + δ) * ((n : ℝ) / (4 * ((p * q : ℕ) : ℝ))))
      refine le_of_eq_of_le ?_ (hmul.trans_eq ?_)
      · field_simp [hpq_pos.ne', hlog_pos.ne']
      · push_cast; field_simp [hp_pos.ne', hq_pos.ne', hlogn_pos.ne', h1ab2_pos.ne']
  have hsum_lo : (1 - δ) * (1 / (1 - a1 - b1)) * ((n : ℝ) / (4 * Real.log (n : ℝ))) *
      ((∑ p ∈ primesIn ((n : ℝ) ^ a1) ((n : ℝ) ^ a2), (1 : ℝ) / (p : ℝ)) *
       (∑ q ∈ primesIn ((n : ℝ) ^ b1) ((n : ℝ) ^ b2), (1 : ℝ) / (q : ℝ))) ≤ triBox n a1 a2 b1 b2 := by
    unfold triBox
    have h1 : ∑ p ∈ primesIn ((n : ℝ) ^ a1) ((n : ℝ) ^ a2),
        ∑ q ∈ primesIn ((n : ℝ) ^ b1) ((n : ℝ) ^ b2),
          (1 - δ) * (1 / (1 - a1 - b1)) * ((n : ℝ) / (4 * Real.log (n : ℝ))) * (((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ))) ≤
        ∑ p ∈ primesIn ((n : ℝ) ^ a1) ((n : ℝ) ^ a2),
          ∑ q ∈ primesIn ((n : ℝ) ^ b1) ((n : ℝ) ^ b2), (primeCountI n (p * q) : ℝ) :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => (hpt p hp q hq).1
    refine le_trans ?_ h1
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
    exact le_rfl
  have hsum_hi : triBox n a1 a2 b1 b2 ≤
      (1 + δ) * (1 / (1 - a2 - b2)) * ((n : ℝ) / (4 * Real.log (n : ℝ))) *
      ((∑ p ∈ primesIn ((n : ℝ) ^ a1) ((n : ℝ) ^ a2), (1 : ℝ) / (p : ℝ)) *
       (∑ q ∈ primesIn ((n : ℝ) ^ b1) ((n : ℝ) ^ b2), (1 : ℝ) / (q : ℝ))) := by
    unfold triBox
    have h1 : ∑ p ∈ primesIn ((n : ℝ) ^ a1) ((n : ℝ) ^ a2),
          ∑ q ∈ primesIn ((n : ℝ) ^ b1) ((n : ℝ) ^ b2), (primeCountI n (p * q) : ℝ) ≤
        ∑ p ∈ primesIn ((n : ℝ) ^ a1) ((n : ℝ) ^ a2),
          ∑ q ∈ primesIn ((n : ℝ) ^ b1) ((n : ℝ) ^ b2),
            (1 + δ) * (1 / (1 - a2 - b2)) * ((n : ℝ) / (4 * Real.log (n : ℝ))) * (((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ))) :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => (hpt p hp q hq).2
    refine h1.trans ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
    exact le_rfl
  have h1mδ : 0 ≤ 1 - δ := by linarith only [hδ_le1]
  have hPab_lo : (1 - δ) ^ 2 * (Real.log (a2 / a1) * Real.log (b2 / b1)) ≤
      (∑ p ∈ primesIn ((n : ℝ) ^ a1) ((n : ℝ) ^ a2), (1 : ℝ) / (p : ℝ)) *
      (∑ q ∈ primesIn ((n : ℝ) ^ b1) ((n : ℝ) ^ b2), (1 : ℝ) / (q : ℝ)) := by
    have ha_lo : (1 - δ) * Real.log (a2 / a1) ≤ ∑ p ∈ primesIn ((n : ℝ) ^ a1) ((n : ℝ) ^ a2), (1 : ℝ) / (p : ℝ) := by
      linarith only [hPa_n.1]
    have hb_lo : (1 - δ) * Real.log (b2 / b1) ≤ ∑ q ∈ primesIn ((n : ℝ) ^ b1) ((n : ℝ) ^ b2), (1 : ℝ) / (q : ℝ) := by
      linarith only [hPb_n.1]
    have hmul := mul_le_mul ha_lo hb_lo (by positivity) (by positivity)
    linarith only [hmul]
  have hPab_hi :
      (∑ p ∈ primesIn ((n : ℝ) ^ a1) ((n : ℝ) ^ a2), (1 : ℝ) / (p : ℝ)) *
      (∑ q ∈ primesIn ((n : ℝ) ^ b1) ((n : ℝ) ^ b2), (1 : ℝ) / (q : ℝ)) ≤
      (1 + δ) ^ 2 * (Real.log (a2 / a1) * Real.log (b2 / b1)) := by
    have ha_hi : ∑ p ∈ primesIn ((n : ℝ) ^ a1) ((n : ℝ) ^ a2), (1 : ℝ) / (p : ℝ) ≤ (1 + δ) * Real.log (a2 / a1) := by
      linarith only [hPa_n.2]
    have hb_hi : ∑ q ∈ primesIn ((n : ℝ) ^ b1) ((n : ℝ) ^ b2), (1 : ℝ) / (q : ℝ) ≤ (1 + δ) * Real.log (b2 / b1) := by
      linarith only [hPb_n.2]
    have hmul := mul_le_mul ha_hi hb_hi (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    linarith only [hmul]
  have h1ab1_pos : 0 < 1 - a1 - b1 := by linarith only [ha12, hb12, hsum]
  have h1ab2_pos : 0 < 1 - a2 - b2 := by linarith only [hsum]
  constructor
  · rw [le_div_iff₀ hscale_pos]
    have h1 := mul_le_mul_of_nonneg_left hPab_lo (by positivity : 0 ≤ (1 - δ) * (1 / (1 - a1 - b1)) * ((n : ℝ) / (4 * Real.log (n : ℝ))))
    have hstep := h1.trans hsum_lo
    have hsq : 1 - 2 * δ ≤ (1 - δ) ^ 2 := by nlinarith only [hδ_pos]
    have hcube : 1 - ε ≤ (1 - δ) * (1 - δ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hsq h1mδ
      nlinarith only [hm, hδ_pos, hδ_le1, hδ_le2]
    have hpos_fac : 0 ≤ (1 / (1 - a1 - b1)) * (Real.log (a2 / a1) * Real.log (b2 / b1)) * ((n : ℝ) / (4 * Real.log (n : ℝ))) := by positivity
    have h2 := mul_le_mul_of_nonneg_right hcube hpos_fac
    linarith only [h2, hstep]
  · rw [div_le_iff₀ hscale_pos]
    have h1 := mul_le_mul_of_nonneg_left hPab_hi (by positivity : 0 ≤ (1 + δ) * (1 / (1 - a2 - b2)) * ((n : ℝ) / (4 * Real.log (n : ℝ))))
    have hstep := hsum_hi.trans h1
    have hsq : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith only [hδ_pos, hδ_le1]
    have hcube : (1 + δ) * (1 + δ) ^ 2 ≤ 1 + ε := by
      have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 + δ)
      nlinarith only [hm, hδ_pos, hδ_le1, hδ_le2]
    have hpos_fac : 0 ≤ (1 / (1 - a2 - b2)) * (Real.log (a2 / a1) * Real.log (b2 / b1)) * ((n : ℝ) / (4 * Real.log (n : ℝ))) := by positivity
    have h2 := mul_le_mul_of_nonneg_right hcube hpos_fac
    linarith only [h2, hstep]

/-- For fixed `a ∈ (0, 1/3)` and `0 < b1 ≤ b2 < 1 - a`, inner integral `∫_{b1}^{b2} db / (b * (1 - a - b))`. -/
lemma inner_triprime_integral {a b1 b2 : ℝ} (hb1 : 0 < b1) (hb12 : b1 ≤ b2) (hb2 : b2 < 1 - a) :
    ∫ b in b1..b2, (1 : ℝ) / (b * (1 - a - b)) =
      (Real.log (b2 / (1 - a - b2)) - Real.log (b1 / (1 - a - b1))) / (1 - a) := by
  have h1a_pos : 0 < 1 - a := by linarith
  have hd : ∀ b ∈ Set.uIcc b1 b2,
      HasDerivAt (fun x => (Real.log x - Real.log (1 - a - x)) / (1 - a)) ((1 : ℝ) / (b * (1 - a - b))) b := by
    intro b hb
    rw [Set.uIcc_of_le hb12] at hb
    have hb0 : 0 < b := lt_of_lt_of_le hb1 hb.1
    have h1ab : 0 < 1 - a - b := by linarith [hb.2]
    have h1 : HasDerivAt Real.log b⁻¹ b := Real.hasDerivAt_log hb0.ne'
    have h2 : HasDerivAt (fun x => Real.log (1 - a - x)) (-1 / (1 - a - b)) b := by
      have hlin : HasDerivAt (fun x : ℝ => (1 - a) - x) (-1) b := (hasDerivAt_id b).const_sub (1 - a)
      simpa [div_eq_mul_inv] using hlin.log h1ab.ne'
    convert (h1.fun_sub h2).div_const (1 - a) using 1
    field_simp [hb0.ne', h1ab.ne', h1a_pos.ne']
    ring
  have hden : Continuous (fun b : ℝ => b * (1 - a - b)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  have hcont : ContinuousOn (fun b : ℝ => (1 : ℝ) / (b * (1 - a - b))) (Set.uIcc b1 b2) := by
    rw [Set.uIcc_of_le hb12]
    refine ContinuousOn.div continuousOn_const hden.continuousOn ?_
    intro b hb
    have hb0 : 0 < b := lt_of_lt_of_le hb1 hb.1
    have h1ab : 0 < 1 - a - b := by linarith [hb.2]
    exact (mul_pos hb0 h1ab).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  have hb2_pos : 0 < b2 := lt_of_lt_of_le hb1 hb12
  have h1ab1 : 0 < 1 - a - b1 := by linarith
  have h1ab2 : 0 < 1 - a - b2 := by linarith
  rw [Real.log_div hb2_pos.ne' h1ab2.ne', Real.log_div hb1.ne' h1ab1.ne', sub_div]
  ring

end Conjectures.TriangleLogSaving.Cp01
