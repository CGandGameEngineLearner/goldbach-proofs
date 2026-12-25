import Mathlib

namespace SurfaceGrowthGap

open Polynomial Filter Topology

lemma nat_log2_le_two_log (H : ℕ) (hH : 2 ≤ H) :
    (Nat.log 2 H : ℝ) ≤ 2 * Real.log (H : ℝ) := by
  have h1 : (2 : ℝ) ^ (Nat.log 2 H) ≤ (H : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : H ≠ 0)
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have h2 : Real.log ((2 : ℝ) ^ (Nat.log 2 H)) ≤ Real.log (H : ℝ) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)]
    have hlt : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact hlt.le
  have hnn : (0 : ℝ) ≤ (Nat.log 2 H : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma log_pow_div_rpow_tendsto_zero (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun H : ℕ => (1 + Real.log (H : ℝ)) ^ α / (H : ℝ) ^ β) atTop (nhds 0) := by
  have hbase : Tendsto (fun x : ℝ => Real.log x ^ α / x ^ β) atTop (nhds 0) := by
    have h0 := isLittleO_log_rpow_rpow_atTop α hβ
    exact h0.tendsto_div_nhds_zero
  have h1 : Tendsto (fun x : ℝ => (1 + Real.log x) ^ α / x ^ β) atTop (nhds 0) := by
    have hcomp : Tendsto (fun x : ℝ => (Real.log (Real.exp 1 * x)) ^ α / (Real.exp 1 * x) ^ β)
        atTop (nhds 0) :=
      hbase.comp (Tendsto.const_mul_atTop (Real.exp_pos 1) tendsto_id)
    have hmul := hcomp.const_mul ((Real.exp 1) ^ β)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.log_mul (Real.exp_pos 1).ne' hx.ne', Real.log_exp,
      Real.mul_rpow (Real.exp_pos 1).le hx.le]
    have hexp : (Real.exp 1) ^ β ≠ 0 := (Real.rpow_pos_of_pos (Real.exp_pos 1) β).ne'
    field_simp [hexp]
  exact h1.comp tendsto_natCast_atTop_atTop

lemma rpow_log_sq_div_rpow_tendsto_zero {d : ℕ} (hd : 0 < d) :
    Tendsto (fun H : ℕ =>
      ((2 * (H : ℝ) ^ (1 / (2 * (d : ℝ))) + 1) * (1 + Real.log (H : ℝ)) ^ (2 : ℕ)) /
        (H : ℝ) ^ (1 / (d : ℝ))) atTop (nhds 0) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hβ1 : (0 : ℝ) < 1 / (2 * (d : ℝ)) := by positivity
  have hβ2 : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have ht1 := (log_pow_div_rpow_tendsto_zero 2 hβ1).const_mul 2
  have ht2 := log_pow_div_rpow_tendsto_zero 2 hβ2
  have hsum := ht1.add ht2
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with H hH
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hsplit : (H : ℝ) ^ (1 / (d : ℝ)) =
      (H : ℝ) ^ (1 / (2 * (d : ℝ))) * (H : ℝ) ^ (1 / (2 * (d : ℝ))) := by
    rw [← Real.rpow_add hHpos]
    congr 1
    field_simp
    ring
  have hpow2 : (1 + Real.log (H : ℝ)) ^ (2 : ℕ) = (1 + Real.log (H : ℝ)) ^ (2 : ℝ) := by
    norm_cast
  have hne : (H : ℝ) ^ (1 / (2 * (d : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hHpos _).ne'
  rw [hpow2, hsplit]
  field_simp [hne]

/-- Sum of absolute values of non-leading coefficients of `q`. -/
private def lowerSum (q : ℤ[X]) : ℝ :=
  ∑ i ∈ Finset.range q.natDegree, |(q.coeff i : ℝ)|

private lemma lowerSum_nonneg (q : ℤ[X]) : 0 ≤ lowerSum q :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- For an even-degree integer polynomial `q` with positive leading coefficient `L`,
`|q(t) - L t^d| ≤ lowerSum q * |t|^(d - 1)` for all `|t| ≥ 1`. -/
private lemma poly_approx (q : ℤ[X]) (hd : 0 < q.natDegree) (heven : Even q.natDegree)
    (t : ℤ) (ht : 1 ≤ |t|) :
    |((q.eval t : ℤ) : ℝ) - (q.leadingCoeff : ℝ) * ((|t| : ℤ) : ℝ) ^ q.natDegree| ≤
      lowerSum q * ((|t| : ℤ) : ℝ) ^ (q.natDegree - 1) := by
  have heq : ((q.eval t : ℤ) : ℝ) = ∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i : ℝ) * (t : ℝ) ^ i := by
    rw [Polynomial.eval_eq_sum_range]
    push_cast
    rfl
  rw [heq, Finset.sum_range_succ]
  have hlead : (q.coeff q.natDegree : ℝ) * (t : ℝ) ^ q.natDegree =
      (q.leadingCoeff : ℝ) * ((|t| : ℤ) : ℝ) ^ q.natDegree := by
    rw [Polynomial.leadingCoeff]
    congr 1
    obtain ⟨k, hk⟩ := heven
    rw [hk, show k + k = 2 * k by omega, pow_mul, pow_mul]
    congr 1
    have : ((|t| : ℤ) : ℝ) ^ 2 = (t : ℝ) ^ 2 := by
      have h1 : |t| ^ 2 = t ^ 2 := sq_abs t
      exact_mod_cast h1
    exact this.symm
  rw [hlead, add_sub_cancel_right]
  have htR : (1 : ℝ) ≤ ((|t| : ℤ) : ℝ) := by exact_mod_cast ht
  calc |∑ i ∈ Finset.range q.natDegree, (q.coeff i : ℝ) * (t : ℝ) ^ i|
      ≤ ∑ i ∈ Finset.range q.natDegree, |(q.coeff i : ℝ) * (t : ℝ) ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range q.natDegree, |(q.coeff i : ℝ)| * |(t : ℝ)| ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_pow]
    _ ≤ ∑ i ∈ Finset.range q.natDegree, |(q.coeff i : ℝ)| * ((|t| : ℤ) : ℝ) ^ (q.natDegree - 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ q.natDegree - 1 := by
          simp only [Finset.mem_range] at hi; omega
        have habs : |(t : ℝ)| = ((|t| : ℤ) : ℝ) := by norm_cast
        rw [habs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ htR hi') (abs_nonneg _)
    _ = lowerSum q * ((|t| : ℤ) : ℝ) ^ (q.natDegree - 1) := by
        rw [← Finset.sum_mul]; rfl

/-- For any `δ ∈ (0, 1)`, eventually `(1 - δ) L |t|^d ≤ q(t) ≤ (1 + δ) L |t|^d`. -/
private lemma poly_sandwich (q : ℤ[X]) (hd : 0 < q.natDegree) (heven : Even q.natDegree)
    (hlc : 0 < q.leadingCoeff) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T0 : ℕ, 1 ≤ T0 ∧ ∀ t : ℤ, T0 ≤ t.natAbs →
      (1 - δ) * (q.leadingCoeff : ℝ) * (t.natAbs : ℝ) ^ q.natDegree ≤ ((q.eval t : ℤ) : ℝ) ∧
      ((q.eval t : ℤ) : ℝ) ≤ (1 + δ) * (q.leadingCoeff : ℝ) * (t.natAbs : ℝ) ^ q.natDegree := by
  have hL : (0 : ℝ) < (q.leadingCoeff : ℝ) := by exact_mod_cast hlc
  set T0 : ℕ := max 1 (Nat.ceil (lowerSum q / (δ * (q.leadingCoeff : ℝ)))) + 1
  refine ⟨T0, by omega, fun t ht => ?_⟩
  have ht1 : 1 ≤ |t| := by
    have : 1 ≤ t.natAbs := by omega
    have hcast : (t.natAbs : ℤ) = |t| := Int.natCast_natAbs t
    omega
  have happ := poly_approx q hd heven t ht1
  have habs : ((|t| : ℤ) : ℝ) = (t.natAbs : ℝ) := by
    rw [← Int.natCast_natAbs t]
    simp
  rw [habs] at happ
  have hTge : lowerSum q / (δ * (q.leadingCoeff : ℝ)) ≤ (t.natAbs : ℝ) := by
    have h1 : lowerSum q / (δ * (q.leadingCoeff : ℝ)) ≤
        (Nat.ceil (lowerSum q / (δ * (q.leadingCoeff : ℝ))) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (lowerSum q / (δ * (q.leadingCoeff : ℝ))) : ℝ) ≤ (t.natAbs : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (lowerSum q / (δ * (q.leadingCoeff : ℝ))) ≤ t.natAbs)
    linarith
  have hlow : lowerSum q ≤ δ * (q.leadingCoeff : ℝ) * (t.natAbs : ℝ) := by
    have hden : 0 < δ * (q.leadingCoeff : ℝ) := mul_pos hδ hL
    have := (div_le_iff₀ hden).mp hTge
    linarith
  have hpow : (t.natAbs : ℝ) ^ q.natDegree = (t.natAbs : ℝ) ^ (q.natDegree - 1) * (t.natAbs : ℝ) := by
    rw [← pow_succ]; congr 1; omega
  have hnn : 0 ≤ (t.natAbs : ℝ) ^ (q.natDegree - 1) := by positivity
  have herr : lowerSum q * (t.natAbs : ℝ) ^ (q.natDegree - 1) ≤
      δ * (q.leadingCoeff : ℝ) * (t.natAbs : ℝ) ^ q.natDegree := by
    rw [hpow]
    calc lowerSum q * (t.natAbs : ℝ) ^ (q.natDegree - 1)
        ≤ (δ * (q.leadingCoeff : ℝ) * (t.natAbs : ℝ)) * (t.natAbs : ℝ) ^ (q.natDegree - 1) :=
          mul_le_mul_of_nonneg_right hlow hnn
      _ = δ * (q.leadingCoeff : ℝ) * ((t.natAbs : ℝ) ^ (q.natDegree - 1) * (t.natAbs : ℝ)) := by
          ring
  have habs_le := abs_le.mp happ
  constructor <;> linarith

lemma poly_box_finite (q : ℤ[X]) (hd : 0 < q.natDegree) (heven : Even q.natDegree)
    (hlc : 0 < q.leadingCoeff) (H : ℕ) :
    Finite {t : ℤ // q.eval t ≤ (H : ℤ)} := by
  obtain ⟨T0, -, hsand⟩ := poly_sandwich q hd heven hlc (show (0 : ℝ) < 1 / 2 by norm_num)
  have hL : (0 : ℝ) < (q.leadingCoeff : ℝ) := by exact_mod_cast hlc
  set B : ℕ := max T0 (Nat.ceil ((2 * (H : ℝ)) / (q.leadingCoeff : ℝ)) + 1)
  have hsub : ∀ t : ℤ, q.eval t ≤ (H : ℤ) → t ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
    intro t ht
    rw [Finset.mem_Icc]
    by_contra hnot
    have hgt : B < t.natAbs := by omega
    have hge : T0 ≤ t.natAbs := by omega
    have hlow := (hsand t hge).1
    have hpow : (t.natAbs : ℝ) ≤ (t.natAbs : ℝ) ^ q.natDegree := by
      have h1 : (1 : ℝ) ≤ (t.natAbs : ℝ) := by exact_mod_cast (by omega : 1 ≤ t.natAbs)
      exact le_self_pow₀ h1 (by omega)
    have hqt : ((q.eval t : ℤ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast ht
    have hBge : (2 * (H : ℝ)) / (q.leadingCoeff : ℝ) < (t.natAbs : ℝ) := by
      have h1 : (2 * (H : ℝ)) / (q.leadingCoeff : ℝ) ≤
          (Nat.ceil ((2 * (H : ℝ)) / (q.leadingCoeff : ℝ)) : ℝ) := Nat.le_ceil _
      have h2N : Nat.ceil ((2 * (H : ℝ)) / (q.leadingCoeff : ℝ)) + 1 ≤ B := le_max_right T0 _
      have h2 : (Nat.ceil ((2 * (H : ℝ)) / (q.leadingCoeff : ℝ)) : ℝ) + 1 ≤ (B : ℝ) := by
        exact_mod_cast h2N
      have h3 : (B : ℝ) < (t.natAbs : ℝ) := by exact_mod_cast hgt
      linarith
    have hmul : 2 * (H : ℝ) < (q.leadingCoeff : ℝ) * (t.natAbs : ℝ) := by
      have := (div_lt_iff₀ hL).mp hBge; linarith
    have hmul2 : (q.leadingCoeff : ℝ) * (t.natAbs : ℝ) ≤
        (q.leadingCoeff : ℝ) * (t.natAbs : ℝ) ^ q.natDegree :=
      mul_le_mul_of_nonneg_left hpow hL.le
    linarith
  have hfin : Set.Finite {t : ℤ | q.eval t ≤ (H : ℤ)} :=
    (Finset.Icc (-(B : ℤ)) (B : ℤ)).finite_toSet.subset (fun t ht => hsub t ht)
  exact hfin.to_subtype

private lemma card_Icc_int (M : ℕ) :
    (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
  rw [Int.card_Icc]
  omega

/-- Counting `{t : ℤ | q(t) ≤ H}` has asymptotic `2 * L^(-1/d) * H^(1/d)`. -/
theorem poly_box_tendsto (q : ℤ[X]) (hd : 0 < q.natDegree) (heven : Even q.natDegree)
    (hlc : 0 < q.leadingCoeff) :
    Tendsto
      (fun H : ℕ =>
        (Nat.card {t : ℤ // q.eval t ≤ (H : ℤ)} : ℝ) / (H : ℝ) ^ (1 / (q.natDegree : ℝ)))
      atTop (nhds (2 * (q.leadingCoeff : ℝ) ^ (-(1 / (q.natDegree : ℝ))))) := by
  set d := q.natDegree
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hL : (0 : ℝ) < (q.leadingCoeff : ℝ) := by exact_mod_cast hlc
  set c0 : ℝ := 2 * (q.leadingCoeff : ℝ) ^ (-(1 / (d : ℝ)))
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick small δ ∈ (0, 1/2) such that 2 * ((1±δ)L)^(-1/d) is within ε/2 of c0
  have hcont : ContinuousAt (fun x : ℝ => 2 * (x * (q.leadingCoeff : ℝ)) ^ (-(1 / (d : ℝ)))) 1 := by
    have hpos : (1 : ℝ) * (q.leadingCoeff : ℝ) ≠ 0 := by positivity
    exact (continuousAt_const.mul ((continuousAt_id.mul continuousAt_const).rpow_const (Or.inl hpos)))
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ0, hδ0pos, hδ0⟩ := hcont (ε / 2) (by linarith)
  set δ : ℝ := min (1 / 2) (δ0 / 2)
  have hδpos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδlt : δ < δ0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hclose_plus :
      |2 * ((1 + δ) * (q.leadingCoeff : ℝ)) ^ (-(1 / (d : ℝ))) - c0| < ε / 2 := by
    have h1 := hδ0 (x := 1 + δ) (by rw [Real.dist_eq]; simp [abs_of_pos hδpos, hδlt])
    rw [Real.dist_eq, one_mul] at h1
    exact h1
  have hclose_minus :
      |2 * ((1 - δ) * (q.leadingCoeff : ℝ)) ^ (-(1 / (d : ℝ))) - c0| < ε / 2 := by
    have h1 := hδ0 (x := 1 - δ) (by
      rw [Real.dist_eq, show (1 - δ) - 1 = -δ by ring, abs_neg, abs_of_pos hδpos]; exact hδlt)
    rw [Real.dist_eq, one_mul] at h1
    exact h1
  obtain ⟨T0, hT0pos, hsand⟩ := poly_sandwich q hd heven hlc hδpos
  -- Bound max of q on [-T0, T0]
  have hfinIcc : (Finset.Icc (-(T0 : ℤ)) (T0 : ℤ)).Nonempty :=
    ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  set M0 : ℤ := (Finset.Icc (-(T0 : ℤ)) (T0 : ℤ)).sup' hfinIcc (fun t => q.eval t)
  -- Threshold H0 so that (2*T0 + 3) / H^(1/d) < ε/2 and H ≥ M0
  have hinv_tends : Tendsto (fun H : ℕ => ((2 * T0 + 3 : ℕ) : ℝ) / (H : ℝ) ^ (1 / (d : ℝ)))
      atTop (nhds 0) := by
    have hpow : Tendsto (fun H : ℕ => (H : ℝ) ^ (1 / (d : ℝ))) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (d : ℝ))).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hpow
  rw [Metric.tendsto_atTop] at hinv_tends
  obtain ⟨H1, hH1⟩ := hinv_tends (ε / 2) (by linarith)
  refine ⟨max (max H1 2) (Int.toNat (max M0 0) + 1), fun H hH => ?_⟩
  have hHgeH1 : H1 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hH2 : 2 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hHM0 : M0 ≤ (H : ℤ) := by
    have : Int.toNat (max M0 0) + 1 ≤ H := le_trans (le_max_right _ _) hH
    omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hHpow_pos : (0 : ℝ) < (H : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hHpos _
  have hsmall : ((2 * T0 + 3 : ℕ) : ℝ) / (H : ℝ) ^ (1 / (d : ℝ)) < ε / 2 := by
    have := hH1 H hHgeH1
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
    exact this
  set K_lo : ℕ := Nat.floor (((H : ℝ) / ((1 + δ) * (q.leadingCoeff : ℝ))) ^ (1 / (d : ℝ)))
  set K_hi : ℕ := Nat.floor (((H : ℝ) / ((1 - δ) * (q.leadingCoeff : ℝ))) ^ (1 / (d : ℝ)))
  have h1p : (0 : ℝ) < (1 + δ) * (q.leadingCoeff : ℝ) := by nlinarith
  have h1m : (0 : ℝ) < (1 - δ) * (q.leadingCoeff : ℝ) := by nlinarith
  -- Lower bound on Nat.card: every t in [-K_lo, K_lo] satisfies q.eval t ≤ H
  have hlower_sub : ∀ t ∈ Finset.Icc (-(K_lo : ℤ)) (K_lo : ℤ), q.eval t ≤ (H : ℤ) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    by_cases hbig : T0 ≤ t.natAbs
    · have hup := (hsand t hbig).2
      have htle : (t.natAbs : ℝ) ≤ ((H : ℝ) / ((1 + δ) * (q.leadingCoeff : ℝ))) ^ (1 / (d : ℝ)) := by
        have h1 : (t.natAbs : ℝ) ≤ (K_lo : ℝ) := by exact_mod_cast (by omega : t.natAbs ≤ K_lo)
        exact h1.trans (Nat.floor_le (by positivity))
      have hpow : (t.natAbs : ℝ) ^ d ≤ (H : ℝ) / ((1 + δ) * (q.leadingCoeff : ℝ)) := by
        have hle := pow_le_pow_left₀ (Nat.cast_nonneg _) htle d
        have hrhs : (((H : ℝ) / ((1 + δ) * (q.leadingCoeff : ℝ))) ^ (1 / (d : ℝ))) ^ d =
            (H : ℝ) / ((1 + δ) * (q.leadingCoeff : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have hmul : (1 / (d : ℝ)) * (d : ℝ) = 1 := one_div_mul_cancel hdR.ne'
          rw [hmul, Real.rpow_one]
        rwa [hrhs] at hle
      have hmul2 : (1 + δ) * (q.leadingCoeff : ℝ) * (t.natAbs : ℝ) ^ d ≤ (H : ℝ) := by
        have := (le_div_iff₀' h1p).mp hpow
        linarith
      exact_mod_cast (hup.trans hmul2)
    · have hmem : t ∈ Finset.Icc (-(T0 : ℤ)) (T0 : ℤ) := by
        rw [Finset.mem_Icc]; omega
      exact (Finset.le_sup' (f := fun t => q.eval t) hmem).trans hHM0
  -- Upper bound on Nat.card: every t with q.eval t ≤ H lies in [-max T0 K_hi, max T0 K_hi]
  have hupper_sub : ∀ t : ℤ, q.eval t ≤ (H : ℤ) →
      t ∈ Finset.Icc (-(max T0 K_hi : ℤ)) (max T0 K_hi : ℤ) := by
    intro t ht
    rw [Finset.mem_Icc]
    by_cases hbig : T0 ≤ t.natAbs
    · have hlow := (hsand t hbig).1
      have hqt : ((q.eval t : ℤ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast ht
      have hpow : (t.natAbs : ℝ) ^ d ≤ (H : ℝ) / ((1 - δ) * (q.leadingCoeff : ℝ)) := by
        rw [le_div_iff₀' h1m]; linarith
      have hrt : (t.natAbs : ℝ) ≤ ((H : ℝ) / ((1 - δ) * (q.leadingCoeff : ℝ))) ^ (1 / (d : ℝ)) := by
        have h1 := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
          mul_one_div_cancel hdR.ne', Real.rpow_one] at h1
        exact h1
      have hnat : t.natAbs ≤ K_hi := Nat.le_floor hrt
      have : t.natAbs ≤ max T0 K_hi := le_trans hnat (le_max_right _ _)
      omega
    · have : t.natAbs ≤ max T0 K_hi := le_trans (by omega : t.natAbs ≤ T0) (le_max_left _ _)
      omega
  have : Finite {t : ℤ // q.eval t ≤ (H : ℤ)} := poly_box_finite q hd heven hlc H
  have hcard_lo : 2 * K_lo + 1 ≤ Nat.card {t : ℤ // q.eval t ≤ (H : ℤ)} := by
    rw [← card_Icc_int K_lo]
    let f : {t : ℤ // t ∈ Finset.Icc (-(K_lo : ℤ)) (K_lo : ℤ)} → {t : ℤ // q.eval t ≤ (H : ℤ)} :=
      fun x => ⟨x.1, hlower_sub x.1 x.2⟩
    have hinj : Function.Injective f := fun a b hab =>
      Subtype.ext (by simpa [f] using congrArg Subtype.val hab)
    have hc := Nat.card_le_card_of_injective f hinj
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
  have hcard_hi : Nat.card {t : ℤ // q.eval t ≤ (H : ℤ)} ≤ 2 * (T0 + K_hi) + 1 := by
    let g : {t : ℤ // q.eval t ≤ (H : ℤ)} →
        {t : ℤ // t ∈ Finset.Icc (-(max T0 K_hi : ℤ)) (max T0 K_hi : ℤ)} :=
      fun x => ⟨x.1, hupper_sub x.1 x.2⟩
    have hinj : Function.Injective g := fun a b hab =>
      Subtype.ext (by simpa [g] using congrArg Subtype.val hab)
    have hc := Nat.card_le_card_of_injective g hinj
    have hcardR : Nat.card {t : ℤ // t ∈ Finset.Icc (-(max T0 K_hi : ℤ)) (max T0 K_hi : ℤ)} =
        2 * max T0 K_hi + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
      omega
    omega
  -- Translate bounds to ℝ and divide by H^(1/d)
  have hKlo_ge : ((H : ℝ) / ((1 + δ) * (q.leadingCoeff : ℝ))) ^ (1 / (d : ℝ)) - 1 < (K_lo : ℝ) :=
    Nat.sub_one_lt_floor _
  have hKhi_le : (K_hi : ℝ) ≤ ((H : ℝ) / ((1 - δ) * (q.leadingCoeff : ℝ))) ^ (1 / (d : ℝ)) :=
    Nat.floor_le (by positivity)
  have hrpow_plus :
      ((H : ℝ) / ((1 + δ) * (q.leadingCoeff : ℝ))) ^ (1 / (d : ℝ)) =
        (H : ℝ) ^ (1 / (d : ℝ)) * ((1 + δ) * (q.leadingCoeff : ℝ)) ^ (-(1 / (d : ℝ))) := by
    rw [Real.div_rpow hHpos.le h1p.le, div_eq_mul_inv, ← Real.rpow_neg h1p.le]
  have hrpow_minus :
      ((H : ℝ) / ((1 - δ) * (q.leadingCoeff : ℝ))) ^ (1 / (d : ℝ)) =
        (H : ℝ) ^ (1 / (d : ℝ)) * ((1 - δ) * (q.leadingCoeff : ℝ)) ^ (-(1 / (d : ℝ))) := by
    rw [Real.div_rpow hHpos.le h1m.le, div_eq_mul_inv, ← Real.rpow_neg h1m.le]
  have hloR : 2 * ((1 + δ) * (q.leadingCoeff : ℝ)) ^ (-(1 / (d : ℝ))) -
      ((2 * T0 + 3 : ℕ) : ℝ) / (H : ℝ) ^ (1 / (d : ℝ)) ≤
      (Nat.card {t : ℤ // q.eval t ≤ (H : ℤ)} : ℝ) / (H : ℝ) ^ (1 / (d : ℝ)) := by
    have h1 : (2 * (K_lo : ℝ) + 1) ≤ (Nat.card {t : ℤ // q.eval t ≤ (H : ℤ)} : ℝ) := by
      exact_mod_cast hcard_lo
    have h2 : 2 * ((H : ℝ) ^ (1 / (d : ℝ)) * ((1 + δ) * (q.leadingCoeff : ℝ)) ^ (-(1 / (d : ℝ)))) -
        ((2 * T0 + 3 : ℕ) : ℝ) ≤ (Nat.card {t : ℤ // q.eval t ≤ (H : ℤ)} : ℝ) := by
      rw [← hrpow_plus]
      have hT0R : (0 : ℝ) ≤ (T0 : ℝ) := Nat.cast_nonneg _
      push_cast
      linarith
    rw [le_div_iff₀ hHpow_pos]
    have h3 : (2 * ((1 + δ) * (q.leadingCoeff : ℝ)) ^ (-(1 / (d : ℝ))) -
        ((2 * T0 + 3 : ℕ) : ℝ) / (H : ℝ) ^ (1 / (d : ℝ))) * (H : ℝ) ^ (1 / (d : ℝ)) =
        2 * ((H : ℝ) ^ (1 / (d : ℝ)) * ((1 + δ) * (q.leadingCoeff : ℝ)) ^ (-(1 / (d : ℝ)))) -
        ((2 * T0 + 3 : ℕ) : ℝ) := by
      field_simp [hHpow_pos.ne']
    linarith
  have hhiR : (Nat.card {t : ℤ // q.eval t ≤ (H : ℤ)} : ℝ) / (H : ℝ) ^ (1 / (d : ℝ)) ≤
      2 * ((1 - δ) * (q.leadingCoeff : ℝ)) ^ (-(1 / (d : ℝ))) +
      ((2 * T0 + 3 : ℕ) : ℝ) / (H : ℝ) ^ (1 / (d : ℝ)) := by
    have h1 : (Nat.card {t : ℤ // q.eval t ≤ (H : ℤ)} : ℝ) ≤ 2 * ((T0 : ℝ) + (K_hi : ℝ)) + 1 := by
      exact_mod_cast hcard_hi
    have h2 : (Nat.card {t : ℤ // q.eval t ≤ (H : ℤ)} : ℝ) ≤
        2 * ((H : ℝ) ^ (1 / (d : ℝ)) * ((1 - δ) * (q.leadingCoeff : ℝ)) ^ (-(1 / (d : ℝ)))) +
        ((2 * T0 + 3 : ℕ) : ℝ) := by
      rw [← hrpow_minus]
      push_cast
      linarith
    rw [div_le_iff₀ hHpow_pos]
    have h3 : (2 * ((1 - δ) * (q.leadingCoeff : ℝ)) ^ (-(1 / (d : ℝ))) +
        ((2 * T0 + 3 : ℕ) : ℝ) / (H : ℝ) ^ (1 / (d : ℝ))) * (H : ℝ) ^ (1 / (d : ℝ)) =
        2 * ((H : ℝ) ^ (1 / (d : ℝ)) * ((1 - δ) * (q.leadingCoeff : ℝ)) ^ (-(1 / (d : ℝ)))) +
        ((2 * T0 + 3 : ℕ) : ℝ) := by
      field_simp [hHpow_pos.ne']
    linarith
  rw [Real.dist_eq, abs_lt]
  have hp := abs_lt.mp hclose_plus
  have hm := abs_lt.mp hclose_minus
  constructor <;> linarith

/-- Higher-degree even polynomial box count is `o(H^(1/d))`. -/
theorem poly_box_little_o (q : ℤ[X]) {d : ℕ} (hd : 0 < d) (hlt : d < q.natDegree)
    (heven : Even q.natDegree) (hlc : 0 < q.leadingCoeff) :
    Tendsto
      (fun H : ℕ =>
        (Nat.card {t : ℤ // q.eval t ≤ (H : ℤ)} : ℝ) / (H : ℝ) ^ (1 / (d : ℝ)))
      atTop (nhds 0) := by
  have hd' : 0 < q.natDegree := by omega
  have h1 := poly_box_tendsto q hd' heven hlc
  have hexp : 1 / (q.natDegree : ℝ) - 1 / (d : ℝ) < 0 := by
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hd'R : (d : ℝ) < (q.natDegree : ℝ) := Nat.cast_lt.mpr hlt
    have : 1 / (q.natDegree : ℝ) < 1 / (d : ℝ) := one_div_lt_one_div_of_lt hdR hd'R
    linarith
  have h2R : Tendsto (fun x : ℝ => x ^ (1 / (q.natDegree : ℝ) - 1 / (d : ℝ)))
      atTop (nhds 0) := by
    have hneg := tendsto_rpow_neg_atTop (show 0 < -(1 / (q.natDegree : ℝ) - 1 / (d : ℝ)) by linarith)
    simpa only [neg_neg] using hneg
  have h2 : Tendsto (fun H : ℕ => (H : ℝ) ^ (1 / (q.natDegree : ℝ) - 1 / (d : ℝ)))
      atTop (nhds 0) :=
    h2R.comp tendsto_natCast_atTop_atTop
  have hprod := h1.mul h2
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with H hH
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  rw [Real.rpow_sub hHpos]
  have hne : (H : ℝ) ^ (1 / (q.natDegree : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hHpos _).ne'
  field_simp [hne]

end SurfaceGrowthGap
