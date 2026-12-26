import Conjectures.TriangleLogSaving.Dy18.Defs
import Conjectures.TriangleLogSaving.Dy14.PrimeInput
import Conjectures.TriangleLogSaving.Dy14.BandMass

/-!
Reciprocal prime masses in the three short windows. We use the interval
estimate of KcTargetThm12Existence.InteriorWeighted (adapted from zicanc,
KcTargetThm12Asymptotic at d0eb482f7, Apache-2.0) as a hypothesis.
-/

namespace TriangleDensity.Thin

open Finset Filter KcSieveInterior
noncomputable section

/-- The lower endpoint of the prime window. -/
private def tdScale (N b : ℕ) : ℝ := (N : ℝ) ^ ((b : ℝ) / 100)

private theorem tdScale_pow (N b : ℕ) : tdScale N b ^ 100 = (N : ℝ) ^ b := by
  unfold tdScale
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ)),
    show (b : ℝ) / 100 * ((100 : ℕ) : ℝ) = (b : ℝ) by push_cast; ring,
    Real.rpow_natCast]

/-- Translate both integral power tests, retaining the strict lower endpoint. -/
private theorem td_mem {N b p : ℕ} (hupper : 2 * tdScale N b ≤ (N : ℝ)) :
    p ∈ pool N b ↔ p.Prime ∧ tdScale N b < (p : ℝ) ∧ (p : ℝ) ≤ 2 * tdScale N b := by
  have hx : 0 ≤ tdScale N b := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h100 : (100 : ℕ) ≠ 0 := by norm_num
  have hle : p ^ 100 ≤ N ^ b ↔ (p : ℝ) ≤ tdScale N b := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_pow, ← tdScale_pow N b,
      pow_le_pow_iff_left₀ (Nat.cast_nonneg p) hx h100]
  have hlo : N ^ b < p ^ 100 ↔ tdScale N b < (p : ℝ) :=
    lt_iff_not_ge.trans ((not_congr hle).trans lt_iff_not_ge.symm)
  have hhi : p ^ 100 ≤ 2 ^ 100 * N ^ b ↔ (p : ℝ) ≤ 2 * tdScale N b := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, ← tdScale_pow N b, ← mul_pow,
      pow_le_pow_iff_left₀ (Nat.cast_nonneg p) (by positivity) h100]
  rw [pool, Finset.mem_filter, Finset.mem_Icc, hlo, hhi]
  exact ⟨And.right, fun hp => ⟨⟨hp.1.two_le, Nat.cast_le.mp (hp.2.2.trans hupper)⟩, hp⟩⟩

private theorem td_pool_eq {N b : ℕ} (hupper : 2 * tdScale N b ≤ (N : ℝ)) :
    pool N b =
      (Icc (⌊tdScale N b⌋₊ + 1) ⌊2 * tdScale N b⌋₊).filter Nat.Prime := by
  have hx : 0 ≤ tdScale N b := Real.rpow_nonneg (Nat.cast_nonneg _) _
  ext p
  rw [td_mem hupper, Finset.mem_filter, Finset.mem_Icc, Nat.succ_le_iff, Nat.floor_lt hx,
    Nat.le_floor_iff (by positivity)]
  exact and_comm

/-- Modulus one, with the scale of the estimate chosen at the upper endpoint. -/
private theorem td_ap {C : ℝ} (hAP : ProgressionEstimate C)
    {l m : ℕ} (hl : l ≤ m) (hm : 2 ≤ m) :
    |(∑ p ∈ (Icc (l + 1) m).filter Nat.Prime, Real.log (p : ℝ)) -
      ((m : ℝ) - (l : ℝ))| ≤ C * Real.sqrt (m : ℝ) * lg m ^ 2 := by
  have hap := hAP 1 0 (l + 1) m m (by decide) (Nat.coprime_one_right 0)
    (Nat.succ_le_succ hl) le_rfl (by omega) hm
  have hs : (Icc (l + 1) m).filter (fun p => p.Prime ∧ Nat.mod p 1 = Nat.mod 0 1) =
      (Icc (l + 1) m).filter Nat.Prime := by
    ext p
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.1⟩,
      fun h => ⟨h.1, h.2, (Nat.mod_one p).trans (Nat.mod_one 0).symm⟩⟩
  rw [Nat.totient_one, Nat.cast_one, div_one, Nat.add_sub_add_right, Nat.cast_sub hl] at hap
  rw [← hs]
  exact hap

/-- The error costs at most a quarter of the window scale, and rounding
either endpoint costs less than one. -/
private theorem td_interval (hap : ∃ C : ℝ, 0 < C ∧ ProgressionEstimate C) :
    ∃ M : ℕ, ∀ x : ℝ, (M : ℝ) ≤ x →
      x / 2 ≤ ∑ p ∈ (Icc (⌊x⌋₊ + 1) ⌊2 * x⌋₊).filter Nat.Prime, Real.log (p : ℝ) ∧
      (∑ p ∈ (Icc (⌊x⌋₊ + 1) ⌊2 * x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) ≤ 2 * x := by
  obtain ⟨C, hC, hAP⟩ := hap
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (scale_budget (show (1 / 2 : ℝ) < 1 by norm_num) 2 hC (show (0 : ℝ) < 1 / 8 by norm_num))
  refine ⟨max 4 M, fun x hx => ?_⟩
  have h4 : (4 : ℝ) ≤ x := by
    exact le_trans (by exact_mod_cast le_max_left (4 : ℕ) M) hx
  have hx0 : 0 ≤ x := by linarith
  have hm : max 4 M ≤ ⌊2 * x⌋₊ := Nat.le_floor (by linarith)
  have hlm : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
  have he := hM ⌊2 * x⌋₊ ((le_max_right _ _).trans hm)
  rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at he
  have hu : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
  have hinterval := abs_le.mp ((td_ap hAP hlm (by omega)).trans he)
  constructor
  · linarith only [hinterval.1, hu, Nat.floor_le hx0, Nat.lt_floor_add_one (2 * x), h4]
  · linarith only [hinterval.2, hu, Nat.lt_floor_add_one x, h4]

/-- Each logarithm is bounded by the ambient log. Dividing by the largest
possible prime gives a lower bound for the reciprocal mass. -/
private theorem td_g_lower {N b : ℕ} (hN : Dyadic N)
    (hupper : 2 * tdScale N b ≤ (N : ℝ))
    (hlo : tdScale N b / 2 ≤ ∑ p ∈ pool N b, Real.log (p : ℝ)) :
    1 / 4 ≤ lg N * g N b := by
  have hx : 0 < tdScale N b := Real.rpow_pos_of_pos hN.pos _
  have hsum : (∑ p ∈ pool N b, Real.log (p : ℝ)) ≤
      2 * tdScale N b * (lg N * g N b) := by
    rw [g, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpp, -, hhi⟩ := (td_mem hupper).mp hp
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hlog : Real.log (p : ℝ) ≤ lg N := Real.log_le_log hp0 (hhi.trans hupper)
    calc
      _ ≤ lg N := hlog
      _ = (p : ℝ) * (lg N * (1 / (p : ℝ))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hhi
        (mul_nonneg hN.log_pos.le (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < 2 * tdScale N b by positivity)
  exact le_trans (show 2 * tdScale N b * (1 / 4) ≤ tdScale N b / 2 by linarith) (hlo.trans hsum)

private theorem td_g_upper {N b : ℕ} (hN : Dyadic N)
    (hupper : 2 * tdScale N b ≤ (N : ℝ)) (hlog : 2 ≤ Real.log (tdScale N b))
    (hhi : (∑ p ∈ pool N b, Real.log (p : ℝ)) ≤ 2 * tdScale N b) : g N b ≤ 1 := by
  have hx : 0 < tdScale N b := Real.rpow_pos_of_pos hN.pos _
  apply le_of_mul_le_mul_left _ (show 0 < 2 * tdScale N b by positivity)
  rw [mul_one, g, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun p hp => ?_) hhi
  have hlo := ((td_mem hupper).mp hp).2.1
  have hp0 := hx.trans hlo
  calc
    2 * tdScale N b * (1 / (p : ℝ)) ≤ 2 * (p : ℝ) * (1 / (p : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo.le (by norm_num)) (by positivity)
    _ = 2 := by field_simp
    _ ≤ Real.log (p : ℝ) := hlog.trans (Real.log_le_log hx hlo.le)

/-- Replacing p by p minus one in the denominator changes the sum by
a factor arbitrarily close to one once the lower endpoint is large. -/
private theorem td_h_bounds {N b : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hupper : 2 * tdScale N b ≤ (N : ℝ)) (hx : 1 / δ + 1 ≤ tdScale N b) :
    g N b ≤ h N b ∧ h N b ≤ (1 + δ) * g N b := by
  have hpoint : ∀ p ∈ pool N b, 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) ∧
      1 / ((p : ℝ) - 1) ≤ (1 + δ) * (1 / (p : ℝ)) := by
    intro p hp
    obtain ⟨hpp, hlo, -⟩ := (td_mem hupper).mp hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
    have hp0 := zero_lt_one.trans hp1
    have hd := sub_pos.mpr hp1
    have hdp : 1 ≤ ((p : ℝ) - 1) * δ := (div_le_iff₀ hδ).mp (by linarith only [hx, hlo])
    refine ⟨one_div_le_one_div_of_le hd (by linarith), ?_⟩
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hd hp0, one_mul, add_mul,
      one_mul, mul_comm δ]
    linarith only [hdp]
  rw [g, h, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun p hp => (hpoint p hp).1,
    Finset.sum_le_sum fun p hp => (hpoint p hp).2⟩

private structure TdBounds (N b : ℕ) (δ : ℝ) : Prop where
  pos : 0 < g N b
  lower : 1 / 4 ≤ lg N * g N b
  upper : g N b ≤ 1
  le_h : g N b ≤ h N b
  h_le : h N b ≤ (1 + δ) * g N b

private theorem td_window (hap : ∃ C : ℝ, 0 < C ∧ ProgressionEstimate C)
    {δ : ℝ} (hδ : 0 < δ) (b : ℕ) (hb : (0 : ℝ) < (b : ℝ) / 100)
    (hb' : (b : ℝ) / 100 < 1) :
    ∀ᶠ N : ℕ in atTop, Dyadic N → TdBounds N b δ := by
  obtain ⟨M, hM⟩ := td_interval hap
  have hscale : Tendsto (fun N : ℕ => tdScale N b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  have hmax := scale_budget hb' 0 (show (0 : ℝ) < 2 by norm_num) zero_lt_one
  filter_upwards [hscale.eventually_ge_atTop (M : ℝ),
    hscale.eventually_ge_atTop (1 / δ + 1),
    (Real.tendsto_log_atTop.comp hscale).eventually_ge_atTop 2, hmax]
    with N hm hx hlog hcut
  intro hN
  have hupper : 2 * tdScale N b ≤ (N : ℝ) := by
    simpa only [pow_zero, mul_one, Real.rpow_one, one_mul, tdScale] using hcut
  obtain ⟨hlo, hhi⟩ := hM (tdScale N b) hm
  rw [← td_pool_eq hupper] at hlo hhi
  have hl := td_g_lower hN hupper hlo
  have hu := td_g_upper hN hupper hlog hhi
  obtain ⟨hgh, hhg⟩ := td_h_bounds hδ hupper hx
  have hg : 0 < g N b := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos hN.log_pos.le hn
    linarith only [hl, this]
  exact ⟨hg, hl, hu, hgh, hhg⟩

private theorem td_mul_three {x y z X Y Z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxX : x ≤ X) (hyY : y ≤ Y) (hzZ : z ≤ Z) : x * y * z ≤ X * Y * Z :=
  mul_le_mul (mul_le_mul hxX hyY hy (hx.trans hxX)) hzZ hz
    (mul_nonneg (hx.trans hxX) (hy.trans hyY))

private theorem td_combine {N : ℕ} {δ t : ℝ} (hc : (1 + δ) ^ 3 ≤ 1 + t)
    (h17 : TdBounds N 17 δ) (h20 : TdBounds N 20 δ) (h23 : TdBounds N 23 δ) :
    0 < G N ∧ 1 / 64 ≤ lg N ^ 3 * G N ∧ G N ≤ H N ∧ H N ≤ (1 + t) * G N ∧ G N ≤ 1 := by
  have hG : 0 < G N := mul_pos (mul_pos h17.pos h20.pos) h23.pos
  refine ⟨hG, ?_, ?_, ?_, ?_⟩
  · have h4 : (0 : ℝ) ≤ 1 / 4 := by norm_num
    calc
      (1 : ℝ) / 64 = 1 / 4 * (1 / 4) * (1 / 4) := by norm_num
      _ ≤ lg N * g N 17 * (lg N * g N 20) * (lg N * g N 23) :=
        td_mul_three h4 h4 h4 h17.lower h20.lower h23.lower
      _ = lg N ^ 3 * G N := by unfold G; ring
  · exact td_mul_three h17.pos.le h20.pos.le h23.pos.le h17.le_h h20.le_h h23.le_h
  · calc
      H N ≤ (1 + δ) * g N 17 * ((1 + δ) * g N 20) * ((1 + δ) * g N 23) :=
        td_mul_three (h17.pos.le.trans h17.le_h) (h20.pos.le.trans h20.le_h)
          (h23.pos.le.trans h23.le_h) h17.h_le h20.h_le h23.h_le
      _ = (1 + δ) ^ 3 * G N := by unfold G; ring
      _ ≤ (1 + t) * G N := mul_le_mul_of_nonneg_right hc hG.le
  · simpa only [one_mul, G] using
      td_mul_three h17.pos.le h20.pos.le h23.pos.le h17.upper h20.upper h23.upper

theorem triple_density (hap : ∃ C : ℝ, 0 < C ∧ KcSieveInterior.ProgressionEstimate C) :
  ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → ∀ᶠ N : ℕ in Filter.atTop, Dyadic N →
    0 < G N ∧ c ≤ lg N ^ 3 * G N ∧ G N ≤ H N ∧ H N ≤ (1 + t) * G N ∧ G N ≤ 1 := by
  refine ⟨1 / 64, by norm_num, fun t ht => ?_⟩
  let δ := min 1 (t / 7)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have h1 : δ ≤ 1 := min_le_left _ _
  have h7 : δ ≤ t / 7 := min_le_right _ _
  have hc : (1 + δ) ^ 3 ≤ 1 + t := by
    have h2 : δ ^ 2 ≤ δ := by
      rw [sq]
      exact mul_le_of_le_one_left hδ.le h1
    have h3 : δ ^ 3 ≤ δ := by
      rw [pow_succ]
      exact (mul_le_of_le_one_right (sq_nonneg δ) h1).trans h2
    rw [show (1 + δ) ^ 3 = 1 + 3 * δ + 3 * δ ^ 2 + δ ^ 3 by ring]
    linarith only [h2, h3, h7]
  filter_upwards [td_window hap hδ 17 (by norm_num) (by norm_num),
    td_window hap hδ 20 (by norm_num) (by norm_num),
    td_window hap hδ 23 (by norm_num) (by norm_num)] with N h17 h20 h23
  intro hN
  exact td_combine hc (h17 hN) (h20 hN) (h23 hN)

end
end TriangleDensity.Thin
