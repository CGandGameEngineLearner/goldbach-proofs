import Conjectures.TriangleLogSaving.Lc13.PrimeAP
import Conjectures.TriangleLogSaving.Lc13.Trips

namespace LeafD
open Finset Filter
open scoped Topology

private theorem manyCount {a b c j : ℕ} {x : ℝ} (hx : 1 < x)
    (ha : x ≤ 8 * a * Real.log x) (hb : x ≤ 8 * b * Real.log x)
    (hc : x^2 ≤ 8 * c * Real.log (x^2))
    (h : (a:ℝ) * b * c ≤ 500 * x^3 * j) :
    x ≤ 512000 * Real.log x ^ 3 * j := by
  have hp : 0 < x := by linarith
  have ht := Real.log_pos hx
  rw [Real.log_pow] at hc
  norm_num at hc
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  calc
    x^3 * x = x * x * x^2 := by ring
    _ ≤ (8 * a * Real.log x) * (8 * b * Real.log x) * (8 * c * (2 * Real.log x)) :=
      mul_le_mul (mul_le_mul ha hb hp.le (hp.le.trans ha)) hc (by positivity) (by positivity)
    _ = 1024 * Real.log x ^ 3 * ((a:ℝ) * b * c) := by ring
    _ ≤ 1024 * Real.log x ^ 3 * (500 * x^3 * j) := by gcongr
    _ = _ := by ring

private theorem logRoom (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, Real.log 4 + Real.log 50 + Real.log 512000 +
      3 * Real.log (Real.log x) < min η (1/2) * Real.log x := by
  let C := Real.log 4 + Real.log 50 + Real.log 512000
  have ht : Tendsto (fun y : ℝ => C / y + 3 * (Real.log y / y)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C)).div_atTop tendsto_id).add
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 3)
  have hu : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hu.eventually (ht.eventually (gt_mem_nhds (show 0 < min η (1/2) by positivity))),
    hu.eventually (eventually_gt_atTop 0)] with x h hx
  change C / Real.log x + 3 * (Real.log (Real.log x) / Real.log x) < min η (1/2) at h
  rw [← mul_div_assoc, ← add_div, div_lt_iff₀ hx] at h
  exact h

private theorem logSupply {x N j : ℕ} {η : ℝ} (hη : 0 < η) (hx : 1 < (x:ℝ))
    (hn : 16 ≤ N) (hu : N ≤ 50*x^2)
    (hr : Real.log 4 + Real.log 50 + Real.log 512000 +
      3 * Real.log (Real.log x) < min η (1/2) * Real.log x)
    (hj : (x:ℝ) ≤ 512000 * Real.log x ^ 3 * j) :
    4 ≤ j ∧ (1 / 2 - η) * Real.log N ≤ Real.log ((j / 2 : ℕ) : ℝ) := by
  have hp : (0:ℝ) < x := by linarith
  have ht := Real.log_pos hx
  have jp : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega, Nat.cast_zero, mul_zero] at hj
    linarith
  have hlog := Real.log_le_log hp hj
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow] at hlog
  norm_num at hlog
  have hf := Real.log_nonneg (show (1:ℝ) ≤ 50 by norm_num)
  have hd := mul_le_mul_of_nonneg_right (min_le_right η (1/2)) ht.le
  have hj4 : 4 ≤ j := by
    by_contra! hj4
    have hm := Real.log_le_log (show (0:ℝ) < j by positivity)
      (show (j:ℝ) ≤ 4 by exact_mod_cast hj4.le)
    linarith
  refine ⟨hj4, ?_⟩
  have hm := Real.log_le_log (show (0:ℝ) < j by positivity)
    (show (j:ℝ) ≤ 4 * ((j / 2 : ℕ) : ℝ) by exact_mod_cast (show j ≤ 4 * (j/2) by omega))
  have hj2 : 0 < j/2 := by omega
  rw [Real.log_mul (by norm_num) (by positivity)] at hm
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN := Real.log_le_log (by linarith : (0:ℝ) < N)
    (show (N:ℝ) ≤ 50 * (x:ℝ)^2 by exact_mod_cast hu)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hN
  norm_num at hN
  have hδ := min_le_left η (1/2)
  have h0 : 0 < min η (1/2) := by positivity
  calc
    _ ≤ (1/2 - min η (1/2)) * Real.log N :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hn1)
    _ ≤ (1/2 - min η (1/2)) * (Real.log 50 + 2 * Real.log x) :=
      mul_le_mul_of_nonneg_left hN (sub_nonneg.mpr (min_le_right _ _))
    _ ≤ _ := by linarith [mul_nonneg h0.le hf, mul_nonneg h0.le ht.le]

theorem supply (L : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, L ≤ N ∧ 16 ≤ N ∧ Even N ∧ N % 3 = 1 ∧
    ∃ J : Finset ℕ, J ⊆ Finset.Icc 2 (D N) ∧ (∀ p ∈ J, {p} ∈ B N) ∧
      ∅ ∈ B N ∧ 2 ≤ J.card / 2 ∧
      (1 / 2 - η) * Real.log N ≤ Real.log ((J.card / 2 : ℕ) : ℝ) := by
  have ha := ap_many 1 2 3 (by decide) (by decide) (by decide)
  have hb := ap_many 2 7 8 (by decide) (by decide) (by decide)
  have hc := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).eventually
    (ap_many 2 25 26 (by decide) (by decide) (by decide))
  obtain ⟨x, hx, hxL, hroom, h1, h2, h3⟩ :=
    ((eventually_ge_atTop 16).and ((eventually_ge_atTop L).and
      ((logRoom η hη).and (ha.and (hb.and hc))))).exists
  obtain ⟨N, hlo, hu, he, hn, J, hs, hv, hcard⟩ := triples x (by omega)
  have hxx : x ≤ x^2 := by nlinarith
  have hn16 : 16 ≤ N := by omega
  have hp : 1 < (x:ℝ) := by exact_mod_cast (show 1 < x by omega)
  change ↑(x^2 : ℕ) ≤ 8 * (ap 2 25 26 (x^2)).card * Real.log ↑(x^2 : ℕ) at h3
  rw [Nat.cast_pow] at h3
  have hcnt := manyCount (j := J.card) hp h1 h2 h3 (by exact_mod_cast hcard)
  obtain ⟨hj, hlog⟩ := logSupply hη hp hn16 hu hroom hcnt
  refine ⟨N, by omega, hn16, he, hn, J, hs, ?_, ?_, by omega, hlog⟩
  · intro p h
    obtain ⟨t, ht, hV⟩ := hv p h
    exact mem_biUnion.mpr ⟨t, ht, mem_image.mpr ⟨t, ht, by rw [hV, inter_self]⟩⟩
  · obtain ⟨p, hpJ, q, hqJ, hpq⟩ := one_lt_card.mp (show 1 < J.card by omega)
    obtain ⟨t, ht, hV⟩ := hv p hpJ
    obtain ⟨s, hs', hW⟩ := hv q hqJ
    refine mem_biUnion.mpr ⟨t, ht, mem_image.mpr ⟨s, hs', ?_⟩⟩
    rw [hV, hW]
    simp [hpq]

end LeafD
