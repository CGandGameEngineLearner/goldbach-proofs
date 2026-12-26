import Conjectures.TriangleLogSaving.Dy14.Defs
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorTypeI

/-!
The first two terms of Vaughan's identity with a common short cutoff.
The reindexing, Abel estimate and coefficient bounds use InteriorReindex,
InteriorComparison and InteriorTypeI of KcTargetThm12Existence, adapted
from zicanc, KcTargetThm12Asymptotic at d0eb482f7 (Apache-2.0).
-/

namespace TriangleDensity

open Finset KcSieveInterior
open scoped Classical
noncomputable section

private theorem typeOne_eta_pos : 0 < eta := by norm_num [eta]

private theorem typeOne_eta_le : eta ≤ 1 := by norm_num [eta]

private theorem typeOne_range {N a n : ℕ} (hN : 1 ≤ N) (hn : n ≤ nhi eta N a) :
    a * n < N := by
  have hu := compare_u0_pos eta typeOne_eta_pos N hN
  have hr := compare_range eta typeOne_eta_le N a n hn
  omega

/-- A rough modulus is odd and hence coprime to the dyadic parameter. -/
private theorem typeOne_coprime {N h : ℕ} (hDy : Dyadic N) (hL : 1 ≤ lg N) (hh : 1 ≤ h)
    (hr : ∀ p ∈ h.primeFactors, zz zeta N < (p : ℝ)) : h.Coprime N := by
  have hz : (2 : ℝ) ≤ zz zeta N := by
    change (2 : ℝ) ≤ Real.exp (lg N ^ zeta)
    have hp : 1 ≤ lg N ^ zeta := Real.one_le_rpow hL (by norm_num [zeta])
    linarith only [hp, Real.add_one_le_exp (lg N ^ zeta)]
  have hodd : ¬ 2 ∣ h := by
    intro hd
    have h2 := hr 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, by omega⟩)
    exact (not_lt_of_ge hz) (by simpa using h2)
  obtain ⟨k, -, rfl⟩ := hDy
  exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm).pow_right k

private theorem typeOne_rough_div {m h : ℕ} {z : ℝ} (hm : 0 < m) (hd : h ∣ m)
    (hr : ∀ p ∈ h.primeFactors, z < (p : ℝ)) :
    (∀ p ∈ (m / h).primeFactors, z < (p : ℝ)) ↔ ∀ p ∈ m.primeFactors, z < (p : ℝ) := by
  obtain ⟨g, rfl⟩ := hd
  have hh := left_ne_zero_of_mul hm.ne'
  have hg := right_ne_zero_of_mul hm.ne'
  rw [Nat.mul_div_cancel_left g (Nat.pos_of_ne_zero hh), Nat.primeFactors_mul hh hg,
    Finset.forall_mem_union]
  exact ⟨fun h' => ⟨hr, h'⟩, And.right⟩

/-- Absorb the power error before summing over the marked divisor or the modulus. -/
private theorem typeOne_absorb {x a h L s : ℝ} (hx : 0 < x) (ha : 0 < a) (hh : 0 < h)
    (hL : 0 < L) (haX : a ≤ x ^ s) (hhX : h ≤ x ^ (2 * s)) (hLX : L ^ 12 ≤ x ^ (2 * s)) :
    x / (a * h * L ^ 12) + x ^ (1 - 5 * s) ≤ 2 * x / (a * h * L ^ 12) := by
  have hsize : a * h * L ^ 12 ≤ x ^ (5 * s) := by
    calc
      _ ≤ x ^ s * x ^ (2 * s) * x ^ (2 * s) :=
        mul_le_mul (mul_le_mul haX hhX hh.le (by positivity)) hLX (by positivity) (by positivity)
      _ = x ^ (5 * s) := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx, show s + 2 * s + 2 * s = 5 * s by ring]
  have he : x ^ (1 - 5 * s) ≤ x / (a * h * L ^ 12) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ x ^ (1 - 5 * s) * x ^ (5 * s) := mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = x := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  exact (add_le_add le_rfl he).trans_eq (by ring)

private def typeOneMask (N a h : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if h ∣ N - a * n ∧ (∀ p ∈ (N - a * n).primeFactors, zz zeta N < (p : ℝ)) then f n else 0

private def typeOneSlice (N a h : ℕ) (f w : ℕ → ℝ) : ℂ :=
  ∑ n ∈ Icc (nlo eta N a) (nhi eta N a),
    if h ∣ N - a * n then
      Rz (zz zeta N) ((N - a * n) / h) * (w ((N - a * n) / h) : ℂ) * (f n : ℂ)
    else 0

/-- For a rough modulus the remaining sieve weight tests the full difference. -/
private theorem typeOne_slice_eq {N a h : ℕ} (hN : 1 ≤ N)
    (hr : ∀ p ∈ h.primeFactors, zz zeta N < (p : ℝ)) (f w : ℕ → ℝ) :
    typeOneSlice N a h f w =
      ((∑ n ∈ Icc (nlo eta N a) (nhi eta N a),
        w ((N - a * n) / h) * typeOneMask N a h f n : ℝ) : ℂ) := by
  unfold typeOneSlice
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  by_cases hd : h ∣ N - a * n
  · have hlt := typeOne_range hN (Finset.mem_Icc.mp hn).2
    have he := typeOne_rough_div (Nat.sub_pos_of_lt hlt) hd hr
    rw [ite_eq_left hd, Rz, typeOneMask]
    simp only [hd, true_and, he]
    split_ifs <;> simp
  · simp only [typeOneMask, hd, false_and, ite_false, mul_zero, Complex.ofReal_zero]

set_option maxHeartbeats 800000 in
/-- Apply Abel's inequality to the reversed cofactor, including empty intervals. -/
private theorem typeOne_slice_bound {s e : ℝ} {N a h : ℕ} {f : ℕ → ℝ}
    (hN : 1 ≤ N) (hL : 1 ≤ lg N) (hpow : lg N ^ 12 ≤ (N : ℝ) ^ (2 * s))
    (hA : AGood zeta e N bands) (ha : a ∈ Aset e N bands) (haN : (a : ℝ) ≤ (N : ℝ) ^ s)
    (hh : 1 ≤ h) (hhN : (h : ℝ) ≤ (N : ℝ) ^ (2 * s)) (hc : h.Coprime N)
    (hr : ∀ p ∈ h.primeFactors, zz zeta N < (p : ℝ)) (hf : LocalControl s N f)
    (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n) (hw : Monotone w) :
    ‖typeOneSlice N a h f w‖ ≤
      w N * (2 * (N : ℝ) / lg N ^ 12) * (1 / (h : ℝ)) * (1 / (a : ℝ)) := by
  have ha1 := Aset_pos ha
  have hlo := compare_nlo_pos eta typeOne_eta_pos typeOne_eta_le N hN a ha1
  have hL0 := zero_lt_one.trans_le hL
  let B := 2 * (N : ℝ) / ((a : ℝ) * h * lg N ^ 12)
  have hB : 0 ≤ B := by unfold B; positivity
  have hsum : ∀ m, nlo eta N a ≤ m → m ≤ nhi eta N a →
      |∑ n ∈ Icc (nlo eta N a) m, typeOneMask N a h f n| ≤ B := by
    intro m hm hm'
    have hloc := hf a h (nlo eta N a) m ha1 haN (hA.cop a ha) (hA.pf_hi a ha)
      hh hhN hc hr hlo hm (typeOne_range hN hm')
    exact hloc.trans (typeOne_absorb (by positivity) (by positivity) (by positivity)
      hL0 haN hhN hpow)
  have hab := compare_abel (typeOneMask N a h f) (fun n => w ((N - a * n) / h)) B
    (nlo eta N a) (nhi eta N a) (fun _ => hw0 _)
    (fun n => hw (Nat.div_le_div_right
      (Nat.sub_le_sub_left (Nat.mul_le_mul_left a (Nat.le_succ n)) N))) hB hsum
  have hwN : w ((N - a * nlo eta N a) / h) ≤ w N :=
    hw ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  rw [typeOne_slice_eq hN hr, Complex.norm_real, Real.norm_eq_abs]
  refine (hab.trans (mul_le_mul_of_nonneg_right hwN hB)).trans_eq ?_
  unfold B
  ring

private theorem typeOne_norm_sum {D : Finset ℕ} {S : ℕ → ℂ} {M H : ℝ} (hM : 0 ≤ M)
    (hH : ∑ d ∈ D, (1 : ℝ) / (d : ℝ) ≤ H)
    (hS : ∀ d ∈ D, ‖S d‖ ≤ M * (1 / (d : ℝ))) :
    ‖∑ d ∈ D, S d‖ ≤ M * H := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hS).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hH hM

private def typeOneBlock (N h : ℕ) (F : ℕ → ℂ) (w : ℕ → ℝ) : ℂ :=
  ∑ g ∈ Icc 1 N, Rz (zz zeta N) g * (w g : ℂ) * F (h * g)

set_option maxHeartbeats 800000 in
/-- Summing the reciprocal divisor bound exactly cancels the normalization. -/
private theorem typeOne_block_bound {s e : ℝ} {N : ℕ} {f : ℕ → ℝ}
    (hN : 1 ≤ N) (hDy : Dyadic N) (hL : 1 ≤ lg N)
    (hpow : lg N ^ 12 ≤ (N : ℝ) ^ (2 * s)) (hA : AGood zeta e N bands)
    (hsmall : ∀ a ∈ Aset e N bands, (a : ℝ) ≤ (N : ℝ) ^ s) (hf : LocalControl s N f)
    (h : ℕ) (hh : 1 ≤ h) (hhN : (h : ℝ) ≤ (N : ℝ) ^ (2 * s))
    (hr : ∀ p ∈ h.primeFactors, zz zeta N < (p : ℝ))
    (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n) (hw : Monotone w) :
    ‖typeOneBlock N h (testWeight e N f) w‖ ≤
      w N * (2 * (N : ℝ) / lg N ^ 12) * (1 / (h : ℝ)) := by
  have hu := compare_u0_pos eta typeOne_eta_pos N hN
  have hv := compare_v0_lt eta typeOne_eta_pos typeOne_eta_le N hN
  have hc := typeOne_coprime hDy hL hh hr
  have hV : 0 < Vn e N bands := lt_of_lt_of_le (by positivity) hA.V_lo
  let C := w N * (2 * (N : ℝ) / lg N ^ 12) * (1 / (h : ℝ))
  have hC : 0 ≤ C := by
    have hwN := hw0 N
    have hL0 := zero_lt_one.trans_le hL
    unfold C
    positivity
  have hbound : ‖∑ a ∈ Aset e N bands, typeOneSlice N a h f w‖ ≤ C * Vn e N bands := by
    refine typeOne_norm_sum hC hA.sum_inv.le ?_
    intro a ha
    exact typeOne_slice_bound hN hL hpow hA ha (hsmall a ha) hh hhN hc hr hf w hw0 hw
  have heq : typeOneBlock N h (testWeight e N f) w =
      (1 / (Vn e N bands : ℂ)) * ∑ a ∈ Aset e N bands, typeOneSlice N a h f w :=
    reindex_main e eta N bands (fun n => (f n : ℂ)) hu hv h hh
      (fun g => Rz (zz zeta N) g * (w g : ℂ))
  rw [heq, norm_mul, norm_div, norm_one, Complex.norm_of_nonneg hV.le]
  refine (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 1 / Vn e N bands)).trans_eq ?_
  change 1 / Vn e N bands * (C * Vn e N bands) = C
  field_simp

/-- Remove the fixed coefficients before using the bound for a single modulus. -/
private theorem typeOne_first_factor (N d : ℕ) (F : ℕ → ℂ) :
    ∑ g ∈ Icc 1 N, nu (zz zeta N) d * Rz (zz zeta N) g *
        ((Real.log (g : ℝ)) : ℂ) * F (d * g) =
      nu (zz zeta N) d * typeOneBlock N d F lg := by
  unfold typeOneBlock lg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [mul_assoc]

private theorem typeOne_second_factor (N h : ℕ) (b : ℂ) (F : ℕ → ℂ) :
    ∑ g ∈ Icc 1 N, b * Rz (zz zeta N) g * F (h * g) =
      b * typeOneBlock N h F (fun _ => 1) := by
  unfold typeOneBlock
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Complex.ofReal_one, mul_one, mul_assoc]

set_option maxHeartbeats 1200000 in
/-- The logarithmic weight costs one log in either sum. Each short variable
contributes at most twice the logarithm through the harmonic sum. -/
private theorem typeOne_terms {s M : ℝ} {N : ℕ} {F : ℕ → ℂ}
    (hs : 0 < s) (hs' : s ≤ 1 / 4000) (hN : 1 ≤ N) (hL : 1 ≤ lg N) (hM : 0 ≤ M)
    (hblock : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ (2 * s) →
      (∀ p ∈ h.primeFactors, zz zeta N < (p : ℝ)) →
      ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) → Monotone w →
        ‖typeOneBlock N h F w‖ ≤ w N * M * (1 / (h : ℝ))) :
    ‖first s N F‖ + ‖second s N F‖ ≤
      lg N * M * (2 * lg N) + lg N * M * (2 * lg N) * (2 * lg N) := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 := zero_lt_one.trans_le hNr
  have hL0 := zero_lt_one.trans_le hL
  have hcut : (cut s N : ℝ) ≤ (N : ℝ) ^ s :=
    Nat.floor_le (Real.rpow_nonneg hN0.le _)
  have hD : ∀ d ∈ Icc 1 (cut s N), (d : ℝ) ≤ (N : ℝ) ^ s := by
    intro d hd
    exact le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2) hcut
  have hDN : (N : ℝ) ^ s ≤ (N : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hNr (show s ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
  have hD2 : (N : ℝ) ^ s ≤ (N : ℝ) ^ (2 * s) :=
    Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  have hH : ∑ d ∈ Icc 1 (cut s N), (1 : ℝ) / (d : ℝ) ≤ 2 * lg N := by
    refine (typeI_harmonic (cut s N) (N : ℝ) (hcut.trans hDN) hNr).trans ?_
    change 1 + lg N ≤ 2 * lg N
    linarith only [hL]
  apply add_le_add
  · unfold first
    refine typeOne_norm_sum (by positivity) hH ?_
    intro d hd
    rw [typeOne_first_factor]
    refine typeI_term1 _ _ _ _ (by positivity) ?_
    intro hr
    exact hblock d (Finset.mem_Icc.mp hd).1 ((hD d hd).trans hD2) hr lg
      Real.log_natCast_nonneg (fun _ _ hxy => compare_log_mono _ _ hxy)
  · unfold second
    refine typeOne_norm_sum (by positivity) hH ?_
    intro d hd
    rw [mul_right_comm (lg N * M) (2 * lg N)]
    refine typeOne_norm_sum (by positivity) hH ?_
    intro j hj
    rw [typeOne_second_factor]
    have hdj : 1 ≤ d * j := Nat.mul_pos (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hj).1
    have hdjN : ((d * j : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 * s) := by
      rw [Nat.cast_mul, two_mul, Real.rpow_add hN0]
      exact mul_le_mul (hD d hd) (hD j hj) (by positivity) (by positivity)
    have hB : 0 ≤ M * (1 / ((d * j : ℕ) : ℝ)) := by positivity
    refine (typeI_term2 (zz zeta N) d j _ _ hB ?_).trans ?_
    · intro hr
      simpa only [one_mul] using hblock (d * j) hdj hdjN hr (fun _ => 1)
        (fun _ => zero_le_one) (fun _ _ _ => le_rfl)
    · have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      have hΛ : ArithmeticFunction.vonMangoldt j ≤ lg N :=
        ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hj0 ((hD j hj).trans hDN))
      refine (mul_le_mul_of_nonneg_right hΛ hB).trans_eq ?_
      rw [Nat.cast_mul]
      ring

private theorem typeOne_total {x L t : ℝ} (hx : 0 ≤ x) (hL : 1 ≤ L) (ht : 0 < t)
    (hLt : 12 / t ≤ L) :
    L ^ 3 * (L * (2 * x / L ^ 12) * (2 * L) +
      L * (2 * x / L ^ 12) * (2 * L) * (2 * L)) ≤ t * x := by
  have hL0 := zero_lt_one.trans_le hL
  have h6 : L ≤ L ^ 6 := by simpa using pow_le_pow_right₀ hL (show (1 : ℕ) ≤ 6 by norm_num)
  have hcoef : 12 / L ^ 6 ≤ t := by
    rw [div_le_iff₀ (pow_pos hL0 _), mul_comm t]
    exact ((div_le_iff₀ ht).mp hLt).trans (mul_le_mul_of_nonneg_right h6 ht.le)
  let Y := L * (2 * x / L ^ 12) * (2 * L)
  have hY : 0 ≤ Y := by unfold Y; positivity
  calc
    L ^ 3 * (Y + Y * (2 * L)) ≤ L ^ 3 * (Y * L + Y * (2 * L)) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_right hY hL) le_rfl) (by positivity)
    _ = 12 / L ^ 6 * x := by
      unfold Y
      field_simp
      ring
    _ ≤ t * x := mul_le_mul_of_nonneg_right hcoef hx

set_option maxHeartbeats 800000 in
theorem type_one {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 4000) {t : ℝ} (ht : 0 < t) :
  ∀ᶠ N : ℕ in Filter.atTop, Dyadic N →
    ∀ (e : ℝ) (f : ℕ → ℝ), AGood zeta e N bands →
    (∀ a ∈ Aset e N bands, (a : ℝ) ≤ (N : ℝ) ^ s) →
    ((Aset e N bands).card : ℝ) ≤ (N : ℝ) ^ s →
    LocalControl s N f →
    lg N ^ 3 * (‖first s N (testWeight e N f)‖ +
      ‖second s N (testWeight e N f)‖) ≤ t * (N : ℝ) := by
  obtain ⟨N₁, h₁⟩ := compare_ev_log_ge (max 1 (12 / t))
  obtain ⟨N₂, h₂⟩ := compare_ev_log_le_rpow (s / 6) (by positivity) 1
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), Filter.eventually_ge_atTop N₁,
    Filter.eventually_ge_atTop N₂] with N hN hN₁ hN₂
  intro hDy e f hA hsmall _hcard hf
  have hL : 1 ≤ lg N := (max_le_iff.mp (h₁ N hN₁)).1
  have hLt : 12 / t ≤ lg N := (max_le_iff.mp (h₁ N hN₁)).2
  have hL0 := zero_lt_one.trans_le hL
  have hpow : lg N ^ 12 ≤ (N : ℝ) ^ (2 * s) := by
    have hroot : lg N ≤ (N : ℝ) ^ (s / 6) := by simpa only [lg, one_mul] using h₂ N hN₂
    calc
      _ ≤ ((N : ℝ) ^ (s / 6)) ^ 12 := pow_le_pow_left₀ hL0.le hroot 12
      _ = (N : ℝ) ^ (2 * s) := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))]
        congr 1
        push_cast
        ring
  have hM : 0 ≤ 2 * (N : ℝ) / lg N ^ 12 := by positivity
  exact (mul_le_mul_of_nonneg_left (typeOne_terms hs hs' hN hL hM
    (typeOne_block_bound hN hDy hL hpow hA hsmall hf)) (by positivity : 0 ≤ lg N ^ 3)).trans
      (typeOne_total (Nat.cast_nonneg N) hL ht hLt)

end
end TriangleDensity
