import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

/- We use Mertens' first theorem as formalized in BinaryShiftShortMixedEnergy.
   On a short interval (a,b] in logarithmic coordinates the factor t(1-t)
   lies between a(1-b) and b(1-a). The same bounds apply to the reciprocal
   difference quotient of the log odds. -/

noncomputable section
open Finset Filter Real
namespace SAPB.PrimeScale

def M (N : ℕ) (c : ℝ) := (Icc 1 N).filter fun r => r.Prime ∧ N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c

def h (N r : ℕ) : ℝ := 1 / (1 - Real.log r / Real.log N)


def P (N : ℕ) (a : ℝ) := Nat.primesLE ⌊(N:ℝ)^a⌋₊

lemma mem_P {N p : ℕ} {a : ℝ} : p ∈ P N a ↔ p.Prime ∧ (p:ℝ) ≤ (N:ℝ)^a := by
  simp [P, Nat.mem_primesLE, Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg N) a), and_comm]

lemma P_mono {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hab : a ≤ b) : P N a ⊆ P N b := by
  intro p hp
  obtain ⟨hpp,hp⟩ := mem_P.mp hp
  exact mem_P.mpr ⟨hpp, hp.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ N by omega)) hab)⟩

def band (N : ℕ) (a b : ℝ) := P N b \ P N a

lemma mem_band {N p : ℕ} {a b : ℝ} :
    p ∈ band N a b ↔ p.Prime ∧ (N:ℝ)^a < p ∧ (p:ℝ) ≤ (N:ℝ)^b := by
  simp only [band, Finset.mem_sdiff, mem_P, not_and, not_le]
  tauto

lemma M_eq_band {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc : c ≤ 1) : M N c = band N (1/3) c := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  ext p
  have he : N < p^3 ↔ (N:ℝ)^((1:ℝ)/3) < p := by
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow]
    rw [← Real.rpow_lt_rpow_iff (by positivity : (0:ℝ) ≤ N)
      (by positivity : (0:ℝ) ≤ (p:ℝ)^3) (by norm_num : (0:ℝ) < 1/3)]
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  rw [mem_band, ← he, M, mem_filter, mem_Icc]
  exact and_iff_right_of_imp (fun h => ⟨h.1.pos, by
    exact_mod_cast h.2.2.trans ((Real.rpow_le_rpow_of_exponent_le hN1 hc).trans_eq
      (Real.rpow_one _))⟩)

def mass (N : ℕ) (a b : ℝ) : ℝ :=
  (∑ p ∈ band N a b, Real.log p / p) / Real.log N

lemma mass_close {a b ε : ℝ} (ha : 0 < a) (hab : a < b) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, |mass N a b - (b-a)| ≤ ε := by
  obtain ⟨K, _, hK⟩ := WeightedTorusJets.Mertens.prime_log_div_bounded_error
  have ht : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_ge_atTop (2*K/ε))]
    with N hN hL
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hr (t : ℝ) (ht : 0 < t) : |(∑ p ∈ P N t, Real.log p / p) - t*Real.log N| ≤ K := by
    rw [← Real.log_rpow hN0]
    exact hK _ (Real.one_le_rpow hN1.le ht.le)
  have hL' : 2*K ≤ ε * Real.log N := by
    rw [mul_comm ε]
    exact (div_le_iff₀ he).mp hL
  have hp := Real.log_pos hN1
  rw [mass, band, sum_sdiff_eq_sub (P_mono hN hab.le)]
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  rcases abs_le.mp (hr a ha) with ⟨ha₁,ha₂⟩
  rcases abs_le.mp (hr b (ha.trans hab)) with ⟨hb₁,hb₂⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def S (N : ℕ) (a b : ℝ) := ∑ p ∈ band N a b, h N p / (p : ℝ)

lemma S_add {N : ℕ} (hN : 2 ≤ N) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    S N a c = S N a b + S N b c := by
  unfold S band
  rw [sum_sdiff_eq_sub (P_mono hN (hab.trans hbc)), sum_sdiff_eq_sub (P_mono hN hab),
    sum_sdiff_eq_sub (P_mono hN hbc)]
  ring

lemma bounds {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hb : b ≤ 1/2) :
    a * (1-b) * S N a b ≤ mass N a b ∧ mass N a b ≤ b * (1-a) * S N a b := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hL := Real.log_pos hN1
  have key (p : ℕ) (hp : p ∈ band N a b) :
      a * (1-b) * (h N p / (p:ℝ)) ≤ Real.log p / p / Real.log N ∧
      Real.log p / p / Real.log N ≤ b * (1-a) * (h N p / (p:ℝ)) := by
    obtain ⟨hp,hl,hu⟩ := mem_band.mp hp
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    have ht : a ≤ Real.log p / Real.log N := by
      rw [le_div_iff₀ hL, ← Real.log_rpow hN0]
      exact Real.log_le_log (by positivity) hl.le
    have hu' : Real.log p / Real.log N ≤ b := by
      rw [div_le_iff₀ hL, ← Real.log_rpow hN0]
      exact Real.log_le_log hp0 hu
    have ht0 := div_nonneg (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.pos)) hL.le
    have ht1 : 0 < 1 - Real.log p / Real.log N := by linarith
    rw [div_right_comm, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hp0,
      div_le_div_iff_of_pos_right hp0]
    unfold h
    rw [← mul_div_assoc, ← mul_div_assoc, mul_one, mul_one, div_le_iff₀ ht1, le_div_iff₀ ht1]
    exact ⟨mul_le_mul ht (by linarith) (by linarith) ht0,
      mul_le_mul hu' (by linarith) ht1.le (ht0.trans hu')⟩
  unfold S mass
  rw [mul_sum, mul_sum, sum_div]
  exact ⟨sum_le_sum fun p hp => (key p hp).1, sum_le_sum fun p hp => (key p hp).2⟩


def D (x : ℝ) := Real.log x - Real.log (1-x)

private lemma log_diff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a * (Real.log b - Real.log a) ≤ b-a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have hh := (le_div_iff₀ ha).mp (le_sub_iff_add_le.mp h)
  linarith

lemma D_bounds {a b : ℝ} (ha : 1/3 ≤ a) (hab : a < b) (hb : b ≤ 1/2) :
    a * (1-b) * (D b - D a) ≤ b-a ∧ b-a ≤ b * (1-a) * (D b - D a) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have ha1 : 0 < 1-a := by linarith
  have hb1 : 0 < 1-b := by linarith
  have h₁ := log_diff (a*(1-b)) (b*(1-a)) (by positivity) (by positivity)
  have h₂ := log_diff (b*(1-a)) (a*(1-b)) (by positivity) (by positivity)
  rw [Real.log_mul ha0.ne' hb1.ne', Real.log_mul hb0.ne' ha1.ne'] at h₁ h₂
  unfold D
  exact ⟨by linarith, by linarith⟩

private lemma squeeze {A B d U V E ε : ℝ}
    (hd : 0 < d) (hA : 1/6 ≤ A) (hB : B-A = d) (hε : 0 < ε) (hsmall : d ≤ ε/72)
    (hV : A * V ≤ d ∧ d ≤ B * V) (hU : A * U ≤ E ∧ E ≤ B * U)
    (he : |E - d| ≤ ε * d / 12) : |U-V| ≤ ε * d := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hV' : V ≤ 6*d := by
    apply le_of_mul_le_mul_left _ hA0
    nlinarith [mul_le_mul_of_nonneg_left hA hd.le, hV.1]
  have hdV : (B-A)*V ≤ ε*d/12 := by
    rw [hB]
    nlinarith [mul_le_mul_of_nonneg_left hV' hd.le, mul_le_mul_of_nonneg_left hsmall hd.le]
  have hAd := mul_le_mul_of_nonneg_right hA (mul_pos hε hd).le
  have hBd := mul_le_mul_of_nonneg_right (show 1/6 ≤ B by linarith) (mul_pos hε hd).le
  obtain ⟨hel, heu⟩ := abs_le.mp he
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ hB0
    linarith [hU.2,hV.1]
  · apply le_of_mul_le_mul_left _ hA0
    linarith [hU.1,hV.2]

lemma small_band {a b ε : ℝ} (ha : 1/3 ≤ a) (hab : a < b) (hb : b ≤ 1/2)
    (he : 0 < ε) (hs : b-a ≤ ε/72) :
    ∀ᶠ N : ℕ in atTop, |S N a b - (D b - D a)| ≤ ε * (b-a) := by
  have hd := sub_pos.mpr hab
  filter_upwards [eventually_ge_atTop 2,
    mass_close (by linarith : 0 < a) hab (by positivity : 0 < ε * (b-a) / 12)]
    with N hN h
  have hA : 1/6 ≤ a * (1-b) := by
    have hm := mul_le_mul ha (show 1/2 ≤ 1-b by linarith) (by norm_num) (by linarith)
    linarith
  exact squeeze hd hA (show b*(1-a) - a*(1-b) = b-a by ring) he hs
    (D_bounds ha hab hb) (bounds hN hb) h

lemma many_bands {ε : ℝ} (he : 0 < ε) (n : ℕ) {a b : ℝ} (ha : 1/3 ≤ a)
    (hab : a < b) (hb : b ≤ 1/2) (hn : b-a ≤ n * (ε/72)) :
    ∀ᶠ N : ℕ in atTop, |S N a b - (D b - D a)| ≤ ε * (b-a) := by
  induction n generalizing a with
  | zero => simp at hn; linarith
  | succ n ih =>
    by_cases hs : b-a ≤ ε/72
    · exact small_band ha hab hb he hs
    let z := a + ε/72
    have haz : a < z := by unfold z; linarith
    have hzb : z < b := by unfold z; linarith
    have hn' : b-z ≤ n * (ε/72) := by push_cast at hn; unfold z; linarith
    filter_upwards [eventually_ge_atTop 2, small_band ha haz (hzb.le.trans hb) he
      (by unfold z; linarith), ih (ha.trans haz.le) hzb hn'] with N hN h₁ h₂
    rw [S_add hN haz.le hzb.le]
    obtain ⟨hl,hu⟩ := abs_le.mp h₁
    obtain ⟨hl',hu'⟩ := abs_le.mp h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem prime_sum {c ε : ℝ} (hc : 1/3 < c) (hc' : c ≤ 1/2) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, |(∑ p ∈ M N c, h N p / (p:ℝ)) - Real.log (2*c/(1-c))| ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((c-1/3)/(ε/72))
  have h₀ : c - 1/3 ≤ n * (ε/72) := ((div_lt_iff₀ (by positivity)).mp hn).le
  filter_upwards [eventually_ge_atTop 2, many_bands he n le_rfl hc hc' h₀] with N hN hm
  have hc0 : 0 < c := by linarith
  have hc1 : 0 < 1-c := by linarith
  have hlog : Real.log (2*c/(1-c)) = D c - D (1/3) := by
    unfold D
    rw [Real.log_div (by positivity) hc1.ne', Real.log_mul (by norm_num) hc0.ne',
      show (1:ℝ) - 1/3 = 2 * (1/3) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [M_eq_band hN (by linarith : c ≤ 1), hlog]
  exact hm.trans (mul_le_of_le_one_right he.le (by linarith))

end SAPB.PrimeScale
