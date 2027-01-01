import Conjectures.EdgePublic.GeoSobolevLogQuadrature.AdjustBound

noncomputable section
namespace GSQ

def twist (R T W : ℝ) (p q : ℂ) : ℝ := window W (p-q) * spinV R T p q

def residual (R T W : ℝ) (p q : ℂ) : ℝ :=
  stress (fieldV R T) p q - twist R T W p q

lemma twist_diag (R T W : ℝ) (p : ℂ) : twist R T W p p = 0 := by
  simp [twist,spinV,spin_zero]

lemma residual_diag (R T W : ℝ) (p : ℂ) : residual R T W p p = 0 := by
  simp [residual,stress,twist_diag]

def ShearEstimate (K : ℝ) : Prop :=
  ∀ D C : ℝ, 0 < D → 0 < C → ∃ A U : ℝ, 0 < A ∧ 1 ≤ U ∧
    ∀ {n : ℕ} (x : Fin n → ℂ) (R : ℝ), PlanarData x R K D C →
    ∀ L : ℝ, U ≤ L → L^16 ≤ R/8 →
      PairOK R (twist R (L^16) (L^4)) ∧ |pairVal x R (twist R (L^16) (L^4))| ≤ A/L

def RemainderEstimate (K : ℝ) : Prop :=
  ∀ D C : ℝ, 0 < D → 0 < C → ∃ A U : ℝ, 0 < A ∧ 1 ≤ U ∧
    ∀ {n : ℕ} (x : Fin n → ℂ) (R : ℝ), PlanarData x R K D C →
    ∀ L : ℝ, U ≤ L → L^16 ≤ R/8 →
      |pairVal x R (residual R (L^16) (L^4)) + ∑ i, traceV R (L^16) (x i)| ≤ A/L

theorem window_of_estimates {K : ℝ} (hK : 2 ≤ K) (hs : ShearEstimate K)
    (he : RemainderEstimate K) : PlanarWindow K := by
  apply planar_window_of_pow
  intro D C hD hC
  obtain ⟨A,U,hA,hU,h1⟩ := hs D C hD hC
  obtain ⟨B,V,hB,hV,h2⟩ := he D C hD hC
  obtain ⟨E,hE,h3⟩ := adjust_bound C hC
  refine ⟨(A+B+E)/(4*Real.pi), max U V, by positivity, le_max_of_le_left hU, ?_⟩
  intro n x R hx L hL hr
  obtain ⟨hu,hv⟩ := max_le_iff.mp hL
  have hl := hU.trans hu
  have h0 := zero_lt_one.trans_le hl
  have ht : 1 ≤ L^16 := one_le_pow₀ hl
  obtain ⟨hj,hu'⟩ := h1 x R hx L hu hr
  have hv' := h2 x R hx L hv hr
  have hq := h3 hx hK _ ht hr
  have hl' : L ≤ (L^16)^2 := by
    rw [← pow_mul]
    exact le_self_pow₀ hl (by norm_num)
  have hfin := hq.trans (div_le_div_of_nonneg_left hE.le h0 hl')
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4 * Real.pi)).mp
  rw [← abs_of_pos (by positivity : 0 < 4 * Real.pi), ← abs_mul,
    radial_balance hx.hR hx.hn2 hx.hx (zero_lt_one.trans_le ht) hj,
    abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  apply (abs_sub _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add hu' hv')) hfin).trans_eq
  have hpi := Real.pi_pos
  field_simp

end GSQ
