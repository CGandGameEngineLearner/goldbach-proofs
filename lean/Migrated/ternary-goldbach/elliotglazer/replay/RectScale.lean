import RationalCoordinates

open Real Finset
noncomputable section
namespace GoldbachEnergy

def rectScale (b : ℝ) (Q : ℕ) (E R G U T V : ℝ) :=
  b*Real.sqrt Q/R*G+b/E*(Real.sqrt Q*(U+7+T+V)+(1+Real.sqrt Q)*(Real.log Q/Real.log 2)*(1+b))

/-- Normalize first, so the height range needs only separate monotone endpoints. -/
theorem scaled_twist {N b E R G U T V δ : ℝ} {q Q : ℕ} {g u : ZeroTiling}
    (hn : 1<N) (hE : 0<E) (he : E ≤ N) (hR : 0<R) (hr : R ≤ Real.sqrt N)
    (hb : Real.log N ≤ b) (hq : 0<q) (hQ : q ≤ Q)
    (hG : 0≤G) (hc0 : 0 ≤ U+7+T+V)
    (hc : conductorBudget q N δ g u ≤ Real.sqrt N*G + (U+7+T+V)) :
    Real.log N/N*twistedBudget N q δ g u ≤ rectScale b Q E R G U T V := by
  let L := Real.log N
  let t := Real.sqrt q
  let v := Real.sqrt Q
  let k := Real.log q/Real.log 2
  let K := Real.log Q/Real.log 2
  have hN : 0<N := by linarith
  have hL : 0<L := Real.log_pos hn
  have hb0 : 0 ≤ b := hL.le.trans hb
  have hh : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqq : (q:ℝ) ≤ Q := by exact_mod_cast hQ
  have ht : t ≤ v := Real.sqrt_le_sqrt hqq
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hk0 : 0 ≤ k := div_nonneg (Real.log_nonneg hh) (Real.log_nonneg (by norm_num))
  have hk : k ≤ K := div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hqq) (Real.log_nonneg (by norm_num))
  have hK0 : 0 ≤ K := hk0.trans hk
  have hsN := Real.sqrt_pos.mpr hN
  have hN2 := Real.sq_sqrt hN.le
  let F := U+7+T+V
  have hbad := mul_le_mul (mul_le_mul (add_le_add_right ht 1) hk hk0 (by linarith))
    (add_le_add_right hb 1) (by linarith : 0 ≤ 1+L) (by positivity : 0 ≤ (1+v)*K)
  have hrest := add_le_add (mul_le_mul_of_nonneg_right ht hc0) hbad
  have hNorm := div_le_div₀ hb0 hb hE he
  have hSrc := mul_le_mul_of_nonneg_left hc ht0
  have hsum : twistedBudget N q δ g u ≤ t*Real.sqrt N*G+(t*F+(1+t)*k*(1+L)) := by
    unfold twistedBudget; dsimp only [L,t,k,F] at hSrc ⊢
    linarith only [hSrc]
  have hmain := mul_le_mul_of_nonneg_right (div_le_div₀ (mul_nonneg hb0 hv0)
    (mul_le_mul hb ht ht0 hb0) hR hr) hG
  have hsmall := mul_le_mul hNorm hrest (add_nonneg (mul_nonneg ht0 hc0) (by positivity)) (div_nonneg hb0 hE.le)
  have hid : L/N*(t*Real.sqrt N*G) = L*t/Real.sqrt N*G := by
    field_simp [hsN.ne',hN.ne']; ring_nf; rw [hN2]; ring
  apply (mul_le_mul_of_nonneg_left hsum (div_nonneg hL.le hN.le)).trans
  change L/N*(_+_) ≤ b*v/R*G + b/E*(v*F+(1+v)*K*(1+b))
  rw [mul_add,hid]
  exact add_le_add hmain hsmall

#print axioms scaled_twist
end GoldbachEnergy
