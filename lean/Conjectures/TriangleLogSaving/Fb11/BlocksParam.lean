import Conjectures.TriangleLogSaving.Fb11.Basic

noncomputable section
namespace FB11
open Filter

private theorem block_scales (X : ℕ) (hl : 1 ≤ L X) :
    1 ≤ H X ∧ 1 ≤ K X ∧ (H X:ℝ) ≤ 2 * (L X)^10 ∧ (L X)^5 ≤ 2 * K X := by
  have hh : (L X)^10 ≤ (H X:ℝ) := Nat.le_ceil _
  have hb : 1 ≤ (L X)^10 := one_le_pow₀ hl
  have hh' : 1 ≤ H X := by exact_mod_cast hb.trans hh
  have hk : 1 ≤ K X := by
    rw [K, Nat.le_sqrt]
    exact hh'
  have hk' : (1:ℝ) ≤ K X := by exact_mod_cast hk
  have hu : (H X:ℝ) < (L X)^10 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hv : (H X:ℝ) < ((K X:ℝ)+1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (H X)
  have hpow : ((L X)^5)^2 < ((K X:ℝ)+1)^2 := by
    rw [← pow_mul]
    exact hh.trans_lt hv
  have hs : (L X)^5 < (K X:ℝ)+1 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hpow
  exact ⟨hh',hk,by linarith only [hb,hu], by linarith only [hs,hk']⟩

private theorem block_smallV {u v l k ε : ℝ}
    (hε : 0 < ε) (hk : l^5 ≤ 2*k) (ha : 3600*u*v/ε^2 ≤ l) :
    1800*u*v*l^4 ≤ ε^2*k := by
  have h : 3600*u*v ≤ l*ε^2 := (div_le_iff₀ (sq_pos_of_pos hε)).mp ha
  have ht := mul_le_mul_of_nonneg_right h (show 0 ≤ l^4 by positivity)
  have hr := mul_le_mul_of_nonneg_left hk (sq_nonneg ε)
  linarith only [ht,hr]

private theorem block_smallR {r h l ε : ℝ}
    (hε : 0 < ε) (hr : 0 ≤ r) (hl : 1 ≤ l)
    (hh : h ≤ 2*l^10) (ha : 6*r/ε ≤ l) : 3*r*h ≤ ε*l^19 := by
  have hm : 6*r ≤ l*ε := (div_le_iff₀ hε).mp ha
  calc
    _ ≤ 3*r*(2*l^10) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = (6*r)*l^10 := by ring
    _ ≤ (l*ε)*l^10 := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = ε*l^11 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by norm_num)) hε.le

private theorem block_scalar {x l h k ε u v r : ℝ}
    (hx : 0 ≤ x) (hl : 0 < l) (hh : 0 < h) (hk : 0 < k) (hε : 0 < ε)
    (hv : 1800*u*v*l^4 ≤ ε^2*k) (hr : 3*r*h ≤ ε*l^19) :
    let B := ε * h / (600*l)
    B * (200*x) + (u*h^2)/B * (v*x*l^2/k) + h*(r*h*x/l^20) ≤ ε*h*x/l := by
  dsimp only
  have h₁ : ε * h / (600*l) * (200*x) = ε*h*x/l/3 := by ring
  have h₂ : (u*h^2)/(ε*h/(600*l)) * (v*x*l^2/k) ≤ ε*h*x/l/3 := by
    calc
      _ = (1800*u*v*l^4) * (h*x/(3*ε*k*l)) := by field_simp; ring
      _ ≤ (ε^2*k) * (h*x/(3*ε*k*l)) := mul_le_mul_of_nonneg_right hv (by positivity)
      _ = _ := by field_simp
  have h₃ : h*(r*h*x/l^20) ≤ ε*h*x/l/3 := by
    calc
      _ = (3*r*h) * (h*x/(3*l^20)) := by ring
      _ ≤ (ε*l^19) * (h*x/(3*l^20)) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := by field_simp
  linarith only [h₁,h₂,h₃]

theorem block_params (ε u v r : ℝ) (hε : 0 < ε) (hr : 0 ≤ r) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ H X ∧ 0 < L X ∧
      ∃ B : ℝ, 0 < B ∧ B * (200 * X) +
      (u * (H X:ℝ)^2)/B * (v * X * (L X)^2 / K X) +
      H X * (r * H X * X / (L X)^20) ≤ ε * H X * X / L X := by
  have hlog : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop (3600*u*v/ε^2)),
    hlog.eventually (eventually_ge_atTop (6*r/ε))] with X hl ha hb
  obtain ⟨hh,hk,hh',hk'⟩ := block_scales X hl
  have hl' : 0 < L X := zero_lt_one.trans_le hl
  have hhr : 0 < (H X:ℝ) := by exact_mod_cast hh
  have hkr : 0 < (K X:ℝ) := by exact_mod_cast hk
  refine ⟨hh,hl',ε * H X / (600*L X),by positivity,?_⟩
  exact block_scalar (Nat.cast_nonneg X) hl' hhr hkr hε
    (block_smallV hε hk' ha) (block_smallR hε hr hl hh' hb)

end FB11
end
