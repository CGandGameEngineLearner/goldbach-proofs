import Conjectures.EdgePublic.GeoSobolevLogQuadrature.SpecIdent

noncomputable section
namespace GSQ
open GCV

variable {P : ℕ → ℝ → ℝ} {n : ℕ}

def sob (β : ℝ) (k : ℕ) := (1+(k:ℝ)*((k:ℝ)+1))^(-β)

def specTerm (β : ℝ) (x : Fin n → CQ.Y) (k : ℕ) :=
  (n:ℝ)^(β-2) * sob β k * weight x k

def equalTerm (β : ℝ) (P : ℕ → ℝ → ℝ) (x : Fin n → CQ.Y) (l : ℕ) :=
  (2*(l:ℝ)+3) * sob β (l+1) * CQ.quad (CQ.Z P (l+1)) x (fun _ => 1/(n:ℝ))

lemma spec_nn (β : ℝ) (x : Fin n → CQ.Y) (k : ℕ) :
    0 ≤ specTerm β x k := by
  unfold specTerm sob
  exact mul_nonneg (by positivity) (weight_nn x k)

lemma equal_nn (h : CQ.Leg P) (β : ℝ) (x : Fin n → CQ.Y) (l : ℕ) :
    0 ≤ equalTerm β P x l := by
  unfold equalTerm sob
  exact mul_nonneg (by positivity) (h.psd _ _ _)

lemma spec_scale (h : CQ.Leg P) (β : ℝ) (x : Fin n → CQ.Y) (hn : 2 ≤ n) (l : ℕ) :
    specTerm β x (l+1) = (n:ℝ)^β * equalTerm β P x l := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh : CQ.quad (CQ.Z P (l+1)) x (fun _ => 1/(n:ℝ)) =
      (1/(n:ℝ)) * (1/(n:ℝ)) * ∑ i, ∑ j, CQ.Z P (l+1) (x i) (x j) := by
    simp only [CQ.quad,Finset.mul_sum]
  rw [specTerm,equalTerm,spec_weight h x (by omega : 1 ≤ l+1),hh,
    Real.rpow_sub hp,Real.rpow_two,Nat.cast_succ]
  ring

lemma spec_sob_le {J k : ℕ} (hj : 1 ≤ J) (hk : J ≤ k)
    {β : ℝ} (hb : 1 < β) : sob β k ≤ (J:ℝ)^(-2*β) := by
  have hj' : 0 < (J:ℝ) := by exact_mod_cast hj
  have he : (J:ℝ)^2 ≤ 1+(k:ℝ)*((k:ℝ)+1) := by
    nlinarith [show (J:ℝ) ≤ k by exact_mod_cast hk]
  unfold sob
  rw [show -2*β = (2:ℝ) * (-β) by ring,Real.rpow_mul hj'.le,Real.rpow_two]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) he (by linarith)

lemma spec_band_ineq (x : Fin n → CQ.Y) (hn : 2 ≤ n) {J : ℕ}
    (hj : 1 ≤ J) {β : ℝ} (hb : 1 < β) :
    (∑ k ∈ Finset.Ico J (2*J), specTerm β x k) ≤
      (n:ℝ)^(β-2) * (J:ℝ)^(-2*β) * ∑ k ∈ Finset.Ico J (2*J), weight x k := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (spec_sob_le hj (Finset.mem_Ico.mp hk).1 hb) (by positivity))
    (weight_nn x k)

end GSQ
