import Conjectures.EdgePublic.TothConditionalHistoryPath.Base
namespace Path765
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section

/-- Joint law of a reconnected torus permutation and its induced segment permutation. -/
def coupled {d l : ℕ} (r k : ℕ) (a : ℝ)
    (G : Equiv.Perm (X d l) → Equiv.Perm (Fin k) → ℝ) : ℝ :=
  boxCutAvg d l r k (fun z t => avg d l a (fun σ => unifK k (fun τ =>
    G (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ)
      (segPerm σ (shiftedCut t z) (shiftedCut_injective t z) * τ))))

variable {d l r k : ℕ} {a : ℝ}
variable (G H : Equiv.Perm (X d l) → Equiv.Perm (Fin k) → ℝ)

lemma coupled_add : coupled r k a (fun σ τ => G σ τ + H σ τ) =
    coupled r k a G + coupled r k a H := by
  unfold coupled
  simp only [unifK_add, avg_add, boxCutAvg_add]

lemma coupled_mul (b : ℝ) : coupled r k a (fun σ τ => b * G σ τ) =
    b * coupled r k a G := by
  unfold coupled
  simp only [unifK_smul, avg_mul_const, boxCutAvg_smul]

lemma coupled_const (hr : r ≤ l+3) (hkr : k ≤ r^d) (c : ℝ) :
    coupled (d := d) (l := l) r k a (fun _ _ => c) = c := by
  unfold coupled
  simp only [unifK_const, avg_const, boxCutAvg_const hr hkr]

lemma coupled_mono (ha : 0 ≤ a) (h : ∀ σ τ, G σ τ ≤ H σ τ) :
    coupled r k a G ≤ coupled r k a H := by
  exact boxCutAvg_mono fun _ _ => avg_mono d l a ha _ _ fun _ =>
    unifK_mono fun _ => h _ _

lemma coupled_project (r k : ℕ) (a : ℝ) (f : Equiv.Perm (X d l) → ℝ) :
    coupled r k a (fun σ _ => f σ) =
    boxCutAvg d l r k (fun z t => unifK k (fun τ =>
      avg d l a (fun σ => f (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ)))) := by
  unfold coupled unifK
  simp only [avg_mul_const, avg_sum]

lemma reconnectFour {M P c : ℝ} {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd a M P c)
    (f : Equiv.Perm (X d l) → ℝ) (h : ∀ σ, |f σ| ≤ 4) :
    avg d l a f ≤ 12 / Real.sqrt (k_param d l : ℝ) +
      coupled (r_param d l) (k_param d l) a (fun σ _ => f σ) := by
  have H := sp.hQ25 (fun σ => 4⁻¹ * f σ) (by
    intro σ
    rw [abs_mul, abs_of_pos (by norm_num : 0 < (4:ℝ)⁻¹)]
    linarith [h σ])
  have H' : |coupled (r_param d l) (k_param d l) a (fun σ _ => 4⁻¹ * f σ) -
      avg d l a (fun σ => 4⁻¹ * f σ)| ≤ 3 / Real.sqrt (k_param d l:ℝ) := by
    rw [coupled_project]
    exact H
  rw [coupled_mul (fun σ _ => f σ), avg_mul_const] at H'
  rw [div_eq_mul_inv (12:ℝ)]
  have hl := (abs_le.mp H').1
  rw [div_eq_mul_inv (3:ℝ)] at hl
  linarith only [hl]

lemma elementary_loss {x y z D : ℝ} (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (h : |y-z| ≤ D) :
    (x-y)^2 ≤ 2 * (x-z)^2 + 4 * D := by
  have hd : |y-z| ≤ 2 := (abs_sub _ _).trans (by linarith)
  nlinarith only [sq_nonneg (x+y-2*z),sq_abs (y-z), h, hd, abs_nonneg (y-z)]

lemma reconnectLoss {M P c : ℝ} {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd a M P c)
    (ha : 0 ≤ a) (A I : Equiv.Perm (X d l) → ℝ)
    (B : Equiv.Perm (Fin (k_param d l)) → ℝ)
    (R : Equiv.Perm (X d l) → Equiv.Perm (Fin (k_param d l)) → ℝ)
    (hA : ∀ σ, |A σ| ≤ 1) (hI : ∀ σ, |I σ| ≤ 1) (hB : ∀ τ, |B τ| ≤ 1)
    {b e J D : ℝ} (hb : 0 ≤ b)
    (hbias : ∀ σ τ, |I σ - B τ| ≤ b * (R σ τ + e))
    (hJ : coupled (r_param d l) (k_param d l) a (fun σ τ => (A σ - B τ)^2) ≤ J)
    (hD : coupled (r_param d l) (k_param d l) a R ≤ D) :
    avg d l a (fun σ => (A σ - I σ)^2) ≤ 12 / Real.sqrt (k_param d l : ℝ) +
      (2 * J + 4 * (b * (D + e))) := by
  refine (reconnectFour sp _ ?_).trans (add_le_add le_rfl ?_)
  · intro σ
    have ht : |A σ - I σ| ≤ 2 := (abs_sub _ _).trans (by linarith [hA σ, hI σ])
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans (by norm_num)
  refine (coupled_mono _ (fun σ τ => 2*(A σ-B τ)^2 + 4*(b*(R σ τ + e))) ha
    (fun σ τ => elementary_loss (hI σ) (hB τ) (hbias σ τ))).trans ?_
  rw [coupled_add, coupled_mul, coupled_mul, coupled_mul, coupled_add,
    coupled_const sp.hr_le sp.hkr]
  gcongr

end
end Path765
