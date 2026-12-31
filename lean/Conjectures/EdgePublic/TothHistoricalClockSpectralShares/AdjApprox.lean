import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.AdjResidue

noncomputable section
namespace HC10.Adj
open MeasureTheory Filter Topology Finset
open scoped Classical
variable {A : Type} [MeasurableSpace A] {m : ℕ} (μ : Fin m → Measure A)
  [∀ j, IsProbabilityMeasure (μ j)] {F G : Vec m A → ℝ} {e : A}
  (u : Fin m → ℝ) (D : ℝ)


lemma approx (he : MeasurableSet ({e} : Set A)) (hf : Bd F) (hg : Bd G)
    (bf : ∀ x, |F x| ≤ 1) {M t δ : ℝ} (hp : 0 < D) (hu : ∀ j, 0 ≤ u j ∧ u j ≤ M)
    (ho : ∑ j, occ μ e j ≤ D) (hM : 0 ≤ M) (hδ : ∀ j, occ μ e j ≤ δ) :
    (∫ x, |gen μ u D F x - 2*t*(F x - G x)| ∂Measure.pi μ) ≤
    Real.sqrt (M^2/D) + 2*|total μ u D e - t| +
      (∫ x, |W u D (up μ e F) x - t*G x| ∂Measure.pi μ) +
      (∫ x, |W u D (dn μ e F) x - t*G x| ∂Measure.pi μ) + (2*δ)*total μ u D e := by
  let U := W u D (up μ e F)
  let Z := W u D (dn μ e F)
  let K := W u D (mark e)
  let s := total μ u D e
  have hk : Bd K := W_bd u D (mark_bd he)
  have hu' : Bd U := W_bd u D (up_bd μ he hf)
  have hz : Bd Z := W_bd u D (dn_bd μ he hf)
  have h₁ := (hk.sub (Bd.const s)).ab.add (Bd.const (2*|s-t|))
  have h₂ := h₁.add (hu'.sub (hg.cm t)).ab
  have h₃ := h₂.add (hz.sub (hg.cm t)).ab
  have h : ∀ x, |gen μ u D F x - 2*t*(F x-G x)| ≤
      |K x-s|+2*|s-t|+|U x-t*G x|+|Z x-t*G x|+2*δ*K x := by
    intro x
    let R (j : Fin m) := u j/D * (mark e j x * (up μ e F j x - occ μ e j * F x))
    have hr : |∑ j, R j| ≤ 2*δ*K x := by
      refine (abs_sum_le_sum_abs ..).trans ?_
      unfold K W
      rw [Finset.mul_sum]
      refine sum_le_sum fun j _ => ?_
      unfold R
      have ha := div_nonneg (hu j).1 hp.le
      have hb := mark_nn e j x
      rw [abs_mul,abs_of_nonneg ha,abs_mul,abs_of_nonneg hb,←mul_assoc,mul_comm (2*δ)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha hb)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (occ_nn μ e j)]
      linarith only [up_le μ he bf j x,mul_le_of_le_one_right (occ_nn μ e j) (bf x),hδ j]
    have id : gen μ u D F x - 2*t*(F x-G x) =
        ((K x-s)+2*(s-t))*F x - (U x-t*G x) - (Z x-t*G x) + ∑ j, R j := by
      rw [gen_id μ u D he hf x]
      unfold R K s U Z
      ring
    rw [id]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) le_rfl)) hr)
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (bf x)).trans ((abs_add_le _ _).trans ?_)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hi := integral_mono (((gen_bd μ u D hf).sub ((hf.sub hg).cm (2*t))).ab.it (Measure.pi μ))
    ((h₃.add (hk.cm (2*δ))).it _) h
  have hK : (∫ x, K x ∂Measure.pi μ) = s := by
    unfold K W
    rw [integral_finsetSum _ (fun j _ => ((mark_bd he j).cm _).it _)]
    simp only [integral_const_mul,flag_int μ he,total,s]
  rw [integral_add (h₃.it _) ((hk.cm _).it _),
    integral_add (h₂.it _) ((hz.sub (hg.cm _)).ab.it _),
    integral_add (h₁.it _) ((hu'.sub (hg.cm _)).ab.it _),
    integral_add ((hk.sub (Bd.const s)).ab.it _) (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_const_mul,hK] at hi
  exact hi.trans (add_le_add (add_le_add (add_le_add
    (add_le_add (fluct μ u D he hp hu ho hM) le_rfl) le_rfl) le_rfl) le_rfl)
end HC10.Adj
end
