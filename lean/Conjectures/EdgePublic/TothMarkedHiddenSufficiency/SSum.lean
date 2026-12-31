import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.IVisible

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l r m k p : ℕ}
open Hide801
variable {ι : Type} [Fintype ι] {D : E d l → ℝ} {z : ℝ} {N : ℕ}
  {φ : Perm (X d l) → ι} {F : Perm (X d l) → ℝ}

def afterStep (D : E d l → ℝ) (F : Perm (X d l) → ℝ) (σ : Perm (X d l)) :=
  ∑ i, D i * F (σ * step d l i)

def bitTest (φ : Perm (X d l) → ι) (F : Perm (X d l) → ℝ) (i : ι)
    (σ : Perm (X d l)) := if φ σ = i then F σ else 0

omit [Fintype ι] in
lemma bit_one (hf : ∀ σ, |F σ| ≤ 1) (i : ι) (σ : Perm (X d l)) :
    |bitTest φ F i σ| ≤ 1 := by
  unfold bitTest
  split
  · exact hf σ
  norm_num

lemma bit_sum (σ : Perm (X d l)) (G : ι → ℝ) :
    (∑ i, G i * bitTest φ F i σ) = G (φ σ) * F σ := by
  simp [bitTest]

lemma bit_step (σ : Perm (X d l)) (G : ι → ℝ) :
    (∑ i, G i * afterStep D (bitTest φ F i) σ) =
      ∑ z, D z * (G (φ (σ * step d l z)) * F (σ * step d l z)) := by
  simp only [afterStep,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← bit_sum (φ:=φ) (F:=F) (σ * step d l z) G,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma bit_bad (hD : ∀ i, 0 ≤ D i ∧ D i ≤ z) (hz : 0 ≤ z)
    (hf : ∀ σ, |F σ| ≤ 1) (σ : Perm (X d l))
    (hc : (univ.filter (fun e : E d l => φ (σ * step d l e) ≠ φ σ)).card ≤ N)
    (G : ι → ℝ) (hG : ∀ i, |G i| ≤ 1) :
    |G (φ σ) * afterStep D F σ - ∑ i, G i * afterStep D (bitTest φ F i) σ| ≤
      N * (z*2) := by
  rw [bit_step,afterStep,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ e, if φ (σ * step d l e) ≠ φ σ then z*2 else 0 := by
      apply sum_le_sum
      intro e _
      let π := σ * step d l e
      by_cases he : φ (σ * step d l e) = φ σ
      · simp only [he,ne_eq,not_true,ite_false]
        rw [mul_left_comm,sub_self,abs_zero]
      rw [ite_eq_left he]
      change |G (φ σ) * (D e * F π) - D e * (G (φ π) * F π)| ≤ _
      rw [show G (φ σ) * (D e * F π) - D e * (G (φ π) * F π) =
          D e * ((G (φ σ) - G (φ π)) * F π) by ring,abs_mul,abs_of_nonneg (hD e).1,abs_mul]
      exact mul_le_mul (hD e).2 ((mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans
        ((abs_sub _ _).trans ((add_le_add (hG _) (hG _)).trans (by norm_num))))
        (by positivity) hz
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

lemma bit_point (hD : ∀ i, 0 ≤ D i ∧ D i ≤ z) (hz : 0 ≤ z) (hn : ∑ i, D i = 1)
    (hf : ∀ σ, |F σ| ≤ 1) (σ : Perm (X d l))
    (hc : (univ.filter (fun e : E d l => φ (σ * step d l e) ≠ φ σ)).card ≤ N)
    (G : ι → ℝ) (hG : ∀ i, |G i| ≤ 1) {g M : ℝ} (hm : |g - G (φ σ)| ≤ M) :
    |(g * F σ - g * afterStep D F σ) -
      ∑ i, (G i * bitTest φ F i σ - G i * afterStep D (bitTest φ F i) σ)| ≤
      2*M + N*(z*2) := by
  rw [sum_sub_distrib,bit_sum]
  have ha : |g * F σ - G (φ σ) * F σ| ≤ M := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf σ)).trans hm
  have hb : |g * afterStep D F σ - G (φ σ) * afterStep D F σ| ≤ M := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (mix_bound (fun i => (hD i).1) hn hf σ)).trans hm
  have hh := bit_bad hD hz hf σ hc G hG
  rw [abs_le] at ha hb hh ⊢
  constructor <;> linarith

end
end Mask847
