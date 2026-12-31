import Conjectures.Bsd.ClosureHwCelllongZero.Proof.ZeroJoint32
import Conjectures.Bsd.ClosureHwCelllongZero.Proof.S1

noncomputable section
namespace ShortPhase.TileLift
open Finset Real FlipGeo FlipHarm.Conductor.ZeroSquare
open Conjectures.Bsd.SeedTests.Window

variable {ι κ : Type*} (s : Finset ι) (x : ι → ℝ) (w : ℕ → ℝ)

def toll33 (d : ℝ) := 8*exp (-d/2) + ∑' k : ℕ, if |d-log k| ≤ 1 then w k else 0
def budget33 := 32 + 8*exp (1/2) * ∑' k, w k

lemma toll_pos33 (hw : ∀ k, 0 ≤ w k) (d : ℝ) : 0 ≤ toll33 w d := by
  apply add_nonneg (by positivity : 0 ≤ (8:ℝ)*exp (-d/2))
  exact tsum_nonneg fun k => by split <;> simp [hw]

lemma fall33 (hs : Spaced s x) (u : ℝ) :
    ∑ i ∈ s, exp (-|x i-u|/2) ≤ 4 := by
  classical
  let l := s.filter fun i => x i ≤ u
  let r := s.filter fun i => ¬ x i ≤ u
  have hl : l ⊆ s := filter_subset _ _
  have hr : r ⊆ s := filter_subset _ _
  have a := exp_sum l x (fun i hi j hj => hs i (hl hi) j (hl hj)) u
    (fun i hi => (mem_filter.mp hi).2)
  have b := exp_sum r (fun i => -x i) (by
    intro i hi j hj ne
    rw [neg_sub_neg]
    exact hs j (hr hj) i (hr hi) ne.symm) (-u)
    (fun i hi => neg_le_neg (le_of_not_ge (mem_filter.mp hi).2))
  rw [← sum_filter_add_sum_filter_not s (fun i => x i ≤ u)]
  refine (add_le_add (le_of_eq ?_) (le_of_eq ?_)).trans ((add_le_add a b).trans (by norm_num))
  · exact sum_congr rfl fun i hi => by
      rw [abs_of_nonpos (sub_nonpos.mpr (mem_filter.mp hi).2),neg_neg]
  · exact sum_congr rfl fun i hi => by
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge (mem_filter.mp hi).2)),neg_sub,neg_sub_neg]

lemma ring33 (hs : Spaced s x) (u d : ℝ) (v : ℝ) (hv : 0 ≤ v) :
    (∑ j ∈ s, if |(|x j-u|) - d| ≤ 1 then v else 0) ≤ 8*exp (1/2)*v := by
  calc
    _ ≤ ∑ j ∈ s, (near 1 (u+d) (x j) + near 1 (u-d) (x j))*v := by
      refine sum_le_sum fun j _ => ?_
      split
      · rename_i h
        apply le_mul_of_one_le_left hv
        have large (z : ℝ) (hz : |z-x j| ≤ 1) : 1 ≤ near 1 z (x j) := by
          rw [near,ite_eq_left hz]
          exact one_le_exp_iff.mpr (by positivity)
        rcases le_total u (x j) with k|k
        · rw [abs_of_nonneg (sub_nonneg.mpr k)] at h
          exact (large (u+d) (by rw [show u+d-x j = -(x j-u-d) by ring,abs_neg]; exact h)).trans
            (le_add_of_nonneg_right (near_nn ..))
        · rw [abs_of_nonpos (sub_nonpos.mpr k),neg_sub] at h
          exact (large (u-d) (by rw [show u-d-x j = u-x j-d by ring]; exact h)).trans
            (le_add_of_nonneg_left (near_nn ..))
      · exact mul_nonneg (add_nonneg (near_nn ..) (near_nn ..)) hv
    _ ≤ _ := by
      rw [← sum_mul,sum_add_distrib]
      apply mul_le_mul_of_nonneg_right _ hv
      linarith only [row s x hs 1 (u+d),row s x hs 1 (u-d)]

theorem row33 (hs : Spaced s x) (sw : Summable w) (hw : ∀ k, 0 ≤ w k) (u : ℝ) :
    ∑ j ∈ s, toll33 w |x j-u| ≤ budget33 w := by
  have sc (j : ι) : Summable (fun k : ℕ => if |(|x j-u|) - log k| ≤ 1 then w k else 0) := by
    exact sw.of_nonneg_of_le (fun k => by split <;> simp [hw]) (fun k => by split <;> simp [hw])
  unfold toll33 budget33
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add (by linarith only [fall33 s x hs u])
    (hasSum_le (fun k : ℕ => ring33 s x hs u (log k) (w k) (hw k))
      (hasSum_sum (s := s) fun j _ => (sc j).hasSum) (sw.hasSum.mul_left _))

theorem charge33 (hs : Spaced s x) (sw : Summable w) (hw : ∀ k, 0 ≤ w k)
    (d : ι → ℝ) (hd : ∀ i ∈ s, 0 ≤ d i) :
    (∑ p ∈ s.offDiag, toll33 w |x p.2 - x p.1| * (d p.1 + d p.2)) ≤
      2 * budget33 w * ∑ i ∈ s, d i := by
  have rowCost : (∑ i ∈ s, ∑ j ∈ s, toll33 w |x j-x i| * d i) ≤
      budget33 w * ∑ i ∈ s, d i := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (row33 s x w hs sw hw _) (hd i hi)
  calc
    _ ≤ ∑ p ∈ s ×ˢ s, toll33 w |x p.2 - x p.1| * (d p.1 + d p.2) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro p hp
        obtain ⟨a,b,_⟩ := mem_offDiag.mp hp
        exact mem_product.mpr ⟨a,b⟩
      · intro p hp _
        obtain ⟨a,b⟩ := mem_product.mp hp
        exact mul_nonneg (toll_pos33 w hw _) (add_nonneg (hd _ a) (hd _ b))
    _ ≤ _ := by
      rw [sum_product]
      simp only [mul_add,sum_add_distrib]
      rw [two_mul,add_mul]
      refine add_le_add rowCost ?_
      rw [sum_comm]
      refine le_trans (le_of_eq ?_) rowCost
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [abs_sub_comm]

end ShortPhase.TileLift
end
