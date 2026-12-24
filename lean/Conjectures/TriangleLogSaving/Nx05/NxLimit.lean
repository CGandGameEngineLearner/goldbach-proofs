import Conjectures.TriangleLogSaving.Nx05.NxPair
namespace NXF
open Finset

variable {c : ℝ} {w v : ℕ → ℝ} {i j : ℕ}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma edge (s : R i ⊆ D) (t : R j ⊆ D) (b : box c w) (b' : box c v)
    (a : same w v) (fi : i ∈ flip w v) (fj : j ∈ flip w v) :
    (171:ℝ) ≤ (R i ∪ R j).card + c*(R i ∩ R j).card ∧
    ((R i ∪ R j).card + c*(R i ∩ R j).card ≤ (171:ℝ) →
      lin (R i) w - lin (R i) v + (lin (R j) w - lin (R j) v) = 0) ∧ ¬ R j ⊂ R i := by
  have x := diffFlip a fi
  have y := diffFlip a fj
  have u := lowPair s t b
  have u' := lowPair s t b'
  refine ⟨by linarith only [u,u',x,y],fun h => by linarith only [h,u,u',x,y],fun h => ?_⟩
  linarith only [x,y,nested s h b,nested s h b']

noncomputable def diff (w v : ℕ → ℝ) (i : ℕ) : ℝ := lin (R i) w - lin (R i) v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma totalRel (z : ℕ → ℤ)
    (hz : ∀ x : Fin 171, (∑ i ∈ I, if x.val ∈ L i then -(z i) else z i) = 0)
    (w : ℕ → ℝ) : ∑ i ∈ I, (z i : ℝ) * lin (R i) w = 0 := by
  unfold lin
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro x hx
  have e : (∑ i ∈ I, if x ∈ L i then - (z i : ℝ) else (z i : ℝ)) = 0 := by
    have h := hz ⟨x,mem_range.mp hx⟩
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at h'
    exact h'
  rw [← zero_mul (w x),← e, sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [R,List.mem_toFinset]
  split <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma relDiff (z : ℕ → ℤ)
    (hz : ∀ x : Fin 171, (∑ i ∈ I, if x.val ∈ L i then -(z i) else z i) = 0)
    (w v : ℕ → ℝ) : ∑ i ∈ flip w v, (z i : ℝ) * diff w v i = 0 := by
  rw [flip,sum_filter]
  apply Eq.trans _ (show (∑ i ∈ I, (z i : ℝ) * lin (R i) w) -
      (∑ i ∈ I, (z i : ℝ) * lin (R i) v) = 0 by rw [totalRel z hz,totalRel z hz,sub_zero])
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold diff
  split
  · ring
  next eq => rw [not_ne_iff.mp eq,sub_self]
end NXF
