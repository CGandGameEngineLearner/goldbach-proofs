import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.SpecProj

noncomputable section
namespace HC10.Sp
open MeasureTheory Finset

variable {m : ℕ}

def flow (S : Finset (Fin m)) (u : Fin m → ℝ) (V : Finset (Fin m) → ℝ) (z : ℝ) :=
  ∑ B ∈ S.powerset, (∏ j ∈ B, Real.exp (-(z * u j))) *
    (∏ j ∈ S \ B, (1 - Real.exp (-(z * u j)))) * V B

def fd (S : Finset (Fin m)) (u : Fin m → ℝ) (V : Finset (Fin m) → ℝ)
    (B : Finset (Fin m)) :=
  ∑ j ∈ S, u j * (V (B.erase j) - V B)

variable (S : Finset (Fin m)) (u : Fin m → ℝ) (V : Finset (Fin m) → ℝ) (z : ℝ)

lemma flow_insert {i : Fin m} (hi : i ∉ S) :
    flow (insert i S) u V z =
      (1 - Real.exp (-(z * u i))) * flow S u V z +
      Real.exp (-(z * u i)) * flow S u (fun B => V (insert i B)) z := by
  unfold flow
  rw [sum_powerset_insert hi, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun B hB => ?_
    have ni : i ∉ B := notMem_mono (mem_powerset.mp hB) hi
    rw [insert_sdiff_of_notMem _ ni, prod_insert (show i ∉ S \ B by simp [hi])]
    ring
  · refine sum_congr rfl fun B hB => ?_
    have ni : i ∉ B := notMem_mono (mem_powerset.mp hB) hi
    rw [prod_insert ni, insert_sdiff_insert, sdiff_insert_of_notMem hi]
    ring

lemma flow_nil : flow ∅ u V z = V ∅ := by simp [flow]

lemma flow_zero : flow S u V 0 = V S := by
  induction S using Finset.induction_on generalizing V with
  | empty => exact flow_nil _ _ _
  | @insert i T hi ih => simp [flow_insert T u V 0 hi, ih]

lemma flow_bd (hu : ∀ i, 0 ≤ u i) (hz : 0 ≤ z) {M : ℝ} (h : ∀ B, |V B| ≤ M) :
    |flow S u V z| ≤ M := by
  induction S using Finset.induction_on generalizing V with
  | empty => rw [flow_nil]; exact h _
  | @insert i T hi ih =>
    have hp := Real.exp_pos (-(z * u i))
    have he := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz (hu i))))
    rw [flow_insert T u V z hi]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg he, abs_of_pos hp]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih V h) he)
      (mul_le_mul_of_nonneg_left (ih _ (fun B => h (insert i B))) hp.le)).trans_eq (by ring)

lemma flow_diff :
    HasDerivAt (flow S u V) (flow S u (fd S u V) z) z := by
  induction S using Finset.induction_on generalizing V with
  | empty =>
    simp only [show flow ∅ u V = fun _ => V ∅ by funext; rw [flow_nil], flow_nil, fd, sum_empty]
    exact hasDerivAt_const _ _
  | @insert i T hi ih =>
    let W := fun B : Finset (Fin m) => V (insert i B)
    have h0 : flow T u (fd (insert i T) u V) z = flow T u (fd T u V) z := by
      refine sum_congr rfl fun B hB => ?_
      have ni : i ∉ B := notMem_mono (mem_powerset.mp hB) hi
      simp [fd, sum_insert hi, erase_eq_of_notMem ni]
    have h1 : flow T u (fun B => fd (insert i T) u V (insert i B)) z =
        u i * (flow T u V z - flow T u W z) + flow T u (fd T u W) z := by
      unfold flow
      rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun B hB => ?_
      have ni : i ∉ B := notMem_mono (mem_powerset.mp hB) hi
      have haux : fd (insert i T) u V (insert i B) =
          u i * (V B - W B) + fd T u W B := by
        unfold fd
        rw [sum_insert hi, erase_insert ni]
        refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
        rw [erase_insert_of_ne (show i ≠ j by rintro rfl; contradiction)]
      simp only [haux]
      ring
    have he : HasDerivAt (fun s : ℝ => Real.exp (-(s * u i)))
        (Real.exp (-(z * u i)) * (-u i)) z := by
      simpa using (((hasDerivAt_id' z).mul_const (u i)).neg.exp)
    rw [show flow (insert i T) u V = fun r =>
      (1 - Real.exp (-(r*u i))) * flow T u V r +
      Real.exp (-(r*u i)) * flow T u W r by funext r; exact flow_insert T u V r hi]
    rw [flow_insert T u _ z hi, h0, h1]
    convert ((he.const_sub 1).mul (ih V)).add (he.mul (ih W)) using 1
    ring

end HC10.Sp
end
