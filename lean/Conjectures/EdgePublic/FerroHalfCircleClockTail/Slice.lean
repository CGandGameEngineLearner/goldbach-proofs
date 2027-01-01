import Conjectures.EdgePublic.FerroHalfCircleClockTail.Cancel
import Conjectures.EdgePublic.FerroHalfCircleClockTail.KernelMass
import Conjectures.EdgePublic.FerroHalfCircleClockTail.GapResult

noncomputable section
namespace FTOD.HC
open Filter Finset Equiv Function
open scoped Classical
variable {l D : ℕ} {s q t β : ℝ}

lemma time_nn (hb : 0 < β) (i : T D) : 0 ≤ time β D i := by
  unfold time small;split <;> positivity

lemma law_nn (hb : 0 < β) (p : Path l D) : 0 ≤ law β p :=
  prod_nonneg fun i _ => ker_nonneg (time_nn hb i) _

lemma expand (i : Fin D) (F : Path l D → ℝ) (β : ℝ) :
    (∑ p, law β p * F p) =
    ∑ f : {j : T D // j ≠ i.castSucc} → W l,
      let p := (funSplitAt i.castSucc (W l)).symm (zeroW l,f)
      (∏ j ∈ univ.erase i.castSucc, ker l (time β D j) (p j)) *
      ∑ w, ker l (small β D) w * F (update p i.castSucc w) := by
  rw [← (funSplitAt i.castSucc (W l)).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun f _ => ?_
  let p := (funSplitAt i.castSucc (W l)).symm (zeroW l,f)
  dsimp only
  rw [Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have he : (funSplitAt i.castSucc (W l)).symm (w,f) = update p i.castSucc w := by
    funext j
    by_cases h : j = i.castSucc
    · simp [h]
    simp [p,funSplitAt,piSplitAt,h]
  rw [he,law,← prod_erase_mul _ _ (mem_univ i.castSucc),update_self,
    show time β D i.castSucc = small β D from ite_eq_right (Fin.castSucc_ne_last _),
    mul_assoc]
  congr 1
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

lemma residue_sum (hb : 0 < β) (hd : 0 < D)
    (hs : small β D ≤ 1) (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1) (hq : |q| ≤ 1)
    (t : ℝ) (x : X l) (hx : a x = 0) (S : Finset (Fin D)) (i : Fin D) :
    |∑ p, law β p * recost a q t (small β D) x S i p| ≤
      1000000*(small β D)^2 * ∑ p : Path l D, law β p * charge t q a p := by
  have hp : 0 < small β D := by unfold small;positivity
  rw [expand i,expand i (charge t q a),Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun f _ => ?_
  dsimp only
  rw [abs_mul,abs_of_nonneg (prod_nonneg fun j _ => ker_nonneg (time_nn hb j) _),
    mul_left_comm (1000000*_)]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun j _ => ker_nonneg (time_nn hb j) _)
  let p := (funSplitAt i.castSucc (W l)).symm (zeroW l,f)
  refine slice_gap x hp hs (fun w => recost a q t (small β D) x S i (update p i.castSucc w))
    (fun w => charge t q a (update p i.castSucc w)) (fun _ => (charge_pos ..).le) ?_
    (charge_insert p i a ha hq t) (fun w e f g => cancellation hp x S i p w e f g a hx) ?_
  · intro w
    simpa only [one_mul] using recost_bound a q t (small β D) x S i (update p i.castSucc w)
      (b:=1) (fun u _ => residue_one hp.le x S i _ u)
  · exact fun w e h => recost_bound _ _ _ _ _ _ _ _ (recost_small hp S i p w e h)

def expect (D : ℕ) (β t : ℝ) (f : Path l D → Spins l D → ℝ) :=
  ∑ p, ∑ u, joint β t p u * f p u

lemma expect_sub (β t : ℝ) (f g : Path l D → Spins l D → ℝ) :
    expect D β t f - expect D β t g = expect D β t (fun p u => f p u - g p u) := by
  simp only [expect,mul_sub,sum_sub_distrib]

lemma expect_plain (β t : ℝ) (f : Path l D → ℝ) :
    expect D β t (fun p _ => f p) = ∑ p, law β p * weight t (net p) * f p := by
  simp only [expect,joint,← sum_mul,← Finset.mul_sum,sum_dye]

end FTOD.HC
