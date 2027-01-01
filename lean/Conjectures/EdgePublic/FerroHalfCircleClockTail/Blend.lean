import Conjectures.EdgePublic.FerroHalfCircleClockTail.Slice
noncomputable section
namespace FTOD.HC
open Filter Finset Equiv Function
open scoped Classical
variable {l D : ℕ} {s q t β : ℝ}

lemma joint_nn (hb : 0 < β) (p : Path l D) (u : Spins l D) : 0 ≤ joint β t p u :=
  mul_nonneg (law_nn hb p) (dye_pos ..)

def error (β : ℝ) (D : ℕ) := D*(1000000*(small β D)^2)

lemma blend_bound (hb : 0 < β) (hd : 0 < D)
    (hs : small β D ≤ 1) (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1) (hq : |q| ≤ 1)
    (t : ℝ) (x : X l) (hx : a x = 0) :
    |expect D β t (fun p u => Tilt a q p * (miss x (seen p)-proxy (small β D) x u))| ≤
      error β D * expect D β t (fun p _ => Tilt a q p) := by
  let g := fun S => expect D β t fun p u => Tilt a q p * ∏ i, blockF (small β D) x p u S i
  let C := (1000000*(small β D)^2) * expect D β t (fun p _ => Tilt a q p)
  have H (S : Finset (Fin D)) : |g S - g ∅| ≤ S.card*C := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      have h : |g (insert i S) - g S| ≤ C := by
        dsimp only [g,C]
        rw [expect_sub,expect_plain]
        have H := residue_sum hb hd hs a ha hq t x hx S i
        simp only [expect,← mul_sub,blend_step hi]
        have h1 (p : Path l D) : (∑ u, joint β t p u * (Tilt a q p * residue (small β D) x S i p u)) =
            law β p * recost a q t (small β D) x S i p := by
          rw [recost,Finset.mul_sum,Finset.mul_sum]
          exact sum_congr rfl fun u _ => by rw [joint];ring
        have h2 (p : Path l D) : law β p * weight t (net p) * Tilt a q p =
              law β p * charge t q a p := by rw [charge];ring
        simp only [h1,h2]
        exact H
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      refine (abs_sub_le _ (g S) _).trans ?_
      linarith only [h,ih]
  have h := H univ
  dsimp only [g] at h
  rw [expect_sub,card_univ,Fintype.card_fin] at h
  simp only [blockF,mem_univ,notMem_empty,↓reduceIte,← mul_sub,miss_all,C,mul_assoc] at h
  simpa only [mul_assoc,proxy,error] using h

lemma tilt_rel (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (x : X l) (p : Path l D) :
    |Tilt (update a x 0) q p - Tilt a q p| ≤ 3*q * Tilt a q p := by
  let z := -q*(a x * miss x (seen p))
  have he : Tilt (update a x 0) q p = Real.exp z * Tilt a q p := by
    rw [Tilt,Tilt,← Real.exp_add]
    congr 1
    have he : (∑ i, update a x 0 i * miss i (seen p)) =
        (∑ i, a i * miss i (seen p)) - a x * miss x (seen p) := by
      rw [← add_sum_erase univ _ (mem_univ x),← add_sum_erase univ
        (fun i => a i * miss i (seen p)) (mem_univ x),update_self,zero_mul,zero_add, add_sub_cancel_left]
      exact sum_congr rfl fun i hi => by rw [update_of_ne (mem_erase.mp hi).1]
    rw [he]
    unfold z;ring
  have hz : |z| ≤ q := by
    unfold z
    rw [abs_mul,abs_neg,abs_of_pos hq,abs_mul,abs_of_nonneg (miss_unit _ _).1]
    exact mul_le_of_le_one_right hq.le ((mul_le_of_le_one_left (miss_unit _ _).1 (ha _)).trans
      (miss_unit _ _).2)
  have hpos := Real.exp_pos z
  have hu : Real.exp z ≤ 3 :=
    (Real.exp_le_exp.mpr ((le_abs_self _).trans (hz.trans hq'))).trans (by linarith [Real.exp_one_lt_d9])
  have h1 := Real.add_one_le_exp z
  have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-z)) hpos.le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h2
  rw [he,← sub_one_mul,abs_mul,abs_of_nonneg (show 0 ≤ Tilt a q p from (Real.exp_pos _).le)]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) (Real.exp_pos _).le
  · linarith only [h1,(abs_le.mp hz).1,hq]
  · nlinarith only [h2,mul_le_mul_of_nonneg_right (abs_le.mp hz).2 hpos.le,
      mul_le_mul_of_nonneg_left hu hq.le]

end FTOD.HC
