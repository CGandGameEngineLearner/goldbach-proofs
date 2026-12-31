import Conjectures.TriangleLogSaving.Lp01.PFixed
import Conjectures.TriangleLogSaving.Lp01.Extra
import Conjectures.TriangleLogSaving.Lp01.PSmall
import Conjectures.TriangleLogSaving.Lp01.PEdges0
import Conjectures.TriangleLogSaving.Lp01.PEdges1
import Conjectures.TriangleLogSaving.Lp01.PEdges2
import Conjectures.TriangleLogSaving.Lp01.PEdges3
import Conjectures.TriangleLogSaving.Lp01.PEdges4

namespace LP01
open Finset

private theorem eBound : Checked pairLow 0 255652 :=
  (pairPart0.join pairPart1).join (pairPart2.join (pairPart3.join pairPart4))

private theorem wrap {h j : ℕ} (hh : h ≤ 87813007) (hr : h % 5 = 2)
    (hj : j ∈ A) (hw : (j+h) % k ∈ A) :
    (j+h) % k + k = j+h ∧ ((j+h) % k) % 5 = 4 := by
  have bj := max_bound hj
  have mj := edge_mod_five hj
  have mw := edge_mod_five hw
  have m : (j+h) % 5 = 0 ∨ (j+h) % 5 = 1 := by
    rw [Nat.add_mod,hr]
    rcases mj with e | e <;> rw [e] <;> decide
  have e : k ≤ j+h := by
    by_contra! t
    rw [Nat.mod_eq_of_lt t] at mw
    omega
  have ev : (j+h) % k + k = j+h := by
    rw [Nat.mod_eq_sub_mod e, Nat.mod_eq_of_lt]
    · exact Nat.sub_add_cancel e
    · change j+h - 3486784401 < 3486784401
      omega
  refine ⟨ev, mw.resolve_left (fun t => ?_)⟩
  have z := congrArg (· % 5) ev
  rw [Nat.add_mod ((j+h) % k), t, show k % 5 = 1 by decide] at z
  omega

private theorem sole_of (h x y : ℕ) (hh : h ≤ 87813007) (hr : h % 5 = 2)
    (he : x + h = y + k) (hp : (h,y) ∈ edgeProbes) : Sole h x y := by
  intro j hj hw
  obtain ⟨ev,mw⟩ := wrap hh hr hj hw
  let z := (j+h) % k
  have e : z + k = j+h := ev
  have m : z % 5 = 4 := mw
  have ub := max_bound hj
  let r := z/5
  have u : Nat.add 4 (Nat.mul 5 r) = z := by
    change 4 + 5*(z/5) = z
    omega
  have b : r < 255652 := by
    change z/5 < 255652
    change z + 3486784401 = j + h at e
    omega
  have ht := eBound r (Nat.zero_le _) b
  unfold pairLow at ht
  rw [u] at ht
  have eo := ok_of_mem hw
  change okLow z = true at eo
  simp only [eo, Bool.not_true, Bool.false_or] at ht
  have ht' := List.all_eq_true.mp ht (h,y) hp
  change ((Nat.blt 3400249652 (z+k-h) || !okLow (z+k-h)) || Nat.beq z y) = true at ht'
  rw [e,Nat.add_sub_cancel,ok_of_mem hj, Bool.not_true, Bool.or_false] at ht'
  have hh' : z = y := Nat.beq_eq.mp ((Bool.or_eq_true_iff.mp ht').resolve_left
      (fun hc => Nat.not_lt.mpr ub (Nat.blt_eq.mp hc)))
  exact ⟨by omega,hh'⟩

private theorem only_of (d y n : ℕ) (hb : N ≤ 2*(d*n))
    (hc : Checked (fixedLow d y) 0 n) : Only d y := by
  intro j hj z hz h
  have hr := ((mem_filter.mp hj).2 z hz).2.1
  obtain ⟨i,_,ei⟩ := mem_image.mp hz
  have recov : ((z-20747636911)/2) % k = j := by
    rw [← ei]
    change ((20747636911 + 2*(j+k*i) - 20747636911)/2) % k = j
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (in_range hj)]
  have ho : z % 2 = 1 := by
    rw [← ei]
    change (20747636911 + 2*(j+k*i)) % 2 = 1
    omega
  obtain ⟨r,rfl⟩ := h
  have rn : r < n := by
    by_contra! hnr
    exact (hb.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d hnr))).not_gt hr
  have ht := hc r (Nat.zero_le _) (by simpa using rn)
  change (((Nat.beq (d*r % 2) 0 || !okLow (((d*r-20747636911)/2) % k)) ||
    Nat.beq (((d*r-20747636911)/2) % k) y) ||
    Nat.beq (((d*r-20747636911)/2) % k) 1150944923) = true at ht
  rw [ho,recov,ok_of_mem hj] at ht
  have hh : j ≠ 1150944923 := by
    rintro rfl
    exact notA_extra hj
  simp only [show Nat.beq 1 0 = false by decide,Bool.not_true,Bool.false_or,
    Bool.or_eq_true_iff,Nat.beq_eq] at ht
  exact ht.resolve_right hh

theorem sole0 : Sole 86675647 3400180418 71664 :=
  sole_of _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem sole1 : Sole 86725837 3400141493 82929 :=
  sole_of _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem only1 : Only 2856779 3400141493 :=
  only_of _ _ 14526 (by decide) fixPart2856779

theorem sole2 : Sole 86704617 3400244463 164679 :=
  sole_of _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem only2 : Only 3581131 164679 :=
  only_of _ _ 11588 (by decide) fixPart3581131

theorem sole3 : Sole 87033677 3400125768 375044 :=
  sole_of _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem only3 : Only 4332067 375044 :=
  only_of _ _ 9579 (by decide) fixPart4332067

theorem sole4 : Sole 87254297 3400105938 575834 :=
  sole_of _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem only4 : Only 6189137 3400105938 :=
  only_of _ _ 6705 (by decide) fixPart6189137

theorem sole5 : Sole 87276307 3400141493 633399 :=
  sole_of _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem only5 : Only 2856779 3400141493 :=
  only_of _ _ 14526 (by decide) fixPart2856779

theorem sole6 : Sole 87303527 3399855918 375044 :=
  sole_of _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem only6 : Only 4332067 375044 :=
  only_of _ _ 9579 (by decide) fixPart4332067

theorem sole7 : Sole 87320777 3399838668 375044 :=
  sole_of _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem only7 : Only 4332067 375044 :=
  only_of _ _ 9579 (by decide) fixPart4332067

theorem sole8 : Sole 87334952 3399824493 375044 :=
  sole_of _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem only8 : Only 4332067 375044 :=
  only_of _ _ 9579 (by decide) fixPart4332067

theorem sole9 : Sole 87638057 3399521388 375044 :=
  sole_of _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem only9 : Only 4332067 375044 :=
  only_of _ _ 9579 (by decide) fixPart4332067

theorem sole10 : Sole 87792212 3400105938 1113749 :=
  sole_of _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem only10 : Only 6189137 3400105938 :=
  only_of _ _ 6705 (by decide) fixPart6189137

theorem sole11 : Sole 87813007 3400141493 1170099 :=
  sole_of _ _ _ (by decide) (by decide) (by decide) (by decide)

theorem only11 : Only 2856779 3400141493 :=
  only_of _ _ 14526 (by decide) fixPart2856779

end LP01
