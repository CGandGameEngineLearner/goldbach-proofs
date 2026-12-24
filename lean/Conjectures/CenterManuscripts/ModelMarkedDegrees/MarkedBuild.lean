import Conjectures.CenterManuscripts.ModelMarkedDegrees.MarkedSmooth
import Conjectures.CenterManuscripts.ModelMarkedDegrees.MarkedShift
import Conjectures.CenterManuscripts.ModelMarkedDegrees.MarkedIrred

noncomputable section
namespace MarkedBuild
open Conjectures.CenterManuscripts.ModelPaddedExistenceCore
open MarkedDegree MarkedShift MarkedIrred MvPolynomial

def Short (l : L) : Prop :=
  ∃ c a b : ℚ, 0 < c ∧ rat l = C c * (MvPolynomial.X 1 ^ 2 - cubic a b) ∧
    4*a^3 + 27*b^2 ≠ 0

lemma evRat (l : L) (x y : K) : ev l (x,y) = aeval ![x,y] (rat l) :=
  (rat_eval l x y).symm

lemma gradRat (l : L) (i : Fin 2) (x y : K) :
    atPt (pderiv i (extK l)) (x,y) = aeval ![x,y] (pderiv i (rat l)) := by
  unfold atPt extK rat
  rw [pderiv_map,pderiv_map,eval_map,aeval_def,eval₂_map]
  rw [show (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K from Subsingleton.elim _ _]

lemma badLift (w : L)
    (hs : ∀ u, ev w u = 0 → (∀ j, atPt (pderiv j (extK w)) u = 0) → False) :
    ∀ u, ¬ bad w u := by
  rintro u ⟨hu,hj⟩
  apply hs (liftQ u)
  · rw [ev_eq_eval_extK,extK,← lift_aeval_int]
    exact map_eq_zero_iff _ (algebraMap ℚ K).injective |>.mpr hu
  · intro j
    unfold atPt extK
    rw [pderiv_map,← lift_aeval_int,hj,map_zero]

set_option maxHeartbeats 2000000 in
theorem fromShort {l : L} (hl : one l) (sh : Short l) (n : ℕ) (hn : 3 ≤ n) :
    clean l n := by
  obtain ⟨c,a,b,hc,he,d⟩ := sh
  obtain ⟨m,k,hk,hd⟩ := allDegrees _ (cubicDegree a b) n hn
  obtain ⟨w,t,ht,hw,hdeg⟩ := integral_rep (form (cubic a b) m k)
  let A := algebraMap ℚ K a
  let B := algebraMap ℚ K b
  have tn : algebraMap ℚ K t ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr ht.ne'
  have dn : 4*A^3 + 27*B^2 ≠ 0 := by
    simpa [A,B] using (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr d
  have el (x y : K) : ev l (x,y) = 0 ↔ y^2 - (x^3+A*x+B) = 0 := by
    rw [evRat,he,map_mul,aeval_C]
    simp [hc.ne',cubic,A,B]
  have ew (x y : K) : ev w (x,y) = 0 ↔
      (x^m*y-x^k)^2 - (x^m)^2*(x^3+A*x+B) = 0 := by
    rw [evRat,hw,map_mul,aeval_C]
    simp [ht.ne',form,cubic,A,B]
  have full : ∀ u, ev w u = 0 → ev (chart m k (-1)).1 u ≠ 0 := by
    rintro ⟨x,y⟩ h
    rw [denom]
    rw [ew] at h
    intro h0
    rcases hk with rfl | rfl
    · simp at h0
    · simp [h0] at h
  have i : iso l w (chart m k 1) (chart m k (-1)) := by
    apply shiftIso
    · obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq ((1:K)^3+A*1+B) (show 0 < 2 by decide)
      exact ⟨1,y,(el 1 y).mpr (sub_eq_zero.mpr hy),by simp⟩
    · intro x y h
      rw [el,ew, mul_add,mul_div_cancel₀ _ h,add_sub_cancel_right,mul_pow,← mul_sub]
      simp [h]
  have hs : ∀ u, ev w u = 0 → (∀ j, atPt (pderiv j (extK w)) u = 0) → False := by
    rintro ⟨x,y⟩ hz hj
    rw [evRat,hw,map_mul,aeval_C] at hz
    apply regular a b dn m k hk x y ((mul_eq_zero.mp hz).resolve_left tn)
    intro j
    specialize hj j
    rw [gradRat,hw,pderiv_C_mul,map_mul,aeval_C] at hj
    exact (mul_eq_zero.mp hj).resolve_left tn
  exact ⟨w,_,_,iso_preserves_one hl (ofFullTarget hl.1 i full hs) i,
    badLift w hs,hdeg.trans hd,i⟩

end MarkedBuild
