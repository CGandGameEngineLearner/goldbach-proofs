import Conjectures.CenterManuscripts.ModelMarkedDegrees.MarkedCore

noncomputable section
open Conjectures.CenterManuscripts.ModelPaddedExistenceCore
namespace MarkedShift

-- m = 0 gives a polynomial shift, k = 0 gives a reciprocal shift.
def chart (m k : ℕ) (s : ℤ) : M :=
  ([(1,m,0)], [(1,m+1,0)], [(1,m,1),(s,k,0)])

lemma denom (m k : ℕ) (s : ℤ) (x y : K) :
    ev (chart m k s).1 (x,y) = x^m := by
  simp [chart,ev,poly]

lemma move (m k : ℕ) (s : ℤ) (x y : K) (h : x^m ≠ 0) :
    act (chart m k s) (x,y) = (x,y + s*x^k/x^m) := by
  apply Prod.ext
  · change ev (chart m k s).2.1 (x,y) / ev (chart m k s).1 (x,y) = x
    rw [denom, div_eq_iff h]
    simp [chart,ev,poly,pow_succ,mul_comm]
  · change ev (chart m k s).2.2 (x,y) / ev (chart m k s).1 (x,y) = y + s*x^k/x^m
    rw [denom, div_eq_iff h, add_mul,div_mul_cancel₀ _ h]
    simp [chart,ev,poly,mul_comm]

theorem shiftIso (l w : L) (m k : ℕ)
    (pt : ∃ x y : K, ev l (x,y) = 0 ∧ x^m ≠ 0)
    (eqn : ∀ x y : K, x^m ≠ 0 →
      (ev l (x,y) = 0 ↔ ev w (x,y+x^k/x^m) = 0)) :
    iso l w (chart m k 1) (chart m k (-1)) := by
  have up (x y : K) (h : x^m ≠ 0) :
      act (chart m k 1) (x,y) = (x,y+x^k/x^m) := by simp [move m k 1 x y h]
  have down (x y : K) (h : x^m ≠ 0) :
      act (chart m k (-1)) (x,y) = (x,y-x^k/x^m) := by
    simp [move m k (-1) x y h,sub_eq_add_neg,neg_div]
  obtain ⟨a,b,hb,ha⟩ := pt
  refine ⟨⟨(a,b),hb,by rwa [denom]⟩,
    ⟨(a,b+a^k/a^m),(eqn a b ha).mp hb,by rwa [denom]⟩,?_,?_⟩
  · rintro ⟨x,y⟩ ⟨he,h⟩
    rw [denom] at h
    rw [up x y h,down x _ h,add_sub_cancel_right]
    exact ⟨⟨(eqn x y h).mp he,by rwa [denom]⟩,rfl⟩
  · rintro ⟨x,y⟩ ⟨he,h⟩
    rw [denom] at h
    rw [down x y h,up x _ h,sub_add_cancel]
    refine ⟨⟨(eqn x _ h).mpr ?_,by rwa [denom]⟩,rfl⟩
    rwa [sub_add_cancel]

end MarkedShift
