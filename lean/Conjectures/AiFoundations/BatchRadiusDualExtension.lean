import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity



theorem Conjectures.AiFoundations.BatchRadiusDualExtension :
  (by
  classical
  exact ∀ (J : Type) [Fintype J] (t : J → ℝ) (a b c : ℝ),
    0 ≤ a → 0 ≤ b → 0 ≤ c → 2 < a + b + c → (∀ j, 1 ≤ t j) →
    let R := a + b + c
    let m := (Finset.univ.filter fun j => t j = 1).card
    (∃ (a' : ℝ) (u w : J → ℝ), 0 ≤ a' ∧ (∀ j, 0 ≤ u j ∧ 0 ≤ w j ∧ w j ≤ c) ∧
      a' + (∑ j, u j) = a ∧ (∑ _ : J, c) ≤ ∑ j, w j ∧
      (∀ j, a' + b + (∑ i, u i) - u j + w j ≤ 1 + t j) ∧
      2*a ≤ 2*a' + ∑ j, (1 + 1 / t j)*u j) ↔
    (m:ℝ)*(R-2) ≤ a ∧ ∀ j, 1 < t j → R ≤ 1 + t j) := by
  classical
  intro J _ t a b c ha _ hc hr ht R m
  let v (j : J) := if t j = 1 then R-2 else 0
  have vs : ∑ j, v j = (m:ℝ)*(R-2) := by
    dsimp only [v, m]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  constructor
  · rintro ⟨d,u,w,hd,hu,he,hw,hcol,hobj⟩
    have full : ∀ j, w j = c := by
      intro j
      by_contra h
      have st : (∑ i, w i) < ∑ _ : J, c :=
        Finset.sum_lt_sum (fun i _ => (hu i).2.2) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hu j).2.2 h⟩
      exact (not_lt.mpr hw) st
    have bound (i : J) : (1 + 1 / t i)*u i ≤ 2*u i := by
      have ti : 0 < t i := lt_of_lt_of_le zero_lt_one (ht i)
      have h : 1/t i ≤ 1 := (div_le_iff₀ ti).2 (by simpa using ht i)
      exact mul_le_mul_of_nonneg_right (by linarith) (hu i).1
    have zz (j : J) (hj : 1 < t j) : u j = 0 := by
      by_contra h
      have up := lt_of_le_of_ne (hu j).1 (Ne.symm h)
      have div : 1/t j < 1 := (div_lt_iff₀ (lt_trans zero_lt_one hj)).2 (by simpa using hj)
      have str : (1+1/t j)*u j < 2*u j := mul_lt_mul_of_pos_right (by linarith) up
      have sums := Finset.sum_lt_sum (s:=Finset.univ) (fun i _ => bound i) ⟨j,Finset.mem_univ j,str⟩
      rw [← Finset.mul_sum] at sums
      linarith
    constructor
    · rw [← vs]
      refine le_trans (Finset.sum_le_sum (g:=u) ?_) (by linarith)
      intro j _
      dsimp only [v]
      split
      · have hj := hcol j
        dsimp only [R]
        linarith [full j]
      · exact (hu j).1
    · intro j hj
      dsimp only [R]
      linarith [hcol j, full j, zz j hj]
  · rintro ⟨hm,ht'⟩
    have hsum : (∑ j, (1+1/t j)*v j) = 2*∑ j, v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      by_cases e : t i = 1
      · rw [e]; norm_num
      · simp [v,e]
    refine ⟨a-(∑ j, v j),v,fun _ => c,by linarith,?_,by ring,le_rfl,?_,by linarith⟩
    · intro j
      refine ⟨?_,hc,le_rfl⟩
      dsimp only [v,R]
      split <;> linarith
    intro j
    rcases (ht j).eq_or_lt with h|h
    · have e := h.symm
      simp only [v,e,if_true,R]; ring_nf; exact le_rfl
    · have tj := ht' j h
      dsimp only [R] at tj
      rw [show v j = 0 from if_neg (ne_of_gt h)]
      linarith
