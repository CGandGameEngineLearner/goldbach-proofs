import Conjectures.TriangleLogSaving.Ot01.Rules

namespace OT01
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
private lemma short : ∀ j ∈ ({6,7,8} : Finset ℕ), ∀ p ∈ catalogue j,
    ((List.range 171).filter p.1.testBit).length ≤ 85 ∧ p.2 < 32 ∧
      (j = 6 → p.2 = 19 ∧ (flag p.1 6 && flag p.1 7) = false ∧ quiet (flag p.1) 25 35 = true) ∧
      (j = 7 → p.2 = 11 ∧ (flag p.1 8 && flag p.1 9) = false ∧ quiet (flag p.1) 25 35 = true) ∧
      (j = 8 → (flag p.1 10 && flag p.1 11 && flag p.1 12 && flag p.1 13) = false) := by
  decide +kernel

private lemma orientation {m p : ℕ} (h : rep m = rep p) :
    m = p ∨ opposite m = p := by
  have e (u : ℕ) : opposite (opposite u) = u := by
    simp [opposite]
  unfold rep at h
  rcases min_choice m (opposite m) with h₁|h₁ <;>
    rcases min_choice p (opposite p) with h₂|h₂ <;> rw [h₁,h₂] at h
  · exact .inl h
  · exact .inr ((congrArg opposite h).trans (e p))
  · exact .inr h
  · exact .inl ((e m).symm.trans ((congrArg opposite h).trans (e p)))

private lemma oriented {C : Finset ℕ} (hc : small C)
    {p : ℕ × ℕ} {j : ℕ} (hj : j ∈ ({6,7,8} : Finset ℕ)) (hp : p ∈ catalogue j) (e : rep (mark C) = rep p.1) :
    mark C = p.1 := by
  rcases orientation e with h|h
  · exact h
  rw [← opp_mark hc.1] at h
  have sub : D \ C ⊆ ((List.range 171).filter p.1.testBit).toFinset := by
    intro j hj
    rw [← h]
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr (mem_range.mp (mem_sdiff.mp hj).1), (mem_mark _ _).mpr hj⟩)
  have bad := (card_le_card sub).trans ((List.toFinset_card_le _).trans (short j hj p hp).1)
  rw [card_sdiff_of_subset hc.1] at bad
  have hD : D.card = 171 := card_range _
  have sz := hc.2.2
  omega

def regular (C : Finset ℕ) := allowed (mark C) (total C) = true

lemma assign {C : Finset ℕ} (ha : regular C) {i : ℕ} (hi : i < 14)
    (h : flag (mark C) i = true) : block (mark C) = part i := by
  have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha).1 i (List.mem_range.mpr hi)
  change (!flag (mark C) i || part i == block (mark C)) = true at hh
  rw [h,Bool.not_true,Bool.false_or] at hh
  exact (beq_iff_eq.mp hh).symm

lemma form {C : Finset ℕ} (a : regular C) :
    shape (flag (mark C)) (rep (mark C)) (block (mark C)) (total C) = true :=
  (Bool.and_eq_true_iff.mp a).2

def Silent (m l h : ℕ) := ∀ i : ℕ, l ≤ i → i < h → flag m i = false

lemma silent {m l h : ℕ} (a : quiet (flag m) l h = true) : Silent m l h := by
  intro i il ih
  have e : i ∈ (List.range h).drop l := by
    apply List.mem_drop_iff_getElem.mpr
    refine ⟨i-l,by rw [List.length_range]; omega,?_⟩
    rw [List.getElem_range]
    omega
  simpa only [Bool.not_eq_true'] using (List.all_eq_true.mp a) _ e

lemma initial {C : Finset ℕ} (a : regular C) (b : block (mark C) < 6) :
    total C = 0 ∧ Silent (mark C) 14 35 := by
  have h := form a
  have e : block (mark C) ≠ 9 := by omega
  rw [shape,ite_eq_right e,ite_eq_left b,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1, silent h.2⟩

lemma description {C : Finset ℕ} (hc : small C) (a : regular C)
    {j : ℕ} (hj : j ∈ ({6,7,8} : Finset ℕ)) (b : block (mark C) = j) (t : total C ≠ 0) :
    ∃ k, (mark C,k) ∈ catalogue j ∧ k < 32 ∧ color C k := by
  have h := form a
  rw [b] at h
  have hj' := hj
  simp only [mem_insert,mem_singleton] at hj'
  have h1 : j ≠ 9 := by omega
  have h2 : ¬j < 6 := by omega
  rw [shape,ite_eq_right h1,ite_eq_right h2,ite_eq_right t] at h
  obtain ⟨p,hp,he⟩ := List.any_eq_true.mp h
  obtain ⟨hr,hz⟩ := Bool.and_eq_true_iff.mp he
  have e := oriented hc hj hp (beq_iff_eq.mp hr)
  have d := beq_iff_eq.mp hz
  refine ⟨p.2,?_,(short j hj p hp).2.1,?_⟩
  · rw [e]
    exact hp
  · unfold color
    omega

lemma tFacts {m k : ℕ} (h : (m,k) ∈ specialT) :
    k = 19 ∧ (flag m 6 && flag m 7) = false ∧ Silent m 25 35 := by
  have e := (short 6 (by decide) (m,k) h).2.2.1 rfl
  exact ⟨e.1,e.2.1,silent e.2.2⟩

lemma uFacts {m k : ℕ} (h : (m,k) ∈ specialU) :
    k = 11 ∧ (flag m 8 && flag m 9) = false ∧ Silent m 25 35 := by
  have e := (short 7 (by decide) (m,k) h).2.2.2.1 rfl
  exact ⟨e.1,e.2.1,silent e.2.2⟩

lemma wFacts {m k : ℕ} (h : (m,k) ∈ special) :
    (flag m 10 && flag m 11 && flag m 12 && flag m 13) = false :=
  (short 8 (by decide) (m,k) h).2.2.2.2 rfl

end OT01
