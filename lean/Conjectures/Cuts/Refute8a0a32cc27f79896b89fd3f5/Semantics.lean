import Conjectures.Cuts.Refute8a0a32cc27f79896b89fd3f5.Rules

namespace OT03
open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
private lemma short : ∀ p ∈ special,
    ((List.range 171).filter p.1.testBit).length ≤ 85 ∧ p.2 < 32 ∧
      ∃ i ∈ finals, flag p.1 i = false := by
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
    {p : ℕ × ℕ} (hp : p ∈ special) (e : rep (mark C) = rep p.1) :
    mark C = p.1 := by
  rcases orientation e with h|h
  · exact h
  rw [← opp_mark hc.1] at h
  have sub : D \ C ⊆ ((List.range 171).filter p.1.testBit).toFinset := by
    intro j hj
    rw [← h]
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr (mem_range.mp (mem_sdiff.mp hj).1), (mem_mark _ _).mpr hj⟩)
  have bad := (card_le_card sub).trans ((List.toFinset_card_le _).trans (short p hp).1)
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

private lemma form {C : Finset ℕ} (a : regular C) :
    shape (flag (mark C)) (rep (mark C)) (block (mark C)) (total C) = true :=
  (Bool.and_eq_true_iff.mp a).2

lemma initial_zero {C : Finset ℕ} (a : regular C) (b : block (mark C) < 6) :
    total C = 0 := by
  have h := form a
  unfold shape at h
  split_ifs at h <;> simp_all

private lemma abs_eq {x y : ℤ} (h : x.natAbs = y.natAbs) : x = y ∨ x = -y := by omega

lemma pair_shape {C : Finset ℕ} (a : regular C) {j : ℕ}
    (b : block (mark C) = j) (p : j = 6 ∨ j = 7) (t : total C ≠ 0) :
    color C (if j = 6 then 19 else 11) ∧
      ¬ (flag (mark C) (2*j-6) = true ∧ flag (mark C) (2*j-5) = true) := by
  have h := form a
  rw [b] at h
  rcases p with rfl|rfl
  · have hh : (!(flag (mark C) 6 && flag (mark C) 7) &&
        (total C).natAbs == (stripe 19).natAbs) = true := by
      simpa [shape,t] using h
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hh
    refine ⟨abs_eq hh.2,?_⟩
    intro w
    have ha : flag (mark C) 6 = true := w.1
    have hb : flag (mark C) 7 = true := w.2
    simp [ha,hb] at hh
  · have hh : (!(flag (mark C) 8 && flag (mark C) 9) &&
        (total C).natAbs == (stripe 11).natAbs) = true := by
      simpa [shape,t] using h
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hh
    refine ⟨abs_eq hh.2,?_⟩
    intro w
    have ha : flag (mark C) 8 = true := w.1
    have hb : flag (mark C) 9 = true := w.2
    simp [ha,hb] at hh

lemma end_shape {C : Finset ℕ} (hc : small C) (a : regular C)
    (b : block (mark C) = 8) (t : total C ≠ 0) :
    ∃ k, (mark C,k) ∈ special ∧ k < 32 ∧ color C k ∧ ∃ i ∈ finals, flag (mark C) i = false := by
  have h := form a
  rw [b] at h
  have ha : special.any (matchesColor (rep (mark C)) (total C)) = true := by
    simpa [shape,t] using h
  obtain ⟨p,hp,he⟩ := List.any_eq_true.mp ha
  obtain ⟨hr,hz⟩ := Bool.and_eq_true_iff.mp he
  have e := oriented hc hp (beq_iff_eq.mp hr)
  have d := beq_iff_eq.mp hz
  refine ⟨p.2,?_,(short p hp).2.1,?_,?_⟩
  · rw [e]
    exact hp
  · exact abs_eq d
  · rw [e]
    exact (short p hp).2.2

end OT03
