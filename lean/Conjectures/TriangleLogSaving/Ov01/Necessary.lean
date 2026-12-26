import Conjectures.TriangleLogSaving.Ov01.Rules

namespace OV01
open PairErasure Finset


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private lemma moments_zero (e : ℕ) (d : ℕ → ℝ) :
    ∑ i ∈ I, (moment e i : ℝ) * lin d i = 0 := by
  simp only [moment, Int.cast_sum, Int.cast_mul, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro a ha
  rw [← mul_sum, relation d ha, mul_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private lemma dependent {a b c d e f g h l x y z : ℝ} (hx : x ≠ 0)
    (h₁ : a*x+b*y+c*z = 0) (h₂ : d*x+e*y+f*z = 0) (h₃ : g*x+h*y+l*z = 0) :
    a*(e*l-f*h)+d*(h*c-l*b)+g*(b*f-c*e) = 0 := by
  apply (mul_eq_zero.mp (show (a*(e*l-f*h)+d*(h*c-l*b)+g*(b*f-c*e))*x = 0 from ?_)).resolve_right hx
  linear_combination (e*l-f*h)*h₁ + (h*c-l*b)*h₂ + (b*f-c*e)*h₃

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private lemma support {u v w : ℤ} {x y z : ℝ} (hx : x ≠ 0)
    (h : (u : ℝ)*x+v*y+w*z = 0) : u = 0 ∨ v ≠ 0 ∨ w ≠ 0 := by
  by_cases hv : v = 0
  · by_cases hw : w = 0
    · left
      simp only [hv,hw,Int.cast_zero,zero_mul,add_zero] at h
      exact_mod_cast (mul_eq_zero.mp h).resolve_right hx
    · exact .inr (.inr hw)
  · exact .inr (.inl hv)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem must_pass {i j k : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (hij : i < j) (hjk : j < k) (d : ℕ → ℝ)
    (hs : ∀ u ∈ I, lin d u ≠ 0 ↔ u = i ∨ u = j ∨ u = k) :
    pass i j k = true := by
  have xi := (hs i hi).mpr (Or.inl rfl)
  have xj := (hs j hj).mpr (Or.inr (Or.inl rfl))
  have xk := (hs k hk).mpr (Or.inr (Or.inr rfl))
  have sub : ({i,j,k} : Finset ℕ) ⊆ I := by
    simpa [insert_subset_iff] using And.intro hi (And.intro hj hk)
  have eqn (t : ℕ) :
      (moment t i : ℝ) * lin d i + (moment t j : ℝ) * lin d j +
        (moment t k : ℝ) * lin d k = 0 := by
    have h := moments_zero t d
    rw [← sum_subset sub (by
      intro u hu hn
      have hz : lin d u = 0 := by
        by_contra hnz
        exact hn (by simpa only [mem_insert,mem_singleton] using (hs u hu).mp hnz)
      rw [hz,mul_zero]),sum_insert (by simp [hij.ne,(hij.trans hjk).ne]),
      sum_pair hjk.ne,← add_assoc] at h
    exact h
  have hd : det i j k = 0 := by
    unfold det
    exact_mod_cast dependent xi (eqn 1) (eqn 2) (eqn 3)
  have h : (jump i : ℝ) * lin d i + (jump j : ℝ) * lin d j +
      (jump k : ℝ) * lin d k = 0 := by
    simp only [jump, Int.cast_sub]
    linear_combination eqn 2 - eqn 1
  simp only [pass, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, or_assoc]
  exact ⟨⟨⟨hd,support xi h⟩,support (y := lin d k) (z := lin d i) xj (by linarith only [h])⟩,support (y := lin d i) (z := lin d j) xk (by linarith only [h])⟩

end OV01
