import Mathlib
set_option maxHeartbeats 4000000 in
theorem Conjectures.TriangleLogSaving.Gd03 : (open scoped Classical in
let row := fun (t v : ℝ) =>
  (t = 0 ∧ v = 0) ∨ (1/4 ≤ t ∧ t ≤ 1/2 ∧ v = t^2) ∨
  (t = 1 ∧ 1/3 ≤ v ∧ v ≤ 3/8)
let feasible := fun (S V G : ℝ) =>
  ∃ (m : ℕ) (a t v : Fin m → ℝ),
    (∀ i, 0 ≤ a i ∧ row (t i) (v i)) ∧
    (∑ i, a i) = 1 ∧ (∑ i, a i * t i) = S ∧
    (∑ i, a i * v i) = V ∧
    (∑ i, if t i = 0 then a i else 0) = G
∀ S V : ℝ, (∃ G, feasible S V G) →
  IsLeast {G : ℝ | feasible S V G} (max 0 (1-6*S+8*V))) := by
  classical
  intro row F S V he
  obtain ⟨g,m,a,t,v,h,h1,h2,h3,_⟩ := he
  have lin (A B C : ℝ) (hl : ∀ x y, row x y → 0 ≤ A+B*x+C*y) : 0 ≤ A+B*S+C*V := by
    have P : 0 ≤ ∑ i, (A*a i+B*(a i*t i)+C*(a i*v i)) :=
      Finset.sum_nonneg fun i _ => by
        nlinarith only [mul_nonneg (h i).1 (hl _ _ (h i).2)]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      ← Finset.mul_sum,h1,h2,h3,mul_one] at P
    exact P
  have A := lin 0 8 (-16) (by
    intro x y hr
    rcases hr with ⟨rfl,rfl⟩|⟨h₁,h₂,rfl⟩|⟨rfl,h₁,h₂⟩ <;> nlinarith)
  have B := lin 0 (-2) 8 (by
    intro x y hr
    rcases hr with ⟨rfl,rfl⟩|⟨h₁,h₂,rfl⟩|⟨rfl,h₁,h₂⟩ <;> nlinarith)
  have C := lin 2 (-26) 72 (by
    intro x y hr
    rcases hr with ⟨rfl,rfl⟩|⟨h₁,h₂,rfl⟩|⟨rfl,h₁,h₂⟩ <;> nlinarith)
  have D := lin 3 6 (-24) (by
    intro x y hr
    rcases hr with ⟨rfl,rfl⟩|⟨h₁,h₂,rfl⟩|⟨rfl,h₁,h₂⟩ <;> nlinarith)
  have E := lin 2 (-2) 0 (by
    intro x y hr
    rcases hr with ⟨rfl,rfl⟩|⟨h₁,h₂,rfl⟩|⟨rfl,h₁,h₂⟩ <;> nlinarith)
  constructor
  · change F S V _
    by_cases h0 : 0 ≤ 1-6*S+8*V
    · rw [max_eq_right h0]
      refine ⟨3, ![1-6*S+8*V,8*S-16*V,-2*S+8*V], ![0,1/4,1/2], ![0,1/16,1/4], ?_,?_,?_,?_,?_⟩
      · intro i
        fin_cases i <;> norm_num [row] <;> linarith
      all_goals norm_num [Fin.sum_univ_succ] <;> ring
    rw [max_eq_left (le_of_not_ge h0)]
    by_cases ht : 0 ≤ 8+8*S-48*V
    · refine ⟨3, ![(8+8*S-48*V)/7,(2-26*S+72*V)/7,(-3+18*S-24*V)/7], ![1/4,1/2,1], ![1/16,1/4,1/3], ?_,?_,?_,?_,?_⟩
      · intro i
        fin_cases i <;> norm_num [row] <;> linarith
      all_goals norm_num [Fin.sum_univ_succ] <;> ring
    · refine ⟨3, ![2-2*S,3+6*S-24*V,-4-4*S+24*V], ![1/2,1,1], ![1/4,1/3,3/8], ?_,?_,?_,?_,?_⟩
      · intro i
        fin_cases i <;> norm_num [row] <;> linarith
      all_goals norm_num [Fin.sum_univ_succ] <;> ring
  · rintro G ⟨k,p,x,y,hh,hp,hx,hy,rfl⟩
    refine max_le (Finset.sum_nonneg fun i _ => by split <;> first | exact (hh i).1 | exact le_refl _) ?_
    have bound : (∑ i, (p i - 6*(p i * x i)+8*(p i * y i))) ≤
        ∑ i, if x i = 0 then p i else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨ha,hr⟩ := hh i
      rcases hr with ⟨h₁,h₂⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
      · simp [h₁,h₂]
      · rw [if_neg (show x i ≠ 0 by linarith),h₃]
        nlinarith only [mul_nonneg ha (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂))]
      · rw [h₁,if_neg (one_ne_zero : (1:ℝ) ≠ 0)]
        nlinarith
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hp,hx,hy] at bound
    exact bound

