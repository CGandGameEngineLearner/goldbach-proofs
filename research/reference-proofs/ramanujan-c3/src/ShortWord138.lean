import UniformDegree138
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix.SpecialLinearGroup
theorem big_cell (s : SL) (h : s.val 1 0 ≠ 0) :
    ∃ x y z : ℂ, s = upper x * lower y * upper z := by
  have hd := s.property
  rw [Matrix.det_fin_two] at hd
  refine ⟨(s.val 0 0 - 1) / s.val 1 0, s.val 1 0, (s.val 1 1 - 1) / s.val 1 0,?_⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper,lower,transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply] <;>
    field_simp <;> ring_nf
  linear_combination -hd

theorem short_word (s : SL) :
    ∃ a x y z : ℂ, s = lower a * (upper x * lower y * upper z) := by
  by_cases h : s.val 1 0 = 0
  · have hd := s.property
    rw [Matrix.det_fin_two,h,mul_zero,sub_zero] at hd
    have ha : s.val 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
    have e : (lower 1 * s).val 1 0 ≠ 0 := by
      simp [lower,transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply,h,ha]
    obtain ⟨x,y,z,hz⟩ := big_cell _ e
    exact ⟨-1,x,y,z,by rw [← hz,← mul_assoc,← lowerSum,neg_add_cancel,lowerZero,one_mul]⟩
  obtain ⟨x,y,z,hz⟩ := big_cell s h
  exact ⟨0,x,y,z,by rw [lowerZero,one_mul,hz]⟩

#print axioms short_word
