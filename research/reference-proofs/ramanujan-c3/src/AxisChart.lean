import ControlSL
namespace ResearchSupport.Defs.Ramanujan.C3.PureComparison
open Module Integration
noncomputable section


open Matrix.SpecialLinearGroup

def axisChart (t : ℂˣ) (s : ℂ) : SL :=
  ⟨!![(t : ℂ),0;s,(t : ℂ)⁻¹],by simp [Matrix.det_fin_two]⟩

def crossChart (t : ℂˣ) (s : ℂ) (h : s ≠ 0) : SL :=
  ⟨!![(t : ℂ),-s⁻¹;s,0],by simp [Matrix.det_fin_two,h]⟩

theorem chart_at_zero (t : ℂˣ) : axisChart t 0 = diagonal t := by
  change _ = diag2 (t : ℂ) t.ne_zero
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisChart,diag2_coe]

theorem chart_change (t : ℂˣ) (s : ℂ) (h : s ≠ 0) :
    axisChart t s * upper (-(t : ℂ)⁻¹*s⁻¹) = crossChart t s h := by
  apply Subtype.ext
  rw [coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisChart,crossChart,upper,transvection_coe,Matrix.mul_apply,
      Matrix.single_apply,Fin.sum_univ_two]
  field_simp
  ring

theorem axis_entries (t : ℕ → ℂˣ) (a : Coord) :
    (fun p : ℂ × ℕ => entries (axisChart (t p.2) p.1) a) ∈ curveSeq := by
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · exact seq_const (fun n => (t n : ℂ))
  · exact seq_const (fun _ => 0)
  · exact seq_var
  · exact seq_const (fun n => (t n : ℂ)⁻¹)

theorem cross_entries (t : ℕ → ℂˣ) (ht : ∀ n, ‖(t n : ℂ)‖ ≤ 1) (s : ℂ) (h : s ≠ 0) (a : Coord) :
    (fun n => entries (crossChart (t n) s h) a) ∈ boundedSeq := by
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · exact ⟨1,ht⟩
  · exact boundedSeq.algebraMap_mem (-s⁻¹)
  · exact boundedSeq.algebraMap_mem s
  · exact boundedSeq.algebraMap_mem 0

theorem inverse_entries {ι : Type} (S : Subalgebra ℂ (ι → ℂ)) (g : ι → SL)
    (he : ∀ a, (fun i => entries (g i) a) ∈ S) (a : Coord) :
    (fun i => entries (g i)⁻¹ a) ∈ S := by
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp only [entries,coe_inv,Matrix.adjugate_fin_two]
  · exact he (1,1)
  · exact S.neg_mem (he (0,1))
  · exact S.neg_mem (he (1,0))
  · exact he (0,0)
