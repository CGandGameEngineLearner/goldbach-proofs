import InducedAgreement
namespace ResearchSupport.Defs.Ramanujan.C3.PureComparison
open Module Integration
noncomputable section

def boundedSeq : Subalgebra ℂ (ℕ → ℂ) where
  carrier := {f | ∃ c : ℝ, ∀ n, ‖f n‖ ≤ c}
  algebraMap_mem' z := ⟨‖z‖,fun n => le_rfl⟩
  add_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun n => (norm_add_le (f n) (g n)).trans (add_le_add (ha n) (hb n))⟩
  mul_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a*b,fun n => ?_⟩
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (ha n) (hb n) (norm_nonneg _) ((norm_nonneg _).trans (ha n))

def simpleCurves : Set (ℂ → ℕ → ℂ) :=
  {f | ∃ a : ℂ → ℂ, Continuous a ∧ ∃ b : ℕ → ℂ, f = fun z => a z • b}

def curves : Subalgebra ℂ (ℂ → ℕ → ℂ) := Algebra.adjoin ℂ simpleCurves

theorem has_curve (a : ℂ → ℂ) (ha : Continuous a) (b : ℕ → ℂ) :
    (fun z => a z • b) ∈ curves := Algebra.subset_adjoin ⟨a,ha,b,rfl⟩

theorem const_curve (b : ℕ → ℂ) : (fun _ : ℂ => b) ∈ curves := by
  simpa using has_curve (fun _ => 1) continuous_const b

theorem curve_span (f : ℂ → ℕ → ℂ) (hf : f ∈ curves) :
    f ∈ Submodule.span ℂ simpleCurves := by
  induction hf using Algebra.adjoin_induction with
  | mem x h => exact Submodule.subset_span h
  | algebraMap c =>
    exact Submodule.subset_span ⟨fun _ => c,continuous_const,fun _ => 1,
      funext fun _ => funext fun _ => (mul_one c).symm⟩
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | mul x y h₁ h₂ hx hy =>
    clear h₁ h₂
    induction hx using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k => rw [add_mul];exact Submodule.add_mem _ h k
    | smul c _ _ h => rw [smul_mul_assoc];exact Submodule.smul_mem _ c h
    | mem x h =>
      obtain ⟨a,ha,b,rfl⟩ := h
      induction hy using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ h k => rw [mul_add];exact Submodule.add_mem _ h k
      | smul c _ _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ c h
      | mem y h =>
        obtain ⟨u,hu,v,rfl⟩ := h
        refine Submodule.subset_span ⟨a*u,ha.mul hu,b*v,?_⟩
        funext z n
        simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
        ring
