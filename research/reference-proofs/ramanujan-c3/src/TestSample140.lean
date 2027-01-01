import PowerSample140
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}


open scoped NNReal

theorem exp_mul {f g : ℕ → ℂ} (hf : f ∈ expSpace) (hg : g ∈ expSpace) :
    f*g ∈ expSpace := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b,rfl⟩ := hy
      exact Submodule.subset_span ⟨a*b,by funext n; simp [geom,mul_pow]⟩
    | zero => rw [mul_zero];exact expSpace.zero_mem
    | add _ _ _ _ h k => rw [mul_add];exact expSpace.add_mem h k
    | smul c _ _ h => rw [mul_smul_comm];exact expSpace.smul_mem c h
  | zero => rw [zero_mul];exact expSpace.zero_mem
  | add _ _ _ _ h k => rw [add_mul];exact expSpace.add_mem h k
  | smul c _ _ h => rw [smul_mul_assoc];exact expSpace.smul_mem c h

abbrev probe (d : ℕ) := MvPolynomial (Dual ℂ (Matrix (Fin d) (Fin d) ℂ)) ℂ
def readPoly (p : probe d) (X : (Matrix (Fin d) (Fin d) ℂ)) := MvPolynomial.eval (fun l => l X) p

theorem exp_poly (p : probe d) (X : ℕ → (Matrix (Fin d) (Fin d) ℂ))
    (h : ∀ l : Dual ℂ (Matrix (Fin d) (Fin d) ℂ), (fun n => l (X n)) ∈ expSpace) :
    (fun n => readPoly p (X n)) ∈ expSpace := by
  unfold readPoly
  induction p using MvPolynomial.induction_on with
  | C z =>
    simp only [MvPolynomial.eval_C]
    have e : (fun _ : ℕ => z) = z • geom 1 := by funext; simp [geom]
    rw [e]
    exact expSpace.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
  | add p q hp hq =>
    simp only [map_add]
    exact expSpace.add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact exp_mul hp (h i)

#print axioms exp_poly
