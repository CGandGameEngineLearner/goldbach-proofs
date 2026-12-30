import LimitFrob136
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

open Reynolds Matrix.SpecialLinearGroup
variable (φ : W × SL →* B.G)
def RegularSlice : Prop :=
  ∀ v : Fin m → ℂ, ∀ l : (Fin m → ℂ) →ₗ[ℂ] ℂ, ∃ p : Poly, ∀ s,
    l ((φ (1,s)).val.val v) = MvPolynomial.eval (entries s) p

def axisRep : ℂˣ →* End ℂ (Fin m → ℂ) :=
  (wdValue φ).comp ((MonoidHom.inr W SL).comp diagonal)

theorem axis_entry (a : Coord) :
    (fun t : SplitPoints 1 ℂ => entries (diagonal (t 0)) a) ∈ weightSpan ℂ 1 := by
  have hd (t : ℂˣ) : diagonal t = diag2 (t : ℂ) (Units.ne_zero t) := rfl
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · apply Submodule.subset_span
    refine ⟨fun _ => 1,?_⟩
    funext t
    simp [weightCharacter,wtEval,entries,hd,diag2_coe]
  · simp [entries,hd,diag2_coe];exact (weightSpan ℂ 1).zero_mem
  · simp [entries,hd,diag2_coe];exact (weightSpan ℂ 1).zero_mem
  · apply Submodule.subset_span
    refine ⟨fun _ => -1,?_⟩
    funext t
    simp [weightCharacter,wtEval,entries,hd,diag2_coe]

theorem axis_span (hr : RegularSlice φ) (v : Fin m → ℂ) (l : Dual ℂ (Fin m → ℂ)) :
    (fun t : SplitPoints 1 ℂ => l (axisRep φ (t 0) v)) ∈ weightSpan ℂ 1 := by
  obtain ⟨p,hp⟩ := hr v l
  change (fun t : SplitPoints 1 ℂ => l ((φ (1,diagonal (t 0))).val.val v)) ∈ _
  simp_rw [hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C z =>
    simp only [MvPolynomial.eval_C]
    have e : (fun _ : SplitPoints 1 ℂ => z) = z • (1 : SplitPoints 1 ℂ → ℂ) := by ext; simp
    rw [e]
    exact Submodule.smul_mem _ z weightSpan.one
  | add p q hp hq =>
    simp only [map_add]
    exact Submodule.add_mem _ hp hq
  | mul_X p a hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact weightSpan.mul hp (axis_entry a)

#print axioms axis_span
