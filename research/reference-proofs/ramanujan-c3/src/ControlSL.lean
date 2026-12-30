import CurveBound
namespace ResearchSupport.Defs.Ramanujan.C3.PureComparison
open Module Integration
noncomputable section


def curveSeq : Subalgebra ℂ (ℂ × ℕ → ℂ) where
  carrier := {f | Function.curry f ∈ curves}
  algebraMap_mem' z := const_curve (fun _ => z)
  add_mem' := fun hf hg => curves.add_mem hf hg
  mul_mem' := fun hf hg => curves.mul_mem hf hg

theorem seq_const (b : ℕ → ℂ) : (fun p : ℂ × ℕ => b p.2) ∈ curveSeq := const_curve b
theorem seq_var : (fun p : ℂ × ℕ => p.1) ∈ curveSeq := by
  have h := has_curve id continuous_id (fun _ => 1)
  change (fun z : ℂ => fun _ : ℕ => z) ∈ curves
  simpa [show (fun z : ℂ => z • (fun _ : ℕ => (1 : ℂ))) =
    fun z _ => z from funext fun z => funext fun _ => mul_one z] using h

variable {ι V W : Type} [AddCommGroup V] [Module ℂ V] [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W V} {P : LocalWD D B}
  {φ : W × SL →* B.G} (S : Subalgebra ℂ (ι → ℂ))

theorem controlled_const (T : End ℂ V) : controlled S (fun _ => T) :=
  fun v l => S.algebraMap_mem (l (T v))

theorem controlled_sl (h : Completes P φ) (g : ι → SL)
    (he : ∀ a, (fun i => entries (g i) a) ∈ S) :
    controlled S (fun i => wdValue φ (1,g i)) := by
  intro v l
  obtain ⟨p,hp⟩ := h.2.2 v l
  change (fun i => l ((φ (1,g i)).val.val v)) ∈ S
  simp_rw [hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C z =>
    simp only [MvPolynomial.eval_C]
    exact S.algebraMap_mem z
  | add p q hp hq =>
    simp only [map_add]
    exact S.add_mem hp hq
  | mul_X p a hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact S.mul_mem hp (he a)
