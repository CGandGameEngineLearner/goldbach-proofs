import Conjectures.LanglandsBridges.Assembly.Core.Vertex
import Conjectures.LanglandsBridges.V2GradedTorusMinorTrace

noncomputable section
namespace LiuTrace
open Conjectures.LanglandsBridges Matrix

theorem line_nonzero (A : ComplexData) (hr : Module.finrank ℂ A.V = 1)
    (hf : A.F ≠ 0) : str A ≠ 0 := by
  let e := Module.finBasisOfFinrankEq ℂ A.V hr
  intro hz
  unfold str at hz
  rw [LinearMap.trace_eq_matrix_trace ℂ e, Matrix.trace, Fintype.sum_unique] at hz
  have h : A.P * A.F = 0 := by
    apply (LinearMap.toMatrix e e).injective
    rw [map_zero]
    ext i j
    rw [Subsingleton.elim i default,Subsingleton.elim j default]
    exact hz
  apply hf
  simpa [← mul_assoc,A.parity] using congrArg (A.P * ·) h

variable {I : Type} [Fintype I] [DecidableEq I]

def pm (A : Matrix I I ℂ) (s : Finset I) : ℂ :=
  (A.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).det

lemma principal (A : Matrix I I ℂ) :
    (1 - A).det = ∑ s : Finset I, (-1 : ℂ)^s.card * pm A s := by
  classical
  have ex : (1 - A).det =
      ∑ s : Finset I, (Matrix.of (s.piecewise (fun i j => (-A) i j) (fun i j => (1 : Matrix I I ℂ) i j))).det := by
    rw [sub_eq_neg_add]
    exact Matrix.detRowAlternating.map_add_univ (fun i j => (-A) i j) (fun i j => (1 : Matrix I I ℂ) i j)
  rw [ex]
  refine Finset.sum_congr rfl fun s _ => ?_
  let e := Equiv.sumCompl (fun i : I => i ∈ s)
  let R := Matrix.of (s.piecewise (fun i j => (-A) i j) (fun i j => (1 : Matrix I I ℂ) i j))
  let T := {i : I // i ∉ s}
  let D := A.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)
  let E := (-A).submatrix (fun i : ↥s => i.val) (fun i : T => i.val)
  have hr : R.submatrix e e = Matrix.fromBlocks (-D) E 0 (1 : Matrix T T ℂ) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simp [R,e,Finset.piecewise, D, i.property]
    · simp [R,e,Finset.piecewise, E, i.property]
    · have h : i.val ≠ j.val := fun h => i.property (h.symm ▸ j.property)
      simp [R,e,Finset.piecewise,i.property,Matrix.one_apply,h]
    · simp [R,e,Finset.piecewise,i.property,Matrix.one_apply,Subtype.ext_iff]
  change R.det = _
  rw [← Matrix.det_submatrix_equiv_self e R,hr, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one,mul_one,Matrix.det_neg,Fintype.card_coe]
  rfl

open scoped Classical

structure SplitInput (X : ComplexData) where
  J : Type
  [fj : Fintype J]
  T : Type
  [tor : CommGroup T]
  α : MulAut T
  χ : J → T →* ℂˣ
  A : Matrix J J ℂ
  B : Matrix J J ℂ
  lang : Function.Surjective (fun t => α t * t⁻¹)
  AB : A * B = 1
  BA : B * A = 1
  entwine : ∀ t i j, A i j * (χ j t : ℂ) = (χ i (α t) : ℂ) * A i j
  free : ∀ v, A.mulVec v = v → v = 0
  scalar : ℂˣ
  basis : Module.Basis {s : Finset J // (∏ i ∈ s, χ i) = 1} ℂ X.V
  diag : ∀ s, LinearMap.toMatrix basis basis (X.P * X.F) s s =
    (scalar : ℂ) * ((-1 : ℂ) ^ s.val.card * pm A s.val)

attribute [instance] SplitInput.fj SplitInput.tor

theorem SplitInput.nonzero {X : ComplexData} (g : SplitInput X) : str X ≠ 0 := by
  have ht := (V2GradedTorusMinorTrace ℂ g.J g.T g.α g.χ g.A g.B
    g.lang g.AB g.BA g.entwine g.A (Set.mem_insert _ _)).1
  have hdet : (1 - g.A).det ≠ 0 := by
    intro h
    obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at hz
    exact hv (g.free v hz.symm)
  have he : str X = (g.scalar : ℂ) * (1 - g.A).det := by
    unfold str
    rw [LinearMap.trace_eq_matrix_trace ℂ g.basis,Matrix.trace,principal]
    simp only [Matrix.diag_apply,g.diag,← Finset.mul_sum]
    let S := Finset.univ.filter (fun s : Finset g.J => (∏ i ∈ s, g.χ i) = 1)
    have aux := Finset.sum_subtype (F := inferInstance) (p := fun s : Finset g.J => (∏ i ∈ s, g.χ i) = 1)
      S (by simp [S]) (fun s => (-1 : ℂ)^s.card * pm g.A s)
    rw [← aux]
    congr 1
    apply Finset.sum_subset (Finset.subset_univ S)
    intro s _ hs
    have hz : pm g.A s = 0 := ht s (by simpa [S] using hs)
    rw [hz,mul_zero]
  rw [he]
  exact mul_ne_zero g.scalar.ne_zero hdet

/-- The two algebraic inputs from 22.12 and 23.4, before nonvanishing. -/
def GenericInput (X : ComplexData) : Prop :=
  (Module.finrank ℂ X.V = 1 ∧ X.F ≠ 0) ∨ Nonempty (SplitInput X)

theorem GenericInput.nonzero {X : ComplexData} (h : GenericInput X) : str X ≠ 0 := by
  rcases h with ⟨hr,hf⟩ | hg
  · exact line_nonzero X hr hf
  · exact (Classical.choice hg).nonzero

end LiuTrace
#print axioms LiuTrace.GenericInput.nonzero
#print axioms LiuTrace.principal
