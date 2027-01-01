import Haar146
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)



open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm


open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

open ResearchSupport.Defs.Ramanujan.C3.Specialization
variable (φ : RankOne →* GLPoints m ℂ)
local notation "d2" => Integration.diagonal
local notation "P1" => SplitPoints 1 ℂ
local notation "S1" => modes ℂ 1

theorem diag_word (z : ℂˣ) :
    d2 z = Integration.upper z * lower (-((z⁻¹ : ℂˣ).val)) * Integration.upper z *
      (Integration.upper (-1) * lower 1 * Integration.upper (-1)) := by
  change Matrix.SpecialLinearGroup.diag2 (z : ℂ) z.ne_zero = _
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.diag2_coe,Integration.upper,lower,Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply]

theorem axis_mem (i : ℤ) : (fun t : P1 => ((t 0)^i : ℂˣ).val) ∈ S1 := by
  change _ ∈ weightSpan ℂ 1
  refine Submodule.subset_span ⟨fun _ => i,?_⟩
  funext t
  simp [weightCharacter,wtEval]

theorem diagonal_reg (hp : polynomialRoots φ) :
    Regular S1 (fun t : P1 => (φ (d2 (t 0))).val) := by
  have hu : Regular (line ℂ) (fun z => (φ (Integration.upper z)).val) := hp.1
  have hl : Regular (line ℂ) (fun z => (φ (lower z)).val) := by
    have h := hp.2
    simp only [dagger_elementary] at h
    exact h
  have e : (fun t : P1 => (t 0 : ℂ)) ∈ S1 := by simpa using axis_mem 1
  have f : (fun t : P1 => -((t 0)⁻¹ : ℂˣ).val) ∈ S1 :=
    (S1).neg_mem (by simpa using axis_mem (-1))
  simp only [diag_word,map_mul,Units.val_mul]
  have a := substitute _ _ hu _ e
  have b := substitute _ _ hl _ f
  exact product _ (product _ (product _ a b) a) (constant _ _)

#print axioms diagonal_reg
