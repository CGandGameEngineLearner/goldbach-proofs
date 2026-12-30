import DualRegular138
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Reynolds Matrix.SpecialLinearGroup
theorem dual_axis (l : Dual ℂ (wide m)) :
    (fun t : SplitPoints 1 ℂ => l (coordEv m (diagonal (t 0)))) ∈ weightSpan ℂ 1 := by
  obtain ⟨p,hp⟩ := dual_regular l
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


def circleSpan (m : ℕ) : Submodule ℂ (Kind m → (End ℂ (Fin m → ℂ))) :=
  Submodule.span ℂ (ev m '' compactRank)

theorem diag_lattice (n : ℤ) : diagonal (Reynolds.rotation ^ n) ∈ compactRank := by
  let z := (Circle.exp 1) ^ n
  have ez : Reynolds.rotation ^ n = Circle.toUnits z := (map_zpow Circle.toUnits _ _).symm
  rw [ez]
  suffices ∀ a : ℂˣ, star (a : ℂ) = (a : ℂ)⁻¹ → diagonal a ∈ compactRank by
    apply this
    change star (z : ℂ) = (z : ℂ)⁻¹
    simp [← Circle.coe_inv_eq_conj]
  intro a ha
  change (starRingEnd ℂ) (a : ℂ) = _ at ha
  change (diag2 (a : ℂ) a.ne_zero).val.conjTranspose * (diag2 (a : ℂ) a.ne_zero).val = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag2_coe,Matrix.mul_apply,Fin.sum_univ_two,ha]

theorem diag_span (m : ℕ) (z : ℂˣ) : ev m (diagonal z) ∈ circleSpan m := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := circleSpan m),Submodule.mem_dualCoannihilator]
  intro l hl
  have h := dual_axis (l.comp (wide m).subtype)
  have e := lattice_dense Reynolds.rotation rotation_injective h (fun s =>
    (Submodule.mem_dualAnnihilator l).mp hl _
      (Submodule.subset_span ⟨_,diag_lattice (s.toAdd 0),rfl⟩))
  exact congrFun e (fun _ => z)

#print axioms diag_span
