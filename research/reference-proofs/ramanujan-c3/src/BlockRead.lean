import BaseRetract
namespace ResearchSupport.Defs.Ramanujan.C3.WordComparison
open Module
noncomputable section
open scoped Classical
variable {P V : Type} [Group P] (H : Subgroup P) [AddCommGroup V] [Module ℂ V]
  (ρ : H →* End ℂ V)

def blockIn (q : P ⧸ H) : V →ₗ[ℂ] (P ⧸ H → V) := LinearMap.single ℂ (fun _ => V) q

def blockArg (q r : P ⧸ H) (g : P) : P :=
  (representative H q)⁻¹ * (g * representative H r)

theorem block_mem (q r : P ⧸ H) (g : P) :
    blockArg H q r g ∈ H ↔ g⁻¹ • q = r := by
  unfold blockArg
  rw [← QuotientGroup.eq,rep_class,class_act,inv_smul_eq_iff]

theorem block_read (q r : P ⧸ H) (g : P) (v : V) (l : Dual ℂ V) (f : P → ℂ)
    (hf : ∀ a : H, f a.val = l (ρ a v)) :
    l (outerAction H ρ g (blockIn H r v) q) =
      (if blockArg H q r g ∈ H then (1 : ℂ) else 0) * f (blockArg H q r g) := by
  change l (ρ (transporter H g q) ((Pi.single r v : P ⧸ H → V) (g⁻¹ • q))) = _
  by_cases h : g⁻¹ • q = r
  · rw [ite_eq_left ((block_mem H q r g).mpr h),one_mul,← h,Pi.single_eq_same]
    exact (hf (transporter H g q)).symm
  · rw [ite_eq_right (mt (block_mem H q r g).mp h),zero_mul,Pi.single_eq_of_ne h,map_zero,map_zero]

theorem block_decompose [Fintype (P ⧸ H)] (v : P ⧸ H → V) :
    v = ∑ r, blockIn H r (v r) := by
  funext q
  rw [Finset.sum_apply,Finset.sum_eq_single q]
  · exact (Pi.single_eq_same q (v q) (M := fun _ => V)).symm
  · intro r _ e
    exact Pi.single_eq_of_ne e.symm _
  · simp
