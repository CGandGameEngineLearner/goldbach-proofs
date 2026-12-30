import Witness
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}

def IntertwinerBound (P Q : LocalWD D B) : Prop :=
  ∀ (X : End ℂ V) (a : ℂ), X ≠ 0 → Q.N * X = X * P.N →
    (Q.r D.frob).val.val * X = a • (X * (P.r D.frob).val.val) → ‖a‖ ≤ 1

theorem unit_spectrum (P Q : LocalWD D B)
    (u : IntertwinerBound P Q) (v : IntertwinerBound Q P)
    (A : End ℂ V) (hn : Q.N = P.N) (he : (Q.r D.frob).val.val = A * (P.r D.frob).val.val)
    (hc : Commute A (P.r D.frob).val.val) (hm : Commute A P.N)
    (z : ℂ) (hz : A.HasEigenvalue z) : ‖z‖ = 1 := by
  obtain ⟨X,hX,ha,hw⟩ := spectral_witness A z hz
  have eq : (Q.r D.frob).val.val * X = z • (X * (P.r D.frob).val.val) := by
    rw [he,mul_assoc,← (hw _ hc).eq,← mul_assoc,ha,smul_mul_assoc]
  have hq : (Q.r D.frob).val.val * X = X * (Q.r D.frob).val.val := by
    rw [he,← (hw A (Commute.refl A) |>.mul_right (hw _ hc)).eq]
  have nz : z ≠ 0 := by
    intro h
    rw [h,zero_smul] at eq
    exact hX ((Q.r D.frob).val.mul_right_inj.mp (eq.trans (mul_zero _).symm))
  apply le_antisymm (u X z hX (by rw [hn];exact (hw _ hm).symm.eq) eq)
  have h := v X z⁻¹ hX (by rw [hn];exact (hw _ hm).symm.eq) (by
    rw [(hw _ hc).symm.eq,← hq,eq,inv_smul_smul₀ nz])
  rw [norm_inv,inv_le_one₀ (norm_pos_iff.mpr nz)] at h
  exact h
