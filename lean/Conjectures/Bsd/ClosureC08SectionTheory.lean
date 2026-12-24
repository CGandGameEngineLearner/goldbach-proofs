import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureC08OptimizerTheory.M22_Wave

/- We use the certified C08 construction from hengbote's
   Conjectures.Bsd.ClosureC08OptimizerTheory (ea16e57a6), based on
   openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
   The two exports use the same spine, with separate proof structures. -/

namespace Conjectures.Bsd.SectionTransfer

open SeedC03 SeedC07 RadcomC08Spine RadcomMegaC07C08

private theorem optimizerCore : SeedC03.C08.CoreTheory :=
  SeedC03.C08.CoreTasks.coreTheory
    RadcomC08Spine.Rotor.atlas_task
    RadcomC08Spine.Rotor.passage_provider
    SeedC03.Rotor.audit_task
    SeedC03.actionTask
    RadcomC08Spine.Rotor.FusionProof.provide
    RadcomC08Spine.Rotor.KernelProof.provide
    RadcomC08Spine.Rotor.GainProof.provide
    SeedC03.C08.CoreTasks.focus

private theorem optimizerSections : SeedC03.C08.SectionTheory :=
  @SeedC03.C08.sectionTheory optimizerCore SeedC03.tensorPressureTheory

variable {W : Coh} {G : QGroup}

private theorem pass_iff (T : Kernel W G) (R : Rotor W G) (A : W.C.Ob) (X U : W.G.Cut) :
    KernelExt.Pass T R A X U ↔ T.Pass R A X U :=
  ⟨fun h => ⟨h.le, h.leak⟩, fun h => ⟨h.le, h.leak⟩⟩

/-- Equality of the two choice predicates identifies the selected sections,
    including on inputs without any regularity assumptions. -/
private theorem gamma_eq (T : Kernel W G) (R : Rotor W G) (A : W.C.Ob) (X : W.G.Cut) :
    KernelExt.gamma T R A X = T.Γ R A X := by
  have hp : (fun V : W.G.Cut => ∀ U, U ≤ V ↔ KernelExt.Pass T R A X U) =
      (fun V : W.G.Cut => ∀ U, U ≤ V ↔ T.Pass R A X U) := by
    funext V
    simp only [pass_iff]
  unfold KernelExt.gamma Kernel.Γ
  rw [hp]

private theorem mask_eq (T : Kernel W G) (R : Rotor W G) (A : W.C.Ob)
    (X : W.G.Cut) (M : SeedC08.Profile G) :
    KernelExt.masked T R A X M = T.masked R A X M := by
  unfold KernelExt.masked Kernel.masked
  rw [gamma_eq]

private theorem transfer : RadcomMegaC07C08.SectionTheory := by
  have h := optimizerSections
  constructor
  · intro W _ _ G R _ _
    exact ⟨fun hx z t => (h.capScaling R).cap_tr hx z t⟩
  · intro W _ _ G R _ _
    exact h.scaling R
  · intro W _ _ G R _ _
    have s := h.sections R
    exact {
      le_gamma_iff ht hx := by
        rw [gamma_eq, pass_iff]
        exact s.le_Γ_iff ht hx
      clear_gamma ht hx := by
        rw [gamma_eq]
        exact s.clear_Γ ht hx
      len_gamma ht hx := by
        rw [gamma_eq]
        exact s.len_Γ ht hx
      len_masked ht hx m := by
        rw [mask_eq]
        exact s.len_masked ht hx m
      uniform_masked hx _ he := by
        simp only [mask_eq]
        exact s.uniform_masked hx he
    }
  · intro W _ _ G R _ _
    have s := h.sectionFun R
    exact {
      gamma_mono ht hx hy hxy := by
        simp only [gamma_eq]
        exact s.Γ_mono ht hx hy hxy
      gamma_inf ht hx hy := by
        simp only [gamma_eq]
        exact s.Γ_inf ht hx hy
      gamma_mul_full ht hx hb := by
        simp only [gamma_eq]
        exact s.Γ_mul_full ht hx hb
      gamma_clear ht hx := by
        rw [gamma_eq]
        exact s.Γ_clear ht hx
      gamma_comap ht ha hy hf := by
        simp only [gamma_eq]
        exact s.Γ_comap ht ha hy hf
      map_gamma_le ht hx hy hf hxy := by
        simp only [gamma_eq]
        exact s.map_Γ_le ht hx hy hf hxy
      gamma_amplify ht hx hb hr := by
        simp only [gamma_eq]
        exact s.Γ_amplify ht hx hb hr
      map_kernel_gamma_le ht hs hx hf _ hd hk := by
        simp only [gamma_eq]
        exact s.map_kernel_Γ_le ht hs hx hf hd hk
      gamma_eq_kernel_comap ht hs hx hf _ hd hk := by
        simp only [gamma_eq]
        exact s.Γ_eq_kernel_comap ht hs hx hf hd hk
    }

end Conjectures.Bsd.SectionTransfer

theorem Conjectures.Bsd.ClosureC08SectionTheory : (Conjectures.Bsd.RadcomMegaC07C08.SectionTheory) := by
  exact Conjectures.Bsd.SectionTransfer.transfer
