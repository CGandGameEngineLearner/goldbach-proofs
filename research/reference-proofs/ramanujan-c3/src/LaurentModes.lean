import OrbitModes
namespace ResearchSupport.Defs.Ramanujan.C3.TorusSpectrum
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {n r : ℕ}

theorem laurent_modes (f : SplitPoints r K → K) (hf : LaurentCoord f)
    (t : SplitPoints r K) (v : Fin n → K) :
    (fun m : ℕ => f (t ^ m) • v) ∈
      ⨆ z : K, (shift (V := Fin n → K) (K := K)).eigenspace z := by
  obtain ⟨s,c,hc⟩ := hf
  let g (a : Weight r) (m : ℕ) := (c a * (wtEval a t : K) ^ m) • v
  have eq : (fun m : ℕ => f (t ^ m) • v) = ∑ a ∈ s, g a := by
    funext m
    simp only [hc,eval_power,Units.val_pow_eq_pow_val,Finset.sum_smul,Finset.sum_apply,g]
  rw [eq]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.mem_iSup_of_mem (wtEval a t : K)
  apply End.mem_eigenspace_iff.mpr
  funext m
  change g a (m+1) = (wtEval a t : K) • g a m
  simp only [g,pow_succ,smul_smul]
  rw [mul_comm ((wtEval a t : K) ^ m),mul_left_comm]
