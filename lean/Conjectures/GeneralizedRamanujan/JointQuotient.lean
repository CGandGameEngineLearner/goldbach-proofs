import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Analysis.Complex.Basic

theorem Conjectures.GeneralizedRamanujan.JointQuotient : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (d : ℕ) (T : Fin d → Module.End ℂ V) (U : Submodule ℂ V) (s : Finset (Fin d → ℂ)) (v : (Fin d → ℂ) → V), (∀ i j, Commute (T i) (T j)) → (∀ i, ∀ x ∈ U, T i x ∈ U) → (∀ z ∈ s, ∀ i, ∃ k : ℕ, ((T i-z i • 1)^k) (v z)=0) → (∑ z ∈ s, v z) ∈ U → ∀ z ∈ s, v z ∈ U) := by
  -- EDGE-Public 9eae387a, 04-temperedness/paper.md, C3 line 210.
  -- Pass to the stable quotient before separating generalized joint weights.
  classical
  intro V _ _ d T U s v hc hu hv hs z hz
  let F : Fin d → Module.End ℂ (V ⧸ U) := fun i => U.mapQ U (T i) (fun x hx => hu i x hx)
  have hf (i) (x : V) : F i (U.mkQ x) = U.mkQ (T i x) := rfl
  have cm (i j) : Commute (F i) (F j) := by
    change F i * F j = F j * F i
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := U.mkQ_surjective y
    simp only [mul_apply_eq_comp,hf]
    exact congrArg U.mkQ (DFunLike.congr_fun (hc i j).eq x)
  let W := fun w : Fin d → ℂ => ⨅ i, (F i).maxGenEigenspace (w i)
  have ind : iSupIndep W := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo F
    (fun i j => Module.End.mapsTo_maxGenEigenspace_of_comm (cm j i))
  have mem (w) (hw : w ∈ s) : U.mkQ (v w) ∈ W w := by
    apply (Module.End.mem_iInf_maxGenEigenspace_iff F w _).mpr
    intro i
    obtain ⟨k,hk⟩ := hv w hw i
    refine ⟨k,?_⟩
    have move (n : ℕ) : ((F i - w i • 1)^n) (U.mkQ (v w)) =
        U.mkQ (((T i - w i • 1)^n) (v w)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,ih]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,hf,map_sub,map_smul]
    rw [move,hk,map_zero]
  have hsum : ∑ w ∈ s, U.mkQ (v w) = 0 := by
    rw [← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hs
  rw [← Finset.add_sum_erase _ _ hz,add_eq_zero_iff_eq_neg] at hsum
  apply (Submodule.Quotient.mk_eq_zero U).mp
  change U.mkQ (v z) = 0
  apply (Submodule.disjoint_def.mp (ind z)) _ (mem z hz)
  rw [hsum]
  apply Submodule.neg_mem
  refine Submodule.sum_mem _ (fun w hw => ?_)
  exact (le_iSup₂ (f := fun j (_ : j ≠ z) => W j) w (Finset.mem_erase.mp hw).1)
    (mem w (Finset.mem_erase.mp hw).2)
