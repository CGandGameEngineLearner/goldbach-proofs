import ShearPeriod
namespace ResearchSupport.Defs.Ramanujan.C3.WeylLift
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [IsAlgClosed K] [FiniteDimensional K V]

theorem shear_order (D G X : (End K V)ˣ) (hc : Commute D G) (he : G * X = X * D * G)
    (hm : Commute D X) (h : (⨆ z : K, D.val.eigenspace z) = ⊤) : D ^ period G.val = 1 := by
  have hi (u : (End K V)ˣ) : Function.Injective u.val :=
    Function.LeftInverse.injective (g := u.inv) (fun v => DFunLike.congr_fun u.inv_val v)
  let d := period G.val
  have hs : (⨆ z : K, D.val.eigenspace z) ≤ LinearMap.ker (D.val ^ d - 1 : End K V) := by
    apply iSup_le
    intro z v hv
    rw [LinearMap.mem_ker,LinearMap.sub_apply,one_apply_eq_self,sub_eq_zero]
    by_cases hn : v = 0
    · rw [hn,map_zero]
    have hz : D.val.HasEigenvalue z := End.hasEigenvalue_of_hasEigenvector (x := v) ⟨hv,hn⟩
    have eq := shear_period D.val G.val X.val (hi _) (hi _) (hi _)
      (congrArg Units.val hc.eq) (congrArg Units.val he) (congrArg Units.val hm.eq) z hz
    have aux (i : ℕ) : (D.val ^ i) v = z ^ i • v := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ',mul_apply_eq_comp,ih,map_smul,End.mem_eigenspace_iff.mp hv,
          smul_smul,pow_succ]
    rw [aux,show z ^ d = 1 from eq,one_smul]
  rw [h] at hs
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_one]
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique hs))
