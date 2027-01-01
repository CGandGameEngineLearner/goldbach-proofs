import SpectralBand
namespace ResearchSupport.Defs.Ramanujan.C3.TorusSpectrum
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def shift : End K (ℕ → V) where
  toFun f m := f (m+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def orbit (A : End K V) : V →ₗ[K] (ℕ → V) where
  toFun x m := (A ^ m) x
  map_add' x y := funext fun _ => map_add _ x y
  map_smul' z x := funext fun _ => map_smul _ z x

theorem of_orbit (A : End K V) (x : V)
    (h : orbit A x ∈ ⨆ z : K, (shift (V := V) (K := K)).eigenspace z) :
    x ∈ ⨆ z : K, A.eigenspace z := by
  let B : End K (ℕ → V) := shift
  obtain ⟨s,hs⟩ := (Submodule.mem_iSup_iff_exists_finset (p := B.eigenspace)).mp h
  apply (Submodule.mem_iSup_iff_exists_finset (p := A.eigenspace)).mpr
  have hi : Function.Injective (orbit A) := by
    intro u v e
    have h0 : (A ^ 0) u = (A ^ 0) v := congrFun e 0
    simpa only [pow_zero,one_apply_eq_self] using h0
  have hf (u : V) : orbit A (A u) = shift (K := K) (orbit A u) := by
    funext m
    change (A ^ m) (A u) = (A ^ (m+1)) u
    rw [pow_succ,mul_apply_eq_comp]
  exact ⟨s,reflect_band A B (orbit A) hi hf s x hs⟩

variable {r : ℕ}

theorem eval_power (a : Weight r) (t : SplitPoints r K) (m : ℕ) :
    wtEval a (t ^ m) = wtEval a t ^ m := by
  simp only [wtEval,Pi.pow_apply,← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]
