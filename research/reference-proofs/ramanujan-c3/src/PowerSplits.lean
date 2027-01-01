import Conjectures.GeneralizedRamanujan.CuspidalLocalFactor
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
variable {K V : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

theorem power_splits (p d : ℕ) [hp : Fact p.Prime] [CharP K p]
    (A : End K V) (hd : finrank K V ≤ p ^ d) :
    (⨆ z : K, (A ^ (p ^ d)).eigenspace z) = ⊤ := by
  nontriviality V
  have : CharP (End K V) p := charP_of_injective_ringHom (algebraMap K (End K V)).injective p
  apply top_unique
  rw [← A.iSup_maxGenEigenspace_eq_top]
  apply iSup_le
  intro z
  apply le_iSup_of_le (z ^ (p ^ d))
  rw [A.maxGenEigenspace_eq_genEigenspace_finrank]
  intro x hx
  rw [End.mem_genEigenspace_nat,LinearMap.mem_ker] at hx
  have h : ((A - z • 1) ^ (p ^ d)) x = 0 := by
    rw [← Nat.sub_add_cancel hd,pow_add,mul_apply_eq_comp,hx,map_zero]
  rw [sub_pow_char_pow_of_commute p d ((Commute.one_right A).smul_right z),smul_pow,one_pow,
    LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,sub_eq_zero] at h
  exact End.mem_eigenspace_iff.mpr h

theorem matrix_power_splits {n : ℕ} (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (x : MatGroup n K) :
    (⨆ z : K, End.eigenspace (Matrix.toLin' (x ^ (p ^ n)).val) z) = ⊤ := by
  rw [Units.val_pow_eq_pow_val,Matrix.toLin'_pow]
  apply power_splits
  simpa using (Nat.lt_pow_self hp.out.one_lt (n := n)).le
