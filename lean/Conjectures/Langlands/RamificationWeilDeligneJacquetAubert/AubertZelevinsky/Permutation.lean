
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.AubertZelevinsky.Realizations
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Trace

/-! Each induced trivial class is the trace of an actual permutation
representation on the functions on W/Wᵢ, with its delta basis. -/

noncomputable section

namespace LFInfra.AubertZelevinsky

namespace Characters
open Finset
open scoped Classical
variable {S W : Type*} [Group W] (A : Weyl S W)

def permutation (I : Finset S) (R : Type*) [CommSemiring R] :
    Representation R W ((W ⧸ A.par I) → R) where
  toFun g := LinearMap.funLeft R R (fun c => g⁻¹ • c)
  map_one' := by
    ext f c
    change f ((1 : W)⁻¹ • c) = f c
    simp
  map_mul' g h := by
    ext f c
    change f ((g*h)⁻¹ • c) = f (h⁻¹ • (g⁻¹ • c))
    rw [mul_inv_rev,mul_smul]

lemma on_delta (I : Finset S) (R : Type*) [CommSemiring R] (t : W)
    (c : W ⧸ A.par I) :
    permutation A I R t (Pi.single c 1) = Pi.single (t • c) 1 := by
  ext b
  change (Pi.single c 1 : (W ⧸ A.par I) → R) (t⁻¹ • b) = _
  simp only [Pi.single_apply,inv_smul_eq_iff]

variable [Fintype W] [Fintype S]

theorem permutation_trace (I : Finset S) (t : W) :
    ev A univ t ((model A).ind I univ (trivial A I)) =
      LinearMap.trace ℤ _ (permutation A I ℤ t) := by
  change ev A univ t (ind A I univ (fun _ => 1)) = _
  rw [ind_trivial A (subset_univ _), ← sum_boole,
    LinearMap.trace_eq_matrix_trace ℤ (Pi.basisFun ℤ (W ⧸ A.par I))]
  simp only [Matrix.trace,Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply, on_delta, Pi.single_apply]
  refine sum_bij (fun x _ => (QuotientGroup.mk x : W ⧸ A.par I))
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro x hx y hy e
    exact A.right_unique (A.mem_transv.mp hx).2 (A.mem_transv.mp hy).2
      (QuotientGroup.eq.mp e) (mul_inv_cancel_left _ _)
  · intro c _
    obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨x,b,hx,hb,rfl⟩ := A.factor I z
    exact ⟨x,A.mem_transv.mpr ⟨A.all_mem _,hx⟩,(QuotientGroup.mk_mul_of_mem x hb).symm⟩
  intro x _
  have h : (QuotientGroup.mk x : W ⧸ A.par I) = t • QuotientGroup.mk x ↔
      pull x t ∈ A.par I := by
    change (QuotientGroup.mk x : W ⧸ A.par I) = QuotientGroup.mk (t*x) ↔ _
    rw [QuotientGroup.eq,pull,mul_assoc]
  simp only [h]

end Characters
end LFInfra.AubertZelevinsky
