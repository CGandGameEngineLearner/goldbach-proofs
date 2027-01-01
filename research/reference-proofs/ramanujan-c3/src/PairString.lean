import BottomLine
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration TensorProduct
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def nilSquare (N : End ℂ V) : End ℂ (V ⊗[ℂ] V) :=
  TensorProduct.map N 1 + TensorProduct.map 1 N

def pairString (N : End ℂ V) (y : V) (j : ℕ) : V ⊗[ℂ] V :=
  ∑ i ∈ Finset.range (j+1), (-1 : ℂ)^i • ((N^i) y ⊗ₜ[ℂ] (N^(j-i)) y)

theorem pair_ne (N : End ℂ V) (y : V) (j : ℕ) (hne : (N^j) y ≠ 0)
    (hz : (N^(j+1)) y = 0) : pairString N y j ≠ 0 := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hne
  let T := TensorProduct.map (l.comp (N^j)) (1 : End ℂ V)
  intro h
  have e := congrArg T h
  rw [map_zero,pairString,map_sum,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))] at e
  · have a := congrArg (TensorProduct.lid ℂ V) e
    apply hne
    simpa [T,hl] using a
  · intro i _ hi
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    have z : (N^j) ((N^(i+1)) y) = 0 := by
      rw [← mul_apply_eq_comp,← pow_add,show j+(i+1)=i+(j+1) by omega,pow_add,
        mul_apply_eq_comp,hz,map_zero]
    simp [T,z]

theorem pair_killed (N : End ℂ V) (y : V) (j : ℕ) (hz : (N^(j+1)) y = 0) :
    nilSquare N (pairString N y j) = 0 := by
  let l (i : ℕ) := (-1 : ℂ)^i • ((N^(i+1)) y ⊗ₜ[ℂ] (N^(j-i)) y)
  let r (i : ℕ) := (-1 : ℂ)^i • ((N^i) y ⊗ₜ[ℂ] (N^(j-i+1)) y)
  have hs : nilSquare N (pairString N y j) =
      (∑ i ∈ Finset.range (j+1), l i) + ∑ i ∈ Finset.range (j+1), r i := by
    rw [pairString,map_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [nilSquare,map_smul,LinearMap.add_apply,map_tmul,one_apply_eq_self,smul_add,l,r,
      pow_succ',mul_apply_eq_comp]
  have e (i : ℕ) (hi : i ∈ Finset.range j) : r (i+1) = -l i := by
    simp only [Finset.mem_range] at hi
    unfold l r
    rw [show j-(i+1)+1=j-i by omega,pow_succ (-1 : ℂ)]
    simp
  rw [hs,Finset.sum_range_succ l,Finset.sum_range_succ' r,Finset.sum_congr rfl e]
  simp [l,r,hz]
