import PairString
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration TensorProduct
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]


theorem pair_eigen (A N : End ℂ V) (z : ℂ) (h : A*N = (z^2 • N)*A)
    (y : V) (j : ℕ) (b : ℂ) (he : A y = b • y) :
    TensorProduct.map A A (pairString N y j) = ((z^2)^j * b^2) • pairString N y j := by
  rw [pairString,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have e : (z^2)^i * (z^2)^(j-i) = (z^2)^j := by
    rw [← pow_add,Nat.add_sub_of_le (by simp at hi;omega)]
  rw [map_smul,map_tmul,scale_nil_power A N _ h,scale_nil_power A N _ h,he,
    map_smul,map_smul,smul_smul,smul_smul,smul_tmul_smul,smul_comm ((z^2)^j * b^2)]
  rw [mul_mul_mul_comm,e,← pow_two]

theorem primitive_square (A N : End ℂ V) (ha : A.IsSemisimple)
    (z : ℂ) (hz : z ≠ 0) (h : A*N = (z^2 • N)*A)
    (x : V) (j : ℕ) (a : ℂ) (hx : N x = 0) (hm : x ∈ LinearMap.range (N^j))
    (hn : x ∉ LinearMap.range (N^(j+1))) (he : A x - (a*z^j) • x ∈ LinearMap.range (N^(j+1))) :
    ∃ y : V ⊗[ℂ] V, y ≠ 0 ∧ nilSquare N y = 0 ∧ TensorProduct.map A A y = a^2 • y := by
  obtain ⟨y,hy,hk,hb⟩ := bottom_line A N ha (z^2) (pow_ne_zero _ hz) h x j _ hx hm hn he
  refine ⟨_,pair_ne N y j hy hk,pair_killed N y j hk,?_⟩
  rw [pair_eigen A N z h y j _ hb,← pow_mul,mul_comm 2 j,pow_mul]
  have e : (z^j)^2 * (a*z^j/(z^j)^2)^2 = a^2 := by
    have hz' := pow_ne_zero j hz
    field_simp
  rw [e]
