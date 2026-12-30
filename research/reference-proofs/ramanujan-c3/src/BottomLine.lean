import LiftEigenMod
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem bottom_line (A N : End ℂ V) (ha : A.IsSemisimple)
    (c : ℂ) (hc : c ≠ 0) (h : A*N = (c • N)*A)
    (x : V) (j : ℕ) (a : ℂ) (hx : N x = 0) (hm : x ∈ LinearMap.range (N^j))
    (hn : x ∉ LinearMap.range (N^(j+1))) (he : A x - a • x ∈ LinearMap.range (N^(j+1))) :
    ∃ y, (N^j) y ≠ 0 ∧ (N^(j+1)) y = 0 ∧ A y = (a / c^j) • y := by
  have st (k : ℕ) (z : V) (hz : (N^k) z = 0) : (N^k) (A z) = 0 := by
    have e := scale_nil_power A N c h k z
    rw [hz,map_zero] at e
    exact (smul_eq_zero_iff_right (pow_ne_zero _ hc)).mp e.symm
  have sk (z : V) (hz : N z = 0) : N (A z) = 0 := by simpa using st 1 z (by simpa)
  let S := LinearMap.range (N^(j+1)) ⊓ LinearMap.ker N
  have hs (z : V) (hz : z ∈ S) : A z ∈ S := by
    refine ⟨?_,sk z hz.2⟩
    obtain ⟨w,rfl⟩ := hz.1
    rw [scale_nil_power A N c h]
    exact Submodule.smul_mem _ _ ⟨_,rfl⟩
  obtain ⟨v,hv,ev⟩ := lift_eigen_mod A ha S hs x a
    ⟨he,by change N (A x - a • x) = 0; rw [map_sub,sk x hx,map_smul,hx,smul_zero,sub_zero]⟩
  have vn : v ≠ 0 := fun e => hn (by simpa [e] using hv.1)
  have vk : N v = 0 := by
    have e : N (x-v) = 0 := hv.2
    simpa [hx] using e
  have vm : v ∈ LinearMap.range (N^j) := by
    obtain ⟨w,hw⟩ := hv.1
    rw [pow_succ,mul_apply_eq_comp] at hw
    exact (sub_sub_cancel x v) ▸ (LinearMap.range (N^j)).sub_mem hm (show x-v ∈ _ from ⟨_,hw⟩)
  obtain ⟨w,hw⟩ := vm
  have ew : A w - (a / c^j) • w ∈ LinearMap.ker (N^j) := by
    have e := scale_nil_power A N c h j w
    rw [hw,ev] at e
    rw [LinearMap.mem_ker,map_sub,map_smul,hw,sub_eq_zero,div_eq_inv_mul,← smul_smul,e,
      inv_smul_smul₀ (pow_ne_zero _ hc)]
  obtain ⟨y,hy,ey⟩ := lift_eigen_mod A ha _ (fun z => st j z) _ _ ew
  have vy : (N^j) y = v := by rw [LinearMap.mem_ker,map_sub,hw,sub_eq_zero] at hy;exact hy.symm
  exact ⟨y,vy ▸ vn,by rw [pow_succ',mul_apply_eq_comp,vy,vk],ey⟩
