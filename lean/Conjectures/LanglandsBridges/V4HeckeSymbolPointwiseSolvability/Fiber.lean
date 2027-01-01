import Mathlib
open MvPolynomial
namespace HSS
set_option maxHeartbeats 400000 in
theorem fiber {A I V : Type} [AddCommGroup V] [Module ℂ V] [Module (MvPolynomial I ℂ) V]
    [IsScalarTower ℂ (MvPolynomial I ℂ) V] [Module.Finite (MvPolynomial I ℂ) V] 
    (δ : A → V) (c : I → ℂ) (ht : (∀ (T : Finset I) (N : ℕ),
      ∃ (m s : ℕ) (y : Fin m → I → ℂ) (w : Fin m → ℂ) (a : ℂ)
        (b : Fin s → A) (η : Fin s → Module.Dual ℂ V),
        a ≠ 0 ∧ (∀ j, ∃ i, y j i ≠ c i) ∧
        ∀ p q : MvPolynomial I ℂ, p.vars ⊆ T → p.totalDegree ≤ N → q.totalDegree ≤ m →
          (∑ h, η h ((p*q) • δ (b h))) =
            a * MvPolynomial.aeval c (p*q) + ∑ j, w j * MvPolynomial.aeval (y j) (p*q)) ) :
    ∃ e : Module.Dual ℂ V, e ≠ 0 ∧ ∀ p : MvPolynomial I ℂ, ∀ v : V,
      e (p • v) = aeval c p * e v := by
  classical
  have ann (p : MvPolynomial I ℂ) (hp : ∀ v : V, p • v = 0) : aeval c p = 0 := by
    obtain ⟨m,s,y,w,a,b,η,ha,hy,h⟩ := ht p.vars p.totalDegree
    choose i hi using hy
    let q : MvPolynomial I ℂ := ∏ j : Fin m, (X (i j) - C (y j (i j)))
    have hq : q.totalDegree ≤ m := by
      apply (totalDegree_finsetProd _ _).trans
      calc
        _ ≤ ∑ _j : Fin m, (1 : ℕ) := by
          exact Finset.sum_le_sum fun j _ => (totalDegree_sub_C_le _ _).trans (by simp)
        _ = m := by simp
    have hv := h p q (by exact Finset.Subset.refl _) le_rfl hq
    have h0 (j : Fin m) : aeval (y j) q = 0 := by
      unfold q
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    have h1 : aeval c q ≠ 0 := by
      unfold q
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => by simpa using sub_ne_zero.mpr (hi j).symm
    simp only [mul_smul, hp, map_zero, Finset.sum_const_zero, map_mul, h0, mul_zero, add_zero] at hv
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hv.symm).resolve_left ha)).resolve_right h1
  let K := RingHom.ker (aeval c : MvPolynomial I ℂ →ₐ[ℂ] ℂ).toRingHom
  let W : Submodule (MvPolynomial I ℂ) V := K • (⊤ : Submodule (MvPolynomial I ℂ) V)
  have hn : W ≠ ⊤ := by
    intro h
    obtain ⟨p,hp,hv⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      K (⊤ : Submodule (MvPolynomial I ℂ) V) Module.Finite.fg_top h.ge
    change aeval c (p - 1) = 0 at hp
    rw [map_sub,map_one,ann p (fun v => hv v trivial),zero_sub] at hp
    exact neg_ne_zero.mpr one_ne_zero hp
  obtain ⟨e,he,ker⟩ := (W.restrictScalars ℂ).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr (fun h => hn ((Submodule.restrictScalars_eq_top_iff ℂ _ _).mp h)))
  refine ⟨e,he,fun p v => ?_⟩
  have hv : (p - algebraMap ℂ (MvPolynomial I ℂ) (aeval c p)) • v ∈ W := by
    refine Submodule.smul_mem_smul ?_ (Submodule.mem_top)
    change aeval c (p - algebraMap ℂ (MvPolynomial I ℂ) (aeval c p)) = 0
    rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
  have hz := LinearMap.mem_ker.mp (ker hv)
  rw [sub_smul,IsScalarTower.algebraMap_smul,map_sub,map_smul e (aeval c p : ℂ) v,smul_eq_mul] at hz
  exact sub_eq_zero.mp hz
end HSS