import FactorAgreement
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

theorem twist_abs_one [FiniteDimensional ℂ U] [Nontrivial U]
    {A : End ℂ V} {X Y : End ℂ U} (hA : UnitRoots A) (hY : UnitRoots Y)
    (j : U →ₗ[ℂ] V) (hj : Function.Injective j) (he : ∀ x, A (j x) = j (X x))
    {c : ℂ} {d : ℕ} (hd : 0 < d) (hy : ∀ x, Y x = c ^ d • X x) : ‖c‖ = 1 := by
  obtain ⟨z,hz⟩ := End.exists_eigenvalue X
  obtain ⟨u,hu,nu⟩ := hz.exists_hasEigenvector
  have e := End.mem_eigenspace_iff.mp hu
  have ha := hA (j u) ((map_ne_zero_iff j hj).mpr nu) z (by rw [he,e,map_smul])
  have hb := hY u nu (c^d*z) (by rw [hy,e,smul_smul])
  rw [norm_mul,norm_pow,ha,mul_one] at hb
  exact (pow_left_inj₀ (norm_nonneg c) (by norm_num : (0 : ℝ) ≤ 1) hd.ne').mp (by simpa using hb)

theorem untwist_at_place {A : End ℂ V} {Y : End ℂ U} {c : ℂ} (hc : ‖c‖ = 1)
    (d : ℕ) (p : V →ₗ[ℂ] U) (h : ∀ x, Y (p x) = c ^ d • p (A x))
    (hu : UnitRoots Y) (x : V) (hx : p x ≠ 0) (z : ℂ) (he : A x = z • x) : ‖z‖ = 1 := by
  have hn := hu _ hx (c ^ d * z) (by rw [h,he,map_smul,smul_smul])
  simpa only [norm_mul,norm_pow,hc,one_pow,one_mul] using hn
