import Mathlib

namespace GD

variable {k F L Ω : Type} [Field k] [Field F] [Field L] [Field Ω]
  [Algebra k L] [Algebra k Ω]

theorem constantIn [IsAlgClosed L] (u : L →ₐ[k] Ω)
    (z : Ω) (hz : IsAlgebraic k z) : ∃ w, u w = z ∧ IsAlgebraic k w := by
  letI : Algebra L Ω := u.toRingHom.toAlgebra
  letI : IsScalarTower k L Ω := IsScalarTower.of_algebraMap_eq fun a => (u.commutes a).symm
  have h : z ∈ algebraicClosure L Ω := mem_algebraicClosure_iff.mpr (hz.tower_top L)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure L Ω)] at h
  obtain ⟨w, hw⟩ := IntermediateField.mem_bot.mp h
  change u w = z at hw
  exact ⟨w,hw,(isAlgebraic_algHom_iff u u.injective).mp (hw.symm ▸ hz)⟩

theorem restrictF [Algebra k F] [Algebra F L] [IsScalarTower k F L] [IsAlgClosure F L]
    (u v : L →ₐ[k] Ω) (h : ∀ a : F, v (algebraMap F L a) = u (algebraMap F L a)) :
    ∃ σ : L ≃ₐ[k] L, (∀ a : F, σ (algebraMap F L a) = algebraMap F L a) ∧
      ∀ z, u (σ z) = v z := by
  letI : Algebra L Ω := u.toRingHom.toAlgebra
  letI : Algebra F Ω := (u.toRingHom.comp (algebraMap F L)).toAlgebra
  letI : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let v' : L →ₐ[F] Ω := { v.toRingHom with commutes' := h }
  let e := v'.restrictNormal' L
  exact ⟨e.restrictScalars k,fun a => e.commutes a,fun z => v'.restrictNormal_commutes L z⟩

theorem degreeZero {q : ℕ} (hq : 1 < q)
    (φ : L ≃ₐ[k] L) (hφ : ∀ z, φ z = z ^ q)
    (x : L) (hx : Transcendental k x) (d : ℤ) (h : (φ ^ d) x = x) : d = 0 := by
  have hp (n : ℕ) : (φ ^ n) x = x ^ (q ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',AlgEquiv.mul_apply,ih,hφ,← pow_mul,pow_succ]
  have hn : (φ ^ d.natAbs) x = x := by
    rw [← zpow_natCast,Int.natCast_natAbs]
    rcases abs_choice d with e|e
    · rwa [e]
    · rw [e,zpow_neg]
      exact (φ ^ d).symm_apply_eq.mpr h.symm
  rw [hp] at hn
  have hX : (Polynomial.X : Polynomial k) ^ (q ^ d.natAbs) = Polynomial.X := by
    apply transcendental_iff_injective.mp hx
    simpa using hn
  have hd := congrArg Polynomial.natDegree hX
  simp only [Polynomial.natDegree_X_pow,Polynomial.natDegree_X] at hd
  by_contra he
  exact (one_lt_pow₀ hq (Int.natAbs_ne_zero.mpr he)).ne' hd
end GD
