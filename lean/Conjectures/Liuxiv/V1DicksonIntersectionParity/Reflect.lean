import Mathlib

namespace DickInt
open Module Submodule

lemma reflExist {K V : Type} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : QuadraticForm K V)
    (h : ∀ x, (∀ y, Q (x + y) - Q x - Q y = 0) → x = 0) :
    0 < finrank K V ↔ ∃ s : V ≃ₗ[K] V, (∀ x, Q (s x) = Q x) ∧ s * s = 1 ∧
      finrank K (LinearMap.range (s.toLinearMap - LinearMap.id)) % 2 = 1 := by
  constructor
  · intro hd
    obtain ⟨v,hv⟩ : ∃ v, Q v ≠ 0 := by
      by_contra! ha
      letI := finrank_pos_iff.mp hd
      obtain ⟨x,hx⟩ := exists_ne (0 : V)
      exact hx (h x (by intro y; simp [ha]))
    have hv' : v ≠ 0 := fun e => hv (e ▸ Q.map_zero)
    let f : V →ₗ[K] K := (Q v)⁻¹ • (Q.polarBilin v)
    have hf (x : V) : f x = (Q v)⁻¹ * (Q.polarBilin v x) := rfl
    have hf0 : f v = 0 := by
      rw [hf]
      change (Q v)⁻¹ * QuadraticMap.polar Q v v = 0
      rw [Q.polar_self, CharTwo.two_nsmul, mul_zero]
    let s := LinearEquiv.transvection hf0
    have hs (x : V) : s x = x + f x • v := rfl
    refine ⟨s, ?_, ?_, ?_⟩
    · intro x
      rw [hs, add_comm, QuadraticMap.map_add Q, Q.map_smul]
      change (f x * f x) * Q v + Q x + Q.polarBilin (f x • v) x = _
      have hb : Q.polarBilin (f x • v) x = f x * Q.polarBilin v x := by
        rw [map_smul]; rfl
      rw [hb, add_comm _ (Q x), add_assoc]
      have ht : f x * f x * Q v = f x * Q.polarBilin v x := by
        rw [hf]
        field_simp
      rw [ht, CharTwo.add_self_eq_zero, add_zero]
    · apply LinearEquiv.ext
      intro x
      change s (s x) = x
      rw [hs, hs, map_add, map_smul, hf0, smul_zero, add_zero, add_assoc,
        ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]
    · obtain ⟨y,hy⟩ : ∃ y, Q.polarBilin v y ≠ 0 := by
        by_contra! ha
        exact hv' (h v ha)
      have hy' : f y ≠ 0 := by rw [hf]; exact mul_ne_zero (inv_ne_zero hv) hy
      have hdiff (x : V) : (s.toLinearMap - LinearMap.id : V →ₗ[K] V) x = f x • v := by
        change x + f x • v - x = _
        abel
      have hr : LinearMap.range (s.toLinearMap - LinearMap.id) = span K {v} := by
        apply le_antisymm
        · rintro _ ⟨x,rfl⟩
          exact mem_span_singleton.mpr ⟨_,(hdiff x).symm⟩
        · apply span_le.mpr
          apply Set.singleton_subset_iff.mpr
          refine ⟨(f y)⁻¹ • y,?_⟩
          rw [hdiff, map_smul, smul_eq_mul, inv_mul_cancel₀ hy', one_smul]
      rw [hr, finrank_span_singleton hv']
      <;> norm_num
  · rintro ⟨s,_,_,hs⟩
    have := Submodule.finrank_le (LinearMap.range (s.toLinearMap - LinearMap.id))
    omega

end DickInt
