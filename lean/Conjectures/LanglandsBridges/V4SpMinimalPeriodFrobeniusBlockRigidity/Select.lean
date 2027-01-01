import Mathlib
namespace MF
open Ideal.Quotient
theorem select {X Y P Z : Type} [PartialOrder P] [WellFoundedLT P]
    (c : Y → ℂ) (f : X → ℂ)
    (T : Y → Module.End ℂ (X → ℂ)) (N : Y → ℕ)
    (ct : P → (X → ℂ) →ₗ[ℂ] (Z → ℂ))
    (R : P → Type) [∀ p, CommRing (R p)] [∀ p, Algebra ℂ (R p)] [∀ p, Algebra.FiniteType ℂ (R p)]
    (a : ∀ p, Y → R p) (act : ∀ p, R p →ₐ[ℂ] Module.End ℂ (Z → ℂ)) :
    let lower := fun p h => ∀ q, q < p → ct q h = 0
    (∃ p, ct p f ≠ 0) → (∀ y, 0 < N y ∧ ((T y - c y • 1) ^ N y) f = 0) →
    (∀ p y h, lower p h → lower p (T y h) ∧ ct p (T y h) = act p (a p y) (ct p h)) →
    ∃ p, ct p f ≠ 0 ∧ lower p f ∧
      ∃ χ : R p →ₐ[ℂ] ℂ, (∀ b, act p b (ct p f) = 0 → χ b = 0) ∧ (∀ y, χ (a p y) = c y) := by
  classical
  intro lower hex hN hct
  obtain ⟨p,hp,ih⟩ : ∃ p, ct p f ≠ 0 ∧ lower p f := by
    obtain ⟨p,hp⟩ := hex
    induction p using WellFoundedLT.induction with
    | ind p ih =>
      by_cases h : lower p f
      · exact ⟨p,hp,h⟩
      unfold lower at h
      push Not at h
      obtain ⟨q,hq,hq'⟩ := h
      exact ih q hq hq'
  let I : Ideal (R p) :=
    { add_mem' := by
        intro x y hx hy
        change act p (x+y) (ct p f) = 0
        rw [map_add,LinearMap.add_apply,show act p x (ct p f) = 0 from hx,
          show act p y (ct p f) = 0 from hy, add_zero]
      carrier := {b | act p b (ct p f) = 0}
      zero_mem' := by simp
      smul_mem' := by
        intro x y hy
        change act p (x*y) (ct p f) = 0
        rw [map_mul,Module.End.mul_apply,show act p y (ct p f) = 0 from hy,map_zero] }
  have hI : I ≠ ⊤ := by
    intro h
    have he : (1 : R p) ∈ I := h.symm ▸ (show (1 : R p) ∈ (⊤ : Ideal (R p)) from trivial)
    change act p 1 (ct p f) = 0 at he
    rw [map_one] at he
    exact hp he
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal I hI
  let : Field (R p ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite ℂ (R p ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ _
  let φ : (R p ⧸ m) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  let χ := φ.comp (Ideal.Quotient.mkₐ ℂ m)
  have hχ (b : R p) (hb : b ∈ I) : χ b = 0 := by
    change φ (Ideal.Quotient.mk m b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle hb), map_zero]
  refine ⟨p,hp,ih,χ,hχ,?_⟩
  intro y
  let gap := a p y - algebraMap ℂ (R p) (c y)
  have hk : gap ^ N y ∈ I := by
    let D := T y - c y • 1
    have iterate (n : ℕ) : lower p ((D^n) f) ∧
        ct p ((D^n) f) = (act p (gap) ^ n) (ct p f) := by
      induction n with
      | zero =>
        rw [pow_zero, pow_zero]
        exact ⟨ih, rfl⟩
      | succ n ind =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ind.2]
        obtain ⟨hl, he⟩ := hct p y _ ind.1
        change lower p (T y ((D ^ n) f) - c y • ((D ^ n) f)) ∧
          ct p (T y ((D ^ n) f) - c y • ((D ^ n) f)) = _
        constructor
        · intro q hq
          rw [map_sub, map_smul, hl q hq, ind.1 q hq, smul_zero, sub_zero]
        · unfold gap
          rw [map_sub, map_smul, he, map_sub, LinearMap.sub_apply, (act p).commutes,
            Algebra.algebraMap_eq_smul_one]
          rfl
    change act p (gap ^ N y) (ct p f) = 0
    have hn : (D ^ N y) f = 0 := (hN y).2
    rw [map_pow, ← (iterate (N y)).2, hn, map_zero]
  have h := hχ _ hk
  rw [map_pow] at h
  have ht := eq_zero_of_pow_eq_zero h
  unfold gap at ht
  rw [map_sub,χ.commutes,Algebra.algebraMap_self_apply] at ht
  exact sub_eq_zero.mp ht
end MF
