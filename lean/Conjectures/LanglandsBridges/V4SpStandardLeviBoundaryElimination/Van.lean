import Mathlib

namespace V4Elim

open scoped BigOperators
open Ideal.Quotient
variable {k : Type} [Field k]

private theorem certificate [IsAlgClosed k] {A I : Type} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (g : I → A)
    (h : ∀ χ : A →ₐ[k] k, ∃ i, χ (g i) ≠ 0) :
    ∃ (B : Finset I) (b : I → A), ∑ i ∈ B, b i * g i = 1 := by
  classical
  have ht : Ideal.span (Set.range g) = ⊤ := by
    by_contra hn
    obtain ⟨m, hm, hm'⟩ := Ideal.exists_le_maximal _ hn
    let : Field (A ⧸ m) := Ideal.Quotient.field m
    have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
    let φ : (A ⧸ m) →ₐ[k] k := IsAlgClosed.lift
    obtain ⟨i, hi⟩ := h (φ.comp (Ideal.Quotient.mkₐ k m))
    apply hi
    change φ (Ideal.Quotient.mk m (g i)) = 0
    have hi' : g i ∈ m := hm' (Ideal.subset_span ⟨i, rfl⟩)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hi', map_zero]
  have h1 : (1 : A) ∈ Ideal.span (Set.range g) := by rw [ht]; trivial
  obtain ⟨b, hb⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp h1
  exact ⟨b.support, b, hb⟩

private theorem kill {A I V : Type} [CommRing A] [Algebra k A] [AddCommGroup V]
    [Module k V] (ρ : A →ₐ[k] Module.End k V) (g : I → A) (v : V)
    (cert : ∃ (B : Finset I) (b : I → A), ∑ i ∈ B, b i * g i = 1)
    (hv : ∀ i, ρ (g i) v = 0) : v = 0 := by
  obtain ⟨B, b, hb⟩ := cert
  let ev : A →+ V :=
    { toFun := fun r => ρ r v
      map_zero' := by simp
      map_add' := by intro a c; rw [map_add, LinearMap.add_apply] }
  have h : ev 1 = 0 := by
    rw [← hb, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    change ρ (b i * g i) v = 0
    rw [map_mul, mul_apply_eq_comp, hv, map_zero]
  change ρ 1 v = 0 at h
  rw [map_one] at h
  exact h

theorem van {X Y P Z : Type} [PartialOrder P] [WellFoundedLT P]
    (d : ℕ) (c : Y → Fin (d+1) → ℂ) (f : X → ℂ)
    (T : Y → Fin (d+1) → Module.End ℂ (X → ℂ)) (N : Y → Fin (d+1) → ℕ)
    (ct : P → (X → ℂ) →ₗ[ℂ] (Z → ℂ))
    (R : P → Type) [∀ p, CommRing (R p)] [∀ p, Algebra ℂ (R p)] [∀ p, Algebra.FiniteType ℂ (R p)]
    (a : ∀ p, Y → Fin (d+1) → R p) (act : ∀ p, R p →ₐ[ℂ] Module.End ℂ (Z → ℂ)) :
    let lower := fun p h => ∀ q, q < p → ct q h = 0
    let gap := fun p y j => a p y j - algebraMap ℂ (R p) (c y j)
    (∀ y j, 0 < N y j ∧ ((T y j - c y j • 1) ^ N y j) f = 0) →
    (∀ p y j h, lower p h → lower p (T y j h) ∧ ct p (T y j h) = act p (a p y j) (ct p h)) →
    (∀ p (χ : R p →ₐ[ℂ] ℂ), (∀ y j, χ (a p y j) = c y j) → False) →
    (∀ p, ∃ (s : Finset (Y × Fin (d+1))) (b : Y × Fin (d+1) → R p),
      ∑ i ∈ s, b i * gap p i.1 i.2 ^ N i.1 i.2 = 1) ∧
    ∀ p, ct p f = 0 := by
  classical
  intro lower gap hN hct hsep
  let g (p : P) (i : Y × Fin (d+1)) := gap p i.1 i.2 ^ N i.1 i.2
  have cert (p : P) : ∃ (s : Finset (Y × Fin (d+1))) (b : Y × Fin (d+1) → R p),
      ∑ i ∈ s, b i * g p i = 1 := by
    apply certificate (k := ℂ)
    intro χ
    by_contra h
    apply hsep p χ
    intro y j
    by_contra hne
    apply h
    refine ⟨(y,j), ?_⟩
    change χ ((a p y j - algebraMap ℂ (R p) (c y j)) ^ N y j) ≠ 0
    rw [map_pow, map_sub, χ.commutes, Algebra.algebraMap_self_apply]
    exact pow_ne_zero _ (sub_ne_zero.mpr hne)
  refine ⟨cert, ?_⟩
  intro p
  apply WellFoundedLT.induction p
  intro p ih
  apply kill (act p) (g p) (ct p f) (cert p)
  rintro ⟨y, j⟩
  let D := T y j - c y j • 1
  have iterate (n : ℕ) : lower p ((D^n) f) ∧
      ct p ((D^n) f) = (act p (gap p y j) ^ n) (ct p f) := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ⟨ih, rfl⟩
    | succ n ind =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ind.2]
      obtain ⟨hl, he⟩ := hct p y j _ ind.1
      change lower p (T y j ((D ^ n) f) - c y j • ((D ^ n) f)) ∧
        ct p (T y j ((D ^ n) f) - c y j • ((D ^ n) f)) = _
      constructor
      · intro q hq
        rw [map_sub, map_smul, hl q hq, ind.1 q hq, smul_zero, sub_zero]
      · unfold gap
        rw [map_sub, map_smul, he, map_sub, LinearMap.sub_apply, (act p).commutes,
          Algebra.algebraMap_eq_smul_one]
        rfl
  change act p (gap p y j ^ N y j) (ct p f) = 0
  have hn : (D ^ N y j) f = 0 := (hN y j).2
  rw [map_pow, ← (iterate (N y j)).2, hn, map_zero]

end V4Elim
