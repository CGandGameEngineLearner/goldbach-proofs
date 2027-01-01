import Conjectures.LanglandsBridges.Assembly.PlacesInertia
open IntermediateField
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
theorem constant_unit (v : Valuation (AlgebraicClosure F) Γ)
    (x : AlgebraicClosure k) (hx : x ≠ 0) : v (emb k F x) = 1 := by
  classical
  let K := adjoin k ({x} : Set (AlgebraicClosure k))
  have : FiniteDimensional k K := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let : Finite K := Module.finite_of_finite k
  let : Fintype K := Fintype.ofFinite K
  let y : K := ⟨x,mem_adjoin_simple_self k x⟩
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  have h := congrArg K.val (FiniteField.pow_card_sub_one_eq_one y hy)
  rw [map_pow,map_one] at h
  have e : x ^ (Fintype.card K - 1) = 1 := h
  apply (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_pos_of_lt
    (Fintype.one_lt_card : 1 < Fintype.card K)).ne').mp
  rw [← map_pow,← map_pow,e,map_one,map_one]

theorem degree_of_residue_trivial (v : Valuation (AlgebraicClosure F) Γ)
    (w : W k F) (h : ∀ x, v x ≤ 1 → v (act k F w x - x) < 1) :
    deg k F w = 1 := by
  let σ : Gal(AlgebraicClosure k/k) := res k F w.val.1
  have he : σ = 1 := by
    apply AlgEquiv.ext
    intro x
    change σ x = x
    by_contra hne
    have hx : x ≠ 0 := by rintro rfl;exact hne (map_zero _)
    have hv := h _ (constant_unit k F v x hx).le
    have eq : emb k F (σ x) = act k F w (emb k F x) := by
      let _ := (emb k F).toAlgebra
      exact ((act k F w).restrictScalars k).restrictNormal_commutes (AlgebraicClosure k) x
    have hd := constant_unit k F v _ (sub_ne_zero.mpr hne)
    rw [map_sub,eq] at hd
    exact hv.ne hd
  apply Multiplicative.toAdd.injective
  apply phi_injective k
  change phi k ^ w.val.2.toAdd = phi k ^ (0:ℤ)
  rw [zpow_zero]
  exact w.property.symm.trans he

theorem inertia_iff {P : Type} {Δ : P → Type}
    [∀ i, LinearOrderedCommGroupWithZero (Δ i)]
    (ν : ∀ i, Valuation (AlgebraicClosure F) (Δ i)) (i : P) (w : W k F) :
    w ∈ inertia k F ν i ↔
      (∀ x, ν i (act k F w x) = ν i x) ∧
      (∀ x, ν i x ≤ 1 → ν i (act k F w x - x) < 1) :=
  ⟨fun h => h.2,fun h => ⟨degree_of_residue_trivial k F (ν i) w h.2,h⟩⟩
#print axioms inertia_iff
end DanusWeil.Places
