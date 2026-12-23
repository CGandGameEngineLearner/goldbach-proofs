import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Edges
-- SPDX-License-Identifier: Apache-2.0

/-!
# Converting the encoding to a rank inequality
An outer bilinear algorithm uses one row of the encoding per product.
Orthogonality turns a diagonal sum of these products over the inner
matrix positions into one scalar product per character of the group.
-/

namespace DoubleProduct
noncomputable section
open Finset
variable {S I T G F : Type} [Fintype I] [AddCommGroup G] [Fintype G]
  [Field F] [Algebra ℂ F]

open scoped Classical in
def Formula (S I F : Type) [Fintype I] [Field F] : Prop :=
  ∃ a b c : I → S → S → F, ∀ p q q' r p' r',
    ∑ i, a i p q * b i q' r * c i p' r' =
      if p = p' ∧ q = q' ∧ r = r' then 1 else 0

private lemma average (α β γ : F) (x y z : G) [DecidableEq G] :
    ∑ χ : AddChar G ℂ, α * algebraMap ℂ F (χ x) *
      (β * algebraMap ℂ F (χ y)) *
      (γ * algebraMap ℂ F (χ z / (Fintype.card G : ℂ))) =
      if x + y + z = 0 then α * β * γ else 0 := by
  have hp : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = ∑ χ : AddChar G ℂ, α * β * γ *
        algebraMap ℂ F (χ (x+y+z) / (Fintype.card G : ℂ)) := by
      apply sum_congr rfl
      intro χ _
      rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, div_eq_mul_inv, div_eq_mul_inv]
      simp only [map_mul]
      ring
    _ = _ := by
      rw [← mul_sum, ← map_sum, ← sum_div, AddChar.sum_apply_eq_ite]
      split <;> simp [hp]

omit [Algebra ℂ F] in
private lemma three_sums (A B C : I → AddChar G ℂ → F) :
    ∑ χ : AddChar G ℂ, (∑ i, A i χ) * (∑ j, B j χ) * (∑ k, C k χ) =
      ∑ i, ∑ j, ∑ k, ∑ χ : AddChar G ℂ, A i χ * B j χ * C k χ := by
  have expand (χ : AddChar G ℂ) :
      (∑ i, A i χ) * (∑ j, B j χ) * (∑ k, C k χ) =
        ∑ i, ∑ j, ∑ k, A i χ * B j χ * C k χ := by
    rw [Finset.sum_mul, Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]

theorem Formula.expand (d : Encoding I T G) (h : Formula S I F) :
    Formula (S × T) (AddChar G ℂ) F := by
  classical
  obtain ⟨a,b,c,e⟩ := h
  refine ⟨
    (fun χ p q => ∑ i, a i p.1 q.1 * algebraMap ℂ F (χ (d.x i p.2 q.2))),
    (fun χ q r => ∑ j, b j q.1 r.1 * algebraMap ℂ F (χ (d.y j q.2 r.2))),
    (fun χ p r => ∑ k, c k p.1 r.1 * algebraMap ℂ F (χ (d.z k p.2 r.2) / (Fintype.card G : ℂ))),
    ?_⟩
  rintro ⟨p,u⟩ ⟨q,v⟩ ⟨q',v'⟩ ⟨r,w⟩ ⟨p',u'⟩ ⟨r',w'⟩
  change ∑ χ : AddChar G ℂ, (∑ i, a i p q * algebraMap ℂ F (χ (d.x i u v))) *
    (∑ j, b j q' r * algebraMap ℂ F (χ (d.y j v' w))) *
    (∑ k, c k p' r' * algebraMap ℂ F (χ (d.z k u' w') / (Fintype.card G : ℂ))) = _
  rw [three_sums (fun i χ => a i p q * algebraMap ℂ F (χ (d.x i u v)))
    (fun j χ => b j q' r * algebraMap ℂ F (χ (d.y j v' w)))
    (fun k χ => c k p' r' * algebraMap ℂ F (χ (d.z k u' w') / (Fintype.card G : ℂ)))]
  simp only [average, d.test, Prod.mk.injEq]
  by_cases hc : u = u' ∧ v = v' ∧ w = w'
  · obtain ⟨rfl,rfl,rfl⟩ := hc
    simpa [ite_and] using e p q q' r p' r'
  · have h₀ : ¬ ((p = p' ∧ u = u') ∧ (q = q' ∧ v = v') ∧ r = r' ∧ w = w') := by
      rintro ⟨⟨_,a'⟩,⟨_,b'⟩,_,c'⟩
      exact hc ⟨a',b',c'⟩
    simp [hc, h₀]

end
end DoubleProduct
