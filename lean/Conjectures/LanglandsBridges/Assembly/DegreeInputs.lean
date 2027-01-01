import Conjectures.LanglandsBridges.Assembly.CharacterUpper
import Conjectures.LanglandsBridges.Assembly.PeriodSourceLink

namespace LiuEisenstein.RowBudget
open Finset Matrix
variable {G I S : Type} [Group G] {F : S → Type} [∀ v, Field (F v)] {r n : ℕ}

/-- Different auxiliary representations can have different dimensions. Only
one nonzero rational entry in each row is required, with no uniform pivot. -/
theorem degreeInputs (ν : ∀ v, F v → ℤ) (laws : ∀ v, OrderLaws (ν v))
    (Q K : Subgroup G) (δ : I → G) (p₀ : Q) (h : I → ℕ) (loss err : G → ℕ)
    (m : Fin r → ℕ) (o : ∀ j, Fin (m j))
    (R : ∀ j v, G →* Matrix (Fin (m j)) (Fin (m j)) (F v))
    (W : Matrix (Fin r) (Fin n) ℝ) (Z : Q →* Multiplicative (Fin n → ℤ))
    (χ : Fin r → Q →* Multiplicative ℤ) (T : Q →* Multiplicative ℤ)
    (poles : ∀ j g, ∃ E : S →₀ ℕ, ∀ v a b, -(E v : ℤ) ≤ ν v (R j v g a b))
    (compact : ∀ j, ∃ B : S →₀ ℕ, ∀ k ∈ K, ∀ v a b, -(B v : ℤ) ≤ ν v (R j v k a b))
    (line : ∀ j (p : Q), ∀ v l, l ≠ o j → R j v p.val (o j) l = 0)
    (deg : ∀ j (p : Q), ∃ D : S →₀ ℤ, (∀ v, ν v (R j v p.val (o j) (o j)) = D v) ∧
      (χ j p).toAdd = total D)
    (rat : ∀ j i, ∃ l, ∃ A : S →₀ ℤ, total A = 0 ∧ ∀ v,
      R j v (δ i) (o j) l ≠ 0 ∧ ν v (R j v (δ i) (o j) l) = A v)
    (pairing : ∀ j p, ((χ j p).toAdd : ℝ) = ∑ l, W j l * ((Z p).toAdd l : ℝ))
    (tensor : ∀ p, (T p).toAdd = -(∑ j, (χ j p).toAdd))
    (control : ∀ g i (p : Q), p.val⁻¹ * (δ i * g) ∈ K →
      (h i : ℝ) / 2 - loss g ≤ ((T p).toAdd : ℝ) - (T p₀).toAdd ∧
      ((T p).toAdd : ℝ) - (T p₀).toAdd ≤ (h i : ℝ) + err g) :
    let v := fun p j => ∑ l, W j l * (((Z p).toAdd l - (Z p₀).toAdd l : ℤ) : ℝ)
    ∃ A : G → ℝ, (∀ g, 0 ≤ A g) ∧ ∀ g i (p : Q), p.val⁻¹ * (δ i * g) ∈ K →
      (∀ j, v p j ≤ A g) ∧ -(∑ j, v p j) ≤ (h i : ℝ) + A g ∧
      (h i : ℝ)/2 - loss g ≤ -(∑ j, v p j) := by
  classical
  intro v
  choose b hb using fun j => characterUpper ν laws (R j) (o j) Q K δ (χ j)
    (poles j) (compact j) (line j) (deg j) (rat j)
  let f := fun g j => (b j g : ℝ) + |((χ j p₀).toAdd : ℝ)|
  have pos (g j) : 0 ≤ f g j := by unfold f; positivity
  let A := fun g => (err g : ℝ) + ∑ j, f g j
  have larger (g) : (err g : ℝ) ≤ A g := le_add_of_nonneg_right (sum_nonneg fun j _ => pos g j)
  refine ⟨A,fun g => (Nat.cast_nonneg _).trans (larger g),?_⟩
  intro g i p hp
  have eval (j) : v p j = ((χ j p).toAdd : ℝ) - (χ j p₀).toAdd := by
    rw [pairing,pairing,← sum_sub_distrib]
    exact sum_congr rfl fun l _ => by rw [Int.cast_sub,mul_sub]
  have et : -(∑ j, v p j) = ((T p).toAdd : ℝ) - (T p₀).toAdd := by
    simp only [eval,tensor,Int.cast_neg,Int.cast_sum,sum_sub_distrib]
    ring
  rw [et]
  refine ⟨?_,(control g i p hp).2.trans (by gcongr; exact larger g),(control g i p hp).1⟩
  intro j
  rw [eval]
  have bnd : ((χ j p).toAdd : ℝ) ≤ b j g := by exact_mod_cast hb j g i p hp
  have one : f g j ≤ ∑ l, f g l := single_le_sum (fun l _ => pos g l) (mem_univ j)
  have hu : f g j ≤ A g := one.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  unfold f at hu
  linarith [neg_le_abs ((χ j p₀).toAdd : ℝ)]

#print axioms degreeInputs
end LiuEisenstein.RowBudget
