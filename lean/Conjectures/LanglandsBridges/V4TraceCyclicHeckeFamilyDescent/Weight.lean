import Mathlib

theorem CH.weight {k X : Type} [Field k] [CharZero k]
    (E : X → Type) [∀ x, Fintype (E x)] (t : ∀ x, E x → X)
    (m : X → ℕ) (s : ∀ x, E x → ℕ) (w : ∀ x, E x → k) (f : X → k) (D : k)
    (hm : ∀ x, 0 < m x)
    (h : ∀ x, D * f x = ∑ e : E x, w x e * (m x : k) / (s x e : k) * f (t x e)) :
    let T := fun g : X →₀ k => g.sum fun x c =>
      ∑ e : E x, Finsupp.single (t x e) (c * w x e * (m (t x e) : k) / (s x e : k))
    let pair := fun g : X →₀ k => g.sum fun x c => c * f x / (m x : k)
    ∀ g : X →₀ k, pair (T g) = D * pair g := by
  intro T pair g
  let p : (X →₀ k) →+ k :=
    { toFun := pair
      map_zero' := by simp [pair]
      map_add' := by
        intro u v
        unfold pair
        exact Finsupp.sum_add_index' (by simp) (by intros; rw [add_mul,add_div]) }
  change p (∑ x ∈ g.support, ∑ e : E x, Finsupp.single (t x e)
    (g x * w x e * (m (t x e) : k) / (s x e : k))) =
    D * (∑ x ∈ g.support, g x * f x / (m x : k))
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_sum,← mul_div_assoc, mul_left_comm D, h, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  change (Finsupp.single (t x e) (g x * w x e * (m (t x e) : k) / (s x e : k))).sum
    (fun y c => c * f y / (m y : k)) = _
  rw [Finsupp.sum_single_index (by simp)]
  have hm1 : (m x : k) ≠ 0 := by exact_mod_cast (hm x).ne'
  have hm2 : (m (t x e) : k) ≠ 0 := by exact_mod_cast (hm (t x e)).ne'
  by_cases hs : (s x e : k) = 0
  · simp [hs]
  · field_simp <;> ring
