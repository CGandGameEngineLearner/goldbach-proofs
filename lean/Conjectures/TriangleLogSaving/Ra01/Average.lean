import Conjectures.TriangleLogSaving.Ra01.Envelope

/-! Sum the pointwise bound over all orderings of the centers,
then over center sets, using just the two computed moments. -/

namespace RAOne.Box
open Finset Ra05Graph

variable {m U k s n : ℕ} (P : Box)

lemma fiber_bound (G : Fin n → Fin n → Bool) (u : Ports k s ≃ Fin m)
    (hm : 1 ≤ m) (hn : k + m = n) (hr : P.rowsOK m = true) (hq : P.quadOK U = true)
    {C : Finset (Fin n)} (hc : C.card = k) (hu : crossCount G C ≤ U) :
    (fiber G u C).card * bot k s U +
      k.factorial * P.top k s U * P.q₁ * crossCount G C ≤
      k.factorial * P.top k s U * (P.q₀ + P.q₂ * crossCount G C ^ 2) := by
  obtain ⟨f⟩ : Nonempty (Fin m ≃ Outside C) :=
    Fintype.card_eq.mp (by rw [card_outside, Fintype.card_fin]; omega)
  have h := sum_le_sum (s := univ) (fun (c : Fin k ≃ ↥C) _ =>
    P.leaf_bound G u hm hr hq hc hu c f)
  rw [sum_add_distrib, ← sum_mul, ← card_fiber G u C f, sum_const, sum_const,
    card_univ, card_orderings hc, smul_eq_mul, smul_eq_mul] at h
  simpa only [mul_assoc] using h

lemma aggregate {α : Type} (S : Finset α) (f X : α → ℕ) (a b c d e : ℕ)
    (h : ∀ i ∈ S, f i * d + e * X i ≤ a * (b + c * X i ^ 2)) :
    (∑ i ∈ S, f i) * d + e * (∑ i ∈ S, X i) ≤
    a * (S.card * b + c * ∑ i ∈ S, X i ^ 2) := by
  have hh := sum_le_sum h
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum, sum_add_distrib,
    ← mul_sum, sum_const, smul_eq_mul] at hh
  exact hh

lemma finish {a b c d e p q r : ℕ}
    (hd : 0 < d) (h : a * d + e * b ≤ c) (ht : c * q ≤ p * r * d + e * b * q) :
    a * q ≤ p * r := by
  have hu := (Nat.mul_le_mul_right q h).trans ht
  rw [add_mul, mul_right_comm a] at hu
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right hu) hd

def wins (n k s U num den B₀ B₁ B₂ : ℕ) : Prop :=
  k.factorial * P.top k s U * (B₀ * P.q₀ + P.q₂ * B₂) * den ≤
    num * n.factorial * bot k s U + k.factorial * P.top k s U * P.q₁ * B₁ * den

instance (n k s U num den B₀ B₁ B₂ : ℕ) : Decidable (P.wins n k s U num den B₀ B₁ B₂) := by
  unfold wins
  infer_instance

theorem upper (G : Fin n → Fin n → Bool)
    (hI : ∀ i, G i i = false) (hS : ∀ i j, G i j = G j i)
    {M V B₀ B₁ B₂ num den : ℕ}
    (hk : 2 ≤ k) (hn : k + m = n) (hs : k + k + s = m) (h3 : 3 * k ≤ n)
    (hgraph : mass G = (M:ℤ) ∧ energy G = (V:ℤ) ∧
      ∀ C ∈ parts n k, crossCount G C ≤ U)
    (h₀ : n.choose k = B₀)
    (h₁ : moment1 n k M = B₁) (h₂ : moment2 n k M V = B₂)
    (hr : P.rowsOK m = true) (hq : P.quadOK U = true)
    (hw : P.wins n k s U num den B₀ B₁ B₂) :
    (canonGoodPerms G k h3).card * den ≤ num * n.factorial := by
  obtain ⟨u⟩ : Nonempty (Ports k s ≃ Fin m) := Fintype.card_eq.mp (by simp [Ports]; omega)
  have hm : 1 ≤ m := by omega
  have h1 := first_moment G hI (show 1 ≤ k by omega)
  have h2 := second_moment G hI hS hk
  rw [hgraph.1, h₁] at h1
  rw [hgraph.1, hgraph.2.1, h₂] at h2
  have h1' : ∑ C ∈ parts n k, crossCount G C = B₁ := by exact_mod_cast h1
  have h2' : ∑ C ∈ parts n k, crossCount G C ^ 2 = B₂ := by exact_mod_cast h2
  have ha := aggregate (parts n k) (fun C => (fiber G u C).card) (crossCount G)
    (k.factorial * P.top k s U) P.q₀ P.q₂ (bot k s U) (k.factorial * P.top k s U * P.q₁)
    (fun C hc => P.fiber_bound G u hm hn hr hq (mem_parts.mp hc) (hgraph.2.2 C hc))
  rw [← card_paths G u h3 hn, h1', h2', card_parts, h₀] at ha
  exact finish (by have := scale_pos; unfold bot; positivity) ha hw

def chooseFast (n k : ℕ) : ℕ := n.factorial / (k.factorial * (n-k).factorial)

lemma numeric_moments (n k M V B₀ B₁ B₂ : ℕ) (hk : 2 ≤ k) (hn : k + 2 ≤ n)
    (h₀ : chooseFast n k = B₀)
    (h₁ : (M:ℤ) * chooseFast (n-2) (k-1) = B₁)
    (h₂ : (M:ℤ) * (M * (chooseFast (n-4) (k-2):ℤ) + chooseFast (n-2) (k-1) -
        chooseFast (n-3) (k-1) - chooseFast (n-3) (k-2) + 2 * chooseFast (n-4) (k-2)) +
      ((chooseFast (n-3) (k-1):ℤ) + chooseFast (n-3) (k-2) - 4 * chooseFast (n-4) (k-2)) * V = B₂) :
    n.choose k = B₀ ∧ moment1 n k M = B₁ ∧ moment2 n k M V = B₂ := by
  have hf {a b : ℕ} (hb : b ≤ a) : a.choose b = chooseFast a b :=
    Nat.choose_eq_factorial_div_factorial hb
  unfold moment1 moment2 w2 wL wR w4
  rw [hf (show k ≤ n by omega), hf (show k-1 ≤ n-2 by omega),
    hf (show k-2 ≤ n-4 by omega), hf (show k-1 ≤ n-3 by omega), hf (show k-2 ≤ n-3 by omega)]
  exact ⟨h₀,h₁,h₂⟩

end RAOne.Box
