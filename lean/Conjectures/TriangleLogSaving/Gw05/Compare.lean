import Conjectures.TriangleLogSaving.Gw05.LayerSum

namespace GW5
open Finset

-- Subtracting 5242880 times the zeroth moment from the first cancels
-- the quadratic term in the number of changed rows.
set_option maxHeartbeats 600000 in
private theorem compareLayers {Q P : Finset ℕ} (hQ : Q ⊆ X) (hP : P ⊆ X)
    (he : ∀ d : ℕ, 0 < d → R (layer Q) d = R (layer P) d) :
    (P.card = Q.card ∨ P.card + Q.card = 215) ∧
      215 * (total Q - total P) = ((Q.card : ℤ) - P.card) * total X := by
  obtain ⟨rq, zq, oq, tq, uq⟩ := layer_sum hQ
  obtain ⟨rp, zp, op', tp, up⟩ := layer_sum hP
  obtain ⟨h₀, h₁⟩ := moments rq rp he
  rw [zq, oq, zp, op'] at h₀ h₁
  rw [tq, uq, tp, up] at h₁
  have hX : X.card ≤ 430 := by rw [Xcard]; decide
  have hq := (card_le_card hQ).trans hX
  have hp := (card_le_card hP).trans hX
  have h₂ := congrArg (fun k : ℕ => (k : ℤ)) h₀
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hq, Nat.cast_sub hp,
    Nat.cast_ofNat] at h₂ h₁
  constructor
  · have e : ((P.card : ℤ) - Q.card) * ((P.card : ℤ) + Q.card - 215) = 0 := by
      linear_combination h₂
    rcases mul_eq_zero.mp e with e | e
    · left
      omega
    · right
      omega
  · have e : 3 * (215 * (total Q - total P) - ((Q.card : ℤ) - P.card) * total X) = 0 := by
      linear_combination 5242880 * h₂ - h₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by decide))

theorem class_base {P : Finset ℕ} (h : P ⊆ X)
    (he : ∀ d : ℕ, 0 < d → R S d = R (layer P) d) : layer P = S ∨ layer P = T := by
  have h₀ : ∀ d : ℕ, 0 < d → R (layer ∅) d = R (layer P) d := by
    rw [layer_empty]
    exact he
  have hc := (compareLayers (empty_subset X) h h₀).1
  rw [card_empty, Nat.add_zero] at hc
  rcases hc with hc | hc
  · left
    rw [card_eq_zero.mp hc, layer_empty]
  · right
    have e : P = X := eq_of_subset_of_card_le h (le_of_eq (Xcard.trans hc.symm))
    rw [e, layer_full]

theorem class_move {P : Finset ℕ} (h : P ⊆ X) {x : ℕ} (hx : x ∈ X)
    (he : ∀ d : ℕ, 0 < d → R (V x) d = R (layer P) d) : layer P = V x := by
  have hs : ({x} : Finset ℕ) ⊆ X := singleton_subset_iff.mpr hx
  have h₀ : ∀ d : ℕ, 0 < d → R (layer {x}) d = R (layer P) d := by
    rw [layer_single hx]
    exact he
  obtain ⟨hc, ht⟩ := compareLayers hs h h₀
  have singletonTotal (u : ℕ) : total {u} = (u : ℤ) := by simp [total]
  rw [card_singleton] at hc ht
  rw [singletonTotal, total_X] at ht
  rcases hc with hc | hc
  · obtain ⟨y, hy⟩ := card_eq_one.mp hc
    rw [hy, card_singleton, singletonTotal] at ht
    have hxy : x = y := by omega
    rw [hy, ← hxy, layer_single hx]
  · have hp : P.card = 214 := by omega
    rw [hp] at ht
    -- The right side is -213 * 2009672511, which is not divisible by 5.
    omega

end GW5
