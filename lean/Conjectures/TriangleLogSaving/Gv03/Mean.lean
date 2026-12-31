import Conjectures.TriangleLogSaving.Gv03.Avg
import Conjectures.TriangleLogSaving.Gv03.Tail

open Finset Filter Real
open scoped Classical
noncomputable section
namespace CellP

private lemma posWeight (y a : ℕ) (S : Finset ℕ) : 0 ≤ mulP (oddP y) a S := by
  apply prod_nonneg
  intro p hp
  have h := odd_prime hp
  have sub : res a S p ⊆ (range p).erase (a % p) := by
    intro x hx
    obtain ⟨hn, hm⟩ := mem_erase.mp hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hm
    exact mem_erase.mpr ⟨hn, mem_range.mpr (Nat.mod_lt _ h.pos)⟩
  have hd := card_le_card sub
  rw [card_erase_of_mem (mem_range.mpr (Nat.mod_lt _ h.pos)), card_range] at hd
  have h1 : (1:ℝ) < p := by exact_mod_cast h.one_lt
  apply sub_nonneg.mpr
  apply (div_le_one (sub_pos.mpr h1)).mpr
  have hc := Nat.cast_le (α := ℝ) |>.mpr hd
  rwa [Nat.cast_sub h.one_le, Nat.cast_one] at hc

theorem mean (k : ℕ) (ε : ℝ) (he : 0 < ε) : ∀ᶠ t : ℝ in atTop,
  ∀ (Q a y : ℕ) (v : ℝ), cutoff t ≤ y → rat (oddP y) ≤ 2 / t →
  0 ≤ v → v ≤ 10*t → |(Q:ℝ)-v| ≤ 1 → (a:ℝ) ≤ v →
  |(∑ S ∈ choices Q a k, mulP (oddP y) a S) - expo (v * rat (oddP y)) k| ≤ ε := by
  let δ := (ε / 2) / (24^k + ε / 2)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [avg k (ε/2) (by positivity), tail k δ hδ,
    eventually_ge_atTop (1:ℝ)] with t h ht ht1 Q a y v hy hr hv hvt hQ ha
  let P := oddP (cutoff t)
  let D := oddP y \ P
  have hsub : P ⊆ oddP y := by
    intro p hp
    obtain ⟨hn, hp'⟩ := mem_erase.mp hp
    obtain ⟨hl, hpr⟩ := Nat.mem_primesLE.mp hp'
    exact mem_erase.mpr ⟨hn, Nat.mem_primesLE.mpr ⟨hl.trans hy, hpr⟩⟩
  have hd : ∀ p ∈ D, Nat.Prime p ∧ cutoff t < p := by
    intro p hp
    obtain ⟨hpy, hn⟩ := mem_sdiff.mp hp
    refine ⟨odd_prime hpy, lt_of_not_ge fun hl => hn ?_⟩
    exact mem_erase.mpr ⟨(mem_erase.mp hpy).1, Nat.mem_primesLE.mpr ⟨hl, odd_prime hpy⟩⟩
  have hrat : rat P * rat D = rat (oddP y) := by
    rw [mul_comm]
    exact prod_sdiff hsub
  obtain ⟨hb, hb'⟩ := rat_mem D (fun p hp => (hd p hp).1)
  have hm := h Q a v (rat D) hb hb' (hrat.trans_le hr) hv (by linarith) hQ
  rw [hrat] at hm
  have e : expo (v * rat (oddP y)) k ≤ 24^k := by
    have h0 := (rat_mem (oddP y) (fun _ hp => odd_prime hp)).1
    have h1 : v * rat (oddP y) ≤ 24 := by
      calc
        _ ≤ 12*t * (2/t) := mul_le_mul (by linarith) hr h0 (by linarith)
        _ = 24 := by
          have : 0 < t := by linarith
          field_simp
          ring
    exact (div_le_self (pow_nonneg (mul_nonneg hv h0) k)
      (by exact_mod_cast Nat.factorial_pos k : (1:ℝ) ≤ k.factorial)).trans
      (pow_le_pow_left₀ (mul_nonneg hv h0) h1 _)
  let w := fun S => mulP P a S * rat D ^ k
  have hsum : (∑ S ∈ choices Q a k, w S) ≤ 24^k + ε/2 := by
    change (∑ S ∈ choices Q a k, mulP (oddP (cutoff t)) a S * rat D ^ k) ≤ _
    linarith [(abs_le.mp hm).2]
  refine (abs_sub_le _ (∑ S ∈ choices Q a k, w S) _).trans ?_
  refine (add_le_add ?_ hm).trans (show ε/2 + ε/2 ≤ ε by linarith)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ S ∈ choices Q a k, δ * w S := by
      refine sum_le_sum fun S hS => ?_
      obtain ⟨hs, hk⟩ := mem_powersetCard.mp hS
      have hi (i : ℕ) (hi : i ∈ S) : (i:ℝ) ≤ 12*t := by
        have hi' : (i:ℝ) < Q := by exact_mod_cast mem_range.mp (mem_erase.mp (hs hi)).2
        linarith [(abs_le.mp hQ).2]
      have hh := ht D a S hd (by linarith) hi (fun h' => (mem_erase.mp (hs h')).1 rfl) hk
      have hw : mulP (oddP y) a S = mulP P a S * mulP D a S := by
        rw [mul_comm]; exact (prod_sdiff hsub).symm
      dsimp only [w]
      rw [hw, ← mul_sub, abs_mul, abs_of_nonneg (posWeight _ _ _), mul_left_comm δ]
      exact mul_le_mul_of_nonneg_left hh (posWeight _ _ _)
    _ = δ * ∑ S ∈ choices Q a k, w S := (mul_sum _ _ _).symm
    _ ≤ δ * (24^k + ε/2) := mul_le_mul_of_nonneg_left hsum hδ.le
    _ = ε/2 := div_mul_cancel₀ _ (by positivity)

end CellP
