import Conjectures.TriangleLogSaving.Gp01.Cube
import Conjectures.TriangleLogSaving.Gp01.Accurate
import Conjectures.TriangleLogSaving.Gp01.Window

open Finset Filter Real
open scoped Topology
namespace ConeM

theorem cubeLaw (c d : ℝ) (hc : 1/4 ≤ c) (h : c < d) (hd : d ≤ 1)
    :
    Tendsto (fun x : ℕ => (∑ p ∈ (slab c d x).filter Nat.Prime, (p:ℝ)^3) *
      (Real.log x / 2) / (x:ℝ)^2) atTop (𝓝 ((d^2-c^2)/4)) := by
  apply cube c d hc h hd
  intro δ hδ
  filter_upwards [(dTop 1 one_pos).eventually (eventually_ge_atTop 1),
    accurate 1 (δ/2) one_pos (half_pos hδ)] with x hD hacc
  intro i j hs
  have hw (p : ℕ) (hp : p ∈ Ioc i j) : √x / 4 ≤ (p:ℝ) ∧ (p:ℝ) ≤ √x := by
    obtain ⟨hl, hu⟩ := (slab_iff c d x p (by linarith) (by linarith)).mp (hs hp)
    constructor
    · rw [div_le_iff₀ (by norm_num), Real.sqrt_le_iff]
      have hh := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) x)
      exact ⟨by positivity, by nlinarith⟩
    · exact Real.le_sqrt (by positivity) (by positivity) |>.mpr
        (hu.trans (mul_le_of_le_one_left (by positivity) hd))
  have hcard : ((Ioc i j).card : ℝ) ≤ √x := by
    by_cases hij : i < j
    · rw [Nat.card_Ioc]
      exact le_trans (Nat.cast_le.mpr (Nat.sub_le j i)) (hw j (mem_Ioc.mpr ⟨hij, le_rfl⟩)).2
    · rw [Ioc_eq_empty hij, card_empty, Nat.cast_zero]
      exact Real.sqrt_nonneg _
  have hb : δ / 2 * (((Ioc i j).card:ℝ) + √x / D 1 x) ≤ δ * √x := by
    have ht := div_le_self (Real.sqrt_nonneg (x:ℝ)) hD
    nlinarith
  unfold Fine
  apply le_trans _ hb
  apply hacc i j (√x) (Real.log x / 2) (Or.inl ⟨rfl, rfl⟩)
  intro k hk
  obtain ⟨hl, hu⟩ := hw k hk
  exact ⟨hl, by linarith [Real.sqrt_nonneg (x:ℝ)]⟩

end ConeM
