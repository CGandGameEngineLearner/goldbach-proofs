import Conjectures.TriangleLogSaving.Gv03.Sieve
import Conjectures.TriangleLogSaving.Gv03.Mean
import Conjectures.TriangleLogSaving.Gv03.Geom
import Conjectures.TriangleLogSaving.Gv03.Cells
import Conjectures.TriangleLogSaving.Gv03.Bin

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace CellP

theorem model (k : ℕ) (ε : ℝ) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∃ d : ℝ, d * (↑(freq n+1:ℕ)) ≤ ε * (seg n).card ∧
    ∀ a ∈ range (freq n + 1), ∀ Q : ℕ, freq n ≤ Q → Q ≤ freq n + 1 →
    |(∑ z ∈ Ico (edge n (a+1)) (edge n a), tw z * ((hits n a Q z).card.choose k : ℝ)) -
      (block n a).card * expo (rate n) k| ≤ d + ε * (block n a).card := by
  filter_upwards [geom, sieve k, tauTop.eventually (mean k ε he),
    tauTop.eventually (eventually_ge_atTop (5/ε))] with n hg hs hm hε
  obtain ⟨hn,ht,hy,hc,hh,hp,hl,hv,hf,hg⟩ := hg
  obtain ⟨E,hE,hsize,hap⟩ := hs hn ht
  have ht0 : 0 < tau n := by linarith
  have hq : (↑(freq n+1:ℕ):ℝ) ≤ 12 * tau n := by push_cast; linarith
  refine ⟨E * (12 * tau n)^k, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ ht0
    calc
      _ ≤ E * (12 * tau n)^k * (12 * tau n) * tau n := by gcongr
      _ ≤ (n:ℝ) := hsize
      _ ≤ 5 * ((seg n).card:ℝ) := by exact_mod_cast hl
      _ ≤ _ := by
        rw [mul_right_comm, mul_comm ε]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hε) (by positivity)
  intro a ha Q hQl hQu
  have ha' : (a:ℝ) ≤ freq n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp ha)
  have hQt : |(Q:ℝ) - extent n| ≤ 1 := by
    have hQ' : (Q:ℝ) ≤ (freq n:ℝ) + 1 := by exact_mod_cast hQu
    have hQ'' : (freq n:ℝ) ≤ (Q:ℝ) := by exact_mod_cast hQl
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmain := hm Q a _ (extent n) hc (mass n ht) (by unfold extent; positivity)
    hv hQt (ha'.trans hf)
  obtain ⟨h1,h2,h3,h4⟩ := spanEdge n a hn hh
  have hcount : ((choices Q a k).card:ℝ) ≤ (12 * tau n)^k := by
    unfold choices
    rw [card_powersetCard]
    have hqc : ((range Q).erase a).card ≤ freq n+1 :=
      (card_le_card (erase_subset _ _)).trans ((card_range _).le.trans hQu)
    apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg _) hq k)
    exact_mod_cast (Nat.choose_le_pow _ k).trans (Nat.pow_le_pow_left hqc k)
  rw [bin]
  refine (abs_sub_le _ ((block n a).card *
    ∑ S ∈ choices Q a k, mulP (oddP (boundP n)) a S) _).trans (add_le_add ?_ ?_)
  · rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans (b := ∑ _S ∈ choices Q a k, E)
    · refine sum_le_sum fun S hS => ?_
      rw [← h4]
      exact hap _ _ _ _ S hp h1 h3 (by omega) (mem_powersetCard.mp hS).2
    · rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hcount hE
  · rw [← mul_sub, abs_mul, Nat.abs_cast, mul_comm ε]
    exact mul_le_mul_of_nonneg_left hmain (by positivity)

end CellP
