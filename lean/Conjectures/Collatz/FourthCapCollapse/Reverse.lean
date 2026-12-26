import Conjectures.Collatz.FourthCapCollapse.Exchange
import Conjectures.Collatz.FourthCapCollapse.Leading
import Conjectures.Collatz.FourthCapCollapse.Ratio

open Finset
open scoped Classical
open Esythium.ScaleProfilePrimitives Esythium.ScaleProfileResearch
namespace CapCollapse

theorem reverse_bound
    (h : ∃ c : ℝ, 0 < c ∧ ∀ r N : ℕ, 1 ≤ r → ∃ n : ℕ, N ≤ n ∧
      c * ((sel r n).card : ℝ)^2 ≤ (E n (sel r n) : ℝ)) : Bounded := by
  by_contra hb
  obtain ⟨c,hc,hh⟩ := h
  obtain ⟨t,ht⟩ := exists_nat_gt (3/c)
  have htc : 3 < (t : ℝ) * c := (div_lt_iff₀ hc).mp ht
  obtain ⟨d₀,hlarge⟩ := ratios (2*t)
  obtain ⟨r,hr,hd'⟩ := layers_unbounded hb (d₀+1)
  have hd : 0 < D r := by omega
  obtain ⟨N,hbin⟩ := hlarge (D r) (by omega)
  let b := (D r).factorial*t*q (D r)*D r*2^(D r-1)
  obtain ⟨n,hn,hlo⟩ := hh r (max N (max (4*D r) b)) hr
  obtain ⟨hn,hh'⟩ := max_le_iff.mp hn
  obtain ⟨hn',hs⟩ := max_le_iff.mp hh'
  have hpos : (0 : ℝ) < (sel r n).card := by exact_mod_cast selected_pos r n hd hn'
  have hub := scarce r n t (lower_small r t n hd hn' hs)
    (fun i hi => leading_small r n t i hd hi (hbin n hn i hi))
  have hu : (t : ℝ) * E n (sel r n) ≤ 3 * ((sel r n).card : ℝ)^2 := by exact_mod_cast hub
  have hlt : 3 * ((sel r n).card : ℝ)^2 < (t : ℝ) * E n (sel r n) := by
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right htc (pow_pos hpos 2)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _)
  exact hlt.not_ge hu

end CapCollapse
