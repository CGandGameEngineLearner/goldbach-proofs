import Conjectures.TriangleLogSaving.Dc04.Defs

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace DR

open scoped Topology

variable {K : ℕ} {s : Finset ℕ}
theorem of_mod (hs : s ∈ mods K) {p : ℕ} (hp : p ∈ s) : p.Prime := by
  exact (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hs).1) hp)).2

theorem prodP_pos (hs : s ∈ mods K) : 0 < prodP s := by
  exact prod_pos fun _ hp => (of_mod hs hp).pos

theorem prodP_le (hs : s ∈ mods K) : prodP s ≤ K := (mem_filter.mp hs).2

theorem prodP_factors (hs : s ∈ mods K) : (prodP s).primeFactors = s :=
  Nat.primeFactors_prod fun _ hp => of_mod hs hp

theorem mods_card (K : ℕ) : (mods K).card ≤ K := by
  have h : (mods K).card ≤ (Icc 1 K).card := by
    apply card_le_card_of_injOn prodP
    · intro t ht
      exact mem_Icc.mpr ⟨prodP_pos ht, prodP_le ht⟩
    · intro t ht u hu h
      exact (prodP_factors ht).symm.trans ((congrArg Nat.primeFactors h).trans (prodP_factors hu))
  simpa using h

theorem rho_bound {p : ℕ} (hp : p.Prime) (n : ℕ) : |rho p n| ≤ 1 := by
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold rho
  split
  · norm_num
  · rw [abs_of_pos (by exact one_div_pos.mpr (by linarith))]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)

theorem term_bound (hs : s ∈ mods K) (n : ℕ) : |term s n| ≤ 1 := by
  rw [term, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun p hp => rho_bound (of_mod hs hp) n

theorem term_congr (_hs : s ∈ mods K) {m n : ℕ} (h : m ≡ n [MOD prodP s]) : term s m = term s n := by
  refine prod_congr rfl fun p hp => ?_
  have h' := h.of_dvd (show p ∣ prodP s from dvd_prod_of_mem _ hp)
  have hd : p ∣ m ↔ p ∣ n := by rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, h']
  simp only [rho, hd]

theorem shift_bound (hs : s ∈ mods K) (n : ℕ) : |shift s n| ≤ 1 := by
  rw [shift, abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
  have hh : (2:ℝ) ≤ p := by exact_mod_cast (of_mod hs hp).two_le
  rw [sig, abs_div, abs_neg, abs_of_pos (by linarith : 0 < (p:ℝ)-1)]
  exact (div_le_iff₀ (by linarith)).mpr (by linarith [rho_bound (of_mod hs hp) n])
end DR
