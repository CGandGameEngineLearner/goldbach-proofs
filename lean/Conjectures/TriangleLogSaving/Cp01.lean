import Mathlib
import Conjectures.TriangleLogSaving.Cp01.KAsymptotics

open Filter Topology
open Conjectures.TriangleLogSaving.Cp01

theorem Conjectures.TriangleLogSaving.Cp01 : (open scoped Classical in
let I := fun n : ℕ => (Finset.range n).filter fun x => n ≤ 4*x ∧ 2*x < n
let P := fun x : ℕ => x.primeFactors.filter fun p => p^2 ≤ x
let cost := fun (n x : ℕ) =>
  if ¬ x.Prime ∧ n < x.minFac^5 then
    let k := ∑ p ∈ P x, ∑ q ∈ P x,
      if p < q ∧ (p*q)^2 ≤ x then (1 : ℕ)
      else if p ≤ q ∧ p*q ∣ x ∧ x < (p*q)^2 ∧ (p*q)^3 < x^2 then 2 else 0
    3*(P x).card - (3+k)
  else (0 : ℕ)
let T := fun n : ℕ => ((I n).filter fun x =>
  ¬ x.Prime ∧ n < x.minFac^3 ∧ x.minFac^5 ≤ n^2).card
let U := fun n : ℕ => ((I n).filter fun x =>
  ¬ x.Prime ∧ n < x.minFac^3 ∧ n^2 < x.minFac^5).card
let K := fun n : ℕ => ∑ x ∈ I n, cost n x
∃ a : ℕ, 1024 ≤ a ∧ ∀ n : ℕ, a ≤ n → Even n →
0 < (K n) ∧ 2008*(K n) + 9000*(U n) < 21000*(T n) ∧ 21000*(T n) < 2009*(K n) + 9000*(U n)) := by
  classical
  dsimp only
  have h1 : Tendsto (fun n : ℕ =>
      (21000 * (cpT n : ℝ) - (2008 * (cpK n : ℝ) + 9000 * (cpU n : ℝ))) /
        ((n : ℝ) / (4 * Real.log (n : ℝ))))
      atTop (nhds (21000 * Real.log (4 / 3) - (2008 * K_const + 9000 * Real.log (3 / 2)))) := by
    have h := (cpT_tendsto.const_mul 21000).sub ((cpK_tendsto.const_mul 2008).add (cpU_tendsto.const_mul 9000))
    refine h.congr fun n => ?_
    ring
  have h2 : Tendsto (fun n : ℕ =>
      ((2009 * (cpK n : ℝ) + 9000 * (cpU n : ℝ)) - 21000 * (cpT n : ℝ)) /
        ((n : ℝ) / (4 * Real.log (n : ℝ))))
      atTop (nhds ((2009 * K_const + 9000 * Real.log (3 / 2)) - 21000 * Real.log (4 / 3))) := by
    have h := ((cpK_tendsto.const_mul 2009).add (cpU_tendsto.const_mul 9000)).sub (cpT_tendsto.const_mul 21000)
    refine h.congr fun n => ?_
    ring
  have hevK : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (cpK n : ℝ) / ((n : ℝ) / (4 * Real.log (n : ℝ))) :=
    cpK_tendsto.eventually (lt_mem_nhds K_const_pos)
  have hev1 : ∀ᶠ n : ℕ in atTop,
      (0 : ℝ) < (21000 * (cpT n : ℝ) - (2008 * (cpK n : ℝ) + 9000 * (cpU n : ℝ))) /
        ((n : ℝ) / (4 * Real.log (n : ℝ))) :=
    h1.eventually (lt_mem_nhds (sub_pos.mpr cp01_lower_gap))
  have hev2 : ∀ᶠ n : ℕ in atTop,
      (0 : ℝ) < ((2009 * (cpK n : ℝ) + 9000 * (cpU n : ℝ)) - 21000 * (cpT n : ℝ)) /
        ((n : ℝ) / (4 * Real.log (n : ℝ))) :=
    h2.eventually (lt_mem_nhds (sub_pos.mpr cp01_upper_gap))
  have hall := (eventually_ge_atTop 1024).and (hevK.and (hev1.and hev2))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨a, ha⟩ := hall
  refine ⟨max 1024 a, le_max_left _ _, fun n hn _ => ?_⟩
  obtain ⟨hn1024, hKn, h1n, h2n⟩ := ha n (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hscale_pos : 0 < (n : ℝ) / (4 * Real.log (n : ℝ)) := by positivity
  have hK_pos : (0 : ℝ) < (cpK n : ℝ) := (div_pos_iff_of_pos_right hscale_pos).mp hKn
  have h1_pos : (0 : ℝ) < 21000 * (cpT n : ℝ) - (2008 * (cpK n : ℝ) + 9000 * (cpU n : ℝ)) :=
    (div_pos_iff_of_pos_right hscale_pos).mp h1n
  have h2_pos : (0 : ℝ) < (2009 * (cpK n : ℝ) + 9000 * (cpU n : ℝ)) - 21000 * (cpT n : ℝ) :=
    (div_pos_iff_of_pos_right hscale_pos).mp h2n
  have hK_nat : 0 < cpK n := by exact_mod_cast hK_pos
  have h1_nat : 2008 * cpK n + 9000 * cpU n < 21000 * cpT n := by
    have : ((2008 * cpK n + 9000 * cpU n : ℕ) : ℝ) < ((21000 * cpT n : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have h2_nat : 21000 * cpT n < 2009 * cpK n + 9000 * cpU n := by
    have : ((21000 * cpT n : ℕ) : ℝ) < ((2009 * cpK n + 9000 * cpU n : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  exact ⟨hK_nat, h1_nat, h2_nat⟩
