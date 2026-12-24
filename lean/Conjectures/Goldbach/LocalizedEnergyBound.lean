import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
A finite threshold-localization inequality for compensated positive parts.
Only the selected exceptional set pays the quadratic energy cost.
-/
namespace MobiusRound14LocalizedEnergy

open scoped BigOperators

theorem compensated_positive_sum_le_localized_energy
    {ι : Type*} [DecidableEq ι] (F B : Finset ι) (eps compensation weight : ι → ℝ) (delta : ℝ)
    (hBsub : B ⊆ F)
    (hbad : ∀ i, i ∈ B → delta < eps i - compensation i)
    (hgood : ∀ i, i ∈ F → i ∉ B → eps i - compensation i ≤ delta)
    (hw : ∀ i, i ∈ F → 0 < weight i)
    (hc : ∀ i, i ∈ F → 0 ≤ compensation i)
    (hd : 0 ≤ delta) :
    (∑ i ∈ F, max (eps i - compensation i) 0) ≤
      delta * ((F.filter (fun i => i ∉ B)).card : ℝ) +
        Real.sqrt
          ((∑ i ∈ B, 1 / weight i) *
            (∑ i ∈ B, weight i * (max (eps i) 0) ^ 2)) := by
  classical
  let G : Finset ι := F.filter (fun i => i ∉ B)
  have hdisj : Disjoint B G := by
    apply Finset.disjoint_left.mpr
    intro i hiB hiG
    exact (Finset.mem_filter.mp hiG).2 hiB
  have hunion : B ∪ G = F := by
    ext i
    constructor
    · intro hi
      rcases Finset.mem_union.mp hi with hiB | hiG
      · exact hBsub hiB
      · exact (Finset.mem_filter.mp hiG).1
    · intro hiF
      by_cases hiB : i ∈ B
      · exact Finset.mem_union.mpr (Or.inl hiB)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hiF, hiB⟩))
  have hbad_eps_pos : ∀ i, i ∈ B → 0 < eps i := by
    intro i hi
    have hdelta := hbad i hi
    have hcomp := hc i (hBsub hi)
    linarith
  have hbad_pointwise : ∀ i, i ∈ B →
      max (eps i - compensation i) 0 ≤ eps i := by
    intro i hi
    have hcomp : 0 ≤ compensation i := hc i (hBsub hi)
    have heps := hbad_eps_pos i hi
    apply max_le
    · exact sub_le_self _ hcomp
    · exact le_of_lt heps
  have hbad_cauchy :
      (∑ i ∈ B, eps i) ^ 2 ≤
        (∑ i ∈ B, 1 / weight i) *
          (∑ i ∈ B, weight i * (max (eps i) 0) ^ 2) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul B
      (fun i hi => le_of_lt (one_div_pos.mpr (hw i (hBsub hi))))
      (fun i hi => mul_nonneg (le_of_lt (hw i (hBsub hi))) (sq_nonneg _))
    intro i hi
    have hwi : weight i ≠ 0 := ne_of_gt (hw i (hBsub hi))
    have heps : max (eps i) 0 = eps i := max_eq_left (le_of_lt (hbad_eps_pos i hi))
    rw [heps]
    field_simp [hwi]
    exact le_rfl
  have hHnonneg : 0 ≤ ∑ i ∈ B, 1 / weight i := by
    apply Finset.sum_nonneg
    intro i hi
    exact le_of_lt (one_div_pos.mpr (hw i (hBsub hi)))
  have hWnonneg : 0 ≤ ∑ i ∈ B, weight i * (max (eps i) 0) ^ 2 := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (le_of_lt (hw i (hBsub hi))) (sq_nonneg _)
  have hprod : 0 ≤
      (∑ i ∈ B, 1 / weight i) *
        (∑ i ∈ B, weight i * (max (eps i) 0) ^ 2) :=
    mul_nonneg hHnonneg hWnonneg
  have hsqrt_sq :
      (Real.sqrt ((∑ i ∈ B, 1 / weight i) *
        (∑ i ∈ B, weight i * (max (eps i) 0) ^ 2))) ^ 2 =
        (∑ i ∈ B, 1 / weight i) *
          (∑ i ∈ B, weight i * (max (eps i) 0) ^ 2) := by
    exact Real.sq_sqrt hprod
  have hbad_sum_nonneg : 0 ≤ ∑ i ∈ B, eps i :=
    Finset.sum_nonneg fun i hi => le_of_lt (hbad_eps_pos i hi)
  have hbad_sum_root :
      (∑ i ∈ B, eps i) ≤
        Real.sqrt ((∑ i ∈ B, 1 / weight i) *
          (∑ i ∈ B, weight i * (max (eps i) 0) ^ 2)) := by
    have hroot_nonneg : 0 ≤ Real.sqrt ((∑ i ∈ B, 1 / weight i) *
          (∑ i ∈ B, weight i * (max (eps i) 0) ^ 2)) := Real.sqrt_nonneg _
    nlinarith [hbad_cauchy, hsqrt_sq]
  have hbad_sum :
      (∑ i ∈ B, max (eps i - compensation i) 0) ≤
        Real.sqrt ((∑ i ∈ B, 1 / weight i) *
          (∑ i ∈ B, weight i * (max (eps i) 0) ^ 2)) := by
    calc
      (∑ i ∈ B, max (eps i - compensation i) 0) ≤ ∑ i ∈ B, eps i :=
        Finset.sum_le_sum fun i hi => hbad_pointwise i hi
      _ ≤ _ := hbad_sum_root
  have hgood_pointwise : ∀ i, i ∈ G → max (eps i - compensation i) 0 ≤ delta := by
    intro i hi
    have hiF : i ∈ F := (Finset.mem_filter.mp hi).1
    have hiB : i ∉ B := (Finset.mem_filter.mp hi).2
    apply max_le
    · exact le_of_not_gt (not_lt_of_ge (hgood i hiF hiB))
    · exact hd
  have hgood_sum :
      (∑ i ∈ G, max (eps i - compensation i) 0) ≤
        delta * (G.card : ℝ) := by
    calc
      (∑ i ∈ G, max (eps i - compensation i) 0) ≤ ∑ _i ∈ G, delta :=
        Finset.sum_le_sum fun i hi => hgood_pointwise i hi
      _ = delta * (G.card : ℝ) := by simp [mul_comm]
  have hsplit :
      (∑ i ∈ F, max (eps i - compensation i) 0) =
        (∑ i ∈ B, max (eps i - compensation i) 0) +
          ∑ i ∈ G, max (eps i - compensation i) 0 := by
    rw [← hunion, Finset.sum_union hdisj]
  have hfinal := add_le_add hbad_sum hgood_sum
  rw [hsplit]
  simpa [G, add_comm] using hfinal



theorem compensated_positive_sum_le_bad_energy
    {ι : Type*} [DecidableEq ι] (F : Finset ι) (eps compensation weight : ι → ℝ)
    (hw : ∀ i, i ∈ F → 0 < weight i)
    (hc : ∀ i, i ∈ F → 0 ≤ compensation i) :
    let B := F.filter (fun i => compensation i < eps i)
    (∑ i ∈ F, max (eps i - compensation i) 0) ≤
      Real.sqrt ((∑ i ∈ B, 1 / weight i) *
        (∑ i ∈ B, weight i * (max (eps i) 0) ^ 2)) := by
  classical
  dsimp only
  have h := compensated_positive_sum_le_localized_energy
    F (F.filter (fun i => compensation i < eps i)) eps compensation weight 0
    (Finset.filter_subset _ _) (by
      intro i hi
      exact sub_pos.mpr (Finset.mem_filter.mp hi).2) (by
      intro i hi hn
      have hle : eps i ≤ compensation i := by
        apply le_of_not_gt
        intro hgt
        exact hn (Finset.mem_filter.mpr ⟨hi, hgt⟩)
      exact sub_nonpos.mpr hle)
    hw hc (le_refl 0)
  simpa using h


end MobiusRound14LocalizedEnergy

theorem Conjectures.Goldbach.LocalizedEnergyBound :
    (∀ {ι : Type*} [DecidableEq ι] (F B : Finset ι) (eps compensation weight : ι → ℝ) (delta : ℝ), B ⊆ F → (∀ i, i ∈ B → delta < eps i - compensation i) → (∀ i, i ∈ F → i ∉ B → eps i - compensation i ≤ delta) → (∀ i, i ∈ F → 0 < weight i) → (∀ i, i ∈ F → 0 ≤ compensation i) → 0 ≤ delta → (∑ i ∈ F, max (eps i - compensation i) 0) ≤ delta * ((F.filter (fun i => i ∉ B)).card : ℝ) + Real.sqrt ((∑ i ∈ B, 1 / weight i) * (∑ i ∈ B, weight i * (max (eps i) 0) ^ 2))) := by
  intro ι hdec F B eps compensation weight delta hBsub hbad hgood hw hc hd
  exact MobiusRound14LocalizedEnergy.compensated_positive_sum_le_localized_energy F B eps compensation weight delta hBsub hbad hgood hw hc hd
