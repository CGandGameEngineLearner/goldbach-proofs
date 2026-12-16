module

public import EHP.RealRootCountStability
public import Mathlib.Analysis.Polynomial.CauchyBound

@[expose] public section

noncomputable section

open Polynomial Filter Set
open scoped Topology NNReal

namespace EHP

theorem real_root_bound_of_coefficient_bounds (p : ℝ[X]) (d : ℕ)
    (hd : p.natDegree ≤ d) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (htop : c ≤ |p.coeff d|) (hcoeff : ∀ j < d, |p.coeff j| ≤ C)
    (x : ℝ) (hx : p.eval x = 0) : |x| ≤ C / c + 1 := by
  have ht : p.coeff d ≠ 0 := abs_pos.mp (lt_of_lt_of_le hc htop)
  have he : p.natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero hd ht
  have hp : p ≠ 0 := by intro hz; exact ht (by simp [hz])
  have hs : (Finset.range p.natDegree).sup (fun j => ‖p.coeff j‖₊) ≤
      (⟨C, hC⟩ : ℝ≥0) := by
    apply Finset.sup_le
    intro j hj
    exact hcoeff j (by simpa [he] using hj)
  have hl : c ≤ ‖p.leadingCoeff‖ := by simpa [leadingCoeff, he, Real.norm_eq_abs] using htop
  have hb : (p.cauchyBound : ℝ) ≤ C / c + 1 := by
    simp only [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one,
      coe_nnNorm]
    gcongr
    · exact_mod_cast hs
  exact (show |x| < (p.cauchyBound : ℝ) from
    Polynomial.IsRoot.norm_lt_cauchyBound hp hx).le.trans hb

/-- At a polynomial of fixed degree whose real zeros are simple, the number
of distinct real zeros cannot increase under a small coefficient perturbation.
No simplicity assumption is imposed on the nonreal zeros. -/
theorem eventually_real_root_count_le_nhds {E : Type*} [TopologicalSpace E]
    (x₀ : E) [(𝓝 x₀).IsCountablyGenerated] (P : E → ℝ[X]) (d : ℕ)
    (hd : ∀ x, (P x).natDegree ≤ d)
    (hc : ∀ j, ContinuousAt (fun x => (P x).coeff j) x₀)
    (htop : (P x₀).coeff d ≠ 0)
    (hsimple : ∀ y, (P x₀).eval y = 0 → (P x₀).derivative.eval y ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, (P x).roots.toFinset.card ≤ (P x₀).roots.toFinset.card := by
  classical
  let C : ℝ := (∑ j ∈ Finset.range (d + 1), |(P x₀).coeff j|) + 1
  let c : ℝ := |(P x₀).coeff d| / 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcpos : 0 < c := half_pos (abs_pos.mpr htop)
  have htopbound : ∀ᶠ x in 𝓝 x₀, c ≤ |(P x).coeff d| := by
    have h := (hc d).abs.eventually (lt_mem_nhds (show c < |(P x₀).coeff d| by
      dsimp [c]; exact half_lt_self (abs_pos.mpr htop)))
    exact h.mono (fun x hx => hx.le)
  have hcoefficient : ∀ᶠ x in 𝓝 x₀, ∀ j < d, |(P x).coeff j| ≤ C := by
    have hsingle (j : ℕ) (hj : j ∈ Finset.range (d + 1)) :
        ∀ᶠ x in 𝓝 x₀, |(P x).coeff j| ≤ C := by
      have hsum : |(P x₀).coeff j| ≤ ∑ i ∈ Finset.range (d + 1), |(P x₀).coeff i| :=
        Finset.single_le_sum (f := fun i => |(P x₀).coeff i|) (fun i _ => abs_nonneg _) hj
      have hless : |(P x₀).coeff j| < C := by dsimp [C]; linarith
      exact ((hc j).abs.eventually (gt_mem_nhds hless)).mono (fun x hx => hx.le)
    have hall := (Filter.eventually_all_finite (Finset.finite_toSet (Finset.range (d + 1)))).mpr hsingle
    filter_upwards [hall] with x hx j hj
    exact hx j (by simp; omega)
  by_contra hnot
  have hfreq : ∃ᶠ x in 𝓝 x₀, ¬ (P x).roots.toFinset.card ≤ (P x₀).roots.toFinset.card :=
    Filter.not_eventually.mp hnot
  have hgoodbad := hfreq.and_eventually (htopbound.and hcoefficient)
  obtain ⟨s, hs, hsb⟩ := exists_seq_forall_of_frequently hgoodbad
  have hzero : P x₀ ≠ 0 := by intro hz; exact htop (by simp [hz])
  have he := eventually_real_root_count_le (fun k => P (s k)) (P x₀) d
    (fun k => hd _) (hd _) hzero (fun j => (hc j).tendsto.comp hs)
    (C / c + 1) (by positivity)
    (fun k y hy => real_root_bound_of_coefficient_bounds (P (s k)) d (hd _) C c hC
      hcpos (hsb k).2.1 (hsb k).2.2 y hy) hsimple
  obtain ⟨k, hk⟩ := he.exists
  exact (hsb k).1 hk

end EHP
