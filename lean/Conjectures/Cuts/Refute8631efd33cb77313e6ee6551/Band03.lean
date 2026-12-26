import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band01
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section JointBernoulli. -/
section
open scoped BigOperators Classical

namespace FiveCycle.JointBernoulli

variable {ι G : Type*} [CommGroup G]

set_option maxHeartbeats 1500000 in
noncomputable def bernoulliWeight (S : Finset ι) (p : ι → ℝ) (J : Finset ι) : ℝ :=
  (∏ i ∈ J, p i) * (∏ i ∈ S \ J, (1 - p i))

set_option maxHeartbeats 1500000 in
noncomputable def bernoulliCoefficient (S : Finset ι) (p : ι → ℝ) (b : ι → G)
    (χ : AddChar (Additive G) ℂ) : ℂ :=
  ∏ i ∈ S, (1 - (p i : ℂ) + (p i : ℂ) * χ (Additive.ofMul (b i)))

set_option maxHeartbeats 1500000 in
noncomputable def bernoulliEnergy (S : Finset ι) (p : ι → ℝ) (b : ι → G)
    (χ : AddChar (Additive G) ℂ) : ℝ :=
  ∑ i ∈ S, p i * (1 - p i) * ‖1 - χ (Additive.ofMul (b i))‖ ^ 2

set_option maxHeartbeats 1500000 in
private theorem norm_bernoulli_factor_le (p : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1 - (p : ℂ) + (p : ℂ) * z‖ ≤ Real.exp (-(p * (1 - p) * ‖1 - z‖ ^ 2) / 2) := by
  have hzSq : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  have hDist : ‖1 - z‖ ^ 2 = (1 - z.re) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have hMod : ‖1 - (p : ℂ) + (p : ℂ) * z‖ ^ 2 =
      (1 - p + p * z.re) ^ 2 + (p * z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im]
    ring
  have hSq : ‖1 - (p : ℂ) + (p : ℂ) * z‖ ^ 2 = 1 - p * (1 - p) * ‖1 - z‖ ^ 2 := by
    rw [hDist, hMod]
    linear_combination p * hzSq
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [hSq, pow_two (Real.exp _), ← Real.exp_add, show
    -(p * (1 - p) * ‖1 - z‖ ^ 2) / 2 + -(p * (1 - p) * ‖1 - z‖ ^ 2) / 2 =
      -(p * (1 - p) * ‖1 - z‖ ^ 2) by ring]
  linarith only [Real.add_one_le_exp (-(p * (1 - p) * ‖1 - z‖ ^ 2))]

set_option maxHeartbeats 1500000 in
theorem norm_bernoulli_coefficient_le [Finite G] (S : Finset ι) (p : ι → ℝ) (b : ι → G)
    (χ : AddChar (Additive G) ℂ) :
    ‖bernoulliCoefficient S p b χ‖ ≤ Real.exp (-(bernoulliEnergy S p b χ) / 2) := by
  rw [bernoulliCoefficient, norm_prod]
  calc
    _ ≤ ∏ i ∈ S, Real.exp (-(p i * (1 - p i) * ‖1 - χ (Additive.ofMul (b i))‖ ^ 2) / 2) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
        norm_bernoulli_factor_le (p i) _ (χ.norm_apply _))
    _ = _ := by rw [← Real.exp_sum, bernoulliEnergy, ← Finset.sum_div, ← Finset.sum_neg_distrib]

set_option maxHeartbeats 1500000 in
private theorem character_prod (χ : AddChar (Additive G) ℂ) (b : ι → G) (J : Finset ι) :
    χ (Additive.ofMul (∏ i ∈ J, b i)) = ∏ i ∈ J, χ (Additive.ofMul (b i)) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    change χ (Additive.ofMul (b i) + Additive.ofMul (∏ r ∈ J, b r)) = _
    rw [AddChar.map_add_eq_mul, ih]

set_option maxHeartbeats 1500000 in
theorem bernoulli_coefficient_eq_subset_sum (S : Finset ι) (p : ι → ℝ) (b : ι → G)
    (χ : AddChar (Additive G) ℂ) :
    bernoulliCoefficient S p b χ =
      ∑ J ∈ S.powerset, (bernoulliWeight S p J : ℂ) *
        χ (Additive.ofMul (∏ i ∈ J, b i)) := by
  calc
    _ = ∏ i ∈ S, ((p i : ℂ) * χ (Additive.ofMul (b i)) + (1 - (p i : ℂ))) :=
      Finset.prod_congr rfl (fun _ _ => add_comm _ _)
    _ = ∑ J ∈ S.powerset, (∏ i ∈ J, (p i : ℂ) * χ (Additive.ofMul (b i))) *
        (∏ i ∈ S \ J, (1 - (p i : ℂ))) := Finset.prod_add _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro J _
      have hA : (∏ i ∈ J, (p i : ℂ)) = ((∏ i ∈ J, p i : ℝ) : ℂ) :=
        (map_prod Complex.ofRealHom p J).symm
      have hB : (∏ i ∈ S \ J, (1 - (p i : ℂ))) = ((∏ i ∈ S \ J, (1 - p i) : ℝ) : ℂ) := by
        have hh := (map_prod Complex.ofRealHom (fun i => 1 - p i) (S \ J)).symm
        change (∏ i ∈ S \ J, ((1 - p i : ℝ) : ℂ)) = ((∏ i ∈ S \ J, (1 - p i) : ℝ) : ℂ) at hh
        simpa only [Complex.ofReal_sub, Complex.ofReal_one] using hh
      rw [Finset.prod_mul_distrib, hA, hB, ← character_prod, mul_right_comm, ← Complex.ofReal_mul]
      rfl

variable [Fintype G]

set_option maxHeartbeats 1500000 in
theorem bernoulli_target_fourier_eq_weight (S : Finset ι) (p : ι → ℝ) (b : ι → G)
    (target : G) :
    (∑ χ : AddChar (Additive G) ℂ, χ (Additive.ofMul target⁻¹) * bernoulliCoefficient S p b χ) =
      (Fintype.card G : ℂ) * ∑ J ∈ S.powerset.filter (fun J => (∏ i ∈ J, b i) = target),
        (bernoulliWeight S p J : ℂ) := by
  let f (χ : AddChar (Additive G) ℂ) (J : Finset ι) :=
    χ (Additive.ofMul (target⁻¹ * ∏ i ∈ J, b i))
  have hExpand (χ : AddChar (Additive G) ℂ) :
      χ (Additive.ofMul target⁻¹) * bernoulliCoefficient S p b χ =
        ∑ J ∈ S.powerset, (bernoulliWeight S p J : ℂ) * f χ J := by
    rw [bernoulli_coefficient_eq_subset_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro J _
    change χ (Additive.ofMul target⁻¹) * ((bernoulliWeight S p J : ℂ) *
      χ (Additive.ofMul (∏ i ∈ J, b i))) =
        (bernoulliWeight S p J : ℂ) *
          χ (Additive.ofMul target⁻¹ + Additive.ofMul (∏ i ∈ J, b i))
    rw [AddChar.map_add_eq_mul, mul_left_comm]
  have hHit (J : Finset ι) :
      Additive.ofMul (target⁻¹ * ∏ i ∈ J, b i) = 0 ↔ (∏ i ∈ J, b i) = target := by
    change target⁻¹ * (∏ i ∈ J, b i) = 1 ↔ (∏ i ∈ J, b i) = target
    rw [inv_mul_eq_one, eq_comm]
  simp_rw [hExpand]
  rw [Finset.sum_comm]
  calc
    (∑ J ∈ S.powerset, ∑ χ : AddChar (Additive G) ℂ, (bernoulliWeight S p J : ℂ) * f χ J) =
        ∑ J ∈ S.powerset, if (∏ i ∈ J, b i) = target then
          (Fintype.card G : ℂ) * (bernoulliWeight S p J : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro J _
      rw [← Finset.mul_sum]
      simp only [f, AddChar.sum_apply_eq_ite, hHit,
        Fintype.card_congr (Additive.ofMul : G ≃ Additive G).symm]
      split_ifs
      · exact mul_comm _ _
      · exact mul_zero _
    _ = _ := by rw [← Finset.sum_filter, ← Finset.mul_sum]

set_option maxHeartbeats 1500000 in
theorem exists_low_energy_character_of_missing_nonempty_target
    (S : Finset ι) (p : ι → ℝ) (b : ι → G) (target : G)
    (Low : Finset (AddChar (Additive G) ℂ)) (E : ℝ)
    (hProb : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1)
    (hMissing : ¬ ∃ J : Finset ι, J ⊆ S ∧ J.Nonempty ∧ (∏ i ∈ J, b i) = target)
    (hPartial : (Fintype.card G : ℝ) * ((∏ i ∈ S, (1 - p i)) + Real.exp (-E / 2)) <
      ‖∑ χ ∈ Low, χ (Additive.ofMul target⁻¹) * bernoulliCoefficient S p b χ‖) :
    ∃ χ : AddChar (Additive G) ℂ, χ ∉ Low ∧ bernoulliEnergy S p b χ < E := by
  let m : ℝ := Fintype.card G
  let w : ℝ := ∏ i ∈ S, (1 - p i)
  let A := S.powerset.filter (fun J => (∏ i ∈ J, b i) = target)
  let f (χ : AddChar (Additive G) ℂ) :=
    χ (Additive.ofMul target⁻¹) * bernoulliCoefficient S p b χ
  have hA : A ⊆ {∅} := by
    intro J hj
    obtain ⟨hSub, hh⟩ := Finset.mem_filter.mp hj
    by_contra hBad
    have hNe := Finset.nonempty_iff_ne_empty.mpr (fun h => hBad (Finset.mem_singleton.mpr h))
    exact hMissing ⟨J, Finset.mem_powerset.mp hSub, hNe, hh⟩
  have hw : 0 ≤ w := Finset.prod_nonneg (fun i hi => sub_nonneg.mpr (hProb i hi).2)
  have hFull : ‖∑ χ, f χ‖ ≤ m * w := calc
    _ = m * ‖∑ J ∈ A, (bernoulliWeight S p J : ℂ)‖ := by
      rw [show (∑ χ, f χ) = (Fintype.card G : ℂ) * ∑ J ∈ A, (bernoulliWeight S p J : ℂ) from
        bernoulli_target_fourier_eq_weight S p b target, norm_mul, Complex.norm_natCast]
    _ ≤ m * ∑ J ∈ A, ‖(bernoulliWeight S p J : ℂ)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ m * ∑ J ∈ ({∅} : Finset (Finset ι)), ‖(bernoulliWeight S p J : ℂ)‖ :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => norm_nonneg _)) (by positivity)
    _ = _ := by
      rw [Finset.sum_singleton, show bernoulliWeight S p ∅ = w by simp [bernoulliWeight, w],
        Complex.norm_real, Real.norm_of_nonneg hw]
  by_contra hNone
  push Not at hNone
  have hTerm (χ : AddChar (Additive G) ℂ) (hχ : χ ∈ Lowᶜ) : ‖f χ‖ ≤ Real.exp (-E / 2) := by
    have he := hNone χ (Finset.mem_compl.mp hχ)
    have hExp : Real.exp (-(bernoulliEnergy S p b χ) / 2) ≤ Real.exp (-E / 2) :=
      Real.exp_le_exp.mpr (by linarith only [he])
    unfold f
    rw [norm_mul, χ.norm_apply, one_mul]
    exact (norm_bernoulli_coefficient_le S p b χ).trans hExp
  have hCard : (Lowᶜ.card : ℝ) ≤ m := by
    have hh := Finset.card_le_univ Lowᶜ
    rw [AddChar.card_eq, Fintype.card_congr (Additive.ofMul : G ≃ Additive G).symm] at hh
    change (Lowᶜ.card : ℝ) ≤ (Fintype.card G : ℝ)
    exact_mod_cast hh
  have hHigh : ‖∑ χ ∈ Lowᶜ, f χ‖ ≤ m * Real.exp (-E / 2) := calc
    _ ≤ ∑ χ ∈ Lowᶜ, ‖f χ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ ∈ Lowᶜ, Real.exp (-E / 2) := Finset.sum_le_sum hTerm
    _ = (Lowᶜ.card : ℝ) * Real.exp (-E / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCard (Real.exp_pos _).le
  have hDisjoint : Disjoint Low Lowᶜ := Finset.disjoint_left.mpr
    (fun χ hχ hNot => (Finset.mem_compl.mp hNot) hχ)
  have hSplit : (∑ χ ∈ Low, f χ) + (∑ χ ∈ Lowᶜ, f χ) = ∑ χ, f χ := by
    rw [← Finset.sum_union hDisjoint, Finset.union_compl]
  have hLow : ‖∑ χ ∈ Low, f χ‖ ≤ m * w + m * Real.exp (-E / 2) := by
    rw [eq_sub_of_add_eq hSplit]
    exact (norm_sub_le _ _).trans (add_le_add hFull hHigh)
  rw [← mul_add] at hLow
  exact (not_lt_of_ge hLow) hPartial

end FiveCycle.JointBernoulli
end

/- Upstream section MasterThinning. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MasterThinning

open FiveCycle.JointBernoulli

variable {α β γ Ω : Type*}

private theorem sum_bernoulliWeight_eq_one (M : Finset β) (p : β → ℝ) :
    (∑ J ∈ M.powerset, bernoulliWeight M p J) = 1 := by
  unfold bernoulliWeight
  rw [← Finset.prod_add]
  simp

theorem sum_containing_eq_prod (M U : Finset β) (p : β → ℝ) (hUM : U ⊆ M) :
    (∑ J ∈ M.powerset.filter (fun J => U ⊆ J), bernoulliWeight M p J) =
      ∏ i ∈ U, p i := by
  let V := (M \ U).powerset
  have hDisj (J : Finset β) (hJ : J ∈ V) : Disjoint J U :=
    Finset.disjoint_left.mpr fun i hi hiU =>
      (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hJ) hi)).2 hiU
  have hSets : M.powerset.filter (fun J => U ⊆ J) = V.image (fun J => J ∪ U) := by
    ext J
    constructor
    · intro hJ
      obtain ⟨hJM, hUJ⟩ := Finset.mem_filter.mp hJ
      exact Finset.mem_image.mpr ⟨J \ U,
        Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff_left U (Finset.mem_powerset.mp hJM)),
        Finset.sdiff_union_of_subset hUJ⟩
    · intro hJ
      obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hJ
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset ((Finset.mem_powerset.mp hK).trans Finset.sdiff_subset) hUM),
        Finset.subset_union_right⟩
  have hInj : Set.InjOn (fun J : Finset β => J ∪ U) ↑V := by
    intro J hJ K hK hEq
    simpa only [Finset.union_sdiff_cancel_right (hDisj J hJ),
      Finset.union_sdiff_cancel_right (hDisj K hK)] using congrArg (· \ U) hEq
  rw [hSets, Finset.sum_image hInj]
  calc
    _ = ∑ J ∈ V, (∏ i ∈ U, p i) * bernoulliWeight (M \ U) p J := by
      apply Finset.sum_congr rfl
      intro J hJ
      have hRest : M \ (J ∪ U) = (M \ U) \ J := by
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
        tauto
      rw [bernoulliWeight, Finset.prod_union (hDisj J hJ), hRest,
        bernoulliWeight, mul_comm (∏ i ∈ J, p i), mul_assoc]
    _ = _ := by
      rw [← Finset.mul_sum]
      change (∏ i ∈ U, p i) * (∑ J ∈ (M \ U).powerset, bernoulliWeight (M \ U) p J) = _
      rw [sum_bernoulliWeight_eq_one, mul_one]

private theorem bernoulliWeight_nonneg (M J : Finset β) (p : β → ℝ) (hJM : J ⊆ M)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) :
    0 ≤ bernoulliWeight M p J :=
  mul_nonneg (Finset.prod_nonneg (fun i hi => (hp i (hJM hi)).1))
    (Finset.prod_nonneg (fun i hi => sub_nonneg.mpr (hp i (Finset.mem_sdiff.mp hi).1).2))

structure DominatedThinning (M : Finset β) (E : Finset Ω) (selected : Ω → Finset β)
    (p : β → ℝ) (w : Ω → ℝ) : Prop where
  subset_master : ∀ ω ∈ E, selected ω ⊆ M
  nonnegative : ∀ ω ∈ E, 0 ≤ w ω
  marginal_le : ∀ J ∈ M.powerset, (∑ ω ∈ E.filter (fun ω => selected ω = J), w ω) ≤
    bernoulliWeight M p J

theorem dominatedThinning_of_marginal_eq {M : Finset β} {E F : Finset Ω}
    {selected : Ω → Finset β} {p : β → ℝ} {w : Ω → ℝ}
    (hEF : E ⊆ F) (hSub : ∀ ω ∈ F, selected ω ⊆ M) (hw : ∀ ω ∈ F, 0 ≤ w ω)
    (hMarginal : ∀ J ∈ M.powerset,
      (∑ ω ∈ F.filter (fun ω => selected ω = J), w ω) = bernoulliWeight M p J) :
    DominatedThinning M E selected p w := by
  refine ⟨fun ω hω => hSub ω (hEF hω), fun ω hω => hw ω (hEF hω), ?_⟩
  intro J hJ
  rw [← hMarginal J hJ]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => Finset.mem_filter.mpr
      ⟨hEF (Finset.mem_filter.mp hω).1, (Finset.mem_filter.mp hω).2⟩)
    (fun ω hω _ => hw ω (Finset.mem_filter.mp hω).1)

theorem sum_event_le_marginal {M : Finset β} {E : Finset Ω} {selected : Ω → Finset β}
    {p : β → ℝ} {w : Ω → ℝ} (h : DominatedThinning M E selected p w)
    (event : Finset β → Prop) [DecidablePred event]
    [DecidablePred (fun ω => event (selected ω))] :
    (∑ ω ∈ E.filter (fun ω => event (selected ω)), w ω) ≤
      ∑ J ∈ M.powerset.filter event, bernoulliWeight M p J := by
  let E' := E.filter (fun ω => event (selected ω))
  let T := M.powerset.filter event
  have hMaps (ω : Ω) (hω : ω ∈ E') : selected ω ∈ T := by
    obtain ⟨hωE, he⟩ := Finset.mem_filter.mp hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (h.subset_master ω hωE), he⟩
  change (∑ ω ∈ E', w ω) ≤ ∑ J ∈ T, bernoulliWeight M p J
  rw [← Finset.sum_fiberwise_of_maps_to hMaps w]
  apply Finset.sum_le_sum
  intro J hJ
  obtain ⟨hJM, he⟩ := Finset.mem_filter.mp hJ
  have heq : E'.filter (fun ω => selected ω = J) =
      E.filter (fun ω => selected ω = J) := by
    ext ω
    simp only [E', Finset.mem_filter]
    constructor
    · rintro ⟨⟨hωE, _⟩, hEq⟩
      exact ⟨hωE, hEq⟩
    · rintro ⟨hωE, hEq⟩
      exact ⟨⟨hωE, hEq.symm ▸ he⟩, hEq⟩
  rw [heq]
  exact h.marginal_le J hJM

theorem sum_success_containing_le {M : Finset β} {E : Finset Ω} {selected : Ω → Finset β}
    {p : β → ℝ} {w : Ω → ℝ} (h : DominatedThinning M E selected p w)
    (U : Finset β) {ρ : ℝ} {l : ℕ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) (hSize : l ≤ U.card) :
    (∑ ω ∈ E.filter (fun ω => U ⊆ selected ω), w ω) ≤ ρ ^ l := by
  refine (sum_event_le_marginal h (fun J => U ⊆ J)).trans ?_
  by_cases hUM : U ⊆ M
  · rw [sum_containing_eq_prod M U p hUM]
    calc
      _ ≤ ρ ^ U.card := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun i hi => (hp i (hUM hi)).1)
          (fun i hi => (hp i (hUM hi)).2)
      _ ≤ _ := pow_le_pow_of_le_one hρ hρ1 hSize
  · have hEmpty : M.powerset.filter (fun J => U ⊆ J) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro J hJ
      obtain ⟨hJM, hUJ⟩ := Finset.mem_filter.mp hJ
      exact hUM (hUJ.trans (Finset.mem_powerset.mp hJM))
    rw [hEmpty, Finset.sum_empty]
    exact pow_nonneg hρ _

theorem sum_card_inter_eq (M X : Finset β) (p : β → ℝ) :
    (∑ J ∈ M.powerset, bernoulliWeight M p J * ((X ∩ J).card : ℝ)) =
      ∑ i ∈ X ∩ M, p i := by
  calc
    _ = ∑ i ∈ X ∩ M, ∑ J ∈ M.powerset.filter (fun J => i ∈ X ∩ J), bernoulliWeight M p J := by
      apply MasterSupport.sum_weight_card_tags
      intro J hJ i hi
      obtain ⟨hiX, hiJ⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_inter.mpr ⟨hiX, Finset.mem_powerset.mp hJ hiJ⟩
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hiX, hiM⟩ := Finset.mem_inter.mp hi
      have hFilter : M.powerset.filter (fun J => i ∈ X ∩ J) =
          M.powerset.filter (fun J => ({i} : Finset β) ⊆ J) := by
        ext J
        simp [hiX]
      rw [hFilter, sum_containing_eq_prod M {i} p (Finset.singleton_subset_iff.mpr hiM),
        Finset.prod_singleton]

theorem sum_success_card_inter_gt_le {M : Finset β} {E : Finset Ω} {selected : Ω → Finset β}
    {p : β → ℝ} {w : Ω → ℝ} (h : DominatedThinning M E selected p w)
    (X : Finset β) (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) :
    (∑ ω ∈ E.filter (fun ω => k < (X ∩ selected ω).card), w ω) ≤
      (X.card : ℝ) * ρ / ((k + 1 : ℕ) : ℝ) := by
  refine (sum_event_le_marginal h (fun J => k < (X ∩ J).card)).trans ?_
  let F := M.powerset.filter (fun J => k < (X ∩ J).card)
  have hk : 0 < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  change (∑ J ∈ F, bernoulliWeight M p J) ≤ (X.card : ℝ) * ρ / ((k + 1 : ℕ) : ℝ)
  apply (le_div_iff₀ hk).mpr
  have hw (J : Finset β) (hJ : J ∈ M.powerset) : 0 ≤ bernoulliWeight M p J :=
    bernoulliWeight_nonneg M J p (Finset.mem_powerset.mp hJ)
      (fun i hi => ⟨(hp i hi).1, (hp i hi).2.trans hρ1⟩)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ J ∈ F, bernoulliWeight M p J * ((X ∩ J).card : ℝ) := by
      apply Finset.sum_le_sum
      intro J hJ
      obtain ⟨hJM, hCard⟩ := Finset.mem_filter.mp hJ
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt hCard) (hw J hJM)
    _ ≤ ∑ J ∈ M.powerset, bernoulliWeight M p J * ((X ∩ J).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun J hJ _ => mul_nonneg (hw J hJ) (Nat.cast_nonneg _))
    _ = ∑ i ∈ X ∩ M, p i := sum_card_inter_eq M X p
    _ ≤ ∑ _i ∈ X ∩ M, ρ :=
      Finset.sum_le_sum (fun i hi => (hp i (Finset.mem_inter.mp hi).2).2)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card (Finset.inter_subset_left : X ∩ M ⊆ X)) hρ

theorem available_of_thinning (high full : α → Finset β) (tag : α → γ)
    (valid : α → Prop) (X M : Finset β) (E : Finset Ω) (T : Finset γ)
    (tags : Ω → Finset γ) (selected : Ω → Finset β) (p : β → ℝ) (w : Ω → ℝ)
    {B D m r l N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) (h : DominatedThinning M E selected p w)
    (hTags : ∀ ω ∈ E, tags ω ⊆ T)
    (hRecord : ∀ ω ∈ E, ∀ t ∈ tags ω, ∃ a : α,
      MasterSupport.Eligible high full tag valid X D l t a ∧ high a ⊆ selected ω)
    (hLower : (T.card : ℝ) * ρ ^ l * ((N - 1 : ℕ) : ℝ) <
      ∑ ω ∈ E, w ω * ((tags ω).card : ℝ))
    (hNeed : B ^ r * m ≤ (B - D) ^ r * N) :
    MasterStages.Available high full tag valid B D m r X :=
  MasterSupport.available_of_weighted_support high full tag valid X E T tags selected w
    (pow_nonneg hρ l) h.nonnegative hTags hRecord
    (fun U hU => sum_success_containing_le h U hρ hρ1 hp hU) hLower hNeed

end FiveCycle.MasterThinning
end

/- Upstream section MasterFresh. -/
section
open scoped BigOperators Classical
namespace FiveCycle.MasterFresh

open MasterThinning MasterStages MasterSupport
variable {α β γ Ω : Type*}

theorem availability_for_all (high full : α → Finset β) (tag : α → γ)
    (valid : α → Prop) (M : Finset β) (E : Finset Ω) (T : Finset γ)
    (selected : Ω → Finset β) (p : β → ℝ) (w : Ω → ℝ)
    {B D m r s l N k : ℕ} {ρ q : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hq : 0 ≤ q)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) (h : DominatedThinning M E selected p w)
    (hSupply : ∀ ω ∈ E, ∀ X : Finset β, X.card < r * s → (X ∩ selected ω).card ≤ k →
      ∃ U : Finset γ, U ⊆ T ∧ q ≤ (U.card : ℝ) ∧ ∀ t ∈ U, ∃ a : α,
        Eligible high full tag valid X D l t a ∧ high a ⊆ selected ω)
    (hLower : (T.card : ℝ) * ρ ^ l * ((N - 1 : ℕ) : ℝ) <
      ((∑ ω ∈ E, w ω) - ((r*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ)) * q)
    (hNeed : B ^ r * m ≤ (B - D) ^ r * N) :
    ∀ X : Finset β, X.card < r * s → Available high full tag valid B D m r X := by
  intro X hX
  let bad (ω : Ω) := k < (X ∩ selected ω).card
  let tags (ω : Ω) := T.filter fun t => ∃ a : α,
    Eligible high full tag valid X D l t a ∧ high a ⊆ selected ω
  have hcount (ω : Ω) (hω : ω ∈ E) (hgood : ¬bad ω) : q ≤ ((tags ω).card : ℝ) := by
    obtain ⟨U, hU, hqU, hrec⟩ := hSupply ω hω X hX (le_of_not_gt hgood)
    have hsub : U ⊆ tags ω := fun t ht => Finset.mem_filter.mpr ⟨hU ht, hrec t ht⟩
    exact hqU.trans (by exact_mod_cast Finset.card_le_card hsub)
  have hloss : (∑ ω ∈ E.filter bad, w ω) ≤
      ((r*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ) := by
    refine le_trans (sum_success_card_inter_gt_le h X k hρ hρ1 hp) ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hX.le) hρ) (Nat.cast_nonneg _)
  have hgood : (∑ ω ∈ E, w ω) - ((r*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ) ≤
      ∑ ω ∈ E.filter (fun ω => ¬ bad ω), w ω := by
    apply sub_le_iff_le_add.mpr
    rw [add_comm, ← Finset.sum_filter_add_sum_filter_not E bad w]
    exact add_le_add_left hloss _
  refine available_of_thinning high full tag valid X M E T tags selected p w
    hρ hρ1 hp h (fun _ _ => Finset.filter_subset _ _)
    (fun _ _ _ ht => (Finset.mem_filter.mp ht).2) (hLower.trans_le ?_) hNeed
  calc
    _ ≤ (∑ ω ∈ E.filter (fun ω => ¬bad ω), w ω) * q :=
      mul_le_mul_of_nonneg_right hgood hq
    _ ≤ ∑ ω ∈ E.filter (fun ω => ¬bad ω), w ω * ((tags ω).card : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun ω hω => ?_
      obtain ⟨he, hn⟩ := Finset.mem_filter.mp hω
      exact mul_le_mul_of_nonneg_left (hcount ω he hn) (h.nonnegative ω he)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun ω hω _ => mul_nonneg (h.nonnegative ω hω) (Nat.cast_nonneg _)

end FiveCycle.MasterFresh
end

/- Upstream section MasterPivot. -/
section
open scoped BigOperators Classical

namespace FiveCycle.MasterPivot

variable {G : Type*} [CommGroup G] {n d : ℕ}

noncomputable def word (χ : Fin n → G) (e : Fin n → Fin d) : G :=
  ∏ i, χ i ^ (e i).val

theorem word_injective {K : Fin n → Type*} [∀ i, CommGroup (K i)]
    (χ : Fin n → G) (π : ∀ i, G →* K i)
    (hord : ∀ i, d ≤ orderOf (π i (χ i)))
    (htri : ∀ i j, i < j → π i (χ j) = 1) :
    Function.Injective (word (d := d) χ) := by
  intro e f heq
  by_contra hne
  let S := Finset.univ.filter fun i => e i ≠ f i
  have hs : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i := S.min' hs
  have hi : e i ≠ f i := (Finset.mem_filter.mp (S.min'_mem hs)).2
  have hother (j : Fin n) (hji : j ≠ i) :
      π i (χ j) ^ (e j).val = π i (χ j) ^ (f j).val := by
    rcases lt_or_gt_of_ne hji with hj | hj
    · have hsame : e j = f j := by
        by_contra hn
        exact (not_le_of_gt hj) (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
      rw [hsame]
    · rw [htri i j hj, one_pow, one_pow]
  have h : (∏ j, π i (χ j) ^ (e j).val) = ∏ j, π i (χ j) ^ (f j).val := by
    simpa only [word, map_prod, map_pow] using congrArg (π i) heq
  have he : (∏ j ∈ Finset.univ.erase i, π i (χ j) ^ (e j).val) =
      ∏ j ∈ Finset.univ.erase i, π i (χ j) ^ (f j).val :=
    Finset.prod_congr rfl fun j hj => hother j (Finset.mem_erase.mp hj).1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => π i (χ j) ^ (f j).val) (Finset.mem_univ i),
    he] at h
  apply hi
  apply Fin.ext
  exact pow_injOn_Iio_orderOf (lt_of_lt_of_le (e i).isLt (hord i))
    (lt_of_lt_of_le (f i).isLt (hord i)) (mul_right_cancel h)

theorem card_of_pivot_differences {K : Fin n → Type*} [∀ i, CommGroup (K i)]
    (χ : Fin n → G) (π : ∀ i, G →* K i)
    (hord : ∀ i, d ≤ orderOf (π i (χ i)))
    (htri : ∀ i j, i < j → π i (χ j) = 1)
    {H : Type*} [Fintype H] (discard : (Fin n → Fin d) → H)
    (good : Finset G)
    (hgood : ∀ e f, discard e = discard f → word χ e / word χ f ∈ good) :
    d ^ n ≤ Fintype.card H * good.card := by
  let E := Fin n → Fin d
  let image : Set H := Set.range discard
  have hex (y : ↥image) : ∃ e : E, discard e = y.val := y.property
  let value (e : E) : ↥image := ⟨discard e, e, rfl⟩
  let rep (e : E) : E := Classical.choose (hex (value e))
  have heq (e f : E) (h : discard e = discard f) : rep e = rep f :=
    congrArg (fun y : ↥image => Classical.choose (hex y))
      (show value e = value f from Subtype.ext h)
  let code (e : E) : H × ↥good :=
    (discard e, ⟨word χ e / word χ (rep e), hgood _ _ (Classical.choose_spec (hex (value e))).symm⟩)
  have hinj : Function.Injective code := by
    intro e f hef
    have h₁ : discard e = discard f := congrArg Prod.fst hef
    have h₂ : word χ e / word χ (rep e) = word χ f / word χ (rep f) :=
      congrArg (fun x : H × ↥good => x.2.val) hef
    rw [heq e f h₁] at h₂
    exact word_injective χ π hord htri (div_left_inj.mp h₂)
  simpa only [E, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_coe] using Fintype.card_le_of_injective code hinj

end FiveCycle.MasterPivot
end
