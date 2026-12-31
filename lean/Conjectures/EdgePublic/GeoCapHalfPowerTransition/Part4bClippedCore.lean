import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy

abbrev Amb (d : ℕ) := Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea.Amb d
abbrev Ed (d : ℕ) := Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea.Ed d
noncomputable abbrev S (d : ℕ) := Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea.S d

/-! ## Section 1: Core Public Definitions (nuEval, nuDouble, SmoothCountConfig) -/

noncomputable def nuEval (d N : ℕ) (x : Fin N → S d) (f : Amb d → ℝ) : ℝ :=
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  (∑ i : Fin N, f (R • (x i : Amb d))) -
    (N : ℝ) * ∫ y : S d, f (R • (y : Amb d)) ∂(sigma d)

noncomputable def nuDouble (d N : ℕ) (x : Fin N → S d) (K : Amb d → Amb d → ℝ) : ℝ :=
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else K (R • (x i : Amb d)) (R • (x j : Amb d)))
  - (N : ℝ) * ∑ i : Fin N, ∫ y : S d, K (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d)
  - (N : ℝ) * ∑ j : Fin N, ∫ y : S d, K (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d)
  + (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d, K (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d)

structure SmoothCountConfig (d N : ℕ) (s p : ℝ) (m_ord : ℕ) (c_sep C_cov C_sc : ℝ) (x : Fin N → S d) : Prop where
  hN : 2 ≤ N
  hmin : Function.Injective x ∧ ∀ y : Fin N → S d, Function.Injective y →
    (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else ‖(x i : Amb d) - (x j : Amb d)‖ ^ (-s)) ≤
    (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else ‖(y i : Amb d) - (y j : Amb d)‖ ^ (-s))
  hc_sep : 0 < c_sep
  hC_cov : 0 < C_cov
  hC_sc : 0 < C_sc
  hsep : ∀ i j : Fin N, i ≠ j → c_sep * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤ ‖(x i : Amb d) - (x j : Amb d)‖
  hcov : ∀ z : S d, ∃ i : Fin N, ‖(x i : Amb d) - (z : Amb d)‖ ≤ C_cov * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))
  hcount : let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    ∀ (x₀ : Amb d) (t B : ℝ) (ψ : Amb d → ℝ),
      ‖x₀‖ = R → 1 ≤ t → t ≤ 3 * R → 0 ≤ B →
      ContDiff ℝ (m_ord : ℕ) ψ →
      (∀ y : Amb d, t < ‖y - x₀‖ → ψ y = 0) →
      (∀ j ≤ m_ord, ∀ y : Amb d, ‖iteratedFDeriv ℝ j ψ y‖ ≤ B * t ^ (-(j : ℝ))) →
      |nuEval d N x ψ| ≤ C_sc * B * t ^ ((d : ℝ) - p)

lemma scaleR_pos {d N : ℕ} (hN : 2 ≤ N) : 0 < (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
  Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _

lemma scaleR_ge_one {d N : ℕ} (hN : 2 ≤ N) : 1 ≤ (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
  Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by positivity)

lemma scaleR_pow_d {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) :
    ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ d = (N : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [one_div_mul_cancel hd0, Real.rpow_one]

lemma scaleR_mul_inv {d N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) = 1 := by
  rw [← Real.rpow_add (by exact_mod_cast (show 0 < N by omega))]
  have : (1 : ℝ) / (d : ℝ) + -(1 : ℝ) / (d : ℝ) = 0 := by ring
  rw [this, Real.rpow_zero]

lemma sep_rescaled {d N : ℕ} {s p c_sep C_cov C_sc : ℝ} {m_ord : ℕ} {x : Fin N → S d}
    (hcfg : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
    {i j : Fin N} (hij : i ≠ j) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    c_sep ≤ ‖R • (x i : Amb d) - R • (x j : Amb d)‖ := by
  intro R
  have hR : 0 < R := scaleR_pos hcfg.hN
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have h1 := mul_le_mul_of_nonneg_left (hcfg.hsep i j hij) hR.le
  have h2 : R * (c_sep * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) = c_sep := by
    calc R * (c_sep * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)))
        = c_sep * (R * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) := by ring
      _ = c_sep * 1 := by rw [scaleR_mul_inv hcfg.hN]
      _ = c_sep := mul_one c_sep
  linarith

/-! ## Section 2: Generalized Restricted Signed Measures -/

noncomputable def ptsEvalOn (d N n : ℕ) (pts : Fin n → S d) (E : Set (Amb d)) (f : Amb d → ℝ) : ℝ :=
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  (∑ i : Fin n, E.indicator f (R • (pts i : Amb d))) -
    (N : ℝ) * ∫ y : S d, E.indicator f (R • (y : Amb d)) ∂(sigma d)

noncomputable def ptsDoubleOn (d N n₁ n₂ : ℕ) (pts₁ : Fin n₁ → S d) (pts₂ : Fin n₂ → S d)
    (E₁ E₂ : Set (Amb d)) (K : Amb d → Amb d → ℝ) : ℝ :=
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  (∑ i : Fin n₁, ∑ j : Fin n₂,
    if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
    then K (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0)
  - (N : ℝ) * ∑ i : Fin n₁, E₁.indicator (fun a =>
      ∫ y : S d, E₂.indicator (K a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))
  - (N : ℝ) * ∑ j : Fin n₂, E₂.indicator (fun b =>
      ∫ y : S d, E₁.indicator (fun a => K a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))
  + (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
      E₁.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)

lemma ptsEvalOn_univ_eq_nuEval (d N : ℕ) (x : Fin N → S d) (f : Amb d → ℝ) :
    ptsEvalOn d N N x Set.univ f = nuEval d N x f := by
  simp [ptsEvalOn, nuEval]

lemma ptsDoubleOn_univ_eq_nuDouble {d N : ℕ} {x : Fin N → S d} (hx : Function.Injective x)
    (K : Amb d → Amb d → ℝ) :
    ptsDoubleOn d N N N x x Set.univ Set.univ K = nuDouble d N x K := by
  unfold ptsDoubleOn nuDouble
  simp only [Set.mem_univ, and_true, Set.indicator_univ]
  congr 3
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · have hne : x i ≠ x j := fun h => hij (hx h)
    simp [hij, hne]

lemma ptsEvalOn_congr {d N n : ℕ} {pts : Fin n → S d} {E : Set (Amb d)} {f g : Amb d → ℝ}
    (h : ∀ y : S d, let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)); R • (y : Amb d) ∈ E → f (R • (y : Amb d)) = g (R • (y : Amb d))) :
    ptsEvalOn d N n pts E f = ptsEvalOn d N n pts E g := by
  unfold ptsEvalOn; dsimp only
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts i : Amb d) ∈ E
    · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi]; exact h (pts i) hi
    · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi]
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d) ∈ E
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; exact h y hy
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]

lemma ptsEvalOn_zero (d N n : ℕ) (pts : Fin n → S d) (E : Set (Amb d)) :
    ptsEvalOn d N n pts E (fun _ => 0) = 0 := by
  simp [ptsEvalOn]

lemma ptsEvalOn_add {d N n : ℕ} {pts : Fin n → S d} {E : Set (Amb d)} {f g : Amb d → ℝ}
    (hf : Integrable (fun y : S d => E.indicator f ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d))
    (hg : Integrable (fun y : S d => E.indicator g ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d)) :
    ptsEvalOn d N n pts E (fun y => f y + g y) =
      ptsEvalOn d N n pts E f + ptsEvalOn d N n pts E g := by
  unfold ptsEvalOn; dsimp only
  have hsum : (∑ i : Fin n, E.indicator (fun y => f y + g y) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts i : Amb d))) =
      (∑ i : Fin n, E.indicator f ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts i : Amb d))) +
      (∑ i : Fin n, E.indicator g ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts i : Amb d))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => congr_fun (Set.indicator_add E f g) _
  have hint_eq : (fun y : S d => E.indicator (fun z => f z + g z) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) =
      fun y : S d => E.indicator f ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d)) +
        E.indicator g ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d)) :=
    funext fun y => congr_fun (Set.indicator_add E f g) _
  rw [hsum, hint_eq, integral_add hf hg]; ring

lemma ptsEvalOn_sub {d N n : ℕ} {pts : Fin n → S d} {E : Set (Amb d)} {f g : Amb d → ℝ}
    (hf : Integrable (fun y : S d => E.indicator f ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d))
    (hg : Integrable (fun y : S d => E.indicator g ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d)) :
    ptsEvalOn d N n pts E (fun y => f y - g y) =
      ptsEvalOn d N n pts E f - ptsEvalOn d N n pts E g := by
  unfold ptsEvalOn; dsimp only
  have hsum : (∑ i : Fin n, E.indicator (fun y => f y - g y) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts i : Amb d))) =
      (∑ i : Fin n, E.indicator f ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts i : Amb d))) -
      (∑ i : Fin n, E.indicator g ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts i : Amb d))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => congr_fun (Set.indicator_sub E f g) _
  have hint_eq : (fun y : S d => E.indicator (fun z => f z - g z) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) =
      fun y : S d => E.indicator f ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d)) -
        E.indicator g ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d)) :=
    funext fun y => congr_fun (Set.indicator_sub E f g) _
  rw [hsum, hint_eq, integral_sub hf hg]; ring

lemma ptsEvalOn_finset_sum {ι : Type*} {d N n : ℕ} {pts : Fin n → S d} {E : Set (Amb d)}
    (s : Finset ι) (f : ι → Amb d → ℝ)
    (hf : ∀ a ∈ s, Integrable (fun y : S d => E.indicator (f a) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d)) :
    ptsEvalOn d N n pts E (fun y => ∑ a ∈ s, f a y) =
      ∑ a ∈ s, ptsEvalOn d N n pts E (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ptsEvalOn]
  | insert a s ha ih =>
    have hf_a := hf a (Finset.mem_insert_self a s)
    have hf_s : Integrable (fun y : S d => E.indicator (fun z => ∑ b ∈ s, f b z)
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d) := by
      have heq : (fun y : S d => E.indicator (fun z => ∑ b ∈ s, f b z)
          ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) =
          fun y : S d => ∑ b ∈ s, E.indicator (f b) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d)) := by
        ext y
        by_cases hy : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d) ∈ E
        · rw [Set.indicator_of_mem hy]
          exact Finset.sum_congr rfl fun b _ => (Set.indicator_of_mem hy (f b)).symm
        · rw [Set.indicator_of_notMem hy]
          exact (Finset.sum_eq_zero fun b _ => Set.indicator_of_notMem hy (f b)).symm
      rw [heq]
      exact integrable_finsetSum s fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hfun : (fun y => ∑ b ∈ insert a s, f b y) = fun y => f a y + ∑ b ∈ s, f b y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun, ptsEvalOn_add hf_a hf_s, Finset.sum_insert ha, ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

lemma integrable_ite_sigma {d N : ℕ} {E : Set (Amb d)} (hE : MeasurableSet E)
    {f : Amb d → ℝ} (hf : Continuous f) :
    Integrable (fun y : S d => E.indicator f ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d) := by
  have hsmul_c : Continuous (fun y : S d => (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d)) :=
    continuous_subtype_val.const_smul ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
  have hcomp_c : Continuous (fun y : S d => f ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) :=
    hf.comp hsmul_c
  have hmeas_E : MeasurableSet {y : S d | (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d) ∈ E} :=
    hsmul_c.measurable hE
  have hint_full : Integrable (fun y : S d => f ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d) :=
    hcomp_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hind : (fun y : S d => E.indicator f ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) =
      {y : S d | (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d) ∈ E}.indicator
        (fun y : S d => f ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) := by
    ext y; by_cases h : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d) ∈ E
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (s := {y : S d | (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d) ∈ E}) h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (s := {y : S d | (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d) ∈ E}) h]
  rw [hind]
  exact hint_full.indicator hmeas_E

lemma ptsEvalOn_compl {d N n : ℕ} {pts : Fin n → S d} {E : Set (Amb d)} (hE : MeasurableSet E)
    {f : Amb d → ℝ} (hf : Continuous f) :
    ptsEvalOn d N n pts Eᶜ f = ptsEvalOn d N n pts Set.univ f - ptsEvalOn d N n pts E f := by
  unfold ptsEvalOn; dsimp only
  simp only [Set.indicator_compl, Set.indicator_univ, Pi.sub_apply]
  have hint_u : Integrable (fun y : S d => f ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d) :=
    (hf.comp (continuous_subtype_val.const_smul ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_e := integrable_ite_sigma (N := N) hE hf
  rw [Finset.sum_sub_distrib, integral_sub hint_u hint_e]; ring

lemma ptsEvalOn_sdiff {d N n : ℕ} {pts : Fin n → S d} {E₁ E₂ : Set (Amb d)}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (hsub : E₂ ⊆ E₁)
    {f : Amb d → ℝ} (hf : Continuous f) :
    ptsEvalOn d N n pts (E₁ \ E₂) f = ptsEvalOn d N n pts E₁ f - ptsEvalOn d N n pts E₂ f := by
  unfold ptsEvalOn; dsimp only
  have hpt : ∀ x : Amb d, (E₁ \ E₂).indicator f x = E₁.indicator f x - E₂.indicator f x := fun x => by
    by_cases h2 : x ∈ E₂
    · rw [Set.indicator_of_notMem (show x ∉ E₁ \ E₂ from fun h => h.2 h2),
        Set.indicator_of_mem (hsub h2), Set.indicator_of_mem h2, sub_self]
    · by_cases h1 : x ∈ E₁
      · rw [Set.indicator_of_mem (show x ∈ E₁ \ E₂ from ⟨h1, h2⟩),
          Set.indicator_of_mem h1, Set.indicator_of_notMem h2, sub_zero]
      · rw [Set.indicator_of_notMem (show x ∉ E₁ \ E₂ from fun h => h1 h.1),
          Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, sub_self]
  simp only [hpt]
  rw [Finset.sum_sub_distrib, integral_sub (integrable_ite_sigma (N := N) hE₁ hf)
    (integrable_ite_sigma (N := N) hE₂ hf)]; ring

def HasClippedCount (d N n : ℕ) (pts : Fin n → S d) (p : ℝ) (m : ℕ) (C_E : ℝ) (E : Set (Amb d)) : Prop :=
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  MeasurableSet E ∧ 0 ≤ C_E ∧
  ∀ (x₀ : Amb d) (t B : ℝ) (ψ : Amb d → ℝ),
    ‖x₀‖ = R → 1 ≤ t → t ≤ 3 * R → 0 ≤ B →
    ContDiff ℝ (m : ℕ) ψ →
    (∀ y : Amb d, t < ‖y - x₀‖ → ψ y = 0) →
    (∀ j ≤ m, ∀ y : Amb d, ‖iteratedFDeriv ℝ j ψ y‖ ≤ B * t ^ (-(j : ℝ))) →
    |ptsEvalOn d N n pts E ψ| ≤ C_E * B * t ^ ((d : ℝ) - p)

lemma hasClippedCount_univ {d N : ℕ} {s p c_sep C_cov C_sc : ℝ} {m_ord : ℕ} {x : Fin N → S d}
    (hcfg : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x) :
    HasClippedCount d N N x p m_ord C_sc Set.univ := by
  refine ⟨MeasurableSet.univ, hcfg.hC_sc.le, fun x₀ t B ψ hx₀ ht1 ht3 hB hcd hsupp hbd => ?_⟩
  rw [ptsEvalOn_univ_eq_nuEval]
  exact hcfg.hcount x₀ t B ψ hx₀ ht1 ht3 hB hcd hsupp hbd

lemma hasClippedCount_mono_m {d N n : ℕ} {pts : Fin n → S d} {p C_E : ℝ} {m m' : ℕ} {E : Set (Amb d)}
    (h : HasClippedCount d N n pts p m C_E E) (hmm : m ≤ m') :
    HasClippedCount d N n pts p m' C_E E := by
  refine ⟨h.1, h.2.1, fun x₀ t B ψ hx₀ ht1 ht3 hB hcd hsupp hbd => ?_⟩
  exact h.2.2 x₀ t B ψ hx₀ ht1 ht3 hB (hcd.of_le (by exact_mod_cast hmm)) hsupp
    fun j hj y => hbd j (by omega) y

lemma hasClippedCount_compl {d N n : ℕ} {pts : Fin n → S d} {p C_u C_E : ℝ} {m : ℕ} {E : Set (Amb d)}
    (hu : HasClippedCount d N n pts p m C_u Set.univ)
    (hE : HasClippedCount d N n pts p m C_E E) :
    HasClippedCount d N n pts p m (C_u + C_E) Eᶜ := by
  refine ⟨hE.1.compl, by linarith [hu.2.1, hE.2.1], fun x₀ t B ψ hx₀ ht1 ht3 hB hcd hsupp hbd => ?_⟩
  rw [ptsEvalOn_compl hE.1 hcd.continuous]
  have h1 := hu.2.2 x₀ t B ψ hx₀ ht1 ht3 hB hcd hsupp hbd
  have h2 := hE.2.2 x₀ t B ψ hx₀ ht1 ht3 hB hcd hsupp hbd
  calc |ptsEvalOn d N n pts Set.univ ψ - ptsEvalOn d N n pts E ψ|
      ≤ |ptsEvalOn d N n pts Set.univ ψ| + |ptsEvalOn d N n pts E ψ| := abs_sub _ _
    _ ≤ C_u * B * t ^ ((d : ℝ) - p) + C_E * B * t ^ ((d : ℝ) - p) := by linarith
    _ = (C_u + C_E) * B * t ^ ((d : ℝ) - p) := by ring

lemma hasClippedCount_sdiff {d N n : ℕ} {pts : Fin n → S d} {p C₁ C₂ : ℝ} {m : ℕ} {E₁ E₂ : Set (Amb d)}
    (h1 : HasClippedCount d N n pts p m C₁ E₁)
    (h2 : HasClippedCount d N n pts p m C₂ E₂)
    (hsub : E₂ ⊆ E₁) :
    HasClippedCount d N n pts p m (C₁ + C₂) (E₁ \ E₂) := by
  refine ⟨h1.1.diff h2.1, by linarith [h1.2.1, h2.2.1], fun x₀ t B ψ hx₀ ht1 ht3 hB hcd hsupp hbd => ?_⟩
  rw [ptsEvalOn_sdiff h1.1 h2.1 hsub hcd.continuous]
  have ha := h1.2.2 x₀ t B ψ hx₀ ht1 ht3 hB hcd hsupp hbd
  have hb := h2.2.2 x₀ t B ψ hx₀ ht1 ht3 hB hcd hsupp hbd
  calc |ptsEvalOn d N n pts E₁ ψ - ptsEvalOn d N n pts E₂ ψ|
      ≤ |ptsEvalOn d N n pts E₁ ψ| + |ptsEvalOn d N n pts E₂ ψ| := abs_sub _ _
    _ ≤ C₁ * B * t ^ ((d : ℝ) - p) + C₂ * B * t ^ ((d : ℝ) - p) := by linarith
    _ = (C₁ + C₂) * B * t ^ ((d : ℝ) - p) := by ring

lemma hasClippedCount_isometry {d N n : ℕ} {pts : Fin n → S d} {p C_E : ℝ} {m : ℕ} {E : Set (Amb d)}
    (hE : HasClippedCount d N n pts p m C_E E) (O : Amb d ≃ₗᵢ[ℝ] Amb d) :
    HasClippedCount d N n (fun i => sphereEquivOfIsometry O (pts i)) p m C_E (O '' E) := by
  have hmeas : MeasurableSet (O '' E) := by
    have heq : O '' E = O.symm ⁻¹' E := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hy; exact ⟨O.symm y, hy, O.apply_symm_apply y⟩
    rw [heq]; exact O.symm.continuous.measurable hE.1
  refine ⟨hmeas, hE.2.1, fun x₀ t B ψ hx₀ ht1 ht3 hB hcd hsupp hbd => ?_⟩
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  let ψ' : Amb d → ℝ := ψ ∘ O
  have hEq : ptsEvalOn d N n (fun i => sphereEquivOfIsometry O (pts i)) (O '' E) ψ =
      ptsEvalOn d N n pts E ψ' := by
    unfold ptsEvalOn; dsimp only
    have hmem : ∀ y : S d, R • (sphereEquivOfIsometry O y : Amb d) ∈ O '' E ↔ R • (y : Amb d) ∈ E := by
      intro y
      change R • O y.1 ∈ O '' E ↔ R • y.1 ∈ E
      rw [← map_smul O R y.1]
      exact O.injective.mem_set_image
    have hpt_ind : ∀ y : S d,
        (O '' E).indicator ψ (R • (sphereEquivOfIsometry O y : Amb d)) = E.indicator ψ' (R • (y : Amb d)) := fun y => by
      by_cases hy : R • (y : Amb d) ∈ E
      · rw [Set.indicator_of_mem ((hmem y).mpr hy), Set.indicator_of_mem hy]
        change ψ (R • O y.1) = ψ (O (R • y.1)); rw [map_smul]
      · rw [Set.indicator_of_notMem (mt (hmem y).mp hy), Set.indicator_of_notMem hy]
    have hsum : (∑ i : Fin n, (O '' E).indicator ψ (R • (sphereEquivOfIsometry O (pts i) : Amb d))) =
        ∑ i : Fin n, E.indicator ψ' (R • (pts i : Amb d)) :=
      Finset.sum_congr rfl fun i _ => hpt_ind (pts i)
    have hmp := measurePreserving_sigma_of_isometry O
    have hme : MeasurableEmbedding (sphereEquivOfIsometry O) := by
      let hhomeo : S d ≃ₜ S d :=
        { toEquiv := sphereEquivOfIsometry O
          continuous_toFun := continuous_sphereEquivOfIsometry O
          continuous_invFun := by
            change Continuous (sphereEquivOfIsometry O).symm
            have hsymm : (sphereEquivOfIsometry O).symm = sphereEquivOfIsometry O.symm := by
              ext y; rfl
            rw [hsymm]; exact continuous_sphereEquivOfIsometry O.symm }
      exact hhomeo.measurableEmbedding
    have hint : ∫ y : S d, (O '' E).indicator ψ (R • (y : Amb d)) ∂(sigma d) =
        ∫ y : S d, E.indicator ψ' (R • (y : Amb d)) ∂(sigma d) := by
      rw [← hmp.integral_comp hme (fun y : S d => (O '' E).indicator ψ (R • (y : Amb d)))]
      exact integral_congr_ae (Eventually.of_forall hpt_ind)
    change (∑ i : Fin n, (O '' E).indicator ψ (R • (sphereEquivOfIsometry O (pts i) : Amb d))) -
        (N : ℝ) * ∫ y : S d, (O '' E).indicator ψ (R • (y : Amb d)) ∂(sigma d) = _
    rw [hsum, hint]
  rw [hEq]
  refine hE.2.2 (O.symm x₀) t B ψ' (by rw [O.symm.norm_map]; exact hx₀) ht1 ht3 hB
    (hcd.comp O.toContinuousLinearMap.contDiff)
    (fun y hy => hsupp (O y) (by
      have : ‖O y - x₀‖ = ‖y - O.symm x₀‖ := by
        rw [← O.symm.norm_map, map_sub, O.symm_apply_apply]
      linarith))
    (fun j hj y => by
      change ‖iteratedFDeriv ℝ j (ψ ∘ O) y‖ ≤ _
      rw [O.norm_iteratedFDeriv_comp_right ψ y]
      exact hbd j hj (O y))

/-! ## Section 3: General Bivariate Off-Diagonal Pair Bounds (S4 Core) -/

lemma ptsDoubleOn_eq_iterated_ptsEvalOn {d N n₁ n₂ : ℕ} {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
    {E₁ E₂ : Set (Amb d)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    {K : Amb d → Amb d → ℝ} (hK_cont : Continuous (Function.uncurry K))
    (hK_diag : ∀ a : Amb d, K a a = 0) :
    ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K =
      ptsEvalOn d N n₁ pts₁ E₁ (fun a => ptsEvalOn d N n₂ pts₂ E₂ (K a)) := by
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hK_b_cont : ∀ b : Amb d, Continuous (fun a => K a b) := fun b =>
    hK_cont.comp (continuous_id.prodMk continuous_const)
  have hterm1 : (∑ i : Fin n₁, ∑ j : Fin n₂,
      if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
      then K (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) =
      ∑ i : Fin n₁, E₁.indicator (fun a => ∑ j : Fin n₂, E₂.indicator (K a) (R • (pts₂ j : Amb d)))
        (R • (pts₁ i : Amb d)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : R • (pts₁ i : Amb d) ∈ E₁
    · rw [Set.indicator_of_mem h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h2 : R • (pts₂ j : Amb d) ∈ E₂
      · rw [Set.indicator_of_mem h2]
        by_cases hne : pts₁ i ≠ pts₂ j
        · simp [hne, h1, h2]
        · push Not at hne; rw [hne]; simp [hK_diag]
      · rw [Set.indicator_of_notMem h2]; simp [h2]
    · rw [Set.indicator_of_notMem h1]; simp [h1]
  have hint_prod : Integrable (fun p : S d × S d =>
      E₁.indicator (fun a => E₂.indicator (K a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d)))
      ((sigma d).prod (sigma d)) := by
    have hsm1 : Continuous (fun p : S d × S d => R • (p.1 : Amb d)) :=
      (continuous_subtype_val.comp continuous_fst).const_smul R
    have hsm2 : Continuous (fun p : S d × S d => R • (p.2 : Amb d)) :=
      (continuous_subtype_val.comp continuous_snd).const_smul R
    have hcont_p : Continuous (fun p : S d × S d => K (R • (p.1 : Amb d)) (R • (p.2 : Amb d))) :=
      hK_cont.comp (hsm1.prodMk hsm2)
    have hmeas_p : MeasurableSet {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂} :=
      (hsm1.measurable hE₁).inter (hsm2.measurable hE₂)
    have hind : (fun p : S d × S d => E₁.indicator (fun a => E₂.indicator (K a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) =
        {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂}.indicator
          (fun p : S d × S d => K (R • (p.1 : Amb d)) (R • (p.2 : Amb d))) := by
      ext p
      by_cases h1 : R • (p.1 : Amb d) ∈ E₁
      · by_cases h2 : R • (p.2 : Amb d) ∈ E₂
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
            Set.indicator_of_mem (show p ∈ {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂} from ⟨h1, h2⟩)]
        · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
            Set.indicator_of_notMem (show p ∉ {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂} from fun h => h2 h.2)]
      · rw [Set.indicator_of_notMem h1,
          Set.indicator_of_notMem (show p ∉ {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂} from fun h => h1 h.1)]
    rw [hind]
    exact (hcont_p.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator hmeas_p
  have hint_y1_inner : Integrable (fun y₁ : S d =>
      E₁.indicator (fun a => ∑ j : Fin n₂, E₂.indicator (K a) (R • (pts₂ j : Amb d))) (R • (y₁ : Amb d))) (sigma d) := by
    have heq : (fun y₁ : S d => E₁.indicator (fun a => ∑ j : Fin n₂, E₂.indicator (K a) (R • (pts₂ j : Amb d)))
        (R • (y₁ : Amb d))) = fun y₁ : S d => ∑ j : Fin n₂,
          E₂.indicator (fun b => E₁.indicator (fun a => K a b) (R • (y₁ : Amb d))) (R • (pts₂ j : Amb d)) := by
      ext y₁
      by_cases h1 : R • (y₁ : Amb d) ∈ E₁
      · rw [Set.indicator_of_mem h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h2 : R • (pts₂ j : Amb d) ∈ E₂
        · rw [Set.indicator_of_mem h2, Set.indicator_of_mem h2, Set.indicator_of_mem h1]
        · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h2]
      · rw [Set.indicator_of_notMem h1]
        symm; refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h2 : R • (pts₂ j : Amb d) ∈ E₂
        · rw [Set.indicator_of_mem h2, Set.indicator_of_notMem h1]
        · rw [Set.indicator_of_notMem h2]
    rw [heq]
    refine integrable_finsetSum _ fun j _ => ?_
    by_cases h2 : R • (pts₂ j : Amb d) ∈ E₂
    · simp only [Set.indicator_of_mem h2]; exact integrable_ite_sigma (N := N) hE₁ (hK_b_cont _)
    · simp only [Set.indicator_of_notMem h2]; exact integrable_zero _ _ _
  have hint_y1_int : Integrable (fun y₁ : S d =>
      E₁.indicator (fun a => (N : ℝ) * ∫ y₂ : S d, E₂.indicator (K a) (R • (y₂ : Amb d)) ∂(sigma d))
        (R • (y₁ : Amb d))) (sigma d) := by
    have heq : (fun y₁ : S d =>
        E₁.indicator (fun a => (N : ℝ) * ∫ y₂ : S d, E₂.indicator (K a) (R • (y₂ : Amb d)) ∂(sigma d))
          (R • (y₁ : Amb d))) = fun y₁ : S d => (N : ℝ) * ∫ y₂ : S d,
          E₁.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) := by
      ext y₁
      by_cases h1 : R • (y₁ : Amb d) ∈ E₁
      · simp only [Set.indicator_of_mem h1]
      · simp only [Set.indicator_of_notMem h1, integral_zero, mul_zero]
    rw [heq]
    exact hint_prod.integral_prod_left.const_mul (N : ℝ)
  have hsum_sub : (∑ i : Fin n₁, E₁.indicator (fun a =>
      (∑ j : Fin n₂, E₂.indicator (K a) (R • (pts₂ j : Amb d))) -
      (N : ℝ) * ∫ y : S d, E₂.indicator (K a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))) =
      (∑ i : Fin n₁, E₁.indicator (fun a => ∑ j : Fin n₂, E₂.indicator (K a) (R • (pts₂ j : Amb d)))
        (R • (pts₁ i : Amb d))) -
      (N : ℝ) * ∑ i : Fin n₁, E₁.indicator (fun a =>
        ∫ y : S d, E₂.indicator (K a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : R • (pts₁ i : Amb d) ∈ E₁
    · simp only [Set.indicator_of_mem h1]
    · simp only [Set.indicator_of_notMem h1, mul_zero, sub_self]
  have hint_split : ∫ y₁ : S d, E₁.indicator (fun a =>
      (∑ j : Fin n₂, E₂.indicator (K a) (R • (pts₂ j : Amb d))) -
      (N : ℝ) * ∫ y₂ : S d, E₂.indicator (K a) (R • (y₂ : Amb d)) ∂(sigma d)) (R • (y₁ : Amb d)) ∂(sigma d) =
      (∑ j : Fin n₂, E₂.indicator (fun b =>
        ∫ y₁ : S d, E₁.indicator (fun a => K a b) (R • (y₁ : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))) -
      (N : ℝ) * ∫ y₁ : S d, ∫ y₂ : S d,
        E₁.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d) := by
    have hfun_sub : (fun y₁ : S d => E₁.indicator (fun a =>
        (∑ j : Fin n₂, E₂.indicator (K a) (R • (pts₂ j : Amb d))) -
        (N : ℝ) * ∫ y₂ : S d, E₂.indicator (K a) (R • (y₂ : Amb d)) ∂(sigma d)) (R • (y₁ : Amb d))) =
        fun y₁ : S d =>
          E₁.indicator (fun a => ∑ j : Fin n₂, E₂.indicator (K a) (R • (pts₂ j : Amb d))) (R • (y₁ : Amb d)) -
          E₁.indicator (fun a => (N : ℝ) * ∫ y₂ : S d, E₂.indicator (K a) (R • (y₂ : Amb d)) ∂(sigma d))
            (R • (y₁ : Amb d)) := funext fun y₁ => congr_fun (Set.indicator_sub _ _ _) _
    rw [hfun_sub, integral_sub hint_y1_inner hint_y1_int]
    congr 1
    · have heq : (fun y₁ : S d =>
          E₁.indicator (fun a => ∑ j : Fin n₂, E₂.indicator (K a) (R • (pts₂ j : Amb d))) (R • (y₁ : Amb d))) =
          fun y₁ : S d => ∑ j : Fin n₂,
            E₂.indicator (fun b => E₁.indicator (fun a => K a b) (R • (y₁ : Amb d))) (R • (pts₂ j : Amb d)) := by
        ext y₁
        by_cases h1 : R • (y₁ : Amb d) ∈ E₁
        · rw [Set.indicator_of_mem h1]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h2 : R • (pts₂ j : Amb d) ∈ E₂
          · rw [Set.indicator_of_mem h2, Set.indicator_of_mem h2, Set.indicator_of_mem h1]
          · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h2]
        · rw [Set.indicator_of_notMem h1]
          symm; refine Finset.sum_eq_zero fun j _ => ?_
          by_cases h2 : R • (pts₂ j : Amb d) ∈ E₂
          · rw [Set.indicator_of_mem h2, Set.indicator_of_notMem h1]
          · rw [Set.indicator_of_notMem h2]
      rw [heq, integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h2 : R • (pts₂ j : Amb d) ∈ E₂
        · simp only [Set.indicator_of_mem h2]
        · simp only [Set.indicator_of_notMem h2, integral_zero]
      · intro j _
        by_cases h2 : R • (pts₂ j : Amb d) ∈ E₂
        · simp only [Set.indicator_of_mem h2]; exact integrable_ite_sigma (N := N) hE₁ (hK_b_cont _)
        · simp only [Set.indicator_of_notMem h2]; exact integrable_zero _ _ _
    · have heq : (fun y₁ : S d =>
          E₁.indicator (fun a => (N : ℝ) * ∫ y₂ : S d, E₂.indicator (K a) (R • (y₂ : Amb d)) ∂(sigma d))
            (R • (y₁ : Amb d))) = fun y₁ : S d => (N : ℝ) * ∫ y₂ : S d,
          E₁.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) := by
        ext y₁
        by_cases h1 : R • (y₁ : Amb d) ∈ E₁
        · simp only [Set.indicator_of_mem h1]
        · simp only [Set.indicator_of_notMem h1, integral_zero, mul_zero]
      rw [heq, integral_const_mul]
  unfold ptsDoubleOn ptsEvalOn; dsimp only
  rw [hterm1, hsum_sub, hint_split]; ring

theorem ptsDoubleOn_smooth_pair_bound {d N n₁ n₂ m : ℕ} {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
    {p C₁ C₂ : ℝ} {E₁ E₂ : Set (Amb d)}
    (hE₁ : HasClippedCount d N n₁ pts₁ p m C₁ E₁)
    (hE₂ : HasClippedCount d N n₂ pts₂ p m C₂ E₂)
    {x₁ x₂ : Amb d} {t M_K : ℝ}
    (hx₁ : ‖x₁‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (hx₂ : ‖x₂‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (ht1 : 1 ≤ t) (ht3 : t ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (hM_K : 0 ≤ M_K)
    {K : Amb d → Amb d → ℝ}
    (hK_cont : Continuous (Function.uncurry K))
    (hK_diag : ∀ a : Amb d, K a a = 0)
    (hK_cd_a : ∀ b : Amb d, ContDiff ℝ (m : ℕ) (fun a => K a b))
    (hK_meas_b : ∀ a : Amb d, ∀ i ≤ m, Continuous (fun b : Amb d => iteratedFDeriv ℝ i (fun a' => K a' b) a))
    (hK_cd_b : ∀ a : Amb d, ∀ i ≤ m, ContDiff ℝ (m : ℕ) (fun b => iteratedFDeriv ℝ i (fun a' => K a' b) a))
    (hK_supp : ∀ a b : Amb d, (t < ‖a - x₁‖ ∨ t < ‖b - x₂‖) → K a b = 0)
    (hK_bd : ∀ i ≤ m, ∀ j ≤ m, ∀ a b : Amb d,
      ‖iteratedFDeriv ℝ j (fun b' => iteratedFDeriv ℝ i (fun a' => K a' b') a) b‖ ≤
        M_K * t ^ (-(i : ℝ) - (j : ℝ))) :
    |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K| ≤ C₁ * C₂ * M_K * t ^ (2 * ((d : ℝ) - p)) := by
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have ht_pos : 0 < t := by linarith
  rw [ptsDoubleOn_eq_iterated_ptsEvalOn hE₁.1 hE₂.1 hK_cont hK_diag]
  let g : Amb d → ℝ := fun a => ptsEvalOn d N n₂ pts₂ E₂ (K a)
  set S₂ : Set (S d) := {y : S d | R • (y : Amb d) ∈ E₂}
  have hS₂_meas : MeasurableSet S₂ := (continuous_subtype_val.const_smul R).measurable hE₂.1
  let μ₂ : Measure (S d) := (sigma d).restrict S₂
  let g_int : Amb d → ℝ := fun a => ∫ y : S d, K a (R • (y : Amb d)) ∂μ₂
  let g_sum : Amb d → ℝ := fun a => ∑ j : Fin n₂, E₂.indicator (K a) (R • (pts₂ j : Amb d))
  have hg_eq : g = fun a => g_sum a - (N : ℝ) * g_int a := by
    ext a
    dsimp only [g, g_sum, g_int, ptsEvalOn, μ₂]
    congr 2
    rw [← integral_indicator hS₂_meas]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : R • (y : Amb d) ∈ E₂
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ S₂ from hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ S₂ from hy)]
  have hg_sum_cd : ContDiff ℝ (m : ℕ) g_sum :=
    ContDiff.sum fun j _ => by
      by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
      · simp only [Set.indicator_of_mem hj]; exact hK_cd_a _
      · simp only [Set.indicator_of_notMem hj]; exact contDiff_const
  have hg_int_info := contDiffOn_integral_finiteMeasure (μ := μ₂) (s := Set.univ) isOpen_univ
    (m := m) (f := fun a (y : S d) => K a (R • (y : Amb d))) (M := fun i => M_K * t ^ (-(i : ℝ)))
    (fun y => (hK_cd_a (R • (y : Amb d))).contDiffOn)
    (fun a _ i hi => ((hK_meas_b a i hi).comp (continuous_subtype_val.const_smul R)).aestronglyMeasurable)
    (fun y a _ i hi => by
      have h0 := hK_bd i hi 0 (Nat.zero_le m) a (R • (y : Amb d))
      rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at h0
      exact h0)
  have hg_int_cd : ContDiff ℝ (m : ℕ) g_int := contDiffOn_univ.mp hg_int_info.1
  have hg_cd : ContDiff ℝ (m : ℕ) g := by
    rw [hg_eq]; exact hg_sum_cd.sub (contDiff_const.mul hg_int_cd)
  have hg_supp : ∀ a : Amb d, t < ‖a - x₁‖ → g a = 0 := by
    intro a ha
    have h0 : K a = fun _ => 0 := funext fun b => hK_supp a b (Or.inl ha)
    dsimp only [g]; rw [h0]; exact ptsEvalOn_zero d N n₂ pts₂ E₂
  have hg_deriv_bd : ∀ i ≤ m, ∀ a : Amb d,
      ‖iteratedFDeriv ℝ i g a‖ ≤ (C₂ * M_K * t ^ ((d : ℝ) - p)) * t ^ (-(i : ℝ)) := by
    intro i hi a
    refine ContinuousMultilinearMap.opNorm_le_bound (by
      have := hE₂.2.1; positivity) fun v => ?_
    have hsum_d : iteratedFDeriv ℝ i g_sum a v =
        ∑ j : Fin n₂, E₂.indicator (fun b => iteratedFDeriv ℝ i (fun a' => K a' b) a v) (R • (pts₂ j : Amb d)) := by
      have hs := iteratedFDeriv_sum (u := Finset.univ)
        (f := fun j a' => E₂.indicator (K a') (R • (pts₂ j : Amb d)))
        (i := i) (fun j _ => by
          by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
          · simp only [Set.indicator_of_mem hj]; exact (hK_cd_a _).of_le (by exact_mod_cast hi)
          · simp only [Set.indicator_of_notMem hj]; exact contDiff_const)
      change iteratedFDeriv ℝ i (fun a' => ∑ j : Fin n₂, E₂.indicator (K a') (R • (pts₂ j : Amb d))) a v = _
      rw [hs, Finset.sum_apply, sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
      · simp only [Set.indicator_of_mem hj]
      · simp only [Set.indicator_of_notMem hj]
        cases i with
        | zero => simp
        | succ i' => rw [iteratedFDeriv_const_zero_of_pos (by omega)]; simp
    have hint_d : iteratedFDeriv ℝ i g_int a v =
        ∫ y : S d, E₂.indicator (fun b => iteratedFDeriv ℝ i (fun a' => K a' b) a v) (R • (y : Amb d)) ∂(sigma d) := by
      have hd := iteratedFDeriv_integral_finiteMeasure_apply (μ := μ₂) (s := Set.univ) isOpen_univ
        (m := m) (f := fun a' (y : S d) => K a' (R • (y : Amb d))) (M := fun i => M_K * t ^ (-(i : ℝ)))
        (fun y => (hK_cd_a (R • (y : Amb d))).contDiffOn)
        (fun a' _ i' hi' => ((hK_meas_b a' i' hi').comp (continuous_subtype_val.const_smul R)).aestronglyMeasurable)
        (fun y a' _ i' hi' => by
          have h0 := hK_bd i' hi' 0 (Nat.zero_le m) a' (R • (y : Amb d))
          rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at h0; exact h0)
        (Set.mem_univ a) hi v
      dsimp only [g_int, μ₂] at hd ⊢
      rw [hd, ← integral_indicator hS₂_meas]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      by_cases hy : R • (y : Amb d) ∈ E₂
      · rw [Set.indicator_of_mem (show y ∈ S₂ from hy), Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem (show y ∉ S₂ from hy), Set.indicator_of_notMem hy]
    have hg_d : iteratedFDeriv ℝ i g a v =
        ptsEvalOn d N n₂ pts₂ E₂ (fun b => iteratedFDeriv ℝ i (fun a' => K a' b) a v) := by
      have hsub := congr_fun (iteratedFDeriv_sub (hg_sum_cd.of_le (by exact_mod_cast hi))
        (((contDiff_const (c := (N : ℝ))).mul hg_int_cd).of_le (by exact_mod_cast hi))) a
      have hsmul := iteratedFDeriv_const_smul_apply' (i := i) (a := (N : ℝ)) (x := a)
        (hg_int_cd.contDiffAt.of_le (by exact_mod_cast hi))
      have hmul_eq : (fun a' => (N : ℝ) * g_int a') = fun a' => (N : ℝ) • g_int a' := rfl
      have h1 : iteratedFDeriv ℝ i g a = iteratedFDeriv ℝ i g_sum a - (N : ℝ) • iteratedFDeriv ℝ i g_int a := by
        rw [hg_eq]; change iteratedFDeriv ℝ i (g_sum - fun a' => (N : ℝ) * g_int a') a = _
        rw [hsub, Pi.sub_apply, hmul_eq, hsmul]
      rw [h1, sub_apply, smul_apply, smul_eq_mul,
        hsum_d, hint_d]
      rfl
    rw [Real.norm_eq_abs, hg_d]
    set P : ℝ := ∏ r : Fin i, ‖v r‖
    have hP_nn : 0 ≤ P := Finset.prod_nonneg fun r _ => norm_nonneg _
    let evalV : (ContinuousMultilinearMap ℝ (fun _ : Fin i => Amb d) ℝ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun T => T v
          map_add' := fun T₁ T₂ => rfl
          map_smul' := fun c T => rfl } P (fun T => by
            rw [mul_comm]; exact T.le_opNorm v)
    have hevalV_norm : ‖evalV‖ ≤ P :=
      ContinuousLinearMap.opNorm_le_bound _ hP_nn fun T => by
        change |T v| ≤ P * ‖T‖; rw [mul_comm, ← Real.norm_eq_abs]; exact T.le_opNorm v
    let ψ_b : Amb d → ℝ := fun b => evalV (iteratedFDeriv ℝ i (fun a' => K a' b) a)
    have hψ_cd : ContDiff ℝ (m : ℕ) ψ_b := evalV.contDiff.comp (hK_cd_b a i hi)
    have hψ_supp : ∀ b : Amb d, t < ‖b - x₂‖ → ψ_b b = 0 := fun b hb => by
      have h0 : (fun a' => K a' b) = fun _ => 0 := funext fun a' => hK_supp a' b (Or.inr hb)
      dsimp only [ψ_b, evalV]; rw [h0]
      cases i with
      | zero => simp
      | succ i' => rw [iteratedFDeriv_const_zero_of_pos (by omega)]; simp
    have hψ_bd : ∀ j ≤ m, ∀ b : Amb d,
        ‖iteratedFDeriv ℝ j ψ_b b‖ ≤ (P * M_K * t ^ (-(i : ℝ))) * t ^ (-(j : ℝ)) := by
      intro j hj b
      have hclm := evalV.norm_iteratedFDeriv_comp_left ((hK_cd_b a i hi).contDiffAt (x := b)) (n := j) (by exact_mod_cast hj)
      change ‖iteratedFDeriv ℝ j (evalV ∘ fun b' => iteratedFDeriv ℝ i (fun a' => K a' b') a) b‖ ≤ _
      refine hclm.trans ?_
      have hpow : t ^ (-(i : ℝ) - (j : ℝ)) = t ^ (-(i : ℝ)) * t ^ (-(j : ℝ)) := by
        rw [← Real.rpow_add ht_pos, sub_eq_add_neg]
      calc ‖evalV‖ * ‖iteratedFDeriv ℝ j (fun b' => iteratedFDeriv ℝ i (fun a' => K a' b') a) b‖
          ≤ P * (M_K * t ^ (-(i : ℝ) - (j : ℝ))) :=
            mul_le_mul hevalV_norm (hK_bd i hi j hj a b) (norm_nonneg _) hP_nn
        _ = (P * M_K * t ^ (-(i : ℝ))) * t ^ (-(j : ℝ)) := by rw [hpow]; ring
    have hcnt2 := hE₂.2.2 x₂ t (P * M_K * t ^ (-(i : ℝ))) ψ_b hx₂ ht1 ht3 (by positivity)
      hψ_cd hψ_supp hψ_bd
    refine hcnt2.trans_eq ?_
    ring
  have hcnt1 := hE₁.2.2 x₁ t (C₂ * M_K * t ^ ((d : ℝ) - p)) g hx₁ ht1 ht3
    (by have := hE₂.2.1; positivity) hg_cd hg_supp hg_deriv_bd
  refine hcnt1.trans_eq ?_
  have h2pow : t ^ ((d : ℝ) - p) * t ^ ((d : ℝ) - p) = t ^ (2 * ((d : ℝ) - p)) := by
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  calc C₁ * (C₂ * M_K * t ^ ((d : ℝ) - p)) * t ^ ((d : ℝ) - p)
      = C₁ * C₂ * M_K * (t ^ ((d : ℝ) - p) * t ^ ((d : ℝ) - p)) := by ring
    _ = C₁ * C₂ * M_K * t ^ (2 * ((d : ℝ) - p)) := by rw [h2pow]

/-- Convolution-product version of `(S4)`: for `K a b = φ₁ a * φ₂ b * H (a - b)`. -/
theorem ptsDoubleOn_conv_pair_bound {d N n₁ n₂ m : ℕ} {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
    {p C₁ C₂ : ℝ} {E₁ E₂ : Set (Amb d)}
    (hE₁ : HasClippedCount d N n₁ pts₁ p m C₁ E₁)
    (hE₂ : HasClippedCount d N n₂ pts₂ p m C₂ E₂)
    {x₁ x₂ : Amb d} {t B₁ B₂ M_H : ℝ}
    (hx₁ : ‖x₁‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (hx₂ : ‖x₂‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (ht1 : 1 ≤ t) (ht3 : t ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hM_H : 0 ≤ M_H)
    {φ₁ φ₂ H : Amb d → ℝ}
    (hφ₁_cd : ContDiff ℝ (m : ℕ) φ₁) (hφ₂_cd : ContDiff ℝ (m : ℕ) φ₂)
    (hH_cd : ContDiff ℝ ((2 * m : ℕ) : ℕ) H)
    (hH_zero : H 0 = 0)
    (hφ₁_supp : ∀ a : Amb d, t < ‖a - x₁‖ → φ₁ a = 0)
    (hφ₂_supp : ∀ b : Amb d, t < ‖b - x₂‖ → φ₂ b = 0)
    (hφ₁_bd : ∀ i ≤ m, ∀ a : Amb d, ‖iteratedFDeriv ℝ i φ₁ a‖ ≤ B₁ * t ^ (-(i : ℝ)))
    (hφ₂_bd : ∀ j ≤ m, ∀ b : Amb d, ‖iteratedFDeriv ℝ j φ₂ b‖ ≤ B₂ * t ^ (-(j : ℝ)))
    (hH_bd : ∀ k ≤ 2 * m, ∀ w : Amb d, ‖iteratedFDeriv ℝ k H w‖ ≤ M_H * t ^ (-(k : ℝ))) :
    |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => φ₁ a * φ₂ b * H (a - b))| ≤
      (2 ^ m : ℝ) ^ 2 * C₁ * C₂ * B₁ * B₂ * M_H * t ^ (2 * ((d : ℝ) - p)) := by
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have ht_pos : 0 < t := by linarith
  have hK_cont : Continuous (Function.uncurry fun a b : Amb d => φ₁ a * φ₂ b * H (a - b)) :=
    ((hφ₁_cd.continuous.comp continuous_fst).mul (hφ₂_cd.continuous.comp continuous_snd)).mul
      (hH_cd.continuous.comp (continuous_fst.sub continuous_snd))
  have hK_diag : ∀ a : Amb d, φ₁ a * φ₂ a * H (a - a) = 0 := fun a => by rw [sub_self, hH_zero, mul_zero]
  rw [ptsDoubleOn_eq_iterated_ptsEvalOn hE₁.1 hE₂.1 hK_cont hK_diag]
  let g0 : Amb d → ℝ := fun a => ptsEvalOn d N n₂ pts₂ E₂ (fun b => φ₂ b * H (a - b))
  have hfactor : ptsEvalOn d N n₁ pts₁ E₁ (fun a => ptsEvalOn d N n₂ pts₂ E₂ (fun b => φ₁ a * φ₂ b * H (a - b))) =
      ptsEvalOn d N n₁ pts₁ E₁ (fun a => φ₁ a * g0 a) := by
    refine ptsEvalOn_congr fun y _ => ?_
    dsimp only [g0, ptsEvalOn]
    have h1 : (∑ j : Fin n₂, E₂.indicator (fun b => φ₁ (R • (y : Amb d)) * φ₂ b * H (R • (y : Amb d) - b))
        (R • (pts₂ j : Amb d))) =
        φ₁ (R • (y : Amb d)) * ∑ j : Fin n₂, E₂.indicator (fun b => φ₂ b * H (R • (y : Amb d) - b))
          (R • (pts₂ j : Amb d)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
      · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj]; ring
      · rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem hj, mul_zero]
    have h2 : ∫ y₂ : S d, E₂.indicator (fun b => φ₁ (R • (y : Amb d)) * φ₂ b * H (R • (y : Amb d) - b))
        (R • (y₂ : Amb d)) ∂(sigma d) =
        φ₁ (R • (y : Amb d)) * ∫ y₂ : S d, E₂.indicator (fun b => φ₂ b * H (R • (y : Amb d) - b))
          (R • (y₂ : Amb d)) ∂(sigma d) := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun y₂ => ?_)
      dsimp only
      by_cases hj : R • (y₂ : Amb d) ∈ E₂
      · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj]; ring
      · rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem hj, mul_zero]
    rw [h1, h2]; ring
  rw [hfactor]
  set S₂ : Set (S d) := {y : S d | R • (y : Amb d) ∈ E₂}
  have hS₂_meas : MeasurableSet S₂ := (continuous_subtype_val.const_smul R).measurable hE₂.1
  let μ₂ : Measure (S d) := (sigma d).restrict S₂
  let g_int : Amb d → ℝ := fun a => ∫ y : S d, φ₂ (R • (y : Amb d)) * H (a - R • (y : Amb d)) ∂μ₂
  let g_sum : Amb d → ℝ := fun a => ∑ j : Fin n₂,
    E₂.indicator (fun b => φ₂ b * H (a - b)) (R • (pts₂ j : Amb d))
  have hg0_eq : g0 = fun a => g_sum a - (N : ℝ) * g_int a := by
    ext a; dsimp only [g0, g_sum, g_int, ptsEvalOn, μ₂]; congr 2
    rw [← integral_indicator hS₂_meas]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : R • (y : Amb d) ∈ E₂
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ S₂ from hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ S₂ from hy)]
  have hH_m : ContDiff ℝ (m : ℕ) H := hH_cd.of_le (by exact_mod_cast (show m ≤ 2 * m by omega))
  have hH_shift_cd : ∀ b : Amb d, ContDiff ℝ (m : ℕ) (fun a => φ₂ b * H (a - b)) := fun b =>
    contDiff_const.mul (hH_m.comp (contDiff_id.sub contDiff_const))
  have hH_shift_deriv : ∀ (i : ℕ), i ≤ m → ∀ (a b : Amb d),
      iteratedFDeriv ℝ i (fun a' => φ₂ b * H (a' - b)) a = φ₂ b • iteratedFDeriv ℝ i H (a - b) := by
    intro i hi a b
    have hcd1 : ContDiffAt ℝ i (fun a' => H (a' - b)) a :=
      (hH_m.comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le (by exact_mod_cast hi)
    have h1 := iteratedFDeriv_const_smul_apply' (i := i) (a := φ₂ b) (x := a) hcd1
    have h2 : iteratedFDeriv ℝ i (fun a' => H (a' - b)) a = iteratedFDeriv ℝ i H (a - b) := by
      have hsub : (fun a' => H (a' - b)) = fun a' => H (a' + (-b)) := by ext a'; simp [sub_eq_add_neg]
      rw [hsub]; simpa [sub_eq_add_neg] using iteratedFDeriv_comp_add_right i (-b) a (f := H)
    change iteratedFDeriv ℝ i (fun a' => φ₂ b • H (a' - b)) a = _
    rw [h1, h2]
  have hφ₂_zero : ∀ b : Amb d, |φ₂ b| ≤ B₂ := fun b => by
    have := hφ₂_bd 0 (Nat.zero_le m) b
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using this
  have hg_sum_cd : ContDiff ℝ (m : ℕ) g_sum :=
    ContDiff.sum fun j _ => by
      by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
      · simp only [Set.indicator_of_mem hj]; exact hH_shift_cd _
      · simp only [Set.indicator_of_notMem hj]; exact contDiff_const
  have hsmul_R : Continuous (fun y : S d => R • (y : Amb d)) := continuous_subtype_val.const_smul R
  have hg_int_info := contDiffOn_integral_finiteMeasure (μ := μ₂) (s := Set.univ) isOpen_univ
    (m := m) (f := fun a (y : S d) => φ₂ (R • (y : Amb d)) * H (a - R • (y : Amb d)))
    (M := fun i => B₂ * M_H * t ^ (-(i : ℝ)))
    (fun y => (hH_shift_cd (R • (y : Amb d))).contDiffOn)
    (fun a _ i hi => by
      have heq : (fun y : S d => iteratedFDeriv ℝ i (fun z => φ₂ (R • (y : Amb d)) * H (z - R • (y : Amb d))) a) =
          fun y : S d => φ₂ (R • (y : Amb d)) • iteratedFDeriv ℝ i H (a - R • (y : Amb d)) :=
        funext fun y => hH_shift_deriv i hi a (R • (y : Amb d))
      rw [heq]
      have hH_cont_i : Continuous (iteratedFDeriv ℝ i H) :=
        hH_m.continuous_iteratedFDeriv (by exact_mod_cast hi)
      exact ((hφ₂_cd.continuous.comp hsmul_R).smul
        (hH_cont_i.comp (continuous_const.sub hsmul_R))).aestronglyMeasurable)
    (fun y a _ i hi => by
      rw [hH_shift_deriv i hi a (R • (y : Amb d)), norm_smul, Real.norm_eq_abs]
      calc |φ₂ (R • (y : Amb d))| * ‖iteratedFDeriv ℝ i H (a - R • (y : Amb d))‖
          ≤ B₂ * (M_H * t ^ (-(i : ℝ))) :=
            mul_le_mul (hφ₂_zero _) (hH_bd i (by omega) _) (norm_nonneg _) hB₂
        _ = B₂ * M_H * t ^ (-(i : ℝ)) := by ring)
  have hg_int_cd : ContDiff ℝ (m : ℕ) g_int := contDiffOn_univ.mp hg_int_info.1
  have hg0_cd : ContDiff ℝ (m : ℕ) g0 := by
    rw [hg0_eq]; exact hg_sum_cd.sub (contDiff_const.mul hg_int_cd)
  have hg0_bd : ∀ i ≤ m, ∀ a : Amb d,
      ‖iteratedFDeriv ℝ i g0 a‖ ≤ ((2 ^ m : ℝ) * C₂ * B₂ * M_H * t ^ ((d : ℝ) - p)) * t ^ (-(i : ℝ)) := by
    intro i hi a
    refine ContinuousMultilinearMap.opNorm_le_bound (by have := hE₂.2.1; positivity) fun v => ?_
    have hsum_d : iteratedFDeriv ℝ i g_sum a v =
        ∑ j : Fin n₂, E₂.indicator (fun b => φ₂ b * iteratedFDeriv ℝ i H (a - b) v) (R • (pts₂ j : Amb d)) := by
      have hs := iteratedFDeriv_sum (u := Finset.univ)
        (f := fun j a' => E₂.indicator (fun b => φ₂ b * H (a' - b)) (R • (pts₂ j : Amb d)))
        (i := i) (fun j _ => by
          by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
          · simp only [Set.indicator_of_mem hj]; exact (hH_shift_cd _).of_le (by exact_mod_cast hi)
          · simp only [Set.indicator_of_notMem hj]; exact contDiff_const)
      change iteratedFDeriv ℝ i (fun a' => ∑ j : Fin n₂,
        E₂.indicator (fun b => φ₂ b * H (a' - b)) (R • (pts₂ j : Amb d))) a v = _
      rw [hs, Finset.sum_apply, sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
      · simp only [Set.indicator_of_mem hj, hH_shift_deriv i hi a (R • (pts₂ j : Amb d)),
          smul_apply, smul_eq_mul]
      · simp only [Set.indicator_of_notMem hj]
        cases i with
        | zero => simp
        | succ i' => rw [iteratedFDeriv_const_zero_of_pos (by omega)]; simp
    have hint_d : iteratedFDeriv ℝ i g_int a v =
        ∫ y : S d, E₂.indicator (fun b => φ₂ b * iteratedFDeriv ℝ i H (a - b) v) (R • (y : Amb d)) ∂(sigma d) := by
      have hd := iteratedFDeriv_integral_finiteMeasure_apply (μ := μ₂) (s := Set.univ) isOpen_univ
        (m := m) (f := fun a' (y : S d) => φ₂ (R • (y : Amb d)) * H (a' - R • (y : Amb d)))
        (M := fun i => B₂ * M_H * t ^ (-(i : ℝ)))
        (fun y => (hH_shift_cd (R • (y : Amb d))).contDiffOn)
        (fun a' _ i' hi' => by
          have heq : (fun y : S d => iteratedFDeriv ℝ i' (fun z => φ₂ (R • (y : Amb d)) * H (z - R • (y : Amb d))) a') =
              fun y : S d => φ₂ (R • (y : Amb d)) • iteratedFDeriv ℝ i' H (a' - R • (y : Amb d)) :=
            funext fun y => hH_shift_deriv i' hi' a' (R • (y : Amb d))
          rw [heq]
          exact ((hφ₂_cd.continuous.comp hsmul_R).smul
            ((hH_m.continuous_iteratedFDeriv (by exact_mod_cast hi')).comp
              (continuous_const.sub hsmul_R))).aestronglyMeasurable)
        (fun y a' _ i' hi' => by
          rw [hH_shift_deriv i' hi' a' (R • (y : Amb d)), norm_smul, Real.norm_eq_abs]
          calc |φ₂ (R • (y : Amb d))| * ‖iteratedFDeriv ℝ i' H (a' - R • (y : Amb d))‖
              ≤ B₂ * (M_H * t ^ (-(i' : ℝ))) :=
                mul_le_mul (hφ₂_zero _) (hH_bd i' (by omega) _) (norm_nonneg _) hB₂
            _ = B₂ * M_H * t ^ (-(i' : ℝ)) := by ring)
        (Set.mem_univ a) hi v
      dsimp only [g_int, μ₂] at hd ⊢
      rw [hd, ← integral_indicator hS₂_meas]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      by_cases hy : R • (y : Amb d) ∈ E₂
      · simp only [Set.indicator_of_mem (show y ∈ S₂ from hy), Set.indicator_of_mem hy,
          hH_shift_deriv i hi a (R • (y : Amb d)), smul_apply, smul_eq_mul]
      · rw [Set.indicator_of_notMem (show y ∉ S₂ from hy), Set.indicator_of_notMem hy]
    have hg0_d : iteratedFDeriv ℝ i g0 a v =
        ptsEvalOn d N n₂ pts₂ E₂ (fun b => φ₂ b * iteratedFDeriv ℝ i H (a - b) v) := by
      have hsub := congr_fun (iteratedFDeriv_sub (hg_sum_cd.of_le (by exact_mod_cast hi))
        (((contDiff_const (c := (N : ℝ))).mul hg_int_cd).of_le (by exact_mod_cast hi))) a
      have hsmul := iteratedFDeriv_const_smul_apply' (i := i) (a := (N : ℝ)) (x := a)
        (hg_int_cd.contDiffAt.of_le (by exact_mod_cast hi))
      have h1 : iteratedFDeriv ℝ i g0 a = iteratedFDeriv ℝ i g_sum a - (N : ℝ) • iteratedFDeriv ℝ i g_int a := by
        rw [hg0_eq]; change iteratedFDeriv ℝ i (g_sum - fun a' => (N : ℝ) * g_int a') a = _
        rw [hsub, Pi.sub_apply]; exact congr_arg (iteratedFDeriv ℝ i g_sum a - ·) hsmul
      rw [h1, sub_apply, smul_apply, smul_eq_mul,
        hsum_d, hint_d]
      rfl
    rw [Real.norm_eq_abs, hg0_d]
    set P : ℝ := ∏ r : Fin i, ‖v r‖
    have hP_nn : 0 ≤ P := Finset.prod_nonneg fun r _ => norm_nonneg _
    let evalV : (ContinuousMultilinearMap ℝ (fun _ : Fin i => Amb d) ℝ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun T => T v
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl } P (fun T => by rw [mul_comm]; exact T.le_opNorm v)
    have hevalV_norm : ‖evalV‖ ≤ P :=
      ContinuousLinearMap.opNorm_le_bound _ hP_nn fun T => by
        change |T v| ≤ P * ‖T‖; rw [mul_comm, ← Real.norm_eq_abs]; exact T.le_opNorm v
    let Hv : Amb d → ℝ := fun b => evalV (iteratedFDeriv ℝ i H (a - b))
    have hHi_cd : ContDiff ℝ (m : ℕ) (iteratedFDeriv ℝ i H) := by
      have hle : ((m : ℕ) : ℕ∞ω) + (i : ℕ) ≤ ((2 * m : ℕ) : ℕ∞ω) := by
        have : m + i ≤ 2 * m := by omega
        exact_mod_cast this
      exact hH_cd.iteratedFDeriv_right hle
    have hHv_cd : ContDiff ℝ (m : ℕ) Hv := evalV.contDiff.comp (hHi_cd.comp (contDiff_const.sub contDiff_id))
    have hHv_bd : ∀ j ≤ m, ∀ b : Amb d,
        ‖iteratedFDeriv ℝ j Hv b‖ ≤ (P * M_H * t ^ (-(i : ℝ))) * t ^ (-(j : ℝ)) := by
      intro j hj b
      have hclm := evalV.norm_iteratedFDeriv_comp_left
        ((hHi_cd.comp ((contDiff_const (c := a)).sub contDiff_id)).contDiffAt (x := b)) (n := j) (by exact_mod_cast hj)
      change ‖iteratedFDeriv ℝ j (evalV ∘ fun b' => iteratedFDeriv ℝ i H (a - b')) b‖ ≤ _
      refine hclm.trans ?_
      have hsub_eq : ‖iteratedFDeriv ℝ j (fun b' => iteratedFDeriv ℝ i H (a - b')) b‖ =
          ‖iteratedFDeriv ℝ (j + i) H (a - b)‖ := by
        have hcomp_sub : iteratedFDeriv ℝ j (fun b' => iteratedFDeriv ℝ i H (a - b')) b =
            (-1 : ℝ) ^ j • iteratedFDeriv ℝ j (iteratedFDeriv ℝ i H) (a - b) := by
          have h1 : (fun b' => iteratedFDeriv ℝ i H (a - b')) =
              fun b' => (fun w => iteratedFDeriv ℝ i H (a + w)) ((-1 : ℝ) • b') := by
            ext b'; simp [sub_eq_add_neg]
          rw [h1]
          have hc := congr_fun (iteratedFDeriv_comp_const_smul (i := j) (-1 : ℝ)
            ((hHi_cd.comp ((contDiff_const (c := a)).add contDiff_id)).of_le (by exact_mod_cast hj))) b
          have hadd := iteratedFDeriv_comp_add_left (𝕜 := ℝ) j a ((-1 : ℝ) • b) (f := iteratedFDeriv ℝ i H)
          simpa [sub_eq_add_neg] using hc.trans (congr_arg ((-1 : ℝ) ^ j • ·) hadd)
        have hnest : ∀ (k l : ℕ) (g : Amb d → ℝ) (w : Amb d),
            ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ l g) w‖ = ‖iteratedFDeriv ℝ (k + l) g w‖ := by
          intro k
          induction k with
          | zero => intro l g w; rw [norm_iteratedFDeriv_zero, zero_add]
          | succ k ih =>
            intro l g w
            rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
              fderiv_iteratedFDeriv, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, ih (l + 1),
              show k + (l + 1) = k + 1 + l by omega]
        rw [hcomp_sub, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          hnest]
      change ‖evalV‖ * ‖iteratedFDeriv ℝ j (fun b' => iteratedFDeriv ℝ i H (a - b')) b‖ ≤ _
      rw [hsub_eq]
      have hpow : t ^ (-((j + i : ℕ) : ℝ)) = t ^ (-(i : ℝ)) * t ^ (-(j : ℝ)) := by
        rw [← Real.rpow_add ht_pos]; congr 1; push_cast; ring
      calc ‖evalV‖ * ‖iteratedFDeriv ℝ (j + i) H (a - b)‖
          ≤ P * (M_H * t ^ (-((j + i : ℕ) : ℝ))) :=
            mul_le_mul hevalV_norm (hH_bd (j + i) (by omega) _) (norm_nonneg _) hP_nn
        _ = (P * M_H * t ^ (-(i : ℝ))) * t ^ (-(j : ℝ)) := by rw [hpow]; ring
    have hprod_bd : ∀ j ≤ m, ∀ b : Amb d,
        ‖iteratedFDeriv ℝ j (fun b' => φ₂ b' * Hv b') b‖ ≤
          ((2 ^ m : ℝ) * B₂ * (P * M_H * t ^ (-(i : ℝ)))) * t ^ (-(j : ℝ)) :=
      fun j hj b => norm_iteratedFDeriv_mul_rescaled ht_pos hB₂ (by positivity) hφ₂_cd hHv_cd
        hφ₂_bd hHv_bd hj b
    have hcnt2 := hE₂.2.2 x₂ t ((2 ^ m : ℝ) * B₂ * (P * M_H * t ^ (-(i : ℝ)))) (fun b => φ₂ b * Hv b)
      hx₂ ht1 ht3 (by positivity) (hφ₂_cd.mul hHv_cd)
      (fun b hb => by simp [hφ₂_supp b hb]) hprod_bd
    refine hcnt2.trans_eq ?_; ring
  have hprod1_bd : ∀ i ≤ m, ∀ a : Amb d,
      ‖iteratedFDeriv ℝ i (fun a' => φ₁ a' * g0 a') a‖ ≤
        ((2 ^ m : ℝ) * B₁ * ((2 ^ m : ℝ) * C₂ * B₂ * M_H * t ^ ((d : ℝ) - p))) * t ^ (-(i : ℝ)) :=
    fun i hi a => norm_iteratedFDeriv_mul_rescaled ht_pos hB₁ (by have := hE₂.2.1; positivity)
      hφ₁_cd hg0_cd hφ₁_bd hg0_bd hi a
  have hcnt1 := hE₁.2.2 x₁ t ((2 ^ m : ℝ) * B₁ * ((2 ^ m : ℝ) * C₂ * B₂ * M_H * t ^ ((d : ℝ) - p)))
    (fun a => φ₁ a * g0 a) hx₁ ht1 ht3 (by have := hE₂.2.1; positivity)
    (hφ₁_cd.mul hg0_cd) (fun a ha => by simp [hφ₁_supp a ha]) hprod1_bd
  refine hcnt1.trans_eq ?_
  have h2pow : t ^ ((d : ℝ) - p) * t ^ ((d : ℝ) - p) = t ^ (2 * ((d : ℝ) - p)) := by
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  calc C₁ * ((2 ^ m : ℝ) * B₁ * ((2 ^ m : ℝ) * C₂ * B₂ * M_H * t ^ ((d : ℝ) - p))) * t ^ ((d : ℝ) - p)
      = (2 ^ m : ℝ) ^ 2 * C₁ * C₂ * B₁ * B₂ * M_H * (t ^ ((d : ℝ) - p) * t ^ ((d : ℝ) - p)) := by ring
    _ = (2 ^ m : ℝ) ^ 2 * C₁ * C₂ * B₁ * B₂ * M_H * t ^ (2 * ((d : ℝ) - p)) := by rw [h2pow]


end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy
