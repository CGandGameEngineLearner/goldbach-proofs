import Mathlib
import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.FreeBoson

open scoped BigOperators Real ComplexConjugate
open Filter Topology MeasureTheory

namespace Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit

open Conjectures.EdgePublic.FerroSingleDeficitEntropy

noncomputable section

/-! ### 3D Bose integral, disjoint-cube step function, `log_Zstar_le`, and Riemann limit `m0 * u^{3/2} → xc` -/

def boseIntegrand (c : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (Real.exp (c * ∑ i : Fin 3, (y i) ^ 2) - 1)⁻¹

lemma boseIntegrand_nonneg {c : ℝ} (hc : 0 < c) (y : Fin 3 → ℝ) : 0 ≤ boseIntegrand c y := by
  unfold boseIntegrand
  have hsum : 0 ≤ ∑ i : Fin 3, (y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hge : 1 ≤ Real.exp (c * ∑ i : Fin 3, (y i) ^ 2) := Real.one_le_exp (mul_nonneg hc.le hsum)
  exact inv_nonneg.mpr (sub_nonneg.mpr hge)

/-- Integrability of `y ↦ (exp(c |y|²) - 1)⁻¹` on `Fin 3 → ℝ` for `c > 0`, via AM-GM product majorant. -/
lemma integrable_boseIntegrand {c : ℝ} (hc : 0 < c) :
    Integrable (boseIntegrand c) (volume : Measure (Fin 3 → ℝ)) := by
  -- 1D integrable function g(t) = (if |t| ≤ 1 then |t|^{-2/3} else 0) + exp(-c t^2 / 2)
  let g1 : ℝ → ℝ := fun t => if |t| ≤ 1 then |t| ^ (-(2 : ℝ) / 3) else 0
  let g2 : ℝ → ℝ := fun t => Real.exp (-(c / 2) * t ^ 2)
  let g : ℝ → ℝ := fun t => g1 t + g2 t
  have hg1_int : Integrable g1 volume := by
    have hIcc : IntegrableOn (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) (Set.Icc (-1 : ℝ) 1) volume := by
      have hpos : IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ) / 3)) (Set.Ioc (0 : ℝ) 1) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(2 : ℝ) / 3)).1
      have hpos' : IntegrableOn (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) (Set.Icc (0 : ℝ) 1) volume :=
        (hpos.congr_fun (fun t ht => by rw [abs_of_pos ht.1]) measurableSet_Ioc).congr_set_ae Ioc_ae_eq_Icc.symm
      have hneg' : IntegrableOn (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) (Set.Icc (-1 : ℝ) 0) volume := by
        have hcomp := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Icc (0 : ℝ) 1)).mpr hpos'
        have hpre : (fun x : ℝ => -x) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (-1 : ℝ) 0 := by
          ext t; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        rw [hpre] at hcomp
        exact hcomp.congr_fun (fun t _ => by simp) measurableSet_Icc
      have hunion : Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 0 ∪ Set.Icc (0 : ℝ) 1 := by
        ext t; simp only [Set.mem_Icc, Set.mem_union]
        constructor
        · intro ⟨h1, h2⟩; rcases le_total t 0 with ht | ht
          · exact Or.inl ⟨h1, ht⟩
          · exact Or.inr ⟨ht, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
      rw [hunion]
      exact hneg'.union hpos'
    have hmeas : MeasurableSet (Set.Icc (-1 : ℝ) 1) := measurableSet_Icc
    rw [← integrable_indicator_iff hmeas] at hIcc
    refine hIcc.congr (Eventually.of_forall fun t => ?_)
    by_cases h : |t| ≤ 1
    · have ht : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp h
      simp [g1, h, Set.indicator_of_mem ht]
    · have ht : t ∉ Set.Icc (-1 : ℝ) 1 := fun hm => h (abs_le.mpr hm)
      simp [g1, h, Set.indicator_of_notMem ht]
  have hg2_int : Integrable g2 volume := integrable_exp_neg_mul_sq (by positivity : 0 < c / 2)
  have hg_int : Integrable g volume := hg1_int.add hg2_int
  -- Product on Fin 3 → ℝ via Fubini / Measure.pi
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    { toFun := fun y => (y 0, (y 1, y 2))
      invFun := fun p i => if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
      left_inv := fun y => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl
      measurable_toFun := (measurable_pi_apply 0).prodMk
        ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
      measurable_invFun := by
        refine Measurable.of_eval fun i => ?_
        fin_cases i
        · exact measurable_fst
        · exact measurable_fst.comp measurable_snd
        · exact measurable_snd.comp measurable_snd }
  have hmp : MeasurePreserving e volume (volume.prod (volume.prod volume)) := by
    have heq : Measure.map e volume = volume.prod (volume.prod volume) := by
      have hsymm : Measure.map e.symm (volume.prod (volume.prod volume)) = volume := by
        symm
        refine Measure.pi_eq fun s hs => ?_
        rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
        have hpre : e.symm ⁻¹' Set.univ.pi s = s 0 ×ˢ (s 1 ×ˢ s 2) := by
          ext ⟨a, b, c'⟩
          simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, e]
          constructor
          · intro h; exact ⟨h 0, h 1, h 2⟩
          · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
        rw [hpre, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three, mul_assoc]
      rw [← hsymm, Measure.map_map e.measurable e.symm.measurable]
      simp
    exact ⟨e.measurable, heq⟩
  have hprod_int : Integrable (fun y : Fin 3 → ℝ => ∏ i : Fin 3, g (y i)) volume := by
    have h2 : Integrable (fun p : ℝ × ℝ => g p.1 * g p.2) (volume.prod volume) := hg_int.mul_prod hg_int
    have h3 : Integrable (fun p : ℝ × (ℝ × ℝ) => g p.1 * (g p.2.1 * g p.2.2))
        (volume.prod (volume.prod volume)) := hg_int.mul_prod h2
    have hpull := hmp.integrable_comp_of_integrable h3
    refine hpull.congr (Eventually.of_forall fun y => ?_)
    simp [e, Fin.prod_univ_three, mul_assoc]
  -- Pointwise domination a.e. (off the coordinate hyperplanes, or everywhere on y ≠ 0!)
  -- Constant factor: C = 1/c + 2
  have hmeas_bose : AEStronglyMeasurable (boseIntegrand c) volume := by
    unfold boseIntegrand
    have hcont : Continuous (fun y : Fin 3 → ℝ => Real.exp (c * ∑ i : Fin 3, (y i) ^ 2) - 1) := by
      continuity
    exact hcont.measurable.inv.aestronglyMeasurable
  refine Integrable.mono' (hprod_int.const_mul (1 / c)) hmeas_bose ?_
  -- Measure zero set: {y | ∃ i, y i = 0}
  have hae : ∀ᵐ y : Fin 3 → ℝ ∂volume, ∀ i : Fin 3, y i ≠ 0 := by
    have h1 : ∀ i : Fin 3, ∀ᵐ y : Fin 3 → ℝ ∂volume, y i ≠ 0 := by
      intro i
      rw [ae_iff]
      have hset : {y : Fin 3 → ℝ | ¬ y i ≠ 0} = (fun y : Fin 3 → ℝ => y i) ⁻¹' {0} := by
        ext y; simp
      rw [hset]
      have hsub : ((fun y : Fin 3 → ℝ => y i) ⁻¹' {0} : Set (Fin 3 → ℝ)) =
          (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) : Set (Fin 3 → ℝ)) := by
        ext y; simp
      rw [hsub]
      refine MeasureTheory.Measure.addHaar_submodule volume _ ?_
      intro htop
      have hmem : (fun _ : Fin 3 => (1 : ℝ)) ∈
          LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) := by
        rw [htop]; trivial
      simp at hmem
    exact ae_all_iff.mpr h1
  filter_upwards [hae] with y hy
  rw [Real.norm_of_nonneg (boseIntegrand_nonneg hc y)]
  set S : ℝ := ∑ i : Fin 3, (y i) ^ 2
  have hSpos : 0 < S := by
    have h0 : 0 < (y 0) ^ 2 := sq_pos_of_ne_zero (hy 0)
    have hle : (y 0) ^ 2 ≤ S := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
    linarith
  have hg_nn : ∀ i : Fin 3, 0 ≤ g (y i) := fun i => by
    dsimp [g, g1, g2]; split_ifs <;> positivity
  by_cases hcube : ∀ i : Fin 3, |y i| ≤ 1
  · -- Inside [-1, 1]^3: (e^{c S} - 1)^{-1} ≤ (c S)^{-1} ≤ (1/(3 c)) * ∏ |y i|^{-2/3} ≤ (1/(3 c)) * ∏ g(y i)
    have hexp : c * S ≤ Real.exp (c * S) - 1 := by linarith [Real.add_one_le_exp (c * S)]
    have h1 : boseIntegrand c y ≤ (c * S)⁻¹ :=
      inv_anti₀ (mul_pos hc hSpos) hexp
    -- AM-GM: 3 * (|y 0|^2 * |y 1|^2 * |y 2|^2)^{1/3} ≤ |y 0|^2 + |y 1|^2 + |y 2|^2 = S
    have hamgm : 3 * (∏ i : Fin 3, |y i| ^ ((2 : ℝ) / 3)) ≤ S := by
      have hgeom := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
        (w := fun _ : Fin 3 => (1 / 3 : ℝ)) (z := fun i : Fin 3 => (y i) ^ 2)
        (fun _ _ => by norm_num) (by simp) (fun _ _ => sq_nonneg _)
      have hp : ∀ i : Fin 3, ((y i) ^ 2) ^ ((1 / 3 : ℝ)) = |y i| ^ ((2 : ℝ) / 3) := by
        intro i
        rw [← sq_abs, ← Real.rpow_natCast |y i| 2, ← Real.rpow_mul (abs_nonneg _)]
        norm_num
      simp_rw [hp, ← Finset.mul_sum] at hgeom
      linarith
    have hprod_pos : 0 < ∏ i : Fin 3, |y i| ^ ((2 : ℝ) / 3) :=
      Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (abs_pos.mpr (hy i)) _
    have h2 : (c * S)⁻¹ ≤ (1 / (3 * c)) * ∏ i : Fin 3, |y i| ^ (-(2 : ℝ) / 3) := by
      have h3 : 3 * c * (∏ i : Fin 3, |y i| ^ ((2 : ℝ) / 3)) ≤ c * S := by nlinarith
      have hinv := inv_anti₀ (by positivity) h3
      have hrw : (3 * c * ∏ i : Fin 3, |y i| ^ ((2 : ℝ) / 3))⁻¹ =
          (1 / (3 * c)) * ∏ i : Fin 3, |y i| ^ (-(2 : ℝ) / 3) := by
        rw [mul_inv, one_div, ← Finset.prod_inv_distrib]
        congr 1; refine Finset.prod_congr rfl fun i _ => ?_
        rw [neg_div, Real.rpow_neg (abs_nonneg _)]
      rwa [hrw] at hinv
    have h3 : (∏ i : Fin 3, |y i| ^ (-(2 : ℝ) / 3)) ≤ ∏ i : Fin 3, g (y i) := by
      gcongr with i _
      have hi : |y i| ≤ 1 := hcube i
      dsimp [g, g1, g2]
      simp only [hi, ↓reduceIte]
      linarith [Real.exp_pos (-(c / 2) * (y i) ^ 2)]
    have hmax : 1 / (3 * c) ≤ 1 / c := by
      have h3c : 0 < 3 * c := by positivity
      exact div_le_div_of_nonneg_left (by norm_num) hc (by linarith)
    calc boseIntegrand c y
        ≤ (1 / (3 * c)) * ∏ i : Fin 3, |y i| ^ (-(2 : ℝ) / 3) := h1.trans h2
      _ ≤ (1 / (3 * c)) * ∏ i : Fin 3, g (y i) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ (1 / c) * ∏ i : Fin 3, g (y i) :=
          mul_le_mul_of_nonneg_right hmax (Finset.prod_nonneg fun i _ => hg_nn i)
  · -- Outside [-1, 1]^3: S ≥ 1, so e^{c S} - 1 ≥ (1 - e^{-c}) e^{c S}? Better:
    --   e^{c S} - 1 = e^{c S / 2} (e^{c S / 2} - e^{-c S / 2}) ≥ e^{c S / 2} * (c S) ≥ c * e^{c S / 2}
    --   WAIT: if c is small, 1/c could be > 2! Wait: max (1/(3c)) 2 vs 1/c!
    --   Use `max (1 / c) 2`! Wait: check `1 / (3 * c) ≤ 1 / c`! Even cleaner: use `1 / c` for BOTH!
    --   CHECK: e^{c S} - 1 ≥ c S * e^{c S / 2} (since e^{a/2} - e^{-a/2} ≥ a for all a ≥ 0!)
    --   Wait: for S ≥ 1: (e^{c S} - 1)^{-1} ≤ (c * S * e^{c S / 2})^{-1} ≤ (1 / c) * e^{-c S / 2}!!
    --   AND (1 / (3 * c)) ≤ (1 / c) too!!
    push Not at hcube
    obtain ⟨i0, hi0⟩ := hcube
    have hS1 : 1 ≤ S := by
      have hsq : 1 ≤ (y i0) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (y i0)]
      exact hsq.trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i0))
    -- Wait: we used `max (1/(3*c)) 2` in `refine Integrable.mono'`! Let's fix it to `1 / c`?
    -- Check: if c = 1, 1/c = 1, 1/(3c) = 1/3 ≤ 1/c! YES! `1 / c` works for ALL c > 0!!
    have hcs : c * S * Real.exp (c * S / 2) ≤ Real.exp (c * S) - 1 := by
      -- Prove e^a - 1 ≥ a * e^{a/2}, i.e., e^{a/2} - e^{-a/2} ≥ a for a ≥ 0
      set a := c * S
      have ha : 0 ≤ a := by positivity
      have hmon : MonotoneOn (fun t : ℝ => Real.exp t - Real.exp (-t) - 2 * t) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact ((Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).sub
            (continuous_const.mul continuous_id)).continuousOn
        · exact ((Real.differentiable_exp.sub (Real.differentiable_exp.comp differentiable_neg)).sub
            ((differentiable_const _).mul differentiable_id)).differentiableOn
        · intro t _
          have hd : HasDerivAt (fun s : ℝ => Real.exp s - Real.exp (-s) - 2 * s)
              (Real.exp t + Real.exp (-t) - 2) t := by
            have d1 : HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
            have d2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
              HasDerivAt.comp t (Real.hasDerivAt_exp (-t)) (hasDerivAt_neg t)
            have d3 : HasDerivAt (fun s : ℝ => 2 * s) (2 * 1) t := (hasDerivAt_id t).const_mul 2
            convert (d1.fun_sub d2).fun_sub d3 using 1; ring
          rw [hd.deriv, Real.exp_neg]
          have hpos' : 0 < Real.exp t := Real.exp_pos t
          have : Real.exp t + (Real.exp t)⁻¹ - 2 = (Real.exp t - 1) ^ 2 / Real.exp t := by
            field_simp [hpos'.ne']; ring
          rw [this]; positivity
      have h0 := hmon (Set.mem_Ici.mpr le_rfl) (by linarith : (0 : ℝ) ≤ a / 2) (by linarith)
      simp at h0
      have hmul := mul_le_mul_of_nonneg_right (show a ≤ Real.exp (a / 2) - Real.exp (-(a / 2)) by linarith)
        (Real.exp_pos (a / 2)).le
      have hprod : (Real.exp (a / 2) - Real.exp (-(a / 2))) * Real.exp (a / 2) = Real.exp a - 1 := by
        rw [sub_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf; simp; ring
      linarith
    have h1 : boseIntegrand c y ≤ (1 / c) * Real.exp (-(c / 2) * S) := by
      have h2 : c * Real.exp (c * S / 2) ≤ Real.exp (c * S) - 1 := by
        calc c * Real.exp (c * S / 2)
            ≤ c * S * Real.exp (c * S / 2) :=
              mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos (c * S / 2)).le
          _ ≤ Real.exp (c * S) - 1 := hcs
      have hinv := inv_anti₀ (by positivity) h2
      have hrw : (c * Real.exp (c * S / 2))⁻¹ = (1 / c) * Real.exp (-(c / 2) * S) := by
        rw [mul_inv, one_div, ← Real.exp_neg]; congr 2; ring
      rwa [hrw] at hinv
    have hexp_prod : Real.exp (-(c / 2) * S) = ∏ i : Fin 3, g2 (y i) := by
      dsimp [g2, S]
      rw [Finset.mul_sum, Real.exp_sum]
    have hprod_le : (∏ i : Fin 3, g2 (y i)) ≤ ∏ i : Fin 3, g (y i) := by
      gcongr with i _
      dsimp [g, g1, g2]
      have : 0 ≤ (if |y i| ≤ 1 then |y i| ^ (-(2 : ℝ) / 3) else 0) := by split_ifs <;> positivity
      linarith
    rw [hexp_prod] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))

/-- Scaled step function representing `m0 l t * u^{3/2}` as an exact integral on `Fin 3 → ℝ`. -/
def m0Cube (h : ℝ) (k : Fin 3 → ℤ) : Set (Fin 3 → ℝ) :=
  Set.univ.pi fun i => Set.Ico (h * ((k i : ℝ) - 1 / 2)) (h * ((k i : ℝ) + 1 / 2))

lemma volume_m0Cube {h : ℝ} (hh : 0 < h) (k : Fin 3 → ℤ) :
    (volume (m0Cube h k)).toReal = h ^ 3 := by
  unfold m0Cube
  rw [volume_pi_pi]
  simp only [Real.volume_Ico]
  have hsub : ∀ i : Fin 3, h * ((k i : ℝ) + 1 / 2) - h * ((k i : ℝ) - 1 / 2) = h := fun i => by ring
  simp_rw [hsub, ENNReal.toReal_prod, ENNReal.toReal_ofReal hh.le]
  simp

lemma m0Cube_disjoint {h : ℝ} (hh : 0 < h) {k₁ k₂ : Fin 3 → ℤ} (hne : k₁ ≠ k₂) :
    Disjoint (m0Cube h k₁) (m0Cube h k₂) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, k₁ i ≠ k₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have h1 := hy1 i (Set.mem_univ i)
  have h2 := hy2 i (Set.mem_univ i)
  simp only [Set.mem_Ico] at h1 h2
  have h1a : (k₁ i : ℝ) - 1 / 2 ≤ y i / h := (le_div_iff₀ hh).mpr (by linarith [h1.1])
  have h1b : y i / h < (k₁ i : ℝ) + 1 / 2 := (div_lt_iff₀ hh).mpr (by linarith [h1.2])
  have h2a : (k₂ i : ℝ) - 1 / 2 ≤ y i / h := (le_div_iff₀ hh).mpr (by linarith [h2.1])
  have h2b : y i / h < (k₂ i : ℝ) + 1 / 2 := (div_lt_iff₀ hh).mpr (by linarith [h2.2])
  have hdiff : |(k₁ i : ℝ) - (k₂ i : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hge1 : (1 : ℝ) ≤ |(k₁ i : ℝ) - (k₂ i : ℝ)| := by
    have : (1 : ℤ) ≤ |k₁ i - k₂ i| := by
      have hne' : k₁ i - k₂ i ≠ 0 := sub_ne_zero.mpr hi
      rcases le_or_gt 0 (k₁ i - k₂ i) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
    exact_mod_cast this
  linarith

def m0Step (l : ℕ) (t : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  ∑ x : NonzeroX l, (m0Cube (Real.sqrt (t / R l ^ 2)) (cVec l x.1)).indicator
    (fun _ => (Real.exp (t * en l x.1) - 1)⁻¹) y

lemma integral_m0Step {l : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ y : Fin 3 → ℝ, m0Step l t y = m0 l t * (t / R l ^ 2) ^ ((3 : ℝ) / 2) := by
  set h := Real.sqrt (t / R l ^ 2)
  have hh : 0 < h := Real.sqrt_pos.mpr (div_pos ht (pow_pos (R_pos l) 2))
  have hh3 : h ^ 3 = (t / R l ^ 2) ^ ((3 : ℝ) / 2) := by
    dsimp only [h]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (div_pos ht (pow_pos (R_pos l) 2)).le]
    norm_num
  have hmeas : ∀ x : NonzeroX l, MeasurableSet (m0Cube h (cVec l x.1)) := fun x =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hfin : ∀ x : NonzeroX l, volume (m0Cube h (cVec l x.1)) < ⊤ := by
    intro x
    unfold m0Cube
    rw [volume_pi_pi]
    refine ENNReal.prod_lt_top fun i _ => ?_
    simp [Real.volume_Ico]
  have hint : ∀ x : NonzeroX l,
      Integrable ((m0Cube h (cVec l x.1)).indicator (fun _ => (Real.exp (t * en l x.1) - 1)⁻¹)) volume :=
    fun x => (integrableOn_const (hs := (hfin x).ne)).integrable_indicator (hmeas x)
  unfold m0Step
  rw [integral_finsetSum _ (fun x _ => hint x)]
  have hterm : ∀ x : NonzeroX l,
      (∫ y : Fin 3 → ℝ, (m0Cube h (cVec l x.1)).indicator (fun _ => (Real.exp (t * en l x.1) - 1)⁻¹) y) =
      (Real.exp (t * en l x.1) - 1)⁻¹ * h ^ 3 := by
    intro x
    rw [integral_indicator_const _ (hmeas x), smul_eq_mul, mul_comm,
      Measure.real_def, volume_m0Cube hh]
  simp_rw [hterm, ← Finset.sum_mul, hh3]
  congr 1
  rw [m0_eq_sum_modeQ]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold modeQ
  have he : Real.exp (t * en l x.1) ≠ 0 := (Real.exp_pos _).ne'
  rw [neg_mul, Real.exp_neg]; field_simp [he]

lemma m0Step_le_boseIntegrand {l : ℕ} {t : ℝ} (ht : 0 < t) (y : Fin 3 → ℝ) :
    m0Step l t y ≤ boseIntegrand 2 y := by
  set u := t / R l ^ 2
  set h := Real.sqrt u
  have hu : 0 < u := div_pos ht (pow_pos (R_pos l) 2)
  have hh : 0 < h := Real.sqrt_pos.mpr hu
  have hh2 : h ^ 2 = u := Real.sq_sqrt hu.le
  by_cases hex : ∃ x : NonzeroX l, y ∈ m0Cube h (cVec l x.1)
  · rcases hex with ⟨x, hx⟩
    have huniq : ∀ x' : NonzeroX l, x' ≠ x → y ∉ m0Cube h (cVec l x'.1) := by
      intro x' hx' hy'
      have hne : cVec l x'.1 ≠ cVec l x.1 := fun hEq => hx' (Subtype.ext (cVec_injective l hEq))
      exact Set.disjoint_left.mp (m0Cube_disjoint hh hne) hy' hx
    unfold m0Step
    rw [Finset.sum_eq_single x]
    · rw [Set.indicator_of_mem hx]
      -- Show 2 * ∑ (y i)^2 ≤ t * en l x.1
      have hysq : (∑ i : Fin 3, (y i) ^ 2) ≤ 4 * u * cSq l x.1 := by
        have hcomp : ∀ i : Fin 3, |y i| ≤ h * |(cVec l x.1 i : ℝ)| + h / 2 := by
          intro i
          have hi := hx i (Set.mem_univ i)
          simp only [Set.mem_Ico] at hi
          have h1 : |y i - h * (cVec l x.1 i : ℝ)| ≤ h / 2 :=
            abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
          have h2 : |y i| - |h * (cVec l x.1 i : ℝ)| ≤ |y i - h * (cVec l x.1 i : ℝ)| :=
            abs_sub_abs_le_abs_sub _ _
          rw [abs_mul, abs_of_pos hh] at h2
          linarith
        have hsq : ∀ i : Fin 3, (y i) ^ 2 ≤ 2 * u * (cVec l x.1 i : ℝ) ^ 2 + u / 2 := by
          intro i
          have habs := hcomp i
          have hnn : 0 ≤ |y i| := abs_nonneg _
          have h1 : (y i) ^ 2 ≤ (h * |(cVec l x.1 i : ℝ)| + h / 2) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ hnn habs 2
          have h2 : (h * |(cVec l x.1 i : ℝ)| + h / 2) ^ 2 ≤
              2 * (h * |(cVec l x.1 i : ℝ)|) ^ 2 + 2 * (h / 2) ^ 2 := by
            nlinarith [sq_nonneg (h * |(cVec l x.1 i : ℝ)| - h / 2)]
          have h3 : 2 * (h * |(cVec l x.1 i : ℝ)|) ^ 2 + 2 * (h / 2) ^ 2 =
              2 * u * (cVec l x.1 i : ℝ) ^ 2 + u / 2 := by
            rw [mul_pow, sq_abs, div_pow, hh2]; ring
          linarith
        calc ∑ i : Fin 3, (y i) ^ 2
            ≤ ∑ i : Fin 3, (2 * u * (cVec l x.1 i : ℝ) ^ 2 + u / 2) :=
              Finset.sum_le_sum fun i _ => hsq i
          _ = 2 * u * cSq l x.1 + 3 * (u / 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cSq]; ring
          _ ≤ 4 * u * cSq l x.1 := by
              have hc1 : 1 ≤ cSq l x.1 := cSq_ge_one x.2
              nlinarith
      have hten : 2 * ∑ i : Fin 3, (y i) ^ 2 ≤ t * en l x.1 := by
        have hen := en_ge_cSq l x.1
        have hR : R l ≠ 0 := (R_pos l).ne'
        have : 8 * u * cSq l x.1 = t * (8 * cSq l x.1 / R l ^ 2) := by
          dsimp [u]; field_simp [hR]
        have hmul : 8 * u * cSq l x.1 ≤ t * en l x.1 := by
          rw [this]; exact mul_le_mul_of_nonneg_left hen ht.le
        linarith
      unfold boseIntegrand
      by_cases hy0 : (∑ i : Fin 3, (y i) ^ 2) = 0
      · -- Wait: if y = 0, then y ∉ m0Cube h (cVec l x.1) because cVec l x.1 ≠ 0!
        exfalso
        have hyz : ∀ i : Fin 3, y i = 0 := by
          intro i
          have hle : (y i) ^ 2 ≤ ∑ j : Fin 3, (y j) ^ 2 :=
            Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          rw [hy0] at hle
          exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
        have hne : cVec l x.1 ≠ 0 := mt (cVec_eq_zero_iff l x.1).mp x.2
        obtain ⟨i, hi⟩ : ∃ i : Fin 3, cVec l x.1 i ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        have hmem := hx i (Set.mem_univ i)
        simp only [Set.mem_Ico, hyz i] at hmem
        have h1 : (cVec l x.1 i : ℝ) - 1 / 2 ≤ 0 := by nlinarith [hmem.1]
        have h2 : 0 < (cVec l x.1 i : ℝ) + 1 / 2 := by nlinarith [hmem.2]
        have hge : (1 : ℝ) ≤ |(cVec l x.1 i : ℝ)| := by
          have : (1 : ℤ) ≤ |cVec l x.1 i| := by
            rcases le_or_gt 0 (cVec l x.1 i) with h | h
            · rw [abs_of_nonneg h]; omega
            · rw [abs_of_neg h]; omega
          exact_mod_cast this
        rcases le_or_gt 0 (cVec l x.1 i : ℝ) with h | h
        · rw [abs_of_nonneg h] at hge; linarith
        · rw [abs_of_neg h] at hge; linarith
      · have hypos : 0 < ∑ i : Fin 3, (y i) ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hy0)
        have hexp_pos : 0 < Real.exp (2 * ∑ i : Fin 3, (y i) ^ 2) - 1 :=
          sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
        exact inv_anti₀ hexp_pos (sub_le_sub_right (Real.exp_le_exp.mpr hten) 1)
    · intro x' _ hx'
      exact Set.indicator_of_notMem (huniq x' hx') _
    · intro h; exact (h (Finset.mem_univ _)).elim
  · push Not at hex
    unfold m0Step
    have h0 : (∑ x : NonzeroX l, (m0Cube h (cVec l x.1)).indicator
        (fun _ => (Real.exp (t * en l x.1) - 1)⁻¹) y) = 0 :=
      Finset.sum_eq_zero fun x _ => Set.indicator_of_notMem (hex x) _
    rw [h0]
    exact boseIntegrand_nonneg (by norm_num : (0 : ℝ) < 2) y

lemma m0Step_nonneg {l : ℕ} {t : ℝ} (ht : 0 < t) (y : Fin 3 → ℝ) :
    0 ≤ m0Step l t y := by
  unfold m0Step
  refine Finset.sum_nonneg fun x _ => ?_
  by_cases h : y ∈ m0Cube (Real.sqrt (t / R l ^ 2)) (cVec l x.1)
  · rw [Set.indicator_of_mem h]
    have : 0 < Real.exp (t * en l x.1) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ht (en_pos x.2)))
    exact inv_nonneg.mpr this.le
  · rw [Set.indicator_of_notMem h]

lemma m0_le_const_rpow :
    ∃ CM : ℝ, 0 < CM ∧ ∀ (l : ℕ) (t : ℝ), 0 < t →
      m0 l t ≤ CM * (t / R l ^ 2) ^ (-(3 : ℝ) / 2) := by
  set I2 := ∫ y : Fin 3 → ℝ, boseIntegrand 2 y
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun y => boseIntegrand_nonneg (by norm_num) y
  refine ⟨I2 + 1, by linarith, ?_⟩
  intro l t ht
  set u := t / R l ^ 2
  have hu : 0 < u := div_pos ht (pow_pos (R_pos l) 2)
  have hint_step : Integrable (m0Step l t) volume := by
    unfold m0Step
    refine integrable_finsetSum (Finset.univ : Finset (NonzeroX l)) fun x _ => ?_
    have hmeas : MeasurableSet (m0Cube (Real.sqrt u) (cVec l x.1)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hfin : volume (m0Cube (Real.sqrt u) (cVec l x.1)) < ⊤ := by
      unfold m0Cube; rw [volume_pi_pi]
      refine ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Ico]
    exact (integrableOn_const (hs := hfin.ne)).integrable_indicator hmeas
  have hle : m0 l t * u ^ ((3 : ℝ) / 2) ≤ I2 := by
    rw [← integral_m0Step ht]
    exact integral_mono hint_step (integrable_boseIntegrand (by norm_num : (0 : ℝ) < 2))
      (m0Step_le_boseIntegrand ht)
  have hpos : 0 < u ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hu _
  have hmul : m0 l t ≤ I2 * u ^ (-(3 : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg hu.le, ← div_eq_mul_inv, le_div_iff₀ hpos]
    exact hle
  have hpos2 : 0 < u ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos hu _
  nlinarith

lemma log_Zstar_le :
    ∃ CZ : ℝ, 0 < CZ ∧ ∀ (l : ℕ) (t : ℝ), 0 < t →
      Real.log (Zstar l t) ≤ CZ * (t / R l ^ 2) ^ (-(3 : ℝ) / 2) := by
  obtain ⟨CM, hCM, hbound⟩ := m0_le_const_rpow
  refine ⟨CM, hCM, fun l t ht => ?_⟩
  have h1 : Real.log (Zstar l t) ≤ m0 l t := by
    rw [Zstar, Real.log_prod (fun x _ => (inv_pos.mpr (sub_pos.mpr (modeQ_lt_one ht x.2))).ne'),
      m0_eq_sum_modeQ]
    refine Finset.sum_le_sum fun x _ => ?_
    have hq0 : 0 < modeQ l t x.1 := modeQ_pos l t x.1
    have hq1 : modeQ l t x.1 < 1 := modeQ_lt_one ht x.2
    have hsub : 0 < 1 - modeQ l t x.1 := sub_pos.mpr hq1
    have hid : (1 - modeQ l t x.1)⁻¹ = 1 + modeQ l t x.1 / (1 - modeQ l t x.1) := by
      field_simp [hsub.ne']; ring
    rw [hid]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  exact h1.trans (hbound l t ht)

lemma Zstar_le_exp :
    ∃ CZ : ℝ, 0 < CZ ∧ ∀ (l : ℕ) (t : ℝ), 0 < t →
      Zstar l t ≤ Real.exp (CZ * (t / R l ^ 2) ^ (-(3 : ℝ) / 2)) := by
  obtain ⟨CZ, hCZ, hlog⟩ := log_Zstar_le
  refine ⟨CZ, hCZ, fun l t ht => ?_⟩
  rw [← Real.exp_log (Zstar_pos ht)]
  exact Real.exp_le_exp.mpr (hlog l t ht)

/-- Exponential moment bound for `p0` at tilt `z = exp(4 u)`: `∑' k, p0 k * exp(4 u k) ≤ Zstar(t/2)`. -/
lemma p0_exp_tilt_le {l : ℕ} {t : ℝ} (ht : 0 < t) :
    let u := t / R l ^ 2
    HasSum (fun k : ℕ => p0 l t k * Real.exp (4 * u * (k : ℝ)))
      (∏ x : NonzeroX l, (1 - modeQ l t x.1) / (1 - modeQ l t x.1 * Real.exp (4 * u))) ∧
    (∑' k : ℕ, p0 l t k * Real.exp (4 * u * (k : ℝ))) ≤ Zstar l (t / 2) := by
  set u := t / R l ^ 2
  have hu : 0 < u := div_pos ht (pow_pos (R_pos l) 2)
  have hq_le : ∀ x : NonzeroX l, modeQ l t x.1 * Real.exp (4 * u) ≤ modeQ l (t / 2) x.1 := by
    intro x
    rw [modeQ, modeQ, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hen := en_ge_cSq l x.1
    have hc1 := cSq_ge_one x.2
    have hR : R l ≠ 0 := (R_pos l).ne'
    have h8 : 8 * u ≤ t * en l x.1 := by
      have : 8 * u * 1 = t * (8 * 1 / R l ^ 2) := by dsimp [u]; field_simp [hR]
      have : 8 * 1 / R l ^ 2 ≤ en l x.1 := by
        have h1 : 8 * 1 / R l ^ 2 ≤ 8 * cSq l x.1 / R l ^ 2 := by
          gcongr
        exact h1.trans hen
      nlinarith
    linarith
  have hlt : ∀ x : NonzeroX l, |Real.exp (4 * u)| * modeQ l t x.1 < 1 := by
    intro x
    rw [abs_of_pos (Real.exp_pos _), mul_comm]
    exact (hq_le x).trans_lt (modeQ_lt_one (by positivity : 0 < t / 2) x.2)
  have hsum := hasSum_p0_real ht (Real.exp (4 * u)) hlt
  have hfun : (fun k : ℕ => p0 l t k * Real.exp (4 * u) ^ k) =
      fun k : ℕ => p0 l t k * Real.exp (4 * u * (k : ℝ)) := by
    funext k; rw [← Real.exp_nat_mul]; congr 2; ring
  rw [hfun] at hsum
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_eq, Zstar]
  refine Finset.prod_le_prod₀ (fun x _ => ?_) (fun x _ => ?_)
  · have hq1 := modeQ_lt_one ht x.2
    have hden : 0 < 1 - modeQ l t x.1 * Real.exp (4 * u) :=
      sub_pos.mpr (by simpa [abs_of_pos (Real.exp_pos _), mul_comm] using hlt x)
    exact div_nonneg (sub_nonneg.mpr hq1.le) hden.le
  · have hnum : 1 - modeQ l t x.1 ≤ 1 := by linarith [modeQ_pos l t x.1]
    have hden : 1 - modeQ l (t / 2) x.1 ≤ 1 - modeQ l t x.1 * Real.exp (4 * u) :=
      sub_le_sub_left (hq_le x) 1
    have hden_pos : 0 < 1 - modeQ l (t / 2) x.1 :=
      sub_pos.mpr (modeQ_lt_one (by positivity : 0 < t / 2) x.2)
    calc (1 - modeQ l t x.1) / (1 - modeQ l t x.1 * Real.exp (4 * u))
        ≤ 1 / (1 - modeQ l t x.1 * Real.exp (4 * u)) :=
          div_le_div_of_nonneg_right hnum (lt_of_lt_of_le hden_pos hden).le
      _ ≤ (1 - modeQ l (t / 2) x.1)⁻¹ := by
          rw [one_div]; exact inv_anti₀ hden_pos hden

private lemma m0Step_eventually_eq {β : ℕ → ℝ} (hβ_pos : ∀ l, 0 < β l)
    (hu0 : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    (hβ_top : Tendsto β atTop atTop) {y : Fin 3 → ℝ} (hy : y ≠ 0) :
    ∀ᶠ l in atTop,
      ∃ x : NonzeroX l, m0Step l (β l) y = (Real.exp (β l * en l x.1) - 1)⁻¹ ∧
        (∀ i : Fin 3, |Real.sqrt (β l / R l ^ 2) * (cVec l x.1 i : ℝ) - y i| ≤
          Real.sqrt (β l / R l ^ 2) / 2) := by
  set u := fun l => β l / R l ^ 2
  set h := fun l => Real.sqrt (u l)
  have hh0 : Tendsto h atTop (𝓝 0) := by simpa [h] using hu0.sqrt
  have hsqrtβ : Tendsto (fun l => Real.sqrt (β l)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hβ_top
  have hy_norm_pos : 0 < ∑ i : Fin 3, (y i) ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, y i ≠ 0 := by
      by_contra hall; push Not at hall; exact hy (funext hall)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (f := fun j : Fin 3 => (y j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  set M : ℝ := 1 + ∑ i : Fin 3, |y i|
  have hM_pos : 0 < M := by positivity
  have hev_h : ∀ᶠ l in atTop, ∀ i : Fin 3, h l < (1 / 4) * Real.sqrt (∑ j : Fin 3, (y j) ^ 2) := by
    have hpos : 0 < (1 / 4) * Real.sqrt (∑ j : Fin 3, (y j) ^ 2) := by positivity
    filter_upwards [hh0.eventually (gt_mem_nhds hpos)] with l hl _ using hl
  have hev_R : ∀ᶠ l in atTop, 4 * M < Real.sqrt (β l) ∧ 4 < R l := by
    have hR_top : Tendsto R atTop atTop := by
      unfold R; exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (hsqrtβ.eventually_gt_atTop (4 * M)).and (hR_top.eventually_gt_atTop 4)
  filter_upwards [hev_h, hev_R] with l hlh ⟨hlβ, hlR⟩
  have hhl_pos : 0 < h l := Real.sqrt_pos.mpr (div_pos (hβ_pos l) (pow_pos (R_pos l) 2))
  let k : Fin 3 → ℤ := fun i => ⌊y i / h l + 1 / 2⌋
  have hk_dist : ∀ i : Fin 3, |h l * (k i : ℝ) - y i| ≤ h l / 2 := by
    intro i
    have hlo : (k i : ℝ) ≤ y i / h l + 1 / 2 := Int.floor_le _
    have hhi : y i / h l + 1 / 2 < (k i : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : h l * (k i : ℝ) ≤ y i + h l / 2 := by
      have := mul_le_mul_of_nonneg_left hlo hhl_pos.le
      rw [mul_add, mul_div_cancel₀ _ hhl_pos.ne'] at this; linarith
    have h2 : y i - h l / 2 < h l * (k i : ℝ) := by
      have := mul_lt_mul_of_pos_left hhi hhl_pos
      rw [mul_add, mul_div_cancel₀ _ hhl_pos.ne'] at this; linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hk_mem : y ∈ m0Cube (h l) k := by
    intro i _
    simp only [Set.mem_Ico]
    have hlo : (k i : ℝ) ≤ y i / h l + 1 / 2 := Int.floor_le _
    have hhi : y i / h l + 1 / 2 < (k i : ℝ) + 1 := Int.lt_floor_add_one _
    constructor
    · have := mul_le_mul_of_nonneg_left hlo hhl_pos.le
      rw [mul_add, mul_div_cancel₀ _ hhl_pos.ne'] at this; linarith
    · have := mul_lt_mul_of_pos_left hhi hhl_pos
      rw [mul_add, mul_div_cancel₀ _ hhl_pos.ne'] at this; linarith
  have hk_ne : k ≠ 0 := by
    intro hk0
    have hsum_le : ∑ i : Fin 3, (y i) ^ 2 ≤ 3 * (h l / 2) ^ 2 := by
      calc ∑ i : Fin 3, (y i) ^ 2
          ≤ ∑ _i : Fin 3, (h l / 2) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hd := hk_dist i
            rw [hk0, Pi.zero_apply, Int.cast_zero, mul_zero, zero_sub, abs_neg] at hd
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
        _ = 3 * (h l / 2) ^ 2 := by simp
    have hsmall := hlh 0
    have hsq1 : (h l) ^ 2 < ((1 / 4) * Real.sqrt (∑ j : Fin 3, (y j) ^ 2)) ^ 2 :=
      pow_lt_pow_left₀ hsmall hhl_pos.le (by norm_num)
    rw [mul_pow, Real.sq_sqrt hy_norm_pos.le] at hsq1
    nlinarith
  have hk_bd : ∀ i : Fin 3, -((l + 3 : ℕ) : ℤ) < 2 * k i ∧ 2 * k i ≤ ((l + 3 : ℕ) : ℤ) := by
    intro i
    have hd := hk_dist i
    have habs : h l * |(k i : ℝ)| ≤ |y i| + h l / 2 := by
      have h1 := abs_sub_abs_le_abs_sub (h l * (k i : ℝ)) (y i)
      rw [abs_mul, abs_of_pos hhl_pos] at h1
      linarith [(abs_le.mp hd).2]
    have hyM : |y i| ≤ M := by
      have : |y i| ≤ ∑ j : Fin 3, |y j| :=
        Finset.single_le_sum (f := fun j : Fin 3 => |y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      linarith
    have hhlR : h l * R l = Real.sqrt (β l) := by
      dsimp [h, u]
      rw [Real.sqrt_div (hβ_pos l).le, Real.sqrt_sq (R_pos l).le, div_mul_cancel₀ _ (R_pos l).ne']
    have h2k : 2 * |(k i : ℝ)| < R l := by
      have hmul : h l * (2 * |(k i : ℝ)|) < h l * R l := by
        rw [hhlR]
        have hhl1 : h l < Real.sqrt (β l) / 4 := by
          have : h l * 4 < h l * R l := mul_lt_mul_of_pos_left hlR hhl_pos
          rw [hhlR] at this; linarith
        calc h l * (2 * |(k i : ℝ)|)
            = 2 * (h l * |(k i : ℝ)|) := by ring
          _ ≤ 2 * (|y i| + h l / 2) := by linarith
          _ ≤ 2 * M + h l := by linarith
          _ < Real.sqrt (β l) := by linarith
      exact lt_of_mul_lt_mul_left hmul hhl_pos.le
    have hRcast : R l = ((l + 3 : ℕ) : ℝ) := by unfold R; push_cast; rfl
    rw [hRcast] at h2k
    have h2k' : 2 * |k i| < ((l + 3 : ℕ) : ℤ) := by
      have h1 : ((2 * |k i| : ℤ) : ℝ) < (((l + 3 : ℕ) : ℤ) : ℝ) := by
        simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_abs, Int.cast_natCast]
        exact h2k
      exact_mod_cast h1
    have habs_lt : -((l + 3 : ℕ) : ℤ) < 2 * k i ∧ 2 * k i < ((l + 3 : ℕ) : ℤ) := by
      have : |2 * k i| < ((l + 3 : ℕ) : ℤ) := by
        rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2)]; exact h2k'
      exact abs_lt.mp this
    exact ⟨habs_lt.1, habs_lt.2.le⟩
  let x0 : TorX l := fun i => (k i : ZMod (l + 3))
  have hx0_cVec : cVec l x0 = k := by
    funext i
    exact cCoord_of_int l (k i) (hk_bd i).1 (hk_bd i).2
  have hx0_ne : x0 ≠ 0 := by
    intro h0
    have := (cVec_eq_zero_iff l x0).mpr h0
    rw [hx0_cVec] at this
    exact hk_ne this
  let x : NonzeroX l := ⟨x0, hx0_ne⟩
  refine ⟨x, ?_, fun i => by simpa [x, hx0_cVec] using hk_dist i⟩
  have hx_mem : y ∈ m0Cube (h l) (cVec l x.1) := by simpa [x, hx0_cVec] using hk_mem
  have huniq : ∀ x' : NonzeroX l, x' ≠ x → y ∉ m0Cube (h l) (cVec l x'.1) := by
    intro x' hx' hy'
    have hne : cVec l x'.1 ≠ cVec l x.1 := fun hEq => hx' (Subtype.ext (cVec_injective l hEq))
    exact Set.disjoint_left.mp (m0Cube_disjoint hhl_pos hne) hy' hx_mem
  unfold m0Step
  rw [Finset.sum_eq_single x]
  · exact Set.indicator_of_mem hx_mem _
  · intro x' _ hx'; exact Set.indicator_of_notMem (huniq x' hx') _
  · intro h'; exact (h' (Finset.mem_univ _)).elim

private lemma tendsto_m0Step_pointwise {β : ℕ → ℝ} (hβ_pos : ∀ l, 0 < β l)
    (hu0 : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    (hβ_top : Tendsto β atTop atTop) {y : Fin 3 → ℝ} (hy : y ≠ 0) :
    Tendsto (fun l => m0Step l (β l) y) atTop
      (𝓝 ((Real.exp (2 * Real.pi ^ 2 * ∑ i : Fin 3, (y i) ^ 2) - 1)⁻¹)) := by
  set u := fun l => β l / R l ^ 2
  set h := fun l => Real.sqrt (u l)
  have hh0 : Tendsto h atTop (𝓝 0) := by simpa [h] using hu0.sqrt
  have hy_norm_pos : 0 < ∑ i : Fin 3, (y i) ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, y i ≠ 0 := by
      by_contra hall; push Not at hall; exact hy (funext hall)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (f := fun j : Fin 3 => (y j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  set M : ℝ := 1 + ∑ i : Fin 3, |y i|
  have hM_pos : 0 < M := by positivity
  have hstep_eq := m0Step_eventually_eq hβ_pos hu0 hβ_top hy
  let Pstep : ℕ → Prop := fun l =>
    ∃ x : NonzeroX l, m0Step l (β l) y = (Real.exp (β l * en l x.1) - 1)⁻¹ ∧
      (∀ i : Fin 3, |h l * (cVec l x.1 i : ℝ) - y i| ≤ h l / 2)
  have hlim_arg : Tendsto (fun l =>
      if hEx : Pstep l
      then β l * en l hEx.choose.1 else 2 * Real.pi ^ 2 * ∑ i : Fin 3, (y i) ^ 2)
      atTop (𝓝 (2 * Real.pi ^ 2 * ∑ i : Fin 3, (y i) ^ 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set A := 2 * Real.pi ^ 2 * ∑ i : Fin 3, (y i) ^ 2
    have h1 : Tendsto (fun l => 12 * Real.pi ^ 2 * M * h l + 3 * Real.pi ^ 2 * (h l) ^ 2 +
        (2 * Real.pi ^ 4 / 3) * (3 * (M + h l) ^ 4) / β l) atTop (𝓝 0) := by
      have hinvβ : Tendsto (fun l => (β l)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hβ_top
      have hnum : Tendsto (fun l => (2 * Real.pi ^ 4 / 3) * (3 * (M + h l) ^ 4)) atTop
          (𝓝 ((2 * Real.pi ^ 4 / 3) * (3 * (M + 0) ^ 4))) :=
        ((tendsto_const_nhds.add hh0).pow 4 |>.const_mul 3).const_mul _
      have hterm3 : Tendsto (fun l => (2 * Real.pi ^ 4 / 3) * (3 * (M + h l) ^ 4) / β l) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hnum.mul hinvβ
      have hterm1 : Tendsto (fun l => 12 * Real.pi ^ 2 * M * h l) atTop (𝓝 0) := by
        simpa using hh0.const_mul (12 * Real.pi ^ 2 * M)
      have hterm2 : Tendsto (fun l => 3 * Real.pi ^ 2 * (h l) ^ 2) atTop (𝓝 0) := by
        simpa using (hh0.pow 2).const_mul (3 * Real.pi ^ 2)
      simpa using (hterm1.add hterm2).add hterm3
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h1) ε hε
    refine ⟨N, fun l hl => ?_⟩
    split_ifs with hEx
    · set x := hEx.choose
      have hdist := hEx.choose_spec.2
      have hhl_pos : 0 < h l := Real.sqrt_pos.mpr (div_pos (hβ_pos l) (pow_pos (R_pos l) 2))
      have hh2 : (h l) ^ 2 = u l := Real.sq_sqrt (div_pos (hβ_pos l) (pow_pos (R_pos l) 2)).le
      have hR : R l ≠ 0 := (R_pos l).ne'
      have hβ_eq : β l * en l x.1 = u l * (R l ^ 2 * en l x.1) := by
        dsimp [u]; field_simp [hR]
      have happrox := en_approx_cSq l x.1
      have hpart1 : |β l * en l x.1 - 2 * Real.pi ^ 2 * (u l * cSq l x.1)| ≤
          (2 * Real.pi ^ 4 / 3) * (3 * (M + h l) ^ 4) / β l := by
        rw [hβ_eq, show u l * (R l ^ 2 * en l x.1) - 2 * Real.pi ^ 2 * (u l * cSq l x.1) =
          u l * (R l ^ 2 * en l x.1 - 2 * Real.pi ^ 2 * cSq l x.1) by ring,
          abs_mul, abs_of_pos (div_pos (hβ_pos l) (pow_pos (R_pos l) 2))]
        have hcomp4 : ∑ i : Fin 3, (u l) ^ 2 * (cVec l x.1 i : ℝ) ^ 4 ≤ 3 * (M + h l) ^ 4 := by
          calc ∑ i : Fin 3, (u l) ^ 2 * (cVec l x.1 i : ℝ) ^ 4
              ≤ ∑ _i : Fin 3, (M + h l) ^ 4 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hd := hdist i
                have habs : |h l * (cVec l x.1 i : ℝ)| ≤ M + h l := by
                  have h1' := abs_sub_abs_le_abs_sub (h l * (cVec l x.1 i : ℝ)) (y i)
                  have hyM : |y i| ≤ M := by
                    have := Finset.single_le_sum (f := fun j : Fin 3 => |y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
                    linarith
                  linarith [(abs_le.mp hd).2]
                have heq4 : (u l) ^ 2 * (cVec l x.1 i : ℝ) ^ 4 = |h l * (cVec l x.1 i : ℝ)| ^ 4 := by
                  rw [abs_mul, abs_of_pos hhl_pos, mul_pow, show (h l) ^ 4 = ((h l) ^ 2) ^ 2 by ring,
                    hh2, show |(cVec l x.1 i : ℝ)| ^ 4 = ((cVec l x.1 i : ℝ) ^ 2) ^ 2 by
                      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]]
                  ring
                rw [heq4]
                exact pow_le_pow_left₀ (abs_nonneg _) habs 4
            _ = 3 * (M + h l) ^ 4 := by simp
        have hmul : u l * ((2 * Real.pi ^ 4 / 3) * (∑ i : Fin 3, (cVec l x.1 i : ℝ) ^ 4) / R l ^ 2) =
            (2 * Real.pi ^ 4 / 3) * (∑ i : Fin 3, (u l) ^ 2 * (cVec l x.1 i : ℝ) ^ 4) / β l := by
          rw [← Finset.mul_sum]; dsimp [u]; field_simp [hR, (hβ_pos l).ne']
        calc u l * |R l ^ 2 * en l x.1 - 2 * Real.pi ^ 2 * cSq l x.1|
            ≤ u l * ((2 * Real.pi ^ 4 / 3) * (∑ i : Fin 3, (cVec l x.1 i : ℝ) ^ 4) / R l ^ 2) :=
              mul_le_mul_of_nonneg_left happrox (div_pos (hβ_pos l) (pow_pos (R_pos l) 2)).le
          _ = (2 * Real.pi ^ 4 / 3) * (∑ i : Fin 3, (u l) ^ 2 * (cVec l x.1 i : ℝ) ^ 4) / β l := hmul
          _ ≤ (2 * Real.pi ^ 4 / 3) * (3 * (M + h l) ^ 4) / β l := by
              have hβnn : 0 ≤ β l := (hβ_pos l).le
              gcongr
      have hpart2 : |2 * Real.pi ^ 2 * (u l * cSq l x.1) - A| ≤
          12 * Real.pi ^ 2 * M * h l + 3 * Real.pi ^ 2 * (h l) ^ 2 := by
        have hdiff : u l * cSq l x.1 - ∑ i : Fin 3, (y i) ^ 2 =
            ∑ i : Fin 3, ((h l * (cVec l x.1 i : ℝ)) ^ 2 - (y i) ^ 2) := by
          rw [cSq, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow, hh2]
        have hA : 2 * Real.pi ^ 2 * (u l * cSq l x.1) - A =
            2 * Real.pi ^ 2 * (u l * cSq l x.1 - ∑ i : Fin 3, (y i) ^ 2) := by dsimp [A]; ring
        rw [hA, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2), hdiff]
        have hsum_le : |∑ i : Fin 3, ((h l * (cVec l x.1 i : ℝ)) ^ 2 - (y i) ^ 2)| ≤
            6 * M * h l + 3 / 2 * (h l) ^ 2 := by
          calc |∑ i : Fin 3, ((h l * (cVec l x.1 i : ℝ)) ^ 2 - (y i) ^ 2)|
              ≤ ∑ i : Fin 3, |(h l * (cVec l x.1 i : ℝ)) ^ 2 - (y i) ^ 2| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin 3, (2 * M * h l + (h l) ^ 2 / 2) := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hd := hdist i
                have hfac : (h l * (cVec l x.1 i : ℝ)) ^ 2 - (y i) ^ 2 =
                    (h l * (cVec l x.1 i : ℝ) - y i) * (h l * (cVec l x.1 i : ℝ) + y i) :=
                  (sq_sub_sq _ _).trans (mul_comm _ _)
                rw [hfac, abs_mul]
                have hhy : |y i| ≤ M := by
                  have := Finset.single_le_sum (f := fun j : Fin 3 => |y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
                  linarith
                have hsum_abs : |h l * (cVec l x.1 i : ℝ) + y i| ≤ 2 * M + h l := by
                  have hsplit : h l * (cVec l x.1 i : ℝ) + y i = (h l * (cVec l x.1 i : ℝ) - y i) + 2 * y i := by ring
                  rw [hsplit]
                  have htri := abs_add_le (h l * (cVec l x.1 i : ℝ) - y i) (2 * y i)
                  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
                  linarith
                calc |h l * (cVec l x.1 i : ℝ) - y i| * |h l * (cVec l x.1 i : ℝ) + y i|
                    ≤ (h l / 2) * (2 * M + h l) :=
                      mul_le_mul hd hsum_abs (abs_nonneg _) (by positivity)
                  _ = M * h l + (h l) ^ 2 / 2 := by ring
                  _ ≤ 2 * M * h l + (h l) ^ 2 / 2 := by nlinarith
            _ = 6 * M * h l + 3 / 2 * (h l) ^ 2 := by simp; ring
        nlinarith [Real.pi_pos]
      rw [Real.dist_eq]
      have htri : |β l * en l x.1 - A| ≤
          |β l * en l x.1 - 2 * Real.pi ^ 2 * (u l * cSq l x.1)| +
          |2 * Real.pi ^ 2 * (u l * cSq l x.1) - A| := by
        have := abs_add_le (β l * en l x.1 - 2 * Real.pi ^ 2 * (u l * cSq l x.1))
          (2 * Real.pi ^ 2 * (u l * cSq l x.1) - A)
        simpa [sub_add_sub_cancel] using this
      have hN' := hN l hl
      have hnn_rhs : 0 ≤ 12 * Real.pi ^ 2 * M * h l + 3 * Real.pi ^ 2 * (h l) ^ 2 +
          (2 * Real.pi ^ 4 / 3) * (3 * (M + h l) ^ 4) / β l := by
        have hβp : 0 < β l := hβ_pos l
        positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_rhs] at hN'
      linarith
    · rw [dist_self]; exact hε
  have hcont : ContinuousAt (fun s : ℝ => (Real.exp s - 1)⁻¹)
      (2 * Real.pi ^ 2 * ∑ i : Fin 3, (y i) ^ 2) := by
    refine (Real.continuous_exp.continuousAt.sub continuousAt_const).inv₀ ?_
    exact (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
  have hcomp := hcont.tendsto.comp hlim_arg
  refine hcomp.congr' ?_
  filter_upwards [hstep_eq] with l hl
  change (Real.exp (if hEx : Pstep l then β l * en l hEx.choose.1 else 2 * Real.pi ^ 2 * ∑ i : Fin 3, (y i) ^ 2) - 1)⁻¹ =
    m0Step l (β l) y
  rw [dite_cond_eq_true (eq_true hl)]
  exact hl.choose_spec.1.symm

/-- 3D Riemann limit `m0 l (β l) * (u l)^{3/2} → xc`. -/
theorem tendsto_m0_mul_rpow {β : ℕ → ℝ} (hβ_pos : ∀ l, 0 < β l)
    (hu0 : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    (hβ_top : Tendsto β atTop atTop) :
    Tendsto (fun l => m0 l (β l) * (β l / R l ^ 2) ^ ((3 : ℝ) / 2)) atTop
      (𝓝 (∫ x : Fin 3 → ℝ, (Real.exp (2 * Real.pi ^ 2 * ∑ i, (x i) ^ 2) - 1)⁻¹)) := by
  have heq : (fun l => m0 l (β l) * (β l / R l ^ 2) ^ ((3 : ℝ) / 2)) =
      fun l => ∫ y : Fin 3 → ℝ, m0Step l (β l) y :=
    funext fun l => (integral_m0Step (hβ_pos l)).symm
  rw [heq]
  have hmeas_step : ∀ l, AEStronglyMeasurable (m0Step l (β l)) volume := by
    intro l
    unfold m0Step
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (NonzeroX l)) fun x _ => ?_
    have hm : MeasurableSet (m0Cube (Real.sqrt (β l / R l ^ 2)) (cVec l x.1)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ico
    exact aestronglyMeasurable_const.indicator hm
  have hbound : ∀ l, ∀ᵐ y : Fin 3 → ℝ ∂volume, ‖m0Step l (β l) y‖ ≤ boseIntegrand 2 y := by
    intro l
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (m0Step_nonneg (hβ_pos l) y)]
    exact m0Step_le_boseIntegrand (hβ_pos l) y
  have hae_lim : ∀ᵐ y : Fin 3 → ℝ ∂volume,
      Tendsto (fun l => m0Step l (β l) y) atTop
        (𝓝 ((Real.exp (2 * Real.pi ^ 2 * ∑ i : Fin 3, (y i) ^ 2) - 1)⁻¹)) := by
    have hae_ne : ∀ᵐ y : Fin 3 → ℝ ∂volume, y ≠ 0 := by
      rw [ae_iff]
      simp [MeasureTheory.measure_singleton]
    filter_upwards [hae_ne] with y hy
    exact tendsto_m0Step_pointwise hβ_pos hu0 hβ_top hy
  exact tendsto_integral_of_dominated_convergence (boseIntegrand 2) hmeas_step
    (integrable_boseIntegrand (by norm_num : (0 : ℝ) < 2)) hbound hae_lim

end
end Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit

