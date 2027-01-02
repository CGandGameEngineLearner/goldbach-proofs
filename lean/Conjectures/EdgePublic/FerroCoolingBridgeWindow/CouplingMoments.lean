import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BridgeDefs
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingMeasure

/-
Jump operator decomposition JPlus / JMinus, exact detailed balance and self-adjointness
with respect to eqLaw, and exact 1st and 2nd moment identities connecting JPlus and JMinus
to unforcedLaw1/2 and forcedLaw1/2.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal FerroBridge

/-! ### JPlus, JMinus, exact detailed balance, and self-adjointness of jump -/

def wPlus (l : ℕ) (α : ℝ) (v z : Z l) : ℝ :=
  if cnt l v < cnt l z then (2 : ℝ) ^ α else (2 : ℝ) ^ (-α)

def wMinus (l : ℕ) (α : ℝ) (v z : Z l) : ℝ :=
  if cnt l v < cnt l z then (2 : ℝ) ^ (1 - α) else (2 : ℝ) ^ (α - 1)

def JPlus (B α : ℝ) (l : ℕ) (v : Z l) (next : Z l → ℝ) : ℝ :=
  ∫ x, wPlus l α v (x :: v) * next (x :: v) ∂mark l B

def JMinus (B α : ℝ) (l : ℕ) (v : Z l) (next : Z l → ℝ) : ℝ :=
  (∑ i : Fin v.length, wMinus l α v (v.eraseIdx i.val) * next (v.eraseIdx i.val)) /
    rateIoc l 0 B

lemma weight_le_pow_add_one {α : ℝ} (hα : 0 < α) :
    (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (α + 1) ∧
    (2 : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (α + 1) ∧
    (2 : ℝ) ^ (1 - α) ≤ (2 : ℝ) ^ (α + 1) ∧
    (2 : ℝ) ^ (α - 1) ≤ (2 : ℝ) ^ (α + 1) := by
  refine ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith),
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith),
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith),
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)⟩

lemma wPlus_pos (l : ℕ) (α : ℝ) (v z : Z l) : 0 < wPlus l α v z := by
  unfold wPlus; split_ifs <;> positivity

lemma wMinus_pos (l : ℕ) (α : ℝ) (v z : Z l) : 0 < wMinus l α v z := by
  unfold wMinus; split_ifs <;> positivity

lemma wPlus_le (l : ℕ) {α : ℝ} (hα : 0 < α) (v z : Z l) :
    wPlus l α v z ≤ (2 : ℝ) ^ (α + 1) := by
  unfold wPlus; split_ifs
  · exact (weight_le_pow_add_one hα).1
  · exact (weight_le_pow_add_one hα).2.1

lemma wMinus_le (l : ℕ) {α : ℝ} (hα : 0 < α) (v z : Z l) :
    wMinus l α v z ≤ (2 : ℝ) ^ (α + 1) := by
  unfold wMinus; split_ifs
  · exact (weight_le_pow_add_one hα).2.2.1
  · exact (weight_le_pow_add_one hα).2.2.2

lemma wPlus_meas {l : ℕ} {Ω : Type} [MeasurableSpace Ω] (α : ℝ)
    {u v : Ω → Z l} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun ω => wPlus l α (u ω) (v ω)) := by
  have h := permPairMeas (l := l) hu hv (fun σ τ =>
    if (cycCount σ : ℝ) < (cycCount τ : ℝ) then (2 : ℝ) ^ α else (2 : ℝ) ^ (-α))
  have heq : (fun ω => wPlus l α (u ω) (v ω)) = fun ω =>
      if (cycCount (perm l (u ω)) : ℝ) < (cycCount (perm l (v ω)) : ℝ)
      then (2 : ℝ) ^ α else (2 : ℝ) ^ (-α) := by
    funext ω; unfold wPlus; simp only [cnt_eq_cycCount]
  rwa [heq]

lemma wMinus_meas {l : ℕ} {Ω : Type} [MeasurableSpace Ω] (α : ℝ)
    {u v : Ω → Z l} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun ω => wMinus l α (u ω) (v ω)) := by
  have h := permPairMeas (l := l) hu hv (fun σ τ =>
    if (cycCount σ : ℝ) < (cycCount τ : ℝ) then (2 : ℝ) ^ (1 - α) else (2 : ℝ) ^ (α - 1))
  have heq : (fun ω => wMinus l α (u ω) (v ω)) = fun ω =>
      if (cycCount (perm l (u ω)) : ℝ) < (cycCount (perm l (v ω)) : ℝ)
      then (2 : ℝ) ^ (1 - α) else (2 : ℝ) ^ (α - 1) := by
    funext ω; unfold wMinus; simp only [cnt_eq_cycCount]
  rwa [heq]

lemma jump_eq_JPlus_add_JMinus (B : ℕ → ℝ) (α : ℝ) (l : ℕ) (hB : 0 < B l)
    (v : Z l) (next : Z l → ℝ) (hnext : Measurable next) (hb : ∃ C : ℝ, ∀ z, |next z| ≤ C) :
    jump B α l v next = JPlus (B l) α l v next + JMinus (B l) α l v next := by
  obtain ⟨C, hC⟩ := hb
  have hm : Measurable (fun x : E l × ℝ => wPlus l α v (x :: v) * next (x :: v)) :=
    (wPlus_meas α measurable_const (consMeas.comp (measurable_id.prodMk measurable_const))).mul
      (hnext.comp (consMeas.comp (measurable_id.prodMk measurable_const)))
  have hbd : ∃ C' : ℝ, ∀ x : E l × ℝ, |wPlus l α v (x :: v) * next (x :: v)| ≤ C' := by
    refine ⟨max ((2 : ℝ) ^ α) ((2 : ℝ) ^ (-α)) * max C 0, fun x => ?_⟩
    rw [abs_mul, abs_of_pos (wPlus_pos l α v _)]
    have hw : wPlus l α v (x :: v) ≤ max ((2 : ℝ) ^ α) ((2 : ℝ) ^ (-α)) := by
      unfold wPlus; split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact mul_le_mul hw ((hC _).trans (le_max_left _ _)) (abs_nonneg _)
      (le_trans (by positivity) (le_max_left _ _))
  unfold jump JPlus JMinus
  rw [mark, markIoc_avg l hB _ hm hbd, rateIoc_zero_eq_Dval]
  have hvol : volIoc l 0 (B l) = 2 * Dval B l := by unfold volIoc Dval; ring
  rw [hvol, add_div, div_div, mul_comm (2 : ℝ) (Dval B l)]
  rfl

lemma wt0_detailed_balance (l : ℕ) (α : ℝ) (v : Z l) (x : E l × ℝ) :
    wt0 (perm l v) * wPlus l α v (x :: v) =
      wt0 (perm l (x :: v)) * wMinus l α (x :: v) v := by
  obtain ⟨a, b, hab, hsw⟩ := perm_cons_conj_swap x.1 x.2 v
  have hc := cycCount_mul_swap (perm l v) hab
  rw [← hsw] at hc
  simp only [wt0_eq_two_pow_cyc, wPlus, wMinus, cnt_eq_cycCount]
  by_cases hsc : (perm l v).SameCycle a b
  · have heq : cycCount (perm l (x :: v)) = cycCount (perm l v) + 1 := hc.1 hsc
    have hlt : (cycCount (perm l v) : ℝ) < (cycCount (perm l (x :: v)) : ℝ) := by
      rw [heq]; push_cast; linarith
    have hnlt : ¬ ((cycCount (perm l (x :: v)) : ℝ) < (cycCount (perm l v) : ℝ)) := by linarith
    rw [ite_eq_left hlt, ite_eq_right hnlt, heq, pow_succ]
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (α - 1) = (2 : ℝ) ^ α := by
      have h := Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1 (α - 1)
      rw [Real.rpow_one, show (1 : ℝ) + (α - 1) = α by ring] at h
      exact h.symm
    calc (2 : ℝ) ^ cycCount (perm l v) * (2 : ℝ) ^ α
        = (2 : ℝ) ^ cycCount (perm l v) * ((2 : ℝ) * (2 : ℝ) ^ (α - 1)) := by rw [h2]
      _ = (2 : ℝ) ^ cycCount (perm l v) * 2 * (2 : ℝ) ^ (α - 1) := by ring
  · have heq : cycCount (perm l (x :: v)) + 1 = cycCount (perm l v) := hc.2 hsc
    have heqr : (cycCount (perm l (x :: v)) : ℝ) + 1 = (cycCount (perm l v) : ℝ) := by
      exact_mod_cast heq
    have hnlt : ¬ ((cycCount (perm l v) : ℝ) < (cycCount (perm l (x :: v)) : ℝ)) := by linarith
    have hlt : (cycCount (perm l (x :: v)) : ℝ) < (cycCount (perm l v) : ℝ) := by linarith
    rw [ite_eq_right hnlt, ite_eq_left hlt, ← heq, pow_succ]
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (-α) = (2 : ℝ) ^ (1 - α) := by
      rw [show (1 : ℝ) - α = 1 + (-α) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_one]
    calc (2 : ℝ) ^ cycCount (perm l (x :: v)) * 2 * (2 : ℝ) ^ (-α)
        = (2 : ℝ) ^ cycCount (perm l (x :: v)) * ((2 : ℝ) * (2 : ℝ) ^ (-α)) := by ring
      _ = (2 : ℝ) ^ cycCount (perm l (x :: v)) * (2 : ℝ) ^ (1 - α) := by rw [h2]

lemma eqLaw_JPlus_JMinus_adjoint (l : ℕ) {B α : ℝ} (hB : 0 < B) (hα : 0 < α)
    (f g : Z l → ℝ) (hf : Measurable f) (hg : Measurable g)
    (bf : ∃ C : ℝ, ∀ w, |f w| ≤ C) (bg : ∃ C : ℝ, ∀ w, |g w| ≤ C)
    (hfsym : ∀ u v : Z l, u.Perm v → valid u → f u = f v) :
    (∫ w, g w * JPlus B α l w f ∂eqLaw l B) =
      ∫ w, JMinus B α l w g * f w ∂eqLaw l B := by
  obtain ⟨Cf, hCf⟩ := bf
  obtain ⟨Cg, hCg⟩ := bg
  have : IsProbabilityMeasure _ := mark_prob l hB
  have : IsProbabilityMeasure _ := baseLaw_prob l hB
  have : IsProbabilityMeasure _ := eqLaw_prob l hB
  rw [integral_eqLaw l hB, integral_eqLaw l hB]
  congr 1
  let H (v z : Z l) : ℝ := wt0 (perm l z) * wMinus l α z v * g v * f z
  have hH_meas : Measurable (Function.uncurry H) :=
    ((((permAnyMeas wt0).comp measurable_snd).mul
      (wMinus_meas α measurable_snd measurable_fst)).mul
      (hg.comp measurable_fst)).mul (hf.comp measurable_snd)
  have hH_sym : ∀ u v w : Z l, v.Perm w → valid v → H u v = H u w := by
    intro u v w hp hv
    have he := perm_eq_of_perm v w hp hv
    dsimp only [H]
    unfold wMinus cnt
    rw [he, hfsym v w hp hv]
  have hH_bdd : ∀ u v : Z l, |H u v| ≤ (2 : ℝ) ^ (V l) * (2 : ℝ) ^ (α + 1) * max Cg 0 * max Cf 0 := by
    intro u v
    dsimp only [H]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (wt0_pos _), abs_of_pos (wMinus_pos l α v u)]
    have h1 : wt0 (perm l v) * wMinus l α v u ≤ (2 : ℝ) ^ (V l) * (2 : ℝ) ^ (α + 1) :=
      mul_le_mul (wt0_le_two_pow_V _) (wMinus_le l hα v u) (wMinus_pos l α v u).le (by positivity)
    have h2 : wt0 (perm l v) * wMinus l α v u * |g u| ≤
        (2 : ℝ) ^ (V l) * (2 : ℝ) ^ (α + 1) * max Cg 0 :=
      mul_le_mul h1 ((hCg u).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
    exact mul_le_mul h2 ((hCf v).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  have hpalm := palm1_baseLaw l hB H hH_meas hH_sym hH_bdd
  have hlhs_eq : (fun v : Z l => wt0 (perm l v) * (g v * JPlus B α l v f)) =
      fun v => ∫ x, H v (x :: v) ∂mark l B := by
    funext v
    unfold JPlus
    rw [← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [H]
    have hdb := wt0_detailed_balance l α v x
    calc wt0 (perm l v) * g v * (wPlus l α v (x :: v) * f (x :: v))
        = (wt0 (perm l v) * wPlus l α v (x :: v)) * g v * f (x :: v) := by ring
      _ = (wt0 (perm l (x :: v)) * wMinus l α (x :: v) v) * g v * f (x :: v) := by rw [hdb]
  have hrhs_eq : (fun w : Z l => wt0 (perm l w) * (JMinus B α l w g * f w)) =
      fun w => (∑ i : Fin w.length, H (w.eraseIdx i.val) w) / rateIoc l 0 B := by
    funext w
    unfold JMinus
    dsimp only [H]
    rw [div_mul_eq_mul_div, mul_div_assoc']
    congr 1
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hlhs_eq, hrhs_eq, hpalm]

lemma eqLaw_jump_self_adjoint (B : ℕ → ℝ) (α : ℝ) (l : ℕ) (hB : 0 < B l) (hα : 0 < α)
    (f g : Z l → ℝ) (hf : Measurable f) (hg : Measurable g)
    (bf : ∃ C : ℝ, ∀ w, |f w| ≤ C) (bg : ∃ C : ℝ, ∀ w, |g w| ≤ C)
    (hfsym : ∀ u v : Z l, u.Perm v → valid u → f u = f v)
    (hgsym : ∀ u v : Z l, u.Perm v → valid u → g u = g v) :
    (∫ w, g w * jump B α l w f ∂eqLaw l (B l)) =
      ∫ w, jump B α l w g * f w ∂eqLaw l (B l) := by
  have : IsProbabilityMeasure _ := mark_prob l hB
  have : IsProbabilityMeasure _ := baseLaw_prob l hB
  have : IsProbabilityMeasure _ := eqLaw_prob l hB
  obtain ⟨Cf, hCf⟩ := bf
  obtain ⟨Cg, hCg⟩ := bg
  have hjf (w : Z l) : jump B α l w f = JPlus (B l) α l w f + JMinus (B l) α l w f :=
    jump_eq_JPlus_add_JMinus B α l hB w f hf ⟨Cf, hCf⟩
  have hjg (w : Z l) : jump B α l w g = JPlus (B l) α l w g + JMinus (B l) α l w g :=
    jump_eq_JPlus_add_JMinus B α l hB w g hg ⟨Cg, hCg⟩
  simp_rw [hjf, hjg, mul_add, add_mul]
  have hint_JP (h : Z l → ℝ) (hh : Measurable h) (Ch : ℝ) (hCh : ∀ w, |h w| ≤ Ch)
      (k : Z l → ℝ) (hk : Measurable k) (Ck : ℝ) (hCk : ∀ w, |k w| ≤ Ck) :
      Integrable (fun w => k w * JPlus (B l) α l w h) (eqLaw l (B l)) := by
    have hm1 : Measurable (fun p : (E l × ℝ) × Z l => wPlus l α p.2 (p.1 :: p.2) * h (p.1 :: p.2)) :=
      (wPlus_meas α measurable_snd consMeas).mul (hh.comp consMeas)
    have hmJP : Measurable (fun w => JPlus (B l) α l w h) :=
      hm1.stronglyMeasurable.integral_prod_left'.measurable
    refine intBdd (eqLaw l (B l)) (hk.mul hmJP) (C := max Ck 0 * ((2 : ℝ) ^ (α + 1) * max Ch 0)) fun w => ?_
    rw [abs_mul]
    have hJP_bd : |JPlus (B l) α l w h| ≤ (2 : ℝ) ^ (α + 1) * max Ch 0 := by
      unfold JPlus
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmw : Measurable (fun x : E l × ℝ => wPlus l α w (x :: w) * h (x :: w)) :=
        (wPlus_meas α measurable_const (consMeas.comp ((measurable_id : Measurable (fun x : E l × ℝ => x)).prodMk measurable_const))).mul
          (hh.comp (consMeas.comp ((measurable_id : Measurable (fun x : E l × ℝ => x)).prodMk measurable_const)))
      have hbdw (x : E l × ℝ) : |wPlus l α w (x :: w) * h (x :: w)| ≤ (2 : ℝ) ^ (α + 1) * max Ch 0 := by
        rw [abs_mul, abs_of_pos (wPlus_pos l α w _)]
        exact mul_le_mul (wPlus_le l hα w _) ((hCh _).trans (le_max_left _ _))
          (abs_nonneg _) (by positivity)
      have hmono := integral_mono (intBdd (mark l (B l)) hmw hbdw).norm (integrable_const _)
        (fun x => (Real.norm_eq_abs _).le.trans (hbdw x))
      rwa [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hmono
    exact mul_le_mul ((hCk w).trans (le_max_left _ _)) hJP_bd (abs_nonneg _) (le_max_right _ _)
  have hint_JM (h : Z l → ℝ) (hh : Measurable h) (Ch : ℝ) (hCh : ∀ w, |h w| ≤ Ch)
      (k : Z l → ℝ) (hk : Measurable k) (Ck : ℝ) (hCk : ∀ w, |k w| ≤ Ck) :
      Integrable (fun w => k w * JMinus (B l) α l w h) (eqLaw l (B l)) := by
    rw [integrable_eqLaw_iff l hB]
    have hmJM : Measurable (fun w => JMinus (B l) α l w h) := by
      rw [listMeas]
      intro n
      have he (v : Fin n → E l × ℝ) : JMinus (B l) α l (List.ofFn v) h =
          (∑ i : Fin n, wMinus l α (List.ofFn v) ((List.ofFn v).eraseIdx i.val) *
            h ((List.ofFn v).eraseIdx i.val)) / rateIoc l 0 (B l) := by
        unfold JMinus
        congr 1
        exact Fintype.sum_equiv (finCongr List.length_ofFn) _ _ (fun _ => rfl)
      simp_rw [he]
      refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
      exact (wMinus_meas α ofFnMeas ((eraseMeas i.val).comp ofFnMeas)).mul
        (hh.comp ((eraseMeas i.val).comp ofFnMeas))
    refine ((lawLength_int (mark l (B l)) (rateIoc_pos l hB)).mul_const
      (max Ck 0 * ((2 : ℝ) ^ (α + 1) * max Ch 0))).mono'
      (hk.mul hmJM).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hJM_bd : |JMinus (B l) α l w h| ≤
        ((w.length : ℝ) / rateIoc l 0 (B l)) * ((2 : ℝ) ^ (α + 1) * max Ch 0) := by
      unfold JMinus
      rw [abs_div, abs_of_pos (rateIoc_pos l hB), div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (rateIoc_pos l hB).le
      refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ) ^ (α + 1) * max Ch 0) fun i _ => ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      rw [abs_mul, abs_of_pos (wMinus_pos l α w _)]
      exact mul_le_mul (wMinus_le l hα w _) ((hCh _).trans (le_max_left _ _))
        (abs_nonneg _) (by positivity)
    calc |k w| * |JMinus (B l) α l w h|
        ≤ max Ck 0 * (((w.length : ℝ) / rateIoc l 0 (B l)) * ((2 : ℝ) ^ (α + 1) * max Ch 0)) :=
          mul_le_mul ((hCk w).trans (le_max_left _ _)) hJM_bd (abs_nonneg _) (le_max_right _ _)
      _ = ((w.length : ℝ) / rateIoc l 0 (B l)) * (max Ck 0 * ((2 : ℝ) ^ (α + 1) * max Ch 0)) := by ring
  have h1 := hint_JP f hf Cf hCf g hg Cg hCg
  have h2 := hint_JM f hf Cf hCf g hg Cg hCg
  have h3 : Integrable (fun w => JPlus (B l) α l w g * f w) (eqLaw l (B l)) := by
    simpa only [mul_comm] using hint_JP g hg Cg hCg f hf Cf hCf
  have h4 : Integrable (fun w => JMinus (B l) α l w g * f w) (eqLaw l (B l)) := by
    simpa only [mul_comm] using hint_JM g hg Cg hCg f hf Cf hCf
  rw [integral_add h1 h2, integral_add h3 h4]
  have ha1 := eqLaw_JPlus_JMinus_adjoint l hB hα f g hf hg ⟨Cf, hCf⟩ ⟨Cg, hCg⟩ hfsym
  have ha2 := eqLaw_JPlus_JMinus_adjoint l hB hα g f hg hf ⟨Cg, hCg⟩ ⟨Cf, hCf⟩ hgsym
  simp_rw [mul_comm (g _) (JMinus _ _ _ _ _), mul_comm (f _) (JPlus _ _ _ _ _)] at ha2 ⊢
  linarith

lemma eqLaw_integral_jump_eq_rate (B : ℕ → ℝ) (α : ℝ) (l : ℕ) (hB : 0 < B l) (hα : 0 < α)
    (f : Z l → ℝ) (hf : Measurable f) (bf : ∃ C : ℝ, ∀ w, |f w| ≤ C)
    (hfsym : ∀ u v : Z l, u.Perm v → valid u → f u = f v) :
    (∫ w, jump B α l w f ∂eqLaw l (B l)) =
      ∫ w, rate B α l w * f w ∂eqLaw l (B l) := by
  have h := eqLaw_jump_self_adjoint B α l hB hα f (fun _ => 1) hf measurable_const bf
    ⟨1, fun _ => by simp⟩ hfsym (fun _ _ _ _ => rfl)
  simpa only [one_mul, rate] using h

/-! ### Exact 1st and 2nd moment identities with unforcedLaw1/2 and forcedLaw1/2 -/

lemma swap_conj_eq {l : ℕ} (γ : Equiv.Perm (X l)) (x y : X l) :
    γ * Equiv.swap x y * γ⁻¹ = Equiv.swap (γ x) (γ y) := by
  ext z
  simp only [Equiv.Perm.mul_apply]
  by_cases h1 : z = γ x
  · subst h1; simp
  · by_cases h2 : z = γ y
    · subst h2; simp
    · have h1' : γ⁻¹ z ≠ x := fun h => h1 (by simpa using congrArg (⇑γ) h)
      have h2' : γ⁻¹ z ≠ y := fun h => h2 (by simpa using congrArg (⇑γ) h)
      rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp

private lemma perm_fun_bdd {l : ℕ} (f : Equiv.Perm (X l) → Equiv.Perm (X l) → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ τ : Equiv.Perm (X l), |f σ τ| ≤ C := by
  refine ⟨∑ σ : Equiv.Perm (X l), ∑ τ : Equiv.Perm (X l), |f σ τ|,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun σ τ => ?_⟩
  have h1 : |f σ τ| ≤ ∑ τ' : Equiv.Perm (X l), |f σ τ'| :=
    Finset.single_le_sum (f := fun τ' => |f σ τ'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ τ)
  have h2 : (∑ τ' : Equiv.Perm (X l), |f σ τ'|) ≤
      ∑ σ' : Equiv.Perm (X l), ∑ τ' : Equiv.Perm (X l), |f σ' τ'| :=
    Finset.single_le_sum (f := fun σ' => ∑ τ' : Equiv.Perm (X l), |f σ' τ'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
  exact h1.trans h2

lemma eqLaw_unforced_moment1 (l : ℕ) {B : ℝ} (hB : 0 < B)
    (f : Equiv.Perm (X l) → Equiv.Perm (X l) → ℝ)
    (hconj : ∀ γ π π' : Equiv.Perm (X l), f (γ * π * γ⁻¹) (γ * π' * γ⁻¹) = f π π') :
    (∫ w, (∫ x, f (perm l w) (perm l (x :: w)) ∂mark l B) ∂eqLaw l B) =
      ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        unforcedLaw1 l B π r * f π (π * Equiv.swap (r 0) (r 1)) := by
  have : IsProbabilityMeasure _ := mark_prob l hB
  have : IsProbabilityMeasure _ := baseLaw_prob l hB
  obtain ⟨Cf, hCf0, hCf⟩ := perm_fun_bdd f
  rw [integral_eqLaw l hB]
  have hm_pair : Measurable (fun p : Z l × (E l × ℝ) =>
      wt0 (perm l p.1) * f (perm l p.1) (perm l (p.2 :: p.1))) :=
    ((permAnyMeas wt0).comp measurable_fst).mul
      (permPairMeas (l := l) measurable_fst (consMeas.comp (measurable_snd.prodMk measurable_fst)) f)
  have hi_pair : Integrable (fun p : Z l × (E l × ℝ) =>
      wt0 (perm l p.1) * f (perm l p.1) (perm l (p.2 :: p.1)))
      ((baseLaw l B).prod (mark l B)) := by
    refine intBdd ((baseLaw l B).prod (mark l B)) hm_pair (C := (2 : ℝ) ^ (V l) * Cf) fun p => ?_
    rw [abs_mul, abs_of_pos (wt0_pos _)]
    exact mul_le_mul (wt0_le_two_pow_V _) (hCf _ _) (abs_nonneg _) (by positivity)
  have hmul : (fun w : Z l => wt0 (perm l w) * ∫ x, f (perm l w) (perm l (x :: w)) ∂mark l B) =
      fun w => ∫ x, wt0 (perm l w) * f (perm l w) (perm l (x :: w)) ∂mark l B :=
    funext fun w => (integral_const_mul _ _).symm
  rw [hmul, integral_integral_swap hi_pair]
  have hinner_eval : ∀ (e : E l) (b : ℝ), 0 < b → b < B →
      (∫ w, wt0 (perm l w) * f (perm l w) (perm l ((e, b) :: w)) ∂baseLaw l B) =
        ∑ σ : Equiv.Perm (X l), p0 l B σ * wt0 σ * f σ (σ * step e) := by
    intro e b hb0 hbB
    have : IsProbabilityMeasure _ := baseLawIoc_prob l hb0
    have : IsProbabilityMeasure _ := baseLawIoc_prob l hbB
    have hm_w : Measurable (fun w : Z l => wt0 (perm l w) * f (perm l w) (perm l ((e, b) :: w))) :=
      (permAnyMeas wt0).mul (permPairMeas (l := l) measurable_id
        (consMeas.comp (measurable_const.prodMk measurable_id)) f)
    have hbd_w : ∃ C : ℝ, ∀ w : Z l, |wt0 (perm l w) * f (perm l w) (perm l ((e, b) :: w))| ≤ C := by
      refine ⟨(2 : ℝ) ^ (V l) * Cf, fun w => ?_⟩
      rw [abs_mul, abs_of_pos (wt0_pos _)]
      exact mul_le_mul (wt0_le_two_pow_V _) (hCf _ _) (abs_nonneg _) (by positivity)
    have hperm_w : ∀ u v : Z l, u.Perm v → valid u →
        wt0 (perm l u) * f (perm l u) (perm l ((e, b) :: u)) =
        wt0 (perm l v) * f (perm l v) (perm l ((e, b) :: v)) := by
      intro u v hp hu
      have he1 := perm_eq_of_perm u v hp hu
      have he2 : perm l ((e, b) :: u) = perm l ((e, b) :: v) := by
        unfold perm
        have hsu := sortedPerm u v hp hu
        have : sorted ((e, b) :: u) = sorted ((e, b) :: v) := by
          change List.orderedInsert _ (e, b) (sorted u) = List.orderedInsert _ (e, b) (sorted v)
          rw [hsu]
        rw [this]
      rw [he1, he2]
    rw [baseLaw, baseLawIoc_split l hb0 hbB _ hm_w hbd_w hperm_w]
    have hcongr1 : (fun w₁ : Z l => ∫ w₂, wt0 (perm l (w₁ ++ w₂)) *
          f (perm l (w₁ ++ w₂)) (perm l ((e, b) :: (w₁ ++ w₂))) ∂baseLawIoc l b B) =ᵐ[baseLawIoc l 0 b]
        (fun w₁ => ∫ w₂, wt0 (perm l w₁ * perm l w₂) *
          f (perm l w₁ * perm l w₂) (perm l w₁ * perm l w₂ * step e) ∂baseLawIoc l b B) := by
      filter_upwards [baseLawIoc_mem_Ioo l hb0] with w₁ hw₁
      refine integral_congr_ae ?_
      filter_upwards [baseLawIoc_mem_Ioo l hbB] with w₂ hw₂
      have hp1 := perm_append_of_lt (fun c hc => (hw₁ c hc).2) (fun c hc => (hw₂ c hc).1)
      have hp2 := perm_cons_between (e := e) (fun c hc => (hw₁ c hc).2) (fun c hc => (hw₂ c hc).1)
      rw [hp1, hp2]
      have hconj1 : perm l w₁ * (perm l w₂ * perm l w₁) * (perm l w₁)⁻¹ = perm l w₁ * perm l w₂ := by
        group
      have hconj2 : perm l w₁ * (perm l w₂ * step e * perm l w₁) * (perm l w₁)⁻¹ =
          perm l w₁ * perm l w₂ * step e := by
        group
      rw [← wt0_conj (perm l w₁), hconj1, ← hconj (perm l w₁), hconj1, hconj2]
    rw [integral_congr_ae hcongr1]
    simp_rw [fun w₁ : Z l => baseLawIoc_perm_avg_p0 l hbB
      (fun A₂ => wt0 (perm l w₁ * A₂) * f (perm l w₁ * A₂) (perm l w₁ * A₂ * step e))]
    rw [baseLawIoc_perm_avg_p0 l hb0 (fun A₁ =>
      ∑ σ : Equiv.Perm (X l), p0 l (B - b) σ * (wt0 (A₁ * σ) * f (A₁ * σ) (A₁ * σ * step e)))]
    simp_rw [sub_zero, Finset.mul_sum]
    have hreidx : ∀ A₁ : Equiv.Perm (X l),
        (∑ A₂ : Equiv.Perm (X l), p0 l b A₁ * (p0 l (B - b) A₂ *
          (wt0 (A₁ * A₂) * f (A₁ * A₂) (A₁ * A₂ * step e)))) =
        ∑ σ : Equiv.Perm (X l), p0 l b A₁ * p0 l (B - b) (A₁⁻¹ * σ) *
          (wt0 σ * f σ (σ * step e)) := by
      intro A₁
      let eqv : Equiv.Perm (X l) ≃ Equiv.Perm (X l) := Equiv.mulLeft A₁
      refine Fintype.sum_equiv eqv _ _ fun A₂ => ?_
      dsimp only [eqv, Equiv.coe_mulLeft]
      have hinv : A₁⁻¹ * (A₁ * A₂) = A₂ := by group
      rw [hinv]
      ring
    simp_rw [hreidx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_mul, ← p0_add_right l b (B - b) σ, add_sub_cancel, mul_assoc]
  have hmark_ae : ∀ᵐ x ∂mark l B, 0 < x.2 ∧ x.2 < B := by
    have h := baseLawIoc_mem_Ioo l hB
    rw [baseLawIoc, lawSum, Measure.ae_sum_iff] at h
    have h1_ne := poisson_singleton_ne_zero (rateIoc_pos l hB) 1
    have h1 := ae_of_smul_ne_zero h1_ne (h 1)
    rw [iid, ae_map_iff ofFnMeas.aemeasurable (memIooMeas l 0 B)] at h1
    have heval : MeasurePreserving (Function.eval (0 : Fin 1))
        (Measure.pi (fun _ : Fin 1 => mark l B)) (mark l B) :=
      measurePreserving_eval (fun _ : Fin 1 => mark l B) 0
    have hset : MeasurableSet {x : E l × ℝ | 0 < x.2 ∧ x.2 < B} := by
      change MeasurableSet ({x : E l × ℝ | 0 < x.2} ∩ {x : E l × ℝ | x.2 < B})
      exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const)
    have hm0 : Measurable (Function.eval (0 : Fin 1) : (Fin 1 → E l × ℝ) → E l × ℝ) :=
      measurable_pi_apply 0
    rw [← heval.map_eq, ae_map_iff hm0.aemeasurable hset]
    filter_upwards [h1] with v hv
    exact hv (v 0) (List.mem_ofFn.mpr ⟨0, rfl⟩)
  have hcongr_mark : (fun x : E l × ℝ =>
        ∫ w, wt0 (perm l w) * f (perm l w) (perm l (x :: w)) ∂baseLaw l B) =ᵐ[mark l B]
      (fun x : E l × ℝ => ∑ σ : Equiv.Perm (X l), p0 l B σ * wt0 σ * f σ (σ * step x.1)) := by
    filter_upwards [hmark_ae] with x hx
    exact hinner_eval x.1 x.2 hx.1 hx.2
  rw [integral_congr_ae hcongr_mark]
  let gE (e : E l) : ℝ := ∑ σ : Equiv.Perm (X l), p0 l B σ * wt0 σ * f σ (σ * step e)
  have hm_const : Measurable (fun x : E l × ℝ => gE x.1) :=
    (measurable_of_countable gE).comp measurable_fst
  have hbd_const : ∃ C : ℝ, ∀ x : E l × ℝ, |gE x.1| ≤ C := by
    refine ⟨∑ σ : Equiv.Perm (X l), p0 l B σ * wt0 σ * Cf, fun x => ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (p0_nonneg l hB.le σ), abs_of_pos (wt0_pos σ)]
    exact mul_le_mul_of_nonneg_left (hCf _ _) (mul_nonneg (p0_nonneg l hB.le σ) (wt0_pos σ).le)
  change (∫ x, gE x.1 ∂mark l B) / bg l B wt0 = _
  rw [mark, markIoc_avg l hB (fun x => gE x.1) hm_const hbd_const]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, gE]
  have hBne : B ≠ 0 := hB.ne'
  have hEcard : (Fintype.card (E l) : ℝ) = 3 * (V l : ℝ) := by
    rw [card_E]; push_cast; ring
  have hvol : volIoc l 0 B = B * (Fintype.card (E l) : ℝ) := by
    rw [volIoc, hEcard]; ring
  rw [← Finset.mul_sum, hvol, mul_div_mul_left _ _ hBne]
  have hSpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (X l)) : ℝ) := by positivity
  have hSsum : (∑ e : E l, ∑ σ : Equiv.Perm (X l), p0 l B σ * wt0 σ * f σ (σ * step e)) =
      (1 / (Fintype.card (Equiv.Perm (X l)) : ℝ)) *
        ∑ e : E l, ∑ γ : Equiv.Perm (X l), ∑ π : Equiv.Perm (X l),
          p0 l B (γ⁻¹ * π * γ) * wt0 π * f π (π * Equiv.swap (γ e.1) (γ (tip e))) := by
    have hinner (e : E l) (γ : Equiv.Perm (X l)) :
        (∑ π : Equiv.Perm (X l), p0 l B (γ⁻¹ * π * γ) * wt0 π *
          f π (π * Equiv.swap (γ e.1) (γ (tip e)))) =
        ∑ σ : Equiv.Perm (X l), p0 l B σ * wt0 σ * f σ (σ * step e) := by
      let eqv : Equiv.Perm (X l) ≃ Equiv.Perm (X l) :=
        { toFun := fun π => γ⁻¹ * π * γ
          invFun := fun σ => γ * σ * γ⁻¹
          left_inv := fun π => by group
          right_inv := fun σ => by group }
      refine Fintype.sum_equiv eqv _ _ fun π => ?_
      dsimp only [eqv, Equiv.coe_fn_mk]
      have hwt : wt0 (γ⁻¹ * π * γ) = wt0 π := by simpa only [inv_inv] using wt0_conj γ⁻¹ π
      have hf : f (γ⁻¹ * π * γ) (γ⁻¹ * π * γ * step e) =
          f π (π * Equiv.swap (γ e.1) (γ (tip e))) := by
        rw [← hconj γ]
        have h1 : γ * (γ⁻¹ * π * γ) * γ⁻¹ = π := by group
        have h2 : γ * (γ⁻¹ * π * γ * step e) * γ⁻¹ = π * (γ * step e * γ⁻¹) := by group
        rw [h1, h2, step, swap_conj_eq]
      rw [hwt, hf]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [hSpos.ne']
  rw [hSsum]
  unfold unforcedLaw1
  have hgroup : ∀ π : Equiv.Perm (X l),
      (∑ r : Fin 2 → X l, ∑ e : E l, ∑ γ : Equiv.Perm (X l),
        (if γ e.1 = r 0 ∧ γ (tip e) = r 1 then p0 l B (γ⁻¹ * π * γ) else 0) *
          f π (π * Equiv.swap (r 0) (r 1))) =
      ∑ e : E l, ∑ γ : Equiv.Perm (X l),
        p0 l B (γ⁻¹ * π * γ) * f π (π * Equiv.swap (γ e.1) (γ (tip e))) := by
    intro π
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_eq_single ![γ e.1, γ (tip e)]]
    · simp
    · intro r _ hr
      have hne : ¬ (γ e.1 = r 0 ∧ γ (tip e) = r 1) := by
        rintro ⟨h0, h1⟩
        apply hr
        funext i
        fin_cases i
        · exact h0.symm
        · exact h1.symm
      rw [ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h_rhs :
      (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        wt0 π / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) * (Fintype.card (E l) : ℝ)) *
          (∑ e : E l, ∑ γ : Equiv.Perm (X l),
            if γ e.1 = r 0 ∧ γ (tip e) = r 1 then p0 l B (γ⁻¹ * π * γ) else 0) *
            f π (π * Equiv.swap (r 0) (r 1))) =
      (∑ π : Equiv.Perm (X l),
        wt0 π / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) * (Fintype.card (E l) : ℝ)) *
          ∑ e : E l, ∑ γ : Equiv.Perm (X l),
            p0 l B (γ⁻¹ * π * γ) * f π (π * Equiv.swap (γ e.1) (γ (tip e)))) := by
    refine Finset.sum_congr rfl fun π _ => ?_
    trans (wt0 π / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) * (Fintype.card (E l) : ℝ)) *
      ∑ r : Fin 2 → X l, (∑ e : E l, ∑ γ : Equiv.Perm (X l),
        if γ e.1 = r 0 ∧ γ (tip e) = r 1 then p0 l B (γ⁻¹ * π * γ) else 0) *
        f π (π * Equiv.swap (r 0) (r 1)))
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    · congr 1
      rw [← hgroup π]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul]
  rw [h_rhs]
  have hswap1 :
      (∑ e : E l, ∑ γ : Equiv.Perm (X l), ∑ π : Equiv.Perm (X l),
        p0 l B (γ⁻¹ * π * γ) * wt0 π * f π (π * Equiv.swap (γ e.1) (γ (tip e)))) =
      ∑ π : Equiv.Perm (X l), ∑ e : E l, ∑ γ : Equiv.Perm (X l),
        wt0 π * (p0 l B (γ⁻¹ * π * γ) * f π (π * Equiv.swap (γ e.1) (γ (tip e)))) := by
    rw [Finset.sum_comm]
    have h1 : ∀ γ : Equiv.Perm (X l),
        (∑ e : E l, ∑ π : Equiv.Perm (X l),
          p0 l B (γ⁻¹ * π * γ) * wt0 π * f π (π * Equiv.swap (γ e.1) (γ (tip e)))) =
        ∑ π : Equiv.Perm (X l), ∑ e : E l,
          wt0 π * (p0 l B (γ⁻¹ * π * γ) * f π (π * Equiv.swap (γ e.1) (γ (tip e)))) := by
      intro γ
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun e _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_comm
  rw [hswap1]
  simp_rw [← Finset.mul_sum, div_eq_mul_inv]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [mul_inv, mul_inv]
  ring

lemma eqLaw_forced_moment1 (l : ℕ) {B : ℝ} (hB : 0 < B)
    (f : Equiv.Perm (X l) → Equiv.Perm (X l) → ℝ)
    (hconj : ∀ γ π π' : Equiv.Perm (X l), f (γ * π * γ⁻¹) (γ * π' * γ⁻¹) = f π π') :
    (∫ w, ((∑ i : Fin w.length, f (perm l w) (perm l (w.eraseIdx i.val))) / rateIoc l 0 B)
        ∂eqLaw l B) =
      ∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
        forcedLaw1 l B π r * f π (π * Equiv.swap (r 0) (r 1)) := by
  have : IsProbabilityMeasure _ := mark_prob l hB
  have : IsProbabilityMeasure _ := baseLaw_prob l hB
  obtain ⟨Cf, hCf0, hCf⟩ := perm_fun_bdd f
  rw [integral_eqLaw l hB]
  let H (v w : Z l) : ℝ := wt0 (perm l w) * f (perm l w) (perm l v)
  have hH_meas : Measurable (Function.uncurry H) :=
    ((permAnyMeas wt0).comp measurable_snd).mul (permPairMeas (l := l) measurable_snd measurable_fst f)
  have hH_sym : ∀ u v w : Z l, v.Perm w → valid v → H u v = H u w := by
    intro u v w hp hv
    dsimp only [H]; rw [perm_eq_of_perm v w hp hv]
  have hH_bdd : ∀ u v : Z l, |H u v| ≤ (2 : ℝ) ^ (V l) * Cf := by
    intro u v; dsimp only [H]
    rw [abs_mul, abs_of_pos (wt0_pos _)]
    exact mul_le_mul (wt0_le_two_pow_V _) (hCf _ _) (abs_nonneg _) (by positivity)
  have hrew : (fun w : Z l => wt0 (perm l w) *
        ((∑ i : Fin w.length, f (perm l w) (perm l (w.eraseIdx i.val))) / rateIoc l 0 B)) =
      fun w => (∑ i : Fin w.length, H (w.eraseIdx i.val) w) / rateIoc l 0 B := by
    funext w; dsimp only [H]; rw [mul_div_assoc', Finset.mul_sum]
  rw [hrew, palm1_baseLaw l hB H hH_meas hH_sym hH_bdd]
  let ftilde (π π' : Equiv.Perm (X l)) : ℝ :=
    (2 : ℝ) ^ ((cycCount π' : ℤ) - (cycCount π : ℤ)) * f π' π
  have hftilde_conj : ∀ γ π π' : Equiv.Perm (X l),
      ftilde (γ * π * γ⁻¹) (γ * π' * γ⁻¹) = ftilde π π' := by
    intro γ π π'; dsimp only [ftilde]; rw [cycCount_conj, cycCount_conj, hconj]
  have hrew2 : (fun v : Z l => ∫ x, H v (x :: v) ∂mark l B) =
      fun v => wt0 (perm l v) * ∫ x, ftilde (perm l v) (perm l (x :: v)) ∂mark l B := by
    funext v
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [H, ftilde]
    have hpow : wt0 (perm l v) * (2 : ℝ) ^ ((cycCount (perm l (x :: v)) : ℤ) - (cycCount (perm l v) : ℤ)) =
        wt0 (perm l (x :: v)) := by
      rw [wt0_eq_two_pow_cyc, wt0_eq_two_pow_cyc, ← zpow_natCast, ← zpow_natCast,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    calc wt0 (perm l (x :: v)) * f (perm l (x :: v)) (perm l v)
        = (wt0 (perm l v) * (2 : ℝ) ^ ((cycCount (perm l (x :: v)) : ℤ) - (cycCount (perm l v) : ℤ))) *
            f (perm l (x :: v)) (perm l v) := by rw [hpow]
      _ = wt0 (perm l v) * ((2 : ℝ) ^ ((cycCount (perm l (x :: v)) : ℤ) - (cycCount (perm l v) : ℤ)) *
            f (perm l (x :: v)) (perm l v)) := by ring
  rw [hrew2, ← integral_eqLaw l hB, eqLaw_unforced_moment1 l hB ftilde hftilde_conj]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_congr rfl fun r _ => ?_
  let eqv : Equiv.Perm (X l) ≃ Equiv.Perm (X l) := Equiv.mulRight (Equiv.swap (r 0) (r 1))
  refine Fintype.sum_equiv eqv _ _ fun π₀ => ?_
  dsimp only [eqv, Equiv.coe_mulRight, forcedLaw1, ftilde]
  have hinv : π₀ * Equiv.swap (r 0) (r 1) * Equiv.swap (r 0) (r 1) = π₀ := by
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  rw [hinv]
  ring

/-! ### Shared helpers for 2nd moment identities -/

lemma mark_prod_avg_eq (l : ℕ) {B C : ℝ} (hB : 0 < B) (_hC : 0 ≤ C)
    (H : (E l × ℝ) × (E l × ℝ) → ℝ) (hH : Measurable H) (hbH : ∀ p, |H p| ≤ C) :
    (∫ p : (E l × ℝ) × (E l × ℝ), H p ∂((mark l B).prod (mark l B))) =
      (∫ b₁ in (0 : ℝ)..B, ∫ b₂ in (0 : ℝ)..B,
        ∑ e₁ : E l, ∑ e₂ : E l, H ((e₁, b₁), (e₂, b₂))) / (volIoc l 0 B) ^ 2 := by
  have : IsProbabilityMeasure _ := mark_prob l hB
  rw [integral_prod H (intBdd ((mark l B).prod (mark l B)) hH hbH)]
  have hm_mid : Measurable (fun x₁ : E l × ℝ => ∫ x₂, H (x₁, x₂) ∂mark l B) :=
    hH.stronglyMeasurable.integral_prod_right'.measurable
  have hb_mid (x₁ : E l × ℝ) : |∫ x₂, H (x₁, x₂) ∂mark l B| ≤ C := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa using integral_mono (intBdd (mark l B) (hH.comp (measurable_const.prodMk measurable_id))
      (fun x₂ => hbH (x₁, x₂))).norm (integrable_const C)
      (fun x₂ => (Real.norm_eq_abs _).le.trans (hbH (x₁, x₂)))
  change (∫ x₁, (∫ x₂, H (x₁, x₂) ∂mark l B) ∂markIoc l 0 B) = _
  rw [markIoc_avg l hB _ hm_mid ⟨C, hb_mid⟩]
  have hinner_avg (e₁ : E l) (b₁ : ℝ) :
      (∫ x₂, H ((e₁, b₁), x₂) ∂mark l B) =
      (∑ e₂ : E l, ∫ b₂ in (0 : ℝ)..B, H ((e₁, b₁), (e₂, b₂))) / volIoc l 0 B :=
    markIoc_avg l hB _ (hH.comp (measurable_const.prodMk measurable_id)) ⟨C, fun x₂ => hbH _⟩
  simp_rw [hinner_avg, intervalIntegral.integral_div, ← Finset.sum_div, div_div, ← sq]
  congr 1
  have hint_ge (e₁ e₂ : E l) (b₁ : ℝ) :
      IntervalIntegrable (fun b₂ => H ((e₁, b₁), (e₂, b₂))) volume 0 B := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 B)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    exact intBdd _ (hH.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      (fun _ => hbH _)
  have hint_g1 (e₁ : E l) :
      IntervalIntegrable (fun b₁ => ∫ b₂ in (0 : ℝ)..B, ∑ e₂ : E l, H ((e₁, b₁), (e₂, b₂))) volume 0 B := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 B)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hm1 : Measurable (fun b₁ : ℝ => ∫ b₂ in Set.Ioc 0 B, ∑ e₂ : E l, H ((e₁, b₁), (e₂, b₂))) :=
      (Finset.measurable_fun_sum _ fun e₂ _ =>
        hH.comp ((measurable_const.prodMk measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
    simp_rw [intervalIntegral.integral_of_le hB.le]
    refine intBdd _ hm1 (C := B * (Fintype.card (E l) : ℝ) * C) fun b₁ => ?_
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      (C := (Fintype.card (E l) : ℝ) * C) fun b₂ _ => ?_).trans_eq ?_
    · rw [Real.norm_eq_abs]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun e₂ _ => hbH _).trans_eq (by simp))
    · rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hB.le]; ring
  have hstep1 : (∑ e₁ : E l, ∫ b₁ in (0 : ℝ)..B, ∑ e₂ : E l, ∫ b₂ in (0 : ℝ)..B, H ((e₁, b₁), (e₂, b₂))) =
      ∑ e₁ : E l, ∫ b₁ in (0 : ℝ)..B, ∫ b₂ in (0 : ℝ)..B, ∑ e₂ : E l, H ((e₁, b₁), (e₂, b₂)) := by
    refine Finset.sum_congr rfl fun e₁ _ => intervalIntegral.integral_congr fun b₁ _ => ?_
    exact (intervalIntegral.integral_finsetSum (fun e₂ _ => hint_ge e₁ e₂ b₁)).symm
  rw [hstep1, ← intervalIntegral.integral_finsetSum (fun e₁ _ => hint_g1 e₁)]
  refine intervalIntegral.integral_congr fun b₁ _ => ?_
  have hint_g2 (e₁ : E l) :
      IntervalIntegrable (fun b₂ => ∑ e₂ : E l, H ((e₁, b₁), (e₂, b₂))) volume 0 B := by
    have heq : (fun b₂ => ∑ e₂ : E l, H ((e₁, b₁), (e₂, b₂))) =
        ∑ e₂ : E l, fun b₂ => H ((e₁, b₁), (e₂, b₂)) := by funext b₂; simp
    rw [heq]
    exact IntervalIntegrable.sum _ fun e₂ _ => hint_ge e₁ e₂ b₁
  exact (intervalIntegral.integral_finsetSum (fun e₁ _ => hint_g2 e₁)).symm

lemma integral_square_of_gap {B : ℝ} (hB : 0 < B)
    (G : ℝ → ℝ → ℝ) (φ : ℝ → ℝ)
    (hGm : Measurable (Function.uncurry G))
    (hGb : ∃ C : ℝ, ∀ b₁ b₂, |G b₁ b₂| ≤ C)
    (hGsym : ∀ b₁ b₂, 0 < b₁ → b₁ < B → 0 < b₂ → b₂ < B → b₁ ≠ b₂ → G b₁ b₂ = G b₂ b₁)
    (hGgap : ∀ b₁ b₂, 0 < b₁ → b₁ < b₂ → b₂ < B → G b₁ b₂ = φ (b₂ - b₁))
    (hφ : ContinuousOn φ (Set.Icc 0 B)) :
    (∫ b₁ in (0 : ℝ)..B, ∫ b₂ in (0 : ℝ)..B, G b₁ b₂) =
      2 * ∫ Δ in (0 : ℝ)..B, (B - Δ) * φ Δ := by
  obtain ⟨C, hC⟩ := hGb
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) B)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  simp_rw [intervalIntegral.integral_of_le hB.le, integral_Ioc_eq_integral_Ioo]
  have hsplit_inner : ∀ b₁ ∈ Set.Ioo (0 : ℝ) B,
      (∫ b₂ in Set.Ioo 0 B, G b₁ b₂) =
      (∫ b₂ in Set.Ioo 0 b₁, G b₁ b₂) + (∫ b₂ in Set.Ioo b₁ B, G b₁ b₂) := by
    intro b₁ hb₁
    have hdisj : Disjoint (Set.Ioo 0 b₁) (Set.Ioo b₁ B) :=
      Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2.le h2.1
    have hae : Set.Ioo (0 : ℝ) B =ᵐ[volume] (Set.Ioo 0 b₁ ∪ Set.Ioo b₁ B : Set ℝ) := by
      refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
      · refine measure_mono_null (t := {b₁}) (fun x ⟨hx1, hx2⟩ => ?_) Real.volume_singleton
        simp only [Set.mem_Ioo, Set.mem_union, not_or] at hx1 hx2
        refine Set.mem_singleton_iff.mpr ?_
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hx2.1 ⟨hx1.1, hlt⟩
        · exact hx2.2 ⟨hgt, hx1.2⟩
      · refine measure_mono_null (t := ∅) (fun x ⟨hx1, hx2⟩ => ?_) measure_empty
        simp only [Set.mem_Ioo, Set.mem_union] at hx1 hx2
        rcases hx1 with ⟨h0, hlt⟩ | ⟨hgt, hB'⟩
        · exact hx2 ⟨h0, hlt.trans hb₁.2⟩
        · exact hx2 ⟨hb₁.1.trans hgt, hB'⟩
    rw [setIntegral_congr_set hae, setIntegral_union hdisj measurableSet_Ioo]
    · have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 b₁)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      exact intBdd _ (hGm.comp (measurable_const.prodMk measurable_id)) (fun _ => hC _ _)
    · have : IsFiniteMeasure (volume.restrict (Set.Ioo b₁ B)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      exact intBdd _ (hGm.comp (measurable_const.prodMk measurable_id)) (fun _ => hC _ _)
  rw [setIntegral_congr_fun measurableSet_Ioo hsplit_inner]
  have hI₁ : Integrable (fun b₁ => ∫ b₂ in Set.Ioo 0 b₁, G b₁ b₂) (volume.restrict (Set.Ioo 0 B)) := by
    let f₁ : ℝ × ℝ → ℝ := fun p => if p.2 < p.1 then G p.1 p.2 else 0
    have hf₁m : Measurable f₁ :=
      Measurable.ite (measurableSet_lt (measurable_snd : Measurable (fun p : ℝ × ℝ => p.2))
        (measurable_fst : Measurable (fun p : ℝ × ℝ => p.1))) hGm measurable_const
    have hi := intBdd ((volume.restrict (Set.Ioo 0 B)).prod (volume.restrict (Set.Ioo 0 B)))
      hf₁m (C := max C 0) fun p => by
        dsimp only [f₁]
        split_ifs
        · exact (hC _ _).trans (le_max_left _ _)
        · rw [abs_zero]; exact le_max_right _ _
    refine hi.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with b₁ hb₁
    have hsub : Set.Ioo 0 b₁ ⊆ Set.Ioo 0 B := fun x hx => ⟨hx.1, hx.2.trans hb₁.2⟩
    conv_rhs => rw [← Measure.restrict_restrict_of_subset hsub,
      ← integral_indicator (s := Set.Ioo 0 b₁) measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun b₂ hb₂ => ?_
    dsimp only [f₁]
    by_cases h : b₂ < b₁
    · simp [Set.indicator, Set.mem_Ioo, hb₂.1, h]
    · simp [Set.indicator, Set.mem_Ioo, h]
  have hI₂ : Integrable (fun b₁ => ∫ b₂ in Set.Ioo b₁ B, G b₁ b₂) (volume.restrict (Set.Ioo 0 B)) := by
    let f₂ : ℝ × ℝ → ℝ := fun p => if p.1 < p.2 then G p.1 p.2 else 0
    have hf₂m : Measurable f₂ :=
      Measurable.ite (measurableSet_lt (measurable_fst : Measurable (fun p : ℝ × ℝ => p.1))
        (measurable_snd : Measurable (fun p : ℝ × ℝ => p.2))) hGm measurable_const
    have hi := intBdd ((volume.restrict (Set.Ioo 0 B)).prod (volume.restrict (Set.Ioo 0 B)))
      hf₂m (C := max C 0) fun p => by
        dsimp only [f₂]
        split_ifs
        · exact (hC _ _).trans (le_max_left _ _)
        · rw [abs_zero]; exact le_max_right _ _
    refine hi.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with b₁ hb₁
    have hsub : Set.Ioo b₁ B ⊆ Set.Ioo 0 B := fun x hx => ⟨hb₁.1.trans hx.1, hx.2⟩
    conv_rhs => rw [← Measure.restrict_restrict_of_subset hsub,
      ← integral_indicator (s := Set.Ioo b₁ B) measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun b₂ hb₂ => ?_
    dsimp only [f₂]
    by_cases h : b₁ < b₂
    · simp [Set.indicator, Set.mem_Ioo, hb₂.2, h]
    · simp [Set.indicator, Set.mem_Ioo, h]
  rw [integral_add hI₁ hI₂]
  have hsym_int : (∫ b₁ in Set.Ioo 0 B, ∫ b₂ in Set.Ioo 0 b₁, G b₁ b₂) =
      ∫ b₁ in Set.Ioo 0 B, ∫ b₂ in Set.Ioo b₁ B, G b₁ b₂ := by
    have h1 : (∫ b₁ in Set.Ioo 0 B, ∫ b₂ in Set.Ioo 0 b₁, G b₁ b₂) =
        ∫ b₁ in Set.Ioo 0 B, ∫ b₂ in Set.Ioo 0 B, if b₂ < b₁ then G b₁ b₂ else 0 := by
      refine setIntegral_congr_fun measurableSet_Ioo fun b₁ hb₁ => ?_
      have hsub : Set.Ioo 0 b₁ ⊆ Set.Ioo 0 B := fun x hx => ⟨hx.1, hx.2.trans hb₁.2⟩
      rw [← Measure.restrict_restrict_of_subset hsub, ← integral_indicator measurableSet_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun b₂ hb₂ => ?_
      by_cases h : b₂ < b₁
      · simp [Set.indicator, Set.mem_Ioo, hb₂.1, h]
      · simp [Set.indicator, Set.mem_Ioo, h]
    have h2 : (∫ b₁ in Set.Ioo 0 B, ∫ b₂ in Set.Ioo b₁ B, G b₁ b₂) =
        ∫ b₁ in Set.Ioo 0 B, ∫ b₂ in Set.Ioo 0 B, if b₁ < b₂ then G b₁ b₂ else 0 := by
      refine setIntegral_congr_fun measurableSet_Ioo fun b₁ hb₁ => ?_
      have hsub : Set.Ioo b₁ B ⊆ Set.Ioo 0 B := fun x hx => ⟨hb₁.1.trans hx.1, hx.2⟩
      rw [← Measure.restrict_restrict_of_subset hsub, ← integral_indicator measurableSet_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun b₂ hb₂ => ?_
      by_cases h : b₁ < b₂
      · simp [Set.indicator, Set.mem_Ioo, hb₂.2, h]
      · simp [Set.indicator, Set.mem_Ioo, h]
    rw [h1, h2]
    have hi_sw : Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then G p.1 p.2 else 0)
        ((volume.restrict (Set.Ioo 0 B)).prod (volume.restrict (Set.Ioo 0 B))) :=
      intBdd _ (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hGm measurable_const)
        (C := max C 0) fun p => by split_ifs; exact (hC _ _).trans (le_max_left _ _); simp
    rw [integral_integral_swap hi_sw]
    refine setIntegral_congr_fun measurableSet_Ioo fun b₂ hb₂ => ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun b₁ hb₁ => ?_
    by_cases h : b₂ < b₁
    · simp only [h, ↓reduceIte]
      exact hGsym b₁ b₂ hb₁.1 hb₁.2 hb₂.1 hb₂.2 h.ne'
    · simp [h]
  rw [hsym_int, ← two_mul]
  congr 1
  have hrew : (∫ b₁ in Set.Ioo 0 B, ∫ b₂ in Set.Ioo b₁ B, G b₁ b₂) =
      ∫ b₁ in Set.Ioo 0 B, ∫ Δ in Set.Ioo 0 (B - b₁), φ Δ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun b₁ hb₁ => ?_
    have hcongr : (∫ b₂ in Set.Ioo b₁ B, G b₁ b₂) = ∫ b₂ in Set.Ioo b₁ B, φ (b₂ - b₁) :=
      setIntegral_congr_fun measurableSet_Ioo fun b₂ hb₂ => hGgap b₁ b₂ hb₁.1 hb₂.1 hb₂.2
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hb₁.2.le,
      ← intervalIntegral.integral_of_le (sub_nonneg.mpr hb₁.2.le)]
    simpa only [sub_self] using intervalIntegral.integral_comp_sub_right φ b₁ (a := b₁) (b := B)
  rw [hrew]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  let φ' (Δ : ℝ) : ℝ := (Set.Ioo 0 B).piecewise φ (fun _ => (0 : ℝ)) Δ
  have hφ'_meas : Measurable φ' :=
    (hφ.mono Set.Ioo_subset_Icc_self).measurable_piecewise continuousOn_const measurableSet_Ioo
  have hrew2 : (∫ b₁ in Set.Ioo 0 B, ∫ Δ in Set.Ioo 0 (B - b₁), φ Δ) =
      ∫ b₁ in Set.Ioo 0 B, ∫ Δ in Set.Ioo 0 B, if b₁ + Δ < B then φ' Δ else 0 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun b₁ hb₁ => ?_
    have hsub : Set.Ioo 0 (B - b₁) ⊆ Set.Ioo 0 B := fun Δ hΔ => ⟨hΔ.1, by linarith [hΔ.2, hb₁.1]⟩
    rw [← Measure.restrict_restrict_of_subset hsub, ← integral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun Δ hΔ => ?_
    by_cases h : b₁ + Δ < B
    · have hΔ' : Δ ∈ Set.Ioo 0 (B - b₁) := ⟨hΔ.1, by linarith⟩
      rw [Set.indicator_of_mem hΔ', ite_eq_left h]
      dsimp only [φ', Set.piecewise]
      rw [ite_eq_left hΔ]
    · have hΔ' : Δ ∉ Set.Ioo 0 (B - b₁) := fun h' => h (by linarith [h'.2])
      rw [Set.indicator_of_notMem hΔ', ite_eq_right h]
  rw [hrew2]
  have hi_sw2 : Integrable (fun p : ℝ × ℝ => if p.1 + p.2 < B then φ' p.2 else 0)
      ((volume.restrict (Set.Ioo 0 B)).prod (volume.restrict (Set.Ioo 0 B))) :=
    intBdd _ (Measurable.ite (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
      (hφ'_meas.comp measurable_snd) measurable_const) (C := max M 0) fun p => by
        split_ifs with h1
        · dsimp only [φ', Set.piecewise]
          split_ifs with h2
          · have hmp := hM p.2 (Set.Ioo_subset_Icc_self h2)
            rw [Real.norm_eq_abs] at hmp
            exact hmp.trans (le_max_left _ _)
          · rw [abs_zero]; exact le_max_right _ _
        · rw [abs_zero]; exact le_max_right _ _
  rw [integral_integral_swap hi_sw2]
  refine setIntegral_congr_fun measurableSet_Ioo fun Δ hΔ => ?_
  have hsub : Set.Ioo 0 (B - Δ) ⊆ Set.Ioo 0 B := fun b₁ hb₁ => ⟨hb₁.1, by linarith [hb₁.2, hΔ.1]⟩
  have hcongr : (∫ b₁ in Set.Ioo 0 B, if b₁ + Δ < B then φ' Δ else 0) =
      ∫ _b₁ in Set.Ioo 0 (B - Δ), φ Δ := by
    symm
    rw [← Measure.restrict_restrict_of_subset hsub, ← integral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun b₁ hb₁ => ?_
    by_cases h : b₁ + Δ < B
    · have hb₁' : b₁ ∈ Set.Ioo 0 (B - Δ) := ⟨hb₁.1, by linarith⟩
      rw [Set.indicator_of_mem hb₁', ite_eq_left h]
      dsimp only [φ', Set.piecewise]
      rw [ite_eq_left hΔ]
    · have hb₁' : b₁ ∉ Set.Ioo 0 (B - Δ) := fun h' => h (by linarith [h'.2])
      rw [Set.indicator_of_notMem hb₁', ite_eq_right h]
  rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hΔ.2.le)]

private lemma cont_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma p0_continuous (l : ℕ) (σ : Equiv.Perm (X l)) : Continuous (fun t : ℝ => p0 l t σ) := by
  let c : ℕ → ℝ := fun n => ∑ e : Fin n → E l, if net e = σ then (1 : ℝ) else 0
  have heq : (fun t : ℝ => p0 l t σ) = fun t =>
      Real.exp (-3 * (V l : ℝ) * t / 2) *
        ∑' n : ℕ, ((t / 2) ^ n / (n.factorial : ℝ)) * c n := rfl
  rw [heq]
  have h1 : Continuous (fun t : ℝ => Real.exp (-3 * (V l : ℝ) * t / 2)) :=
    Real.continuous_exp.comp (((continuous_const.mul continuous_id).div_const 2))
  have hc_nonneg (n : ℕ) : 0 ≤ c n :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hc_le (n : ℕ) : c n ≤ (Fintype.card (E l) : ℝ) ^ n := by
    refine (Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num : c n ≤ ∑ _e : Fin n → E l, (1 : ℝ)).trans_eq ?_
    simp
  have h2 : Continuous (fun t : ℝ => ∑' n : ℕ, ((t / 2) ^ n / (n.factorial : ℝ)) * c n) := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let R : ℝ := |t₀| + 1
    have hR0 : 0 ≤ R := by positivity
    have hcontOn : ContinuousOn (fun t : ℝ => ∑' n : ℕ, ((t / 2) ^ n / (n.factorial : ℝ)) * c n)
        (Metric.closedBall t₀ 1) := by
      refine continuousOn_tsum
        (u := fun n => ((R / 2) * (Fintype.card (E l) : ℝ)) ^ n / (n.factorial : ℝ))
        (fun n => (((continuous_id.div_const 2).pow n).div_const _).mul continuous_const |>.continuousOn)
        (Real.summable_pow_div_factorial _) (fun n t ht => ?_)
      have htR : |t| ≤ R := by
        rw [Metric.mem_closedBall, Real.dist_eq] at ht
        have := abs_sub_abs_le_abs_sub t t₀
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos (by positivity : (0 : ℝ) < (n.factorial : ℝ)), abs_of_nonneg (hc_nonneg n),
        mul_pow, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right htR (by norm_num)) n)
        (hc_le n) (hc_nonneg n) (by positivity)
    exact hcontOn.continuousAt (Metric.closedBall_mem_nhds t₀ zero_lt_one)
  exact h1.mul h2

private lemma unforcedLaw2_gap_continuous (l : ℕ) (B : ℝ) (π : Equiv.Perm (X l)) (r : Fin 4 → X l) :
    Continuous (fun Δ : ℝ => unforcedLaw2_gap l B Δ π r) := by
  unfold unforcedLaw2_gap
  refine continuous_const.mul ?_
  refine cont_finset_sum _ _ fun e₁ _ => cont_finset_sum _ _ fun e₂ _ =>
    cont_finset_sum _ _ fun A₂ _ => cont_finset_sum _ _ fun γ _ => ?_
  split_ifs
  · exact (p0_continuous l A₂).mul
      ((p0_continuous l (γ⁻¹ * π * γ * A₂⁻¹)).comp (continuous_const.sub continuous_id))
  · exact continuous_const

set_option maxHeartbeats 600000 in
lemma sum_A_eq_unforcedLaw2_gap (l : ℕ) {B b₁ b₂ : ℝ} (hB : 0 ≤ B)
    (Φ : Equiv.Perm (X l) → (Fin 4 → X l) → ℝ)
    (hconj : ∀ γ π r, Φ (γ * π * γ⁻¹) (γ ∘ r) = Φ π r) :
    (∑ e₁ : E l, ∑ e₂ : E l, ∑ A₁ : Equiv.Perm (X l), ∑ A₂ : Equiv.Perm (X l), ∑ A₃ : Equiv.Perm (X l),
      p0 l b₁ A₁ * p0 l (b₂ - b₁) A₂ * p0 l (B - b₂) A₃ * wt0 (A₁ * A₃ * A₂) *
        Φ (A₁ * A₃ * A₂) ![e₁.1, tip e₁, A₂⁻¹ e₂.1, A₂⁻¹ (tip e₂)]) =
    bg l B wt0 * ((Fintype.card (E l) : ℝ) ^ 2) *
      ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l, unforcedLaw2_gap l B (b₂ - b₁) π r * Φ π r := by
  have hinner_A13 (e₁ e₂ : E l) (A₂ : Equiv.Perm (X l)) :
      (∑ A₁ : Equiv.Perm (X l), ∑ A₃ : Equiv.Perm (X l),
        p0 l b₁ A₁ * p0 l (b₂ - b₁) A₂ * p0 l (B - b₂) A₃ * wt0 (A₁ * A₃ * A₂) *
          Φ (A₁ * A₃ * A₂) ![e₁.1, tip e₁, A₂⁻¹ e₂.1, A₂⁻¹ (tip e₂)]) =
      ∑ σ : Equiv.Perm (X l),
        p0 l (b₂ - b₁) A₂ * p0 l (B - (b₂ - b₁)) (σ * A₂⁻¹) * wt0 σ *
          Φ σ ![e₁.1, tip e₁, A₂⁻¹ e₂.1, A₂⁻¹ (tip e₂)] := by
    have hreidx (A₁ : Equiv.Perm (X l)) :
        (∑ A₃ : Equiv.Perm (X l),
          p0 l b₁ A₁ * p0 l (b₂ - b₁) A₂ * p0 l (B - b₂) A₃ * wt0 (A₁ * A₃ * A₂) *
            Φ (A₁ * A₃ * A₂) ![e₁.1, tip e₁, A₂⁻¹ e₂.1, A₂⁻¹ (tip e₂)]) =
        ∑ σ : Equiv.Perm (X l),
          p0 l b₁ A₁ * p0 l (B - b₂) (A₁⁻¹ * (σ * A₂⁻¹)) *
            (p0 l (b₂ - b₁) A₂ * wt0 σ * Φ σ ![e₁.1, tip e₁, A₂⁻¹ e₂.1, A₂⁻¹ (tip e₂)]) := by
      let eqv : Equiv.Perm (X l) ≃ Equiv.Perm (X l) :=
        (Equiv.mulLeft A₁).trans (Equiv.mulRight A₂)
      refine Fintype.sum_equiv eqv _ _ fun A₃ => ?_
      dsimp only [eqv, Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight]
      have hinv : A₁⁻¹ * (A₁ * A₃ * A₂ * A₂⁻¹) = A₃ := by group
      rw [hinv]; ring
    simp_rw [hreidx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_mul, ← p0_add_right l b₁ (B - b₂) (σ * A₂⁻¹)]
    have htime : b₁ + (B - b₂) = B - (b₂ - b₁) := by ring
    rw [htime]; ring
  have hreord :
      (∑ e₁ : E l, ∑ e₂ : E l, ∑ A₁ : Equiv.Perm (X l), ∑ A₂ : Equiv.Perm (X l), ∑ A₃ : Equiv.Perm (X l),
        p0 l b₁ A₁ * p0 l (b₂ - b₁) A₂ * p0 l (B - b₂) A₃ * wt0 (A₁ * A₃ * A₂) *
          Φ (A₁ * A₃ * A₂) ![e₁.1, tip e₁, A₂⁻¹ e₂.1, A₂⁻¹ (tip e₂)]) =
      ∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), ∑ σ : Equiv.Perm (X l),
        p0 l (b₂ - b₁) A₂ * p0 l (B - (b₂ - b₁)) (σ * A₂⁻¹) * wt0 σ *
          Φ σ ![e₁.1, tip e₁, A₂⁻¹ e₂.1, A₂⁻¹ (tip e₂)] := by
    refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun A₂ _ => hinner_A13 e₁ e₂ A₂
  rw [hreord]
  have hSpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (X l)) : ℝ) := by positivity
  have hconj_step (e₁ e₂ : E l) (A₂ : Equiv.Perm (X l)) :
      (∑ σ : Equiv.Perm (X l),
        p0 l (b₂ - b₁) A₂ * p0 l (B - (b₂ - b₁)) (σ * A₂⁻¹) * wt0 σ *
          Φ σ ![e₁.1, tip e₁, A₂⁻¹ e₂.1, A₂⁻¹ (tip e₂)]) =
      (1 / (Fintype.card (Equiv.Perm (X l)) : ℝ)) *
        ∑ γ : Equiv.Perm (X l), ∑ π : Equiv.Perm (X l),
          p0 l (b₂ - b₁) A₂ * p0 l (B - (b₂ - b₁)) (γ⁻¹ * π * γ * A₂⁻¹) * wt0 π *
            Φ π ![γ e₁.1, γ (tip e₁), γ (A₂⁻¹ e₂.1), γ (A₂⁻¹ (tip e₂))] := by
    have h1 (γ : Equiv.Perm (X l)) :
        (∑ π : Equiv.Perm (X l),
          p0 l (b₂ - b₁) A₂ * p0 l (B - (b₂ - b₁)) (γ⁻¹ * π * γ * A₂⁻¹) * wt0 π *
            Φ π ![γ e₁.1, γ (tip e₁), γ (A₂⁻¹ e₂.1), γ (A₂⁻¹ (tip e₂))]) =
        ∑ σ : Equiv.Perm (X l),
          p0 l (b₂ - b₁) A₂ * p0 l (B - (b₂ - b₁)) (σ * A₂⁻¹) * wt0 σ *
            Φ σ ![e₁.1, tip e₁, A₂⁻¹ e₂.1, A₂⁻¹ (tip e₂)] := by
      let eqv : Equiv.Perm (X l) ≃ Equiv.Perm (X l) :=
        { toFun := fun π => γ⁻¹ * π * γ
          invFun := fun σ => γ * σ * γ⁻¹
          left_inv := fun π => by group
          right_inv := fun σ => by group }
      refine Fintype.sum_equiv eqv _ _ fun π => ?_
      dsimp only [eqv, Equiv.coe_fn_mk]
      have hwt : wt0 (γ⁻¹ * π * γ) = wt0 π := by simpa only [inv_inv] using wt0_conj γ⁻¹ π
      have hΦ : Φ (γ⁻¹ * π * γ) ![e₁.1, tip e₁, A₂⁻¹ e₂.1, A₂⁻¹ (tip e₂)] =
          Φ π ![γ e₁.1, γ (tip e₁), γ (A₂⁻¹ e₂.1), γ (A₂⁻¹ (tip e₂))] := by
        rw [← hconj γ]
        have h1 : γ * (γ⁻¹ * π * γ) * γ⁻¹ = π := by group
        have h2 : γ ∘ ![e₁.1, tip e₁, A₂⁻¹ e₂.1, A₂⁻¹ (tip e₂)] =
            ![γ e₁.1, γ (tip e₁), γ (A₂⁻¹ e₂.1), γ (A₂⁻¹ (tip e₂))] := by
          funext i; fin_cases i <;> rfl
        rw [h1, h2]
      rw [hwt, hΦ]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hSpos.ne']
  simp_rw [hconj_step, ← Finset.mul_sum]
  unfold unforcedLaw2_gap
  have hgroup : ∀ π : Equiv.Perm (X l),
      (∑ r : Fin 4 → X l,
        (∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
          if γ e₁.1 = r 0 ∧ γ (tip e₁) = r 1 ∧ γ (A₂⁻¹ e₂.1) = r 2 ∧ γ (A₂⁻¹ (tip e₂)) = r 3
          then p0 l (b₂ - b₁) A₂ * p0 l (B - (b₂ - b₁)) (γ⁻¹ * π * γ * A₂⁻¹)
          else 0) * Φ π r) =
      ∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
        p0 l (b₂ - b₁) A₂ * p0 l (B - (b₂ - b₁)) (γ⁻¹ * π * γ * A₂⁻¹) *
          Φ π ![γ e₁.1, γ (tip e₁), γ (A₂⁻¹ e₂.1), γ (A₂⁻¹ (tip e₂))] := by
    intro π
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_eq_single ![γ e₁.1, γ (tip e₁), γ (A₂⁻¹ e₂.1), γ (A₂⁻¹ (tip e₂))]]
    · simp
    · intro r _ hr
      have hne : ¬ (γ e₁.1 = r 0 ∧ γ (tip e₁) = r 1 ∧ γ (A₂⁻¹ e₂.1) = r 2 ∧ γ (A₂⁻¹ (tip e₂)) = r 3) := by
        rintro ⟨h0, h1, h2, h3⟩
        apply hr
        funext i; fin_cases i
        · exact h0.symm
        · exact h1.symm
        · exact h2.symm
        · exact h3.symm
      rw [ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hRHS :
      bg l B wt0 * ((Fintype.card (E l) : ℝ) ^ 2) *
        (∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
          wt0 π / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) * ((Fintype.card (E l) : ℝ) ^ 2)) *
            (∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
              if γ e₁.1 = r 0 ∧ γ (tip e₁) = r 1 ∧ γ (A₂⁻¹ e₂.1) = r 2 ∧ γ (A₂⁻¹ (tip e₂)) = r 3
              then p0 l (b₂ - b₁) A₂ * p0 l (B - (b₂ - b₁)) (γ⁻¹ * π * γ * A₂⁻¹)
              else 0) * Φ π r) =
      (1 / (Fintype.card (Equiv.Perm (X l)) : ℝ)) *
        ∑ π : Equiv.Perm (X l), ∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
          p0 l (b₂ - b₁) A₂ * p0 l (B - (b₂ - b₁)) (γ⁻¹ * π * γ * A₂⁻¹) * wt0 π *
            Φ π ![γ e₁.1, γ (tip e₁), γ (A₂⁻¹ e₂.1), γ (A₂⁻¹ (tip e₂))] := by
    have hEne : (Fintype.card (E l) : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (card_E_pos l).ne'
    have hbgne : bg l B wt0 ≠ 0 := (bg_wt0_pos l hB).ne'
    have hStep1 : ∀ π : Equiv.Perm (X l),
        (∑ r : Fin 4 → X l,
          wt0 π / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) * ((Fintype.card (E l) : ℝ) ^ 2)) *
            (∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
              if γ e₁.1 = r 0 ∧ γ (tip e₁) = r 1 ∧ γ (A₂⁻¹ e₂.1) = r 2 ∧ γ (A₂⁻¹ (tip e₂)) = r 3
              then p0 l (b₂ - b₁) A₂ * p0 l (B - (b₂ - b₁)) (γ⁻¹ * π * γ * A₂⁻¹)
              else 0) * Φ π r) =
        wt0 π / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) * ((Fintype.card (E l) : ℝ) ^ 2)) *
          ∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
            p0 l (b₂ - b₁) A₂ * p0 l (B - (b₂ - b₁)) (γ⁻¹ * π * γ * A₂⁻¹) *
              Φ π ![γ e₁.1, γ (tip e₁), γ (A₂⁻¹ e₂.1), γ (A₂⁻¹ (tip e₂))] := by
      intro π
      trans (wt0 π / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) * ((Fintype.card (E l) : ℝ) ^ 2)) *
        ∑ r : Fin 4 → X l, (∑ e₁ : E l, ∑ e₂ : E l, ∑ A₂ : Equiv.Perm (X l), ∑ γ : Equiv.Perm (X l),
          if γ e₁.1 = r 0 ∧ γ (tip e₁) = r 1 ∧ γ (A₂⁻¹ e₂.1) = r 2 ∧ γ (A₂⁻¹ (tip e₂)) = r 3
          then p0 l (b₂ - b₁) A₂ * p0 l (B - (b₂ - b₁)) (γ⁻¹ * π * γ * A₂⁻¹)
          else 0) * Φ π r)
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      · exact congrArg (wt0 π / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) * ((Fintype.card (E l) : ℝ) ^ 2)) * ·) (hgroup π)
    simp_rw [hStep1]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hc : bg l B wt0 * (Fintype.card (E l) : ℝ) ^ 2 *
        (wt0 π / (bg l B wt0 * (Fintype.card (Equiv.Perm (X l)) : ℝ) * (Fintype.card (E l) : ℝ) ^ 2)) =
        (1 / (Fintype.card (Equiv.Perm (X l)) : ℝ)) * wt0 π := by
      field_simp [hbgne, hSpos.ne', hEne]
    rw [← mul_assoc, hc, mul_assoc]
    refine congrArg ((1 / (Fintype.card (Equiv.Perm (X l)) : ℝ)) * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => by ring
  rw [hRHS]
  refine congrArg ((1 / (Fintype.card (Equiv.Perm (X l)) : ℝ)) * ·) ?_
  let term (e₁ e₂ : E l) (A₂ γ π : Equiv.Perm (X l)) : ℝ :=
    p0 l (b₂ - b₁) A₂ * p0 l (B - (b₂ - b₁)) (γ⁻¹ * π * γ * A₂⁻¹) * wt0 π *
      Φ π ![γ e₁.1, γ (tip e₁), γ (A₂⁻¹ e₂.1), γ (A₂⁻¹ (tip e₂))]
  change (∑ e₁, ∑ e₂, ∑ A₂, ∑ γ, ∑ π, term e₁ e₂ A₂ γ π) =
    ∑ π, ∑ e₁, ∑ e₂, ∑ A₂, ∑ γ, term e₁ e₂ A₂ γ π
  calc (∑ e₁, ∑ e₂, ∑ A₂, ∑ γ, ∑ π, term e₁ e₂ A₂ γ π)
      = ∑ e₁, ∑ e₂, ∑ A₂, ∑ π, ∑ γ, term e₁ e₂ A₂ γ π := by
        refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ =>
          Finset.sum_congr rfl fun A₂ _ => Finset.sum_comm
    _ = ∑ e₁, ∑ e₂, ∑ π, ∑ A₂, ∑ γ, term e₁ e₂ A₂ γ π := by
        refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => Finset.sum_comm
    _ = ∑ e₁, ∑ π, ∑ e₂, ∑ A₂, ∑ γ, term e₁ e₂ A₂ γ π := by
        refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_comm
    _ = ∑ π, ∑ e₁, ∑ e₂, ∑ A₂, ∑ γ, term e₁ e₂ A₂ γ π := Finset.sum_comm

private lemma pull_unforcedLaw2_integral (l : ℕ) {B : ℝ} (hB : 0 < B)
    (Φ : Equiv.Perm (X l) → (Fin 4 → X l) → ℝ) :
    2 * (∫ Δ in (0 : ℝ)..B, (B - Δ) *
      (bg l B wt0 * ((Fintype.card (E l) : ℝ) ^ 2) *
        ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l, unforcedLaw2_gap l B Δ π r * Φ π r)) /
      (volIoc l 0 B) ^ 2 / bg l B wt0 =
    ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l, unforcedLaw2 l B π r * Φ π r := by
  have hrew : (fun Δ : ℝ => (B - Δ) *
      (bg l B wt0 * ((Fintype.card (E l) : ℝ) ^ 2) *
        ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l, unforcedLaw2_gap l B Δ π r * Φ π r)) =
      fun Δ => bg l B wt0 * ((Fintype.card (E l) : ℝ) ^ 2) *
        ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
          ((B - Δ) * unforcedLaw2_gap l B Δ π r) * Φ π r := by
    funext Δ
    rw [← mul_assoc, mul_comm (B - Δ), mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hrew, intervalIntegral.integral_const_mul]
  have hsum_int :
      (∫ Δ in (0 : ℝ)..B, ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        ((B - Δ) * unforcedLaw2_gap l B Δ π r) * Φ π r) =
      ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        (∫ Δ in (0 : ℝ)..B, (B - Δ) * unforcedLaw2_gap l B Δ π r) * Φ π r := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun π _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun r _ => intervalIntegral.integral_mul_const _ _
      · intro r _
        exact (((continuous_const.sub continuous_id).mul (unforcedLaw2_gap_continuous l B π r)).mul
          continuous_const).intervalIntegrable _ _
    · intro π _
      exact (cont_finset_sum _ _ fun r _ =>
        ((continuous_const.sub continuous_id).mul (unforcedLaw2_gap_continuous l B π r)).mul
          continuous_const).intervalIntegrable _ _
  rw [hsum_int]
  have hvol : volIoc l 0 B = B * (Fintype.card (E l) : ℝ) := by
    rw [volIoc, card_E]; push_cast; ring
  have hBne : B ≠ 0 := hB.ne'
  have hEne : (Fintype.card (E l) : ℝ) ≠ 0 := (card_E_pos l).ne'
  have hbgne : bg l B wt0 ≠ 0 := (bg_wt0_pos l hB.le).ne'
  rw [hvol, mul_pow, div_div]
  unfold unforcedLaw2
  trans (2 / B ^ 2 * ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
      (∫ Δ in (0 : ℝ)..B, (B - Δ) * unforcedLaw2_gap l B Δ π r) * Φ π r)
  · field_simp [hBne, hEne, hbgne]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring

set_option maxHeartbeats 600000 in
lemma eqLaw_unforced_moment2 (l : ℕ) {B : ℝ} (hB : 0 < B)
    (f : Equiv.Perm (X l) → Equiv.Perm (X l) → ℝ)
    (hconj : ∀ γ π π' : Equiv.Perm (X l), f (γ * π * γ⁻¹) (γ * π' * γ⁻¹) = f π π') :
    (∫ w, (∫ x, f (perm l w) (perm l (x :: w)) ∂mark l B) ^ 2 ∂eqLaw l B) =
      ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        unforcedLaw2 l B π r * f π (π * Equiv.swap (r 0) (r 1)) *
          f π (π * Equiv.swap (r 2) (r 3)) := by
  have : IsProbabilityMeasure _ := mark_prob l hB
  have : IsProbabilityMeasure _ := baseLaw_prob l hB
  obtain ⟨Cf, hCf0, hCf⟩ := perm_fun_bdd f
  rw [integral_eqLaw l hB]
  let F3 (w : Z l) (x₁ x₂ : E l × ℝ) : ℝ :=
    wt0 (perm l w) * f (perm l w) (perm l (x₁ :: w)) * f (perm l w) (perm l (x₂ :: w))
  have hm_F3 : Measurable (fun p : Z l × ((E l × ℝ) × (E l × ℝ)) => F3 p.1 p.2.1 p.2.2) :=
    (((permAnyMeas wt0).comp measurable_fst).mul
      (permPairMeas (l := l) measurable_fst
        (consMeas.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)) f)).mul
      (permPairMeas (l := l) measurable_fst
        (consMeas.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)) f)
  have hb_F3 (w : Z l) (x₁ x₂ : E l × ℝ) : |F3 w x₁ x₂| ≤ (2 : ℝ) ^ (V l) * Cf ^ 2 := by
    dsimp only [F3]
    rw [abs_mul, abs_mul, abs_of_pos (wt0_pos _), sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul (wt0_le_two_pow_V _) (hCf _ _) (abs_nonneg _) (by positivity))
      (hCf _ _) (abs_nonneg _) (by positivity)
  have hsq (w : Z l) :
      wt0 (perm l w) * (∫ x, f (perm l w) (perm l (x :: w)) ∂mark l B) ^ 2 =
      ∫ p : (E l × ℝ) × (E l × ℝ), F3 w p.1 p.2 ∂((mark l B).prod (mark l B)) := by
    have hm_w : Measurable (fun p : (E l × ℝ) × (E l × ℝ) => F3 w p.1 p.2) :=
      (measurable_const.mul
        (permPairMeas (l := l) measurable_const
          (consMeas.comp (measurable_fst.prodMk measurable_const)) f)).mul
        (permPairMeas (l := l) measurable_const
          (consMeas.comp (measurable_snd.prodMk measurable_const)) f)
    have hi : Integrable (fun p : (E l × ℝ) × (E l × ℝ) => F3 w p.1 p.2)
        ((mark l B).prod (mark l B)) :=
      intBdd _ hm_w (fun p => hb_F3 w p.1 p.2)
    rw [integral_prod _ hi]
    dsimp only [F3]
    simp_rw [integral_const_mul, integral_mul_const]
    rw [integral_const_mul]
    ring
  simp_rw [hsq]
  have hi_F3 : Integrable
      (Function.uncurry (fun (w : Z l) (p : (E l × ℝ) × (E l × ℝ)) => F3 w p.1 p.2))
      ((baseLaw l B).prod ((mark l B).prod (mark l B))) :=
    intBdd ((baseLaw l B).prod ((mark l B).prod (mark l B))) hm_F3 (fun p => hb_F3 p.1 p.2.1 p.2.2)
  have hswap_F3 := integral_integral_swap (μ := baseLaw l B) (ν := (mark l B).prod (mark l B))
    (f := fun (w : Z l) (p : (E l × ℝ) × (E l × ℝ)) => F3 w p.1 p.2) hi_F3
  rw [hswap_F3]
  let H (p : (E l × ℝ) × (E l × ℝ)) : ℝ := ∫ w, F3 w p.1 p.2 ∂baseLaw l B
  have hm_H : Measurable H := hm_F3.stronglyMeasurable.integral_prod_left'.measurable
  have hb_H (p : (E l × ℝ) × (E l × ℝ)) : |H p| ≤ (2 : ℝ) ^ (V l) * Cf ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hm_p : Measurable (fun w : Z l => F3 w p.1 p.2) :=
      ((permAnyMeas wt0).mul
        (permPairMeas (l := l) measurable_id (consMeas.comp (measurable_const.prodMk measurable_id)) f)).mul
        (permPairMeas (l := l) measurable_id (consMeas.comp (measurable_const.prodMk measurable_id)) f)
    have hmono := integral_mono (intBdd (baseLaw l B) hm_p (fun w => hb_F3 w p.1 p.2)).norm
      (integrable_const _) (fun w => (Real.norm_eq_abs _).le.trans (hb_F3 w p.1 p.2))
    rwa [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hmono
  rw [mark_prod_avg_eq l hB (by positivity) H hm_H hb_H]
  let G (b₁ b₂ : ℝ) : ℝ := ∑ e₁ : E l, ∑ e₂ : E l, H ((e₁, b₁), (e₂, b₂))
  let Φ (π : Equiv.Perm (X l)) (r : Fin 4 → X l) : ℝ :=
    f π (π * Equiv.swap (r 0) (r 1)) * f π (π * Equiv.swap (r 2) (r 3))
  have hΦ_conj : ∀ γ π r, Φ (γ * π * γ⁻¹) (γ ∘ r) = Φ π r := by
    intro γ π r
    dsimp only [Φ]
    have h1 : γ * π * γ⁻¹ * Equiv.swap ((γ ∘ r) 0) ((γ ∘ r) 1) =
        γ * (π * Equiv.swap (r 0) (r 1)) * γ⁻¹ := by
      simp only [Function.comp_apply, ← swap_conj_eq]; group
    have h2 : γ * π * γ⁻¹ * Equiv.swap ((γ ∘ r) 2) ((γ ∘ r) 3) =
        γ * (π * Equiv.swap (r 2) (r 3)) * γ⁻¹ := by
      simp only [Function.comp_apply, ← swap_conj_eq]; group
    rw [h1, h2, hconj, hconj]
  let φ (Δ : ℝ) : ℝ :=
    bg l B wt0 * ((Fintype.card (E l) : ℝ) ^ 2) *
      ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l, unforcedLaw2_gap l B Δ π r * Φ π r
  have hGmeas : Measurable (Function.uncurry G) :=
    Finset.measurable_fun_sum _ fun e₁ _ => Finset.measurable_fun_sum _ fun e₂ _ =>
      hm_H.comp ((measurable_const.prodMk measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd))
  have hGbdd : ∃ C : ℝ, ∀ b₁ b₂, |G b₁ b₂| ≤ C := by
    refine ⟨((Fintype.card (E l) : ℝ) ^ 2) * ((2 : ℝ) ^ (V l) * Cf ^ 2), fun b₁ b₂ => ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun e₁ _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun e₂ _ => hb_H ((e₁, b₁), (e₂, b₂)))).trans_eq ?_
    simp [sq, mul_assoc]
  have hGsym : ∀ b₁ b₂, 0 < b₁ → b₁ < B → 0 < b₂ → b₂ < B → b₁ ≠ b₂ → G b₁ b₂ = G b₂ b₁ := by
    intro b₁ b₂ _ _ _ _ _
    dsimp only [G]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
    dsimp only [H, F3]
    congr 1; funext w; ring
  have hGgap : ∀ b₁ b₂, 0 < b₁ → b₁ < b₂ → b₂ < B → G b₁ b₂ = φ (b₂ - b₁) := by
    intro b₁ b₂ hb₁ h12 hb₂
    have : IsProbabilityMeasure _ := baseLawIoc_prob l hb₁
    have : IsProbabilityMeasure _ := baseLawIoc_prob l h12
    have : IsProbabilityMeasure _ := baseLawIoc_prob l hb₂
    have hHe (e₁ e₂ : E l) :
        H ((e₁, b₁), (e₂, b₂)) =
          ∑ A₁ : Equiv.Perm (X l), ∑ A₂ : Equiv.Perm (X l), ∑ A₃ : Equiv.Perm (X l),
            p0 l b₁ A₁ * p0 l (b₂ - b₁) A₂ * p0 l (B - b₂) A₃ * wt0 (A₁ * A₃ * A₂) *
              Φ (A₁ * A₃ * A₂) ![e₁.1, tip e₁, A₂⁻¹ e₂.1, A₂⁻¹ (tip e₂)] := by
      dsimp only [H]
      have hperm_w : ∀ u v : Z l, u.Perm v → valid u →
          F3 u (e₁, b₁) (e₂, b₂) = F3 v (e₁, b₁) (e₂, b₂) := by
        intro u v hp hu
        have hs := sortedPerm u v hp hu
        have hp0 : perm l u = perm l v := perm_eq_of_perm u v hp hu
        have hp1 : perm l ((e₁, b₁) :: u) = perm l ((e₁, b₁) :: v) := by
          unfold perm; change ((List.orderedInsert _ (e₁, b₁) (sorted u)).map _).reverse.prod = _
          rw [hs]; rfl
        have hp2 : perm l ((e₂, b₂) :: u) = perm l ((e₂, b₂) :: v) := by
          unfold perm; change ((List.orderedInsert _ (e₂, b₂) (sorted u)).map _).reverse.prod = _
          rw [hs]; rfl
        dsimp only [F3]; rw [hp0, hp1, hp2]
      have hm_e : Measurable (fun w : Z l => F3 w (e₁, b₁) (e₂, b₂)) :=
        ((permAnyMeas wt0).mul
          (permPairMeas (l := l) measurable_id (consMeas.comp (measurable_const.prodMk measurable_id)) f)).mul
          (permPairMeas (l := l) measurable_id (consMeas.comp (measurable_const.prodMk measurable_id)) f)
      rw [baseLaw_split3 l hb₁ h12 hb₂ _ hm_e
        ⟨_, fun w => hb_F3 w _ _⟩ hperm_w]
      have hcongr :
          (∫ w₁, ∫ w₂, ∫ w₃, F3 (w₁ ++ w₂ ++ w₃) (e₁, b₁) (e₂, b₂)
            ∂baseLawIoc l b₂ B ∂baseLawIoc l b₁ b₂ ∂baseLawIoc l 0 b₁) =
          ∫ w₁, ∫ w₂, ∫ w₃,
            wt0 (perm l w₁ * perm l w₃ * perm l w₂) *
              Φ (perm l w₁ * perm l w₃ * perm l w₂)
                ![e₁.1, tip e₁, (perm l w₂)⁻¹ e₂.1, (perm l w₂)⁻¹ (tip e₂)]
            ∂baseLawIoc l b₂ B ∂baseLawIoc l b₁ b₂ ∂baseLawIoc l 0 b₁ := by
        refine integral_congr_ae ?_
        filter_upwards [baseLawIoc_mem_Ioo l hb₁] with w₁ hw₁
        refine integral_congr_ae ?_
        filter_upwards [baseLawIoc_mem_Ioo l h12] with w₂ hw₂
        refine integral_congr_ae ?_
        filter_upwards [baseLawIoc_mem_Ioo l hb₂] with w₃ hw₃
        have h12_lt : ∀ c ∈ w₁ ++ w₂, c.2 < b₂ := fun c hc => by
          rcases List.mem_append.mp hc with h1 | h2
          · exact (hw₁ c h1).2.trans h12
          · exact (hw₂ c h2).2
        have h23_gt : ∀ c ∈ w₂ ++ w₃, b₁ < c.2 := fun c hc => by
          rcases List.mem_append.mp hc with h2 | h3
          · exact (hw₂ c h2).1
          · exact h12.trans (hw₃ c h3).1
        have hp0 : perm l (w₁ ++ w₂ ++ w₃) = perm l w₃ * perm l w₂ * perm l w₁ := by
          rw [perm_append_of_lt h12_lt (fun c hc => (hw₃ c hc).1),
            perm_append_of_lt (fun c hc => (hw₁ c hc).2) (fun c hc => (hw₂ c hc).1), mul_assoc]
        have hp1 : perm l ((e₁, b₁) :: (w₁ ++ w₂ ++ w₃)) =
            perm l w₃ * perm l w₂ * step e₁ * perm l w₁ := by
          rw [List.append_assoc, perm_cons_between (fun c hc => (hw₁ c hc).2) h23_gt,
            perm_append_of_lt (fun c hc => (hw₂ c hc).2) (fun c hc => (hw₃ c hc).1)]
        have hp2 : perm l ((e₂, b₂) :: (w₁ ++ w₂ ++ w₃)) =
            perm l w₃ * step e₂ * perm l w₂ * perm l w₁ := by
          rw [perm_cons_between h12_lt (fun c hc => (hw₃ c hc).1),
            perm_append_of_lt (fun c hc => (hw₁ c hc).2) (fun c hc => (hw₂ c hc).1)]; group
        dsimp only [F3, Φ]
        rw [hp0, hp1, hp2]
        have hc0 : perm l w₁ * (perm l w₃ * perm l w₂ * perm l w₁) * (perm l w₁)⁻¹ =
            perm l w₁ * perm l w₃ * perm l w₂ := by group
        have hc1 : perm l w₁ * (perm l w₃ * perm l w₂ * step e₁ * perm l w₁) * (perm l w₁)⁻¹ =
            perm l w₁ * perm l w₃ * perm l w₂ * step e₁ := by group
        have hc2 : perm l w₁ * (perm l w₃ * step e₂ * perm l w₂ * perm l w₁) * (perm l w₁)⁻¹ =
            perm l w₁ * perm l w₃ * perm l w₂ * ((perm l w₂)⁻¹ * step e₂ * perm l w₂) := by group
        have hsw2 : (perm l w₂)⁻¹ * step e₂ * perm l w₂ =
            Equiv.swap ((perm l w₂)⁻¹ e₂.1) ((perm l w₂)⁻¹ (tip e₂)) := by
          simpa [step] using swap_conj_eq (perm l w₂)⁻¹ e₂.1 (tip e₂)
        rw [← wt0_conj (perm l w₁), hc0, ← hconj (perm l w₁), hc0, hc1,
          ← hconj (perm l w₁) (perm l w₃ * perm l w₂ * perm l w₁), hc0, hc2, hsw2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, step]
        ring
      rw [hcongr]
      simp_rw [fun w₁ w₂ => baseLawIoc_perm_avg_p0 l hb₂
        (fun A₃ => wt0 (perm l w₁ * A₃ * perm l w₂) *
          Φ (perm l w₁ * A₃ * perm l w₂) ![e₁.1, tip e₁, (perm l w₂)⁻¹ e₂.1, (perm l w₂)⁻¹ (tip e₂)])]
      simp_rw [fun w₁ => baseLawIoc_perm_avg_p0 l h12
        (fun A₂ => ∑ A₃ : Equiv.Perm (X l), p0 l (B - b₂) A₃ *
          (wt0 (perm l w₁ * A₃ * A₂) *
            Φ (perm l w₁ * A₃ * A₂) ![e₁.1, tip e₁, A₂⁻¹ e₂.1, A₂⁻¹ (tip e₂)]))]
      rw [baseLawIoc_perm_avg_p0 l hb₁ (fun A₁ =>
        ∑ A₂ : Equiv.Perm (X l), p0 l (b₂ - b₁) A₂ *
          ∑ A₃ : Equiv.Perm (X l), p0 l (B - b₂) A₃ *
            (wt0 (A₁ * A₃ * A₂) * Φ (A₁ * A₃ * A₂) ![e₁.1, tip e₁, A₂⁻¹ e₂.1, A₂⁻¹ (tip e₂)]))]
      simp only [sub_zero]
      refine Finset.sum_congr rfl fun A₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A₃ _ => by ring
    dsimp only [G]
    simp_rw [hHe]
    exact sum_A_eq_unforcedLaw2_gap l hB.le Φ hΦ_conj
  have hφ_cont : ContinuousOn φ (Set.Icc 0 B) := by
    refine Continuous.continuousOn ?_
    dsimp only [φ]
    refine continuous_const.mul (cont_finset_sum _ _ fun π _ =>
      cont_finset_sum _ _ fun r _ => (unforcedLaw2_gap_continuous l B π r).mul continuous_const)
  change (∫ b₁ in (0 : ℝ)..B, ∫ b₂ in (0 : ℝ)..B, G b₁ b₂) / (volIoc l 0 B) ^ 2 / bg l B wt0 = _
  rw [integral_square_of_gap hB G φ hGmeas hGbdd hGsym hGgap hφ_cont]
  have hfin := pull_unforcedLaw2_integral l hB Φ
  rw [hfin]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun r _ => by dsimp only [Φ]; ring

set_option maxHeartbeats 600000 in
lemma eqLaw_forced_moment2 (l : ℕ) {B : ℝ} (hB : 0 < B)
    (f : Equiv.Perm (X l) → Equiv.Perm (X l) → ℝ)
    (hconj : ∀ γ π π' : Equiv.Perm (X l), f (γ * π * γ⁻¹) (γ * π' * γ⁻¹) = f π π') :
    (∫ w, ((∑ i : Fin w.length, f (perm l w) (perm l (w.eraseIdx i.val))) / rateIoc l 0 B) ^ 2
        ∂eqLaw l B) =
      (1 / rateIoc l 0 B) *
        (∑ π : Equiv.Perm (X l), ∑ r : Fin 2 → X l,
          forcedLaw1 l B π r * (f π (π * Equiv.swap (r 0) (r 1))) ^ 2) +
      ∑ π : Equiv.Perm (X l), ∑ r : Fin 4 → X l,
        forcedLaw2 l B π r * f π (π * Equiv.swap (r 0) (r 1)) *
          f π (π * Equiv.swap (r 0) (r 1) * Equiv.swap (r 2) (r 3) * Equiv.swap (r 0) (r 1)) := by
  have : IsProbabilityMeasure _ := mark_prob l hB
  have : IsProbabilityMeasure _ := baseLaw_prob l hB
  have : IsProbabilityMeasure _ := eqLaw_prob l hB
  let D := rateIoc l 0 B
  have hD : 0 < D := rateIoc_pos l hB
  obtain ⟨Cf, hCf0, hCf⟩ := perm_fun_bdd f
  let diag (w : Z l) : ℝ :=
    (1 / D) * ((∑ i : Fin w.length, (f (perm l w) (perm l (w.eraseIdx i.val))) ^ 2) / D)
  let off (w : Z l) : ℝ :=
    (∑ i : Fin w.length, ∑ j : Fin w.length,
      if i ≠ j then f (perm l w) (perm l (w.eraseIdx i.val)) *
        f (perm l w) (perm l (w.eraseIdx j.val)) else 0) / D ^ 2
  have hsplit_sq : ∀ w : Z l,
      ((∑ i : Fin w.length, f (perm l w) (perm l (w.eraseIdx i.val))) / D) ^ 2 =
      diag w + off w := by
    intro w
    dsimp only [diag, off]
    rw [div_pow, sq (∑ i : Fin w.length, f (perm l w) (perm l (w.eraseIdx i.val))),
      Finset.sum_mul_sum]
    have hsplit : (∑ i : Fin w.length, ∑ j : Fin w.length,
        f (perm l w) (perm l (w.eraseIdx i.val)) * f (perm l w) (perm l (w.eraseIdx j.val))) =
        (∑ i : Fin w.length, (f (perm l w) (perm l (w.eraseIdx i.val))) ^ 2) +
        (∑ i : Fin w.length, ∑ j : Fin w.length,
          if i ≠ j then f (perm l w) (perm l (w.eraseIdx i.val)) *
            f (perm l w) (perm l (w.eraseIdx j.val)) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
      congr 1
      rw [← Finset.sum_filter]
      have hf_eq : Finset.univ.filter (fun j : Fin w.length => i ≠ j) = Finset.univ.erase i := by
        ext j; simp [ne_comm]
      rw [hf_eq]
    rw [hsplit, add_div]
    congr 1; ring
  have hm_diag : Measurable diag := by
    rw [listMeas]; intro n
    have he (v : Fin n → E l × ℝ) : diag (List.ofFn v) =
        (1 / D) * ((∑ i : Fin n, (f (perm l (List.ofFn v))
          (perm l ((List.ofFn v).eraseIdx i.val))) ^ 2) / D) := by
      dsimp only [diag]; congr 2
      exact Fintype.sum_equiv (finCongr List.length_ofFn) _ _ (fun _ => rfl)
    simp_rw [he]
    exact measurable_const.mul ((Finset.measurable_fun_sum (Finset.univ : Finset (Fin n)) fun (i : Fin n) _ =>
      (permPairMeas (l := l) ofFnMeas ((eraseMeas i.val).comp ofFnMeas) f).pow_const 2).div_const _)
  have hm_off : Measurable off := by
    rw [listMeas]; intro n
    have he (v : Fin n → E l × ℝ) : off (List.ofFn v) =
        (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then f (perm l (List.ofFn v)) (perm l ((List.ofFn v).eraseIdx i.val)) *
            f (perm l (List.ofFn v)) (perm l ((List.ofFn v).eraseIdx j.val)) else 0) / D ^ 2 := by
      dsimp only [off]; congr 1
      let e : Fin (List.ofFn v).length ≃ Fin n := finCongr List.length_ofFn
      refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
      have hne : (i ≠ j) ↔ (e i ≠ e j) := e.injective.ne_iff.symm
      by_cases hij : i ≠ j
      · rw [ite_eq_left hij, ite_eq_left (hne.mp hij)]; rfl
      · rw [ite_eq_right hij, ite_eq_right (mt hne.mpr hij)]
    simp_rw [he]
    refine (Finset.measurable_fun_sum (Finset.univ : Finset (Fin n)) fun (i : Fin n) _ =>
      Finset.measurable_fun_sum (Finset.univ : Finset (Fin n)) fun (j : Fin n) _ => ?_).div_const _
    by_cases hij : i ≠ j
    · simp_rw [ite_eq_left hij]
      exact (permPairMeas (l := l) ofFnMeas ((eraseMeas i.val).comp ofFnMeas) f).mul
        (permPairMeas (l := l) ofFnMeas ((eraseMeas j.val).comp ofFnMeas) f)
    · simp_rw [ite_eq_right hij]; exact measurable_const
  have hi_diag : Integrable diag (eqLaw l B) := by
    rw [integrable_eqLaw_iff l hB]
    refine ((lawLength_int (mark l B) hD).mul_const ((1 / D) * Cf ^ 2)).mono'
      hm_diag.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    dsimp only [diag]
    rw [abs_mul, abs_of_pos (div_pos one_pos hD), abs_div, abs_of_pos hD]
    have hsum_le : |∑ i : Fin w.length, (f (perm l w) (perm l (w.eraseIdx i.val))) ^ 2| ≤
        (w.length : ℝ) * Cf ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ => Cf ^ 2) fun i _ => ?_).trans_eq ?_)
      · rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hCf _ _) 2
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc 1 / D * (|∑ i : Fin w.length, (f (perm l w) (perm l (w.eraseIdx i.val))) ^ 2| / D)
        ≤ 1 / D * ((w.length : ℝ) * Cf ^ 2 / D) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_le hD.le) (by positivity)
      _ = (w.length : ℝ) / D * (1 / D * Cf ^ 2) := by ring
  have hi_off : Integrable off (eqLaw l B) := by
    rw [integrable_eqLaw_iff l hB]
    refine ((lawLengthSq_int (mark l B) hD).mul_const (Cf ^ 2)).mono'
      hm_off.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    dsimp only [off]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hD), div_pow, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg D)
    calc |∑ i : Fin w.length, ∑ j : Fin w.length,
            if i ≠ j then f (perm l w) (perm l (w.eraseIdx i.val)) *
              f (perm l w) (perm l (w.eraseIdx j.val)) else 0|
        ≤ ∑ i : Fin w.length, ∑ j : Fin w.length, Cf ^ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          split_ifs
          · rw [abs_mul, sq]; exact mul_le_mul (hCf _ _) (hCf _ _) (abs_nonneg _) hCf0
          · rw [abs_zero]; exact sq_nonneg Cf
      _ = (w.length : ℝ) ^ 2 * Cf ^ 2 := by
          trans (∑ _i : Fin w.length, (w.length : ℝ) * Cf ^ 2)
          · refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  change (∫ w, ((∑ i : Fin w.length, f (perm l w) (perm l (w.eraseIdx i.val))) / D) ^ 2 ∂eqLaw l B) = _
  simp_rw [hsplit_sq]
  rw [integral_add hi_diag hi_off]
  congr 1
  · have hsq_conj : ∀ γ π π' : Equiv.Perm (X l),
        (f (γ * π * γ⁻¹) (γ * π' * γ⁻¹)) ^ 2 = (f π π') ^ 2 := fun γ π π' => by rw [hconj]
    dsimp only [diag]
    rw [integral_const_mul]
    congr 1
    exact eqLaw_forced_moment1 l hB (fun π π' => (f π π') ^ 2) hsq_conj
  · rw [integral_eqLaw l hB]
    let H3 (u v w : Z l) : ℝ := wt0 (perm l w) * f (perm l w) (perm l u) * f (perm l w) (perm l v)
    have hm_H3 : Measurable (fun p : (Z l × Z l) × Z l => H3 p.1.1 p.1.2 p.2) :=
      (((permAnyMeas wt0).comp measurable_snd).mul
        (permPairMeas (l := l) measurable_snd (measurable_fst.comp measurable_fst) f)).mul
        (permPairMeas (l := l) measurable_snd (measurable_snd.comp measurable_fst) f)
    have hsym_H3 : ∀ u₁ u₂ v₁ v₂ w₁ w₂ : Z l,
        u₁.Perm u₂ → v₁.Perm v₂ → w₁.Perm w₂ → valid u₁ → valid v₁ → valid w₁ →
          H3 u₁ v₁ w₁ = H3 u₂ v₂ w₂ := by
      intro u₁ u₂ v₁ v₂ w₁ w₂ hu hv hw hvu hvv hvw
      dsimp only [H3]
      rw [perm_eq_of_perm u₁ u₂ hu hvu, perm_eq_of_perm v₁ v₂ hv hvv, perm_eq_of_perm w₁ w₂ hw hvw]
    have hbdd_H3 (u v w : Z l) : |H3 u v w| ≤ (2 : ℝ) ^ (V l) * Cf ^ 2 := by
      dsimp only [H3]
      rw [abs_mul, abs_mul, abs_of_pos (wt0_pos _), sq, ← mul_assoc]
      exact mul_le_mul (mul_le_mul (wt0_le_two_pow_V _) (hCf _ _) (abs_nonneg _) (by positivity))
        (hCf _ _) (abs_nonneg _) (by positivity)
    have hrew_off : (fun w : Z l => wt0 (perm l w) * off w) =
        fun w => (∑ i : Fin w.length, ∑ j : Fin w.length,
          if i ≠ j then H3 (w.eraseIdx i.val) (w.eraseIdx j.val) w else 0) / D ^ 2 := by
      funext w
      dsimp only [off, H3]
      rw [mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hrew_off, palm2_baseLaw l hB H3 hm_H3 hsym_H3 hbdd_H3]
    let F4 (v : Z l) (x₁ x₂ : E l × ℝ) : ℝ := H3 (x₂ :: v) (x₁ :: v) (x₁ :: x₂ :: v)
    have hm_F4 : Measurable (fun p : Z l × ((E l × ℝ) × (E l × ℝ)) => F4 p.1 p.2.1 p.2.2) := by
      let c12 : Measurable (fun p : Z l × ((E l × ℝ) × (E l × ℝ)) => p.2.1 :: p.2.2 :: p.1) :=
        consMeas.comp ((measurable_fst.comp measurable_snd).prodMk
          (consMeas.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)))
      exact (((permAnyMeas wt0).comp c12).mul
        (permPairMeas (l := l) c12 (consMeas.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)) f)).mul
        (permPairMeas (l := l) c12 (consMeas.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)) f)
    have hb_F4 (v : Z l) (x₁ x₂ : E l × ℝ) : |F4 v x₁ x₂| ≤ (2 : ℝ) ^ (V l) * Cf ^ 2 :=
      hbdd_H3 _ _ _
    have hprod_v (v : Z l) :
        (∫ x₁, (∫ x₂, F4 v x₁ x₂ ∂mark l B) ∂mark l B) =
        ∫ p : (E l × ℝ) × (E l × ℝ), F4 v p.1 p.2 ∂((mark l B).prod (mark l B)) := by
      have hm_v : Measurable (fun p : (E l × ℝ) × (E l × ℝ) => F4 v p.1 p.2) :=
        let c12 : Measurable (fun p : (E l × ℝ) × (E l × ℝ) => p.1 :: p.2 :: v) :=
          consMeas.comp (measurable_fst.prodMk (consMeas.comp (measurable_snd.prodMk measurable_const)))
        (((permAnyMeas wt0).comp c12).mul
          (permPairMeas (l := l) c12 (consMeas.comp (measurable_snd.prodMk measurable_const)) f)).mul
          (permPairMeas (l := l) c12 (consMeas.comp (measurable_fst.prodMk measurable_const)) f)
      exact (integral_prod _ (intBdd _ hm_v (fun p => hb_F4 v p.1 p.2))).symm
    have hrew2 : (∫ v, (∫ x₁, (∫ x₂, F4 v x₁ x₂ ∂mark l B) ∂mark l B) ∂baseLaw l B) =
        ∫ v, (∫ p : (E l × ℝ) × (E l × ℝ), F4 v p.1 p.2 ∂((mark l B).prod (mark l B))) ∂baseLaw l B :=
      integral_congr_ae (ae_of_all _ hprod_v)
    change (∫ v, (∫ x₁, (∫ x₂, F4 v x₁ x₂ ∂mark l B) ∂mark l B) ∂baseLaw l B) / bg l B wt0 = _
    rw [hrew2]
    have hi_F4 : Integrable
        (Function.uncurry (fun (v : Z l) (p : (E l × ℝ) × (E l × ℝ)) => F4 v p.1 p.2))
        ((baseLaw l B).prod ((mark l B).prod (mark l B))) :=
      intBdd ((baseLaw l B).prod ((mark l B).prod (mark l B))) hm_F4 (fun p => hb_F4 p.1 p.2.1 p.2.2)
    have hswap_F4 := integral_integral_swap (μ := baseLaw l B) (ν := (mark l B).prod (mark l B))
      (f := fun (v : Z l) (p : (E l × ℝ) × (E l × ℝ)) => F4 v p.1 p.2) hi_F4
    rw [hswap_F4]
    let H (p : (E l × ℝ) × (E l × ℝ)) : ℝ := ∫ v, F4 v p.1 p.2 ∂baseLaw l B
    have hm_H : Measurable H := hm_F4.stronglyMeasurable.integral_prod_left'.measurable
    have hm_F4_v (x₁ x₂ : E l × ℝ) : Measurable (fun v : Z l => F4 v x₁ x₂) :=
      let c12 : Measurable (fun v : Z l => x₁ :: x₂ :: v) :=
        consMeas.comp (measurable_const.prodMk (consMeas.comp (measurable_const.prodMk measurable_id)))
      (((permAnyMeas wt0).comp c12).mul
        (permPairMeas (l := l) c12 (consMeas.comp (measurable_const.prodMk measurable_id)) f)).mul
        (permPairMeas (l := l) c12 (consMeas.comp (measurable_const.prodMk measurable_id)) f)
    have hb_H (p : (E l × ℝ) × (E l × ℝ)) : |H p| ≤ (2 : ℝ) ^ (V l) * Cf ^ 2 := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmono := integral_mono
        (intBdd (baseLaw l B) (hm_F4_v p.1 p.2) (fun v => hb_F4 v p.1 p.2)).norm
        (integrable_const _) (fun v => (Real.norm_eq_abs _).le.trans (hb_F4 v p.1 p.2))
      rwa [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hmono
    rw [mark_prod_avg_eq l hB (by positivity) H hm_H hb_H]
    let G (b₁ b₂ : ℝ) : ℝ := ∑ e₁ : E l, ∑ e₂ : E l, H ((e₁, b₁), (e₂, b₂))
    let Φ (π₀ : Equiv.Perm (X l)) (r : Fin 4 → X l) : ℝ :=
      let s₁ := Equiv.swap (r 0) (r 1)
      let s₂ := Equiv.swap (r 2) (r 3)
      let π := π₀ * s₂ * s₁
      (2 : ℝ) ^ ((cycCount π : ℤ) - (cycCount π₀ : ℤ)) * f π (π₀ * s₂) * f π (π₀ * s₁)
    have hΦ_conj : ∀ γ π₀ r, Φ (γ * π₀ * γ⁻¹) (γ ∘ r) = Φ π₀ r := by
      intro γ π₀ r
      dsimp only [Φ]
      have hs1 : Equiv.swap ((γ ∘ r) 0) ((γ ∘ r) 1) = γ * Equiv.swap (r 0) (r 1) * γ⁻¹ :=
        (swap_conj_eq γ (r 0) (r 1)).symm
      have hs2 : Equiv.swap ((γ ∘ r) 2) ((γ ∘ r) 3) = γ * Equiv.swap (r 2) (r 3) * γ⁻¹ :=
        (swap_conj_eq γ (r 2) (r 3)).symm
      have h1 : γ * π₀ * γ⁻¹ * Equiv.swap ((γ ∘ r) 2) ((γ ∘ r) 3) =
          γ * (π₀ * Equiv.swap (r 2) (r 3)) * γ⁻¹ := by rw [hs2]; group
      have h2 : γ * π₀ * γ⁻¹ * Equiv.swap ((γ ∘ r) 0) ((γ ∘ r) 1) =
          γ * (π₀ * Equiv.swap (r 0) (r 1)) * γ⁻¹ := by rw [hs1]; group
      have h3 : γ * π₀ * γ⁻¹ * Equiv.swap ((γ ∘ r) 2) ((γ ∘ r) 3) * Equiv.swap ((γ ∘ r) 0) ((γ ∘ r) 1) =
          γ * (π₀ * Equiv.swap (r 2) (r 3) * Equiv.swap (r 0) (r 1)) * γ⁻¹ := by rw [hs1, hs2]; group
      rw [h3, h1, h2, cycCount_conj, cycCount_conj, hconj, hconj]
    let φ (Δ : ℝ) : ℝ :=
      bg l B wt0 * ((Fintype.card (E l) : ℝ) ^ 2) *
        ∑ π₀ : Equiv.Perm (X l), ∑ r : Fin 4 → X l, unforcedLaw2_gap l B Δ π₀ r * Φ π₀ r
    have hGmeas : Measurable (Function.uncurry G) :=
      Finset.measurable_fun_sum _ fun e₁ _ => Finset.measurable_fun_sum _ fun e₂ _ =>
        hm_H.comp ((measurable_const.prodMk measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd))
    have hGbdd : ∃ C : ℝ, ∀ b₁ b₂, |G b₁ b₂| ≤ C := by
      refine ⟨((Fintype.card (E l) : ℝ) ^ 2) * ((2 : ℝ) ^ (V l) * Cf ^ 2), fun b₁ b₂ => ?_⟩
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun e₁ _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun e₂ _ => hb_H ((e₁, b₁), (e₂, b₂)))).trans_eq ?_
      simp [sq, mul_assoc]
    have hGsym : ∀ b₁ b₂, 0 < b₁ → b₁ < B → 0 < b₂ → b₂ < B → b₁ ≠ b₂ → G b₁ b₂ = G b₂ b₁ := by
      intro b₁ b₂ _ _ _ _ hne
      dsimp only [G]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
      dsimp only [H]
      refine integral_congr_ae ?_
      have havoid (t : ℝ) : ∀ᵐ v ∂baseLaw l B, t ∉ v.map Prod.snd := by
        rw [baseLaw, baseLawIoc, lawSum, Measure.ae_sum_iff]
        intro n
        apply Measure.ae_smul_measure
        have hS : MeasurableSet {w : Z l | t ∉ w.map Prod.snd} := by
          apply listSetMeas.mpr; intro m; simp only [Set.mem_ofPred_eq]
          have : {u : Fin m → E l × ℝ | t ∉ (List.ofFn u).map Prod.snd} =
              ⋂ i : Fin m, {u : Fin m → E l × ℝ | (u i).2 ≠ t} := by
            ext u; simp [List.mem_ofFn, ne_comm]
          rw [this]
          exact MeasurableSet.iInter fun i =>
            (measurableSet_eq_fun (measurable_pi_apply i).snd measurable_const).compl
        rw [iid, ae_map_iff ofFnMeas.aemeasurable hS]
        have h1 : ∀ᵐ x ∂mark l B, x.2 ≠ t := by
          rw [ae_iff, mark, markIoc_raw l hB, smul_apply, smul_eq_mul]
          have h0 : (Measure.count.prod ((volume : Measure ℝ).restrict (Set.Ioc 0 B)))
              {x : E l × ℝ | ¬ x.2 ≠ t} = 0 := by
            have : {x : E l × ℝ | ¬ x.2 ≠ t} = Set.univ ×ˢ {t} := by ext x; simp
            rw [this, Measure.prod_prod, Measure.restrict_apply (measurableSet_singleton t),
              measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]
          rw [h0, mul_zero]
        have hall : ∀ i : Fin n, ∀ᵐ u ∂Measure.pi (fun _ : Fin n => mark l B), (u i).2 ≠ t := fun i =>
          (measurePreserving_eval (fun _ : Fin n => mark l B) i).quasiMeasurePreserving.ae h1
        filter_upwards [ae_all_iff.mpr hall] with u hu
        simp only [List.mem_map, not_exists, not_and]
        intro c hc
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
        exact hu i
      filter_upwards [baseLawIoc_valid l hB, havoid b₁, havoid b₂] with v hv hb₁v hb₂v
      have hval12 : valid ((e₂, b₁) :: (e₁, b₂) :: v) :=
        List.nodup_cons.mpr ⟨by simp [hne, hb₁v], List.nodup_cons.mpr ⟨hb₂v, hv⟩⟩
      have hpeq : perm l ((e₂, b₁) :: (e₁, b₂) :: v) = perm l ((e₁, b₂) :: (e₂, b₁) :: v) :=
        perm_eq_of_perm _ _ (List.Perm.swap _ _ v) hval12
      dsimp only [F4, H3]
      rw [hpeq]; ring
    have hGgap : ∀ b₁ b₂, 0 < b₁ → b₁ < b₂ → b₂ < B → G b₁ b₂ = φ (b₂ - b₁) := by
      intro b₁ b₂ hb₁ h12 hb₂
      have : IsProbabilityMeasure _ := baseLawIoc_prob l hb₁
      have : IsProbabilityMeasure _ := baseLawIoc_prob l h12
      have : IsProbabilityMeasure _ := baseLawIoc_prob l hb₂
      have hHe (e₁ e₂ : E l) :
          H ((e₁, b₁), (e₂, b₂)) =
            ∑ A₁ : Equiv.Perm (X l), ∑ A₂ : Equiv.Perm (X l), ∑ A₃ : Equiv.Perm (X l),
              p0 l b₁ A₁ * p0 l (b₂ - b₁) A₂ * p0 l (B - b₂) A₃ * wt0 (A₁ * A₃ * A₂) *
                Φ (A₁ * A₃ * A₂) ![e₁.1, tip e₁, A₂⁻¹ e₂.1, A₂⁻¹ (tip e₂)] := by
        dsimp only [H]
        have hperm_v : ∀ u v : Z l, u.Perm v → valid u →
            F4 u (e₁, b₁) (e₂, b₂) = F4 v (e₁, b₁) (e₂, b₂) := by
          intro u v hp hu
          have hs := sortedPerm u v hp hu
          have hp1 : perm l ((e₁, b₁) :: u) = perm l ((e₁, b₁) :: v) := by
            unfold perm; change ((List.orderedInsert _ (e₁, b₁) (sorted u)).map _).reverse.prod = _
            rw [hs]; rfl
          have hp2 : perm l ((e₂, b₂) :: u) = perm l ((e₂, b₂) :: v) := by
            unfold perm; change ((List.orderedInsert _ (e₂, b₂) (sorted u)).map _).reverse.prod = _
            rw [hs]; rfl
          have hp12 : perm l ((e₁, b₁) :: (e₂, b₂) :: u) = perm l ((e₁, b₁) :: (e₂, b₂) :: v) := by
            unfold perm
            change ((List.orderedInsert _ (e₁, b₁) (List.orderedInsert _ (e₂, b₂) (sorted u))).map _).reverse.prod = _
            rw [hs]; rfl
          dsimp only [F4, H3]; rw [hp1, hp2, hp12]
        rw [baseLaw_split3 l hb₁ h12 hb₂ _ (hm_F4_v (e₁, b₁) (e₂, b₂))
          ⟨_, fun v => hb_F4 v _ _⟩ hperm_v]
        have hcongr :
            (∫ w₁, ∫ w₂, ∫ w₃, F4 (w₁ ++ w₂ ++ w₃) (e₁, b₁) (e₂, b₂)
              ∂baseLawIoc l b₂ B ∂baseLawIoc l b₁ b₂ ∂baseLawIoc l 0 b₁) =
            ∫ w₁, ∫ w₂, ∫ w₃,
              wt0 (perm l w₁ * perm l w₃ * perm l w₂) *
                Φ (perm l w₁ * perm l w₃ * perm l w₂)
                  ![e₁.1, tip e₁, (perm l w₂)⁻¹ e₂.1, (perm l w₂)⁻¹ (tip e₂)]
              ∂baseLawIoc l b₂ B ∂baseLawIoc l b₁ b₂ ∂baseLawIoc l 0 b₁ := by
          refine integral_congr_ae ?_
          filter_upwards [baseLawIoc_valid l hb₁, baseLawIoc_mem_Ioo l hb₁] with w₁ hw₁v hw₁
          refine integral_congr_ae ?_
          filter_upwards [baseLawIoc_valid l h12, baseLawIoc_mem_Ioo l h12] with w₂ hw₂v hw₂
          refine integral_congr_ae ?_
          filter_upwards [baseLawIoc_valid l hb₂, baseLawIoc_mem_Ioo l hb₂] with w₃ hw₃v hw₃
          have h12_lt : ∀ c ∈ w₁ ++ w₂, c.2 < b₂ := fun c hc => by
            rcases List.mem_append.mp hc with h1 | h2
            · exact (hw₁ c h1).2.trans h12
            · exact (hw₂ c h2).2
          have h23_gt : ∀ c ∈ w₂ ++ w₃, b₁ < c.2 := fun c hc => by
            rcases List.mem_append.mp hc with h2 | h3
            · exact (hw₂ c h2).1
            · exact h12.trans (hw₃ c h3).1
          have hp1 : perm l ((e₁, b₁) :: (w₁ ++ w₂ ++ w₃)) =
              perm l w₃ * perm l w₂ * step e₁ * perm l w₁ := by
            rw [List.append_assoc, perm_cons_between (fun c hc => (hw₁ c hc).2) h23_gt,
              perm_append_of_lt (fun c hc => (hw₂ c hc).2) (fun c hc => (hw₃ c hc).1)]
          have hp2 : perm l ((e₂, b₂) :: (w₁ ++ w₂ ++ w₃)) =
              perm l w₃ * step e₂ * perm l w₂ * perm l w₁ := by
            rw [perm_cons_between h12_lt (fun c hc => (hw₃ c hc).1),
              perm_append_of_lt (fun c hc => (hw₁ c hc).2) (fun c hc => (hw₂ c hc).1)]; group
          have hp12 : perm l ((e₁, b₁) :: (e₂, b₂) :: (w₁ ++ w₂ ++ w₃)) =
              perm l w₃ * step e₂ * perm l w₂ * step e₁ * perm l w₁ := by
            have hval_all : valid ((e₁, b₁) :: (e₂, b₂) :: (w₁ ++ w₂ ++ w₃)) := by
              have hval12 : valid (w₁ ++ w₂) := by
                unfold valid; rw [List.map_append, List.nodup_append]
                refine ⟨hw₁v, hw₂v, fun x hx y hy => ?_⟩
                obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hx
                obtain ⟨c2, hc2, rfl⟩ := List.mem_map.mp hy
                linarith [(hw₁ c1 hc1).2, (hw₂ c2 hc2).1]
              have hval123 : valid (w₁ ++ w₂ ++ w₃) := by
                unfold valid; rw [List.map_append, List.nodup_append]
                refine ⟨hval12, hw₃v, fun x hx y hy => ?_⟩
                obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hx
                obtain ⟨c2, hc2, rfl⟩ := List.mem_map.mp hy
                linarith [h12_lt c1 hc1, (hw₃ c2 hc2).1]
              have hnb2 : b₂ ∉ (w₁ ++ w₂ ++ w₃).map Prod.snd := by
                intro hm
                obtain ⟨c, hc, hcb⟩ := List.mem_map.mp hm
                rcases List.mem_append.mp hc with h12' | h3'
                · linarith [h12_lt c h12']
                · linarith [(hw₃ c h3').1]
              have hnb1 : b₁ ∉ ((e₂, b₂) :: (w₁ ++ w₂ ++ w₃)).map Prod.snd := by
                intro hm
                simp only [List.map_cons, List.mem_cons] at hm
                rcases hm with h | hm
                · linarith
                · obtain ⟨c, hc, hcb⟩ := List.mem_map.mp hm
                  rcases List.mem_append.mp hc with h12' | h3'
                  · rcases List.mem_append.mp h12' with h1' | h2'
                    · linarith [(hw₁ c h1').2]
                    · linarith [(hw₂ c h2').1]
                  · linarith [(hw₃ c h3').1]
              exact List.nodup_cons.mpr ⟨hnb1, List.nodup_cons.mpr ⟨hnb2, hval123⟩⟩
            have hperm_re : ((e₁, b₁) :: (e₂, b₂) :: (w₁ ++ w₂ ++ w₃)).Perm
                ((e₁, b₁) :: (w₁ ++ ((e₂, b₂) :: (w₂ ++ w₃)))) := by
              refine List.Perm.cons (e₁, b₁) ?_
              rw [List.append_assoc]
              exact List.perm_middle.symm
            rw [perm_eq_of_perm _ _ hperm_re hval_all]
            have hgt1 : ∀ c ∈ (e₂, b₂) :: (w₂ ++ w₃), b₁ < c.2 := fun c hc => by
              rcases List.mem_cons.mp hc with rfl | hc'
              · exact h12
              · exact h23_gt c hc'
            rw [perm_cons_between (fun c hc => (hw₁ c hc).2) hgt1,
              perm_cons_between (fun c hc => (hw₂ c hc).2) (fun c hc => (hw₃ c hc).1)]
          dsimp only [F4, H3, Φ]
          rw [hp1, hp2, hp12]
          set A₁ := perm l w₁
          set A₂ := perm l w₂
          set A₃ := perm l w₃
          set σ₀ := A₁ * A₃ * A₂
          set s₁ := Equiv.swap e₁.1 (tip e₁)
          set s₂ := Equiv.swap (A₂⁻¹ e₂.1) (A₂⁻¹ (tip e₂))
          have hs₂ : s₂ = A₂⁻¹ * step e₂ * A₂ := (swap_conj_eq A₂⁻¹ e₂.1 (tip e₂)).symm
          have hπ : A₁ * (A₃ * step e₂ * A₂ * step e₁ * A₁) * A₁⁻¹ = σ₀ * s₂ * s₁ := by
            rw [hs₂]; dsimp only [σ₀, s₁, step]; group
          have hπ2 : A₁ * (A₃ * step e₂ * A₂ * A₁) * A₁⁻¹ = σ₀ * s₂ := by
            rw [hs₂]; dsimp only [σ₀]; group
          have hπ1 : A₁ * (A₃ * A₂ * step e₁ * A₁) * A₁⁻¹ = σ₀ * s₁ := by
            dsimp only [σ₀, s₁, step]; group
          have hwt_eq : wt0 (A₃ * step e₂ * A₂ * step e₁ * A₁) =
              wt0 σ₀ * (2 : ℝ) ^ ((cycCount (σ₀ * s₂ * s₁) : ℤ) - (cycCount σ₀ : ℤ)) := by
            rw [← wt0_conj A₁, hπ, wt0_eq_two_pow_cyc, wt0_eq_two_pow_cyc,
              ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; omega
          rw [hwt_eq, ← hconj A₁ (A₃ * step e₂ * A₂ * step e₁ * A₁), hπ, hπ2,
            ← hconj A₁ (A₃ * step e₂ * A₂ * step e₁ * A₁), hπ, hπ1]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring
        rw [hcongr]
        simp_rw [fun w₁ w₂ => baseLawIoc_perm_avg_p0 l hb₂
          (fun A₃ => wt0 (perm l w₁ * A₃ * perm l w₂) *
            Φ (perm l w₁ * A₃ * perm l w₂) ![e₁.1, tip e₁, (perm l w₂)⁻¹ e₂.1, (perm l w₂)⁻¹ (tip e₂)])]
        simp_rw [fun w₁ => baseLawIoc_perm_avg_p0 l h12
          (fun A₂ => ∑ A₃ : Equiv.Perm (X l), p0 l (B - b₂) A₃ *
            (wt0 (perm l w₁ * A₃ * A₂) *
              Φ (perm l w₁ * A₃ * A₂) ![e₁.1, tip e₁, A₂⁻¹ e₂.1, A₂⁻¹ (tip e₂)]))]
        rw [baseLawIoc_perm_avg_p0 l hb₁ (fun A₁ =>
          ∑ A₂ : Equiv.Perm (X l), p0 l (b₂ - b₁) A₂ *
            ∑ A₃ : Equiv.Perm (X l), p0 l (B - b₂) A₃ *
              (wt0 (A₁ * A₃ * A₂) * Φ (A₁ * A₃ * A₂) ![e₁.1, tip e₁, A₂⁻¹ e₂.1, A₂⁻¹ (tip e₂)]))]
        simp only [sub_zero]
        refine Finset.sum_congr rfl fun A₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A₂ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A₃ _ => by ring
      dsimp only [G]
      simp_rw [hHe]
      exact sum_A_eq_unforcedLaw2_gap l hB.le Φ hΦ_conj
    have hφ_cont : ContinuousOn φ (Set.Icc 0 B) := by
      refine Continuous.continuousOn ?_
      dsimp only [φ]
      refine continuous_const.mul (cont_finset_sum _ _ fun π₀ _ =>
        cont_finset_sum _ _ fun r _ => (unforcedLaw2_gap_continuous l B π₀ r).mul continuous_const)
    change (∫ b₁ in (0 : ℝ)..B, ∫ b₂ in (0 : ℝ)..B, G b₁ b₂) / (volIoc l 0 B) ^ 2 / bg l B wt0 = _
    rw [integral_square_of_gap hB G φ hGmeas hGbdd hGsym hGgap hφ_cont,
      pull_unforcedLaw2_integral l hB Φ]
    rw [Finset.sum_comm]
    symm
    rw [Finset.sum_comm]
    symm
    refine Finset.sum_congr rfl fun r _ => ?_
    let s₁ := Equiv.swap (r 0) (r 1)
    let s₂ := Equiv.swap (r 2) (r 3)
    let eqv : Equiv.Perm (X l) ≃ Equiv.Perm (X l) := Equiv.mulRight (s₂ * s₁)
    refine Fintype.sum_equiv eqv _ _ fun π₀ => ?_
    dsimp only [eqv, Equiv.coe_mulRight, forcedLaw2, Φ]
    have hπ0 : π₀ * (s₂ * s₁) * s₁ * s₂ = π₀ := by
      have h1 : s₁ * s₁ = 1 := Equiv.swap_mul_self _ _
      have h2 : s₂ * s₂ = 1 := Equiv.swap_mul_self _ _
      calc π₀ * (s₂ * s₁) * s₁ * s₂ = π₀ * s₂ * (s₁ * s₁) * s₂ := by group
        _ = π₀ * (s₂ * s₂) := by rw [h1]; group
        _ = π₀ := by rw [h2, mul_one]
    have harg1 : π₀ * s₂ = π₀ * (s₂ * s₁) * s₁ := by
      have h1 : s₁ * s₁ = 1 := Equiv.swap_mul_self _ _
      calc π₀ * s₂ = π₀ * s₂ * (s₁ * s₁) := by rw [h1, mul_one]
        _ = π₀ * (s₂ * s₁) * s₁ := by group
    have hassoc : π₀ * (s₂ * s₁) = π₀ * s₂ * s₁ := by group
    rw [hπ0, ← harg1, hassoc]
    ring

end FerroBridge
