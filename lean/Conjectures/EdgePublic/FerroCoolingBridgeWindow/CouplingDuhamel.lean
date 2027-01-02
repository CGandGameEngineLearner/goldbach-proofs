import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BridgeDefs
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingMeasure
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingMoments
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingIdeal
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingDeunif
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.CouplingOps

/-
Unfolded finite-n Duhamel representation, tail bounds, inductive L¹(eqLaw) convergence
of walkAct to walkEff, pieceAct to pieceEff, and full convergence of act to ideal ∘ rank.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal

private lemma integrable_sum_fin {α ι : Type} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fin {α ι : Type} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_fin s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_sum_fin {ι : Type} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma measurable_tsum_of_summable {Ω : Type} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable (f n)) (hs : ∀ ω, Summable (fun n => f n ω)) :
    Measurable (fun ω => ∑' n : ℕ, f n ω) :=
  measurable_of_tendsto_metrizable' (atTop : Filter ℕ)
    (fun N => Finset.measurable_fun_sum (Finset.range N) fun n _ => hm n)
    (tendsto_pi_nhds.mpr fun ω => (hs ω).hasSum.tendsto_sum_nat)

/-! ### Part 1: Action Duhamel expansion `actTerm`, `pieceAct`, and tail bounds -/

def actBase (β : ℕ → ℝ) (α T : ℝ) (F : (ℝ → Y) → ℝ) (l : ℕ)
    (u : ℝ) (v : Z l) (q : ℝ → Y) : ℝ :=
  Real.exp (-(T - u) * rate β α l v) * F q

def actGo (β : ℕ → ℝ) (α T : ℝ) (l : ℕ)
    (h : ℝ → Z l → (ℝ → Y) → ℝ) (u : ℝ) (v : Z l) (q : ℝ → Y) : ℝ :=
  ∫ t in u..T, Real.exp (-(t - u) * rate β α l v) *
    jump β α l v (fun z => h t z (fun s => if s < t then q s else rank l z))

def actTerm (β : ℕ → ℝ) (α T : ℝ) (F : (ℝ → Y) → ℝ) (l : ℕ) (n : ℕ)
    (u : ℝ) (v : Z l) (q : ℝ → Y) : ℝ :=
  ((actGo β α T l)^[n] (actBase β α T F l)) u v q

def pieceAct (β : ℕ → ℝ) (α T : ℝ) (F : (ℝ → Y) → ℝ) (l : ℕ) (n : ℕ) (w : Z l) : ℝ :=
  actTerm β α T F l n 0 w (fun _ => rank l w)

lemma act_eq_tsum_pieceAct (β : ℕ → ℝ) (α T : ℝ) (F : (ℝ → Y) → ℝ) (l : ℕ) (w : Z l) :
    act β α T F l w = ∑' n : ℕ, pieceAct β α T F l n w := rfl

lemma actTerm_succ (β : ℕ → ℝ) (α T : ℝ) (F : (ℝ → Y) → ℝ) (l n : ℕ)
    (u : ℝ) (v : Z l) (q : ℝ → Y) :
    actTerm β α T F l (n + 1) u v q =
      ∫ t in u..T, Real.exp (-(t - u) * rate β α l v) *
        jump β α l v (fun z => actTerm β α T F l n t z (fun s => if s < t then q s else rank l z)) := by
  simp only [actTerm, Function.iterate_succ_apply', actGo]

private lemma remAbsInt {ι : Type} {a b : ℝ} (h : a ≤ b) (s : Finset ι)
    (f : ι → ℝ → ℝ) (g : ℝ → ℝ) (hg : IntervalIntegrable g volume a b)
    (hb : ∀ x ∈ Set.Icc a b, ∑ i ∈ s, |f i x| ≤ g x) :
    (∑ i ∈ s, |∫ x in a..b, f i x|) ≤ ∫ x in a..b, g x := by
  let k (i : ι) := if IntervalIntegrable (f i) volume a b then (fun x => |f i x|) else fun _ => (0 : ℝ)
  have hk (i : ι) (_ : i ∈ s) : IntervalIntegrable (k i) volume a b := by
    unfold k
    split
    · exact IntervalIntegrable.abs ‹_›
    · exact intervalIntegrable_const
  have hle (i : ι) (_ : i ∈ s) : |∫ x in a..b, f i x| ≤ ∫ x in a..b, k i x := by
    unfold k
    split
    · exact intervalIntegral.abs_integral_le_integral_abs h
    · rw [intervalIntegral.integral_undef ‹_›]; simp
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← intervalIntegral.integral_finsetSum hk]
  have hsum : IntervalIntegrable (fun x => ∑ i ∈ s, k i x) volume a b := by
    rw [show (fun x => ∑ i ∈ s, k i x) = ∑ i ∈ s, k i from
      funext fun x => (Finset.sum_apply x s k).symm]
    exact IntervalIntegrable.sum s hk
  refine intervalIntegral.integral_mono_on h hsum hg fun x hx => ?_
  refine le_trans (Finset.sum_le_sum ?_) (hb x hx)
  intro i _
  unfold k
  split
  · exact le_rfl
  · exact abs_nonneg _

private lemma remWait (u T R : ℝ) :
    (∫ t in u..T, Real.exp (-(t - u) * R) * R) = 1 - Real.exp (-(T - u) * R) := by
  have hd (t : ℝ) : HasDerivAt (fun y : ℝ => -Real.exp (-(y - u) * R))
      (Real.exp (-(t - u) * R) * R) t := by
    have h := ((((hasDerivAt_id' t).sub_const u).neg.mul_const R).exp.neg)
    change HasDerivAt (fun y : ℝ => -Real.exp (-(y - u) * R))
      (-(Real.exp (-(t - u) * R) * (-1 * R))) t at h
    simpa only [neg_mul, one_mul, mul_neg, neg_neg] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((show Continuous (fun t => Real.exp (-(t - u) * R) * R) by fun_prop).intervalIntegrable _ _)]
  simp
  ring

private lemma wPlus_intervalIntegrable {β : ℕ → ℝ} {α : ℝ} {l : ℕ} (hB : 0 < β l) (hα : 0 < α)
    (v : Z l) (e : E l) :
    IntervalIntegrable (fun b : ℝ => wPlus l α v ((e, b) :: v)) volume 0 (β l) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le]
  have hm : Measurable (fun b : ℝ => wPlus l α v ((e, b) :: v)) :=
    wPlus_meas α measurable_const (consMeas.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const))
  have hfin : volume (Set.Ioc (0 : ℝ) (β l)) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  refine IntegrableOn.of_bound hfin hm.aestronglyMeasurable ((2 : ℝ) ^ (α + 1)) ?_
  exact ae_of_all _ fun b => by
    rw [Real.norm_eq_abs, abs_of_pos (wPlus_pos l α v _)]
    exact wPlus_le l hα v _

private lemma remJumpBound {β : ℕ → ℝ} {α : ℝ} {l : ℕ} (hB : 0 < β l) (hα : 0 < α)
    (v : Z l) (N : ℕ) (g : ℕ → Z l → ℝ)
    (hg : ∀ z, ∑ n ∈ Finset.range N, |g n z| ≤ 1) :
    ∑ n ∈ Finset.range N, |jump β α l v (g n)| ≤ rate β α l v := by
  have hD : 0 < Dval β l := by rw [← rateIoc_zero_eq_Dval]; exact rateIoc_pos l hB
  let a (n : ℕ) (e : E l) := ∫ b in (0 : ℝ)..β l, wPlus l α v ((e, b) :: v) * g n ((e, b) :: v)
  let b (n : ℕ) (i : Fin v.length) := wMinus l α v (v.eraseIdx i.val) * g n (v.eraseIdx i.val)
  have ha (e : E l) : ∑ n ∈ Finset.range N, |a n e| ≤ ∫ c in (0 : ℝ)..β l, wPlus l α v ((e, c) :: v) := by
    refine remAbsInt hB.le (Finset.range N)
      (fun n c => wPlus l α v ((e, c) :: v) * g n ((e, c) :: v))
      (fun c => wPlus l α v ((e, c) :: v)) (wPlus_intervalIntegrable hB hα v e) fun c _ => ?_
    have hrew : (∑ n ∈ Finset.range N, |wPlus l α v ((e, c) :: v) * g n ((e, c) :: v)|) =
        wPlus l α v ((e, c) :: v) * ∑ n ∈ Finset.range N, |g n ((e, c) :: v)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by rw [abs_mul, abs_of_pos (wPlus_pos l α v _)]
    rw [hrew]
    exact mul_le_of_le_one_right (wPlus_pos l α v _).le (hg _)
  have hA : ∑ n ∈ Finset.range N, ∑ e : E l, |a n e| ≤
      ∑ e : E l, ∫ c in (0 : ℝ)..β l, wPlus l α v ((e, c) :: v) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun e _ => ha e
  have hBsum : ∑ n ∈ Finset.range N, ∑ i : Fin v.length, |b n i| ≤
      ∑ i : Fin v.length, wMinus l α v (v.eraseIdx i.val) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    have hrew : (∑ n ∈ Finset.range N, |b n i|) =
        wMinus l α v (v.eraseIdx i.val) * ∑ n ∈ Finset.range N, |g n (v.eraseIdx i.val)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by dsimp only [b]; rw [abs_mul, abs_of_pos (wMinus_pos l α v _)]
    rw [hrew]
    exact mul_le_of_le_one_right (wMinus_pos l α v _).le (hg _)
  calc ∑ n ∈ Finset.range N, |jump β α l v (g n)|
      ≤ ∑ n ∈ Finset.range N, ((∑ e : E l, |a n e|) / 2 + ∑ i : Fin v.length, |b n i|) / Dval β l := by
        refine Finset.sum_le_sum fun n _ => ?_
        unfold jump
        rw [abs_div, abs_of_pos hD]
        refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hD.le
        refine add_le_add ?_ (Finset.abs_sum_le_sum_abs _ _)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ = ((∑ n ∈ Finset.range N, ∑ e : E l, |a n e|) / 2 +
          ∑ n ∈ Finset.range N, ∑ i : Fin v.length, |b n i|) / Dval β l := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div]
    _ ≤ ((∑ e : E l, ∫ c in (0 : ℝ)..β l, wPlus l α v ((e, c) :: v)) / 2 +
          ∑ i : Fin v.length, wMinus l α v (v.eraseIdx i.val)) / Dval β l := by
        refine div_le_div_of_nonneg_right ?_ hD.le
        exact add_le_add (div_le_div_of_nonneg_right hA (by norm_num)) hBsum
    _ = rate β α l v := by
        unfold rate jump wPlus wMinus
        simp only [mul_one]

lemma remTermSum {β : ℕ → ℝ} {α T : ℝ} {l : ℕ} (hB : 0 < β l) (hα : 0 < α)
    (N : ℕ) (F : ℕ → (ℝ → Y) → ℝ) (hF : ∀ n p, |F n p| ≤ 1)
    {u : ℝ} (hu : u ≤ T) (w : Z l) (q : ℝ → Y) :
    ∑ n ∈ Finset.range N, |actTerm β α T (F n) l n u w q| ≤ 1 := by
  induction N generalizing F u w q with
  | zero => simp
  | succ N ih =>
    let J (n : ℕ) (t : ℝ) (z : Z l) :=
      actTerm β α T (F (n + 1)) l n t z (fun s => if s < t then q s else rank l z)
    let G (n : ℕ) (t : ℝ) := Real.exp (-(t - u) * rate β α l w) * jump β α l w (J n t)
    let B (t : ℝ) := Real.exp (-(t - u) * rate β α l w) * rate β α l w
    have hg (t : ℝ) (ht : t ∈ Set.Icc u T) : (∑ n ∈ Finset.range N, |G n t|) ≤ B t := by
      have hJ (z : Z l) : ∑ n ∈ Finset.range N, |J n t z| ≤ 1 :=
        ih (fun n => F (n + 1)) (fun n => hF (n + 1)) ht.2 z _
      simp only [G, B, abs_mul, abs_of_pos (Real.exp_pos _), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (remJumpBound hB hα w N (fun n => J n t) hJ) (Real.exp_pos _).le
    have hcon : Continuous B := by unfold B; fun_prop
    have hsum := remAbsInt hu (Finset.range N) G B (hcon.intervalIntegrable _ _) hg
    unfold B at hsum
    rw [remWait] at hsum
    have he (n : ℕ) : actTerm β α T (F (n + 1)) l (n + 1) u w q = ∫ t in u..T, G n t :=
      actTerm_succ β α T (F (n + 1)) l n u w q
    rw [Finset.sum_range_succ']
    simp_rw [he]
    have h0 : |actTerm β α T (F 0) l 0 u w q| ≤ Real.exp (-(T - u) * rate β α l w) := by
      change |Real.exp (-(T - u) * rate β α l w) * F 0 q| ≤ _
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (hF _ _)
    exact (add_le_add hsum h0).trans_eq (sub_add_cancel _ _)

lemma pieceAct_bdd {β : ℕ → ℝ} {α T : ℝ} {l : ℕ} (hB : 0 < β l) (hα : 0 < α) (hT : 0 < T)
    {F : (ℝ → Y) → ℝ} (hF : ∀ p, |F p| ≤ 1) (n : ℕ) (w : Z l) :
    |pieceAct β α T F l n w| ≤ 1 := by
  have h := remTermSum hB hα (n + 1) (fun _ => F) (fun _ => hF) hT.le w (fun _ => rank l w)
  exact le_trans (Finset.single_le_sum (f := fun i => |pieceAct β α T F l i w|)
    (fun _ _ => abs_nonneg _) (Finset.self_mem_range_succ n)) h

lemma actTerm_one_nonneg {β : ℕ → ℝ} {α T : ℝ} {l : ℕ} (hB : 0 < β l)
    (n : ℕ) {u : ℝ} (hu : u ≤ T) (w : Z l) (q : ℝ → Y) :
    0 ≤ actTerm β α T (fun _ => 1) l n u w q := by
  have hD : 0 < Dval β l := by rw [← rateIoc_zero_eq_Dval]; exact rateIoc_pos l hB
  induction n generalizing u w q with
  | zero =>
    change 0 ≤ Real.exp _ * (1 : ℝ)
    positivity
  | succ n ih =>
    rw [actTerm_succ]
    refine intervalIntegral.integral_nonneg hu fun t ht => ?_
    refine mul_nonneg (Real.exp_pos _).le ?_
    unfold jump
    refine div_nonneg (add_nonneg (div_nonneg ?_ (by norm_num)) ?_) hD.le
    · refine Finset.sum_nonneg fun e _ => intervalIntegral.integral_nonneg hB.le fun c _ => ?_
      exact mul_nonneg (wPlus_pos l α w _).le (ih ht.2 _ _)
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (wMinus_pos l α w _).le (ih ht.2 _ _)

lemma pieceAct_one_nonneg {β : ℕ → ℝ} {α T : ℝ} {l : ℕ} (hB : 0 < β l) (hT : 0 < T)
    (n : ℕ) (w : Z l) : 0 ≤ pieceAct β α T (fun _ => 1) l n w :=
  actTerm_one_nonneg hB n hT.le w _

lemma pieceAct_summable {β : ℕ → ℝ} {α T : ℝ} {l : ℕ} (hB : 0 < β l) (hα : 0 < α) (hT : 0 < T)
    {F : (ℝ → Y) → ℝ} (hF : ∀ p, |F p| ≤ 1) (w : Z l) :
    Summable (fun n => pieceAct β α T F l n w) := by
  apply summable_abs_iff.mp
  exact summable_of_sum_range_le (c := 1) (fun _ => abs_nonneg _) fun N =>
    remTermSum hB hα N (fun _ => F) (fun _ => hF) hT.le w _

lemma act_bdd {β : ℕ → ℝ} {α T : ℝ} {l : ℕ} (hB : 0 < β l) (hα : 0 < α) (hT : 0 < T)
    {F : (ℝ → Y) → ℝ} (hF : ∀ p, |F p| ≤ 1) (w : Z l) :
    |act β α T F l w| ≤ 1 := by
  rw [act_eq_tsum_pieceAct, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (pieceAct_summable hB hα hT hF w).norm).trans ?_
  simp only [Real.norm_eq_abs]
  exact Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) fun N =>
    remTermSum hB hα N (fun _ => F) (fun _ => hF) hT.le w _

private lemma remMixed {β : ℕ → ℝ} {α T : ℝ} {l : ℕ} (hB : 0 < β l) (hα : 0 < α) (hT : 0 < T)
    {F : (ℝ → Y) → ℝ} (hF : ∀ p, |F p| ≤ 1) (N M : ℕ) (w : Z l) :
    (∑ n ∈ Finset.range N, pieceAct β α T (fun _ => 1) l n w) +
      ∑ n ∈ Finset.range M, |pieceAct β α T F l (n + N) w| ≤ 1 := by
  let U (n : ℕ) : (ℝ → Y) → ℝ := if n < N then fun _ => 1 else F
  have hU (n p) : |U n p| ≤ 1 := by
    unfold U; split
    · simp
    · exact hF p
  have h := remTermSum hB hα (N + M) U hU hT.le w (fun _ => rank l w)
  rw [Finset.sum_range_add] at h
  refine le_of_eq_of_le (congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)) h
  · intro n hn
    have he : U n = fun _ => 1 := by simp [U, Finset.mem_range.mp hn]
    rw [he]
    exact (abs_of_nonneg (pieceAct_one_nonneg hB hT n w)).symm
  · intro n _
    have he : U (N + n) = F := by simp [U]
    rw [he, Nat.add_comm N n]
    rfl

lemma act_rest {β : ℕ → ℝ} {α T : ℝ} {l : ℕ} (hB : 0 < β l) (hα : 0 < α) (hT : 0 < T)
    {F : (ℝ → Y) → ℝ} (hF : ∀ p, |F p| ≤ 1) (N : ℕ) (w : Z l) :
    |act β α T F l w - ∑ n ∈ Finset.range N, pieceAct β α T F l n w| ≤
      1 - ∑ n ∈ Finset.range N, pieceAct β α T (fun _ => 1) l n w := by
  have hs := pieceAct_summable hB hα hT hF w
  rw [act_eq_tsum_pieceAct, ← hs.sum_add_tsum_nat_add N, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm ((summable_nat_add_iff N).mpr hs).norm).trans ?_
  simp only [Real.norm_eq_abs]
  exact Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) fun M =>
    le_sub_iff_add_le'.mpr (remMixed hB hα hT hF N M w)

/-! ### Part 2: Unfolded `walkAct`, joint measurability, permutation invariance, and `pieceAct` link -/

def holdAct (β : ℕ → ℝ) (α : ℝ) (l : ℕ) (u v : ℝ) (w : Z l) : ℝ :=
  Real.exp (-max 0 (v - u) * rate β α l w)

lemma holdAct_pos (β : ℕ → ℝ) (α : ℝ) (l : ℕ) (u v : ℝ) (w : Z l) :
    0 < holdAct β α l u v w := Real.exp_pos _

lemma holdAct_le_one {β : ℕ → ℝ} {α : ℝ} {l : ℕ} (hB : 0 < β l) (u v : ℝ) (w : Z l) :
    holdAct β α l u v w ≤ 1 := by
  unfold holdAct
  rw [Real.exp_le_one_iff]
  have h1 : 0 ≤ max (0 : ℝ) (v - u) := le_max_left _ _
  have h2 : 0 ≤ rate β α l w := rate_nonneg hB w
  nlinarith

lemma holdAct_sub_holdEff_le {β : ℕ → ℝ} {α : ℝ} {l : ℕ} (hB : 0 < β l)
    {u v : ℝ} (huv : u ≤ v) (w : Z l) :
    |holdAct β α l u v w - holdEff α u v (rank l w)| ≤
      (v - u) * |rate β α l w - r_eff α (rank l w)| := by
  unfold holdAct holdEff
  rw [max_eq_right (sub_nonneg.mpr huv)]
  have h1 : 0 ≤ (v - u) * rate β α l w := mul_nonneg (sub_nonneg.mpr huv) (rate_nonneg hB w)
  have h2 : 0 ≤ (v - u) * r_eff α (rank l w) :=
    mul_nonneg (sub_nonneg.mpr huv) (r_eff_bounds α (rank_state l w)).1.le
  have hexp := abs_exp_neg_sub_le h1 h2
  rw [← neg_mul, ← neg_mul] at hexp
  refine hexp.trans_eq ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr huv)]

def walkAct (β : ℕ → ℝ) (α T C : ℝ) (l : ℕ) :
    ∀ (n : ℕ), (Fin n → ℝ) → ℝ → (List Y → ℝ) → Z l → ℝ
  | 0, _, u, G, w =>
      if cntRatio β l w ≤ C then holdAct β α l u T w * G [rank l w] else 0
  | n + 1, t, u, G, w =>
      if cntRatio β l w ≤ C then
        holdAct β α l u (t 0) w *
          jump β α l w (walkAct β α T C l n (fun i => t i.succ) (t 0) (preF G (rank l w)))
      else 0

lemma jump_sub_of_bdd {β : ℕ → ℝ} {α : ℝ} {l : ℕ} (hB : 0 < β l)
    (v : Z l) (f g : Z l → ℝ) (hf : Measurable f) (hg : Measurable g)
    (bf : ∃ M, ∀ z, |f z| ≤ M) (bg : ∃ M, ∀ z, |g z| ≤ M) :
    jump β α l v (fun z => f z - g z) = jump β α l v f - jump β α l v g := by
  have : IsProbabilityMeasure _ := mark_prob l hB
  obtain ⟨Mf, hMf⟩ := bf
  obtain ⟨Mg, hMg⟩ := bg
  have hbfg : ∃ M, ∀ z, |f z - g z| ≤ M :=
    ⟨max Mf 0 + max Mg 0, fun z => (abs_sub _ _).trans
      (add_le_add ((hMf z).trans (le_max_left _ _)) ((hMg z).trans (le_max_left _ _)))⟩
  rw [jump_eq_JPlus_add_JMinus β α l hB v (fun z => f z - g z) (show Measurable (fun z => f z - g z) from hf.sub hg) hbfg,
    jump_eq_JPlus_add_JMinus β α l hB v f hf ⟨Mf, hMf⟩,
    jump_eq_JPlus_add_JMinus β α l hB v g hg ⟨Mg, hMg⟩]
  have hJP : JPlus (β l) α l v (fun z => f z - g z) = JPlus (β l) α l v f - JPlus (β l) α l v g := by
    unfold JPlus
    have hif : Integrable (fun x : E l × ℝ => wPlus l α v (x :: v) * f (x :: v)) (mark l (β l)) := by
      refine intBdd _ ((wPlus_meas α measurable_const
        (consMeas.comp ((measurable_id : Measurable (fun x : E l × ℝ => x)).prodMk measurable_const))).mul
        (hf.comp (consMeas.comp ((measurable_id : Measurable (fun x : E l × ℝ => x)).prodMk measurable_const))))
        (C := max ((2 : ℝ) ^ α) ((2 : ℝ) ^ (-α)) * max Mf 0) fun x => ?_
      rw [abs_mul, abs_of_pos (wPlus_pos l α v _)]
      have hw : wPlus l α v (x :: v) ≤ max ((2 : ℝ) ^ α) ((2 : ℝ) ^ (-α)) := by
        unfold wPlus; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
      exact mul_le_mul hw ((hMf _).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
    have hig : Integrable (fun x : E l × ℝ => wPlus l α v (x :: v) * g (x :: v)) (mark l (β l)) := by
      refine intBdd _ ((wPlus_meas α measurable_const
        (consMeas.comp ((measurable_id : Measurable (fun x : E l × ℝ => x)).prodMk measurable_const))).mul
        (hg.comp (consMeas.comp ((measurable_id : Measurable (fun x : E l × ℝ => x)).prodMk measurable_const))))
        (C := max ((2 : ℝ) ^ α) ((2 : ℝ) ^ (-α)) * max Mg 0) fun x => ?_
      rw [abs_mul, abs_of_pos (wPlus_pos l α v _)]
      have hw : wPlus l α v (x :: v) ≤ max ((2 : ℝ) ^ α) ((2 : ℝ) ^ (-α)) := by
        unfold wPlus; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
      exact mul_le_mul hw ((hMg _).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
    rw [← integral_sub hif hig]
    congr 1; funext x; ring
  have hJM : JMinus (β l) α l v (fun z => f z - g z) = JMinus (β l) α l v f - JMinus (β l) α l v g := by
    unfold JMinus
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hJP, hJM]; ring

lemma jump_abs_le_jump_abs {β : ℕ → ℝ} {α : ℝ} {l : ℕ} (hB : 0 < β l)
    (v : Z l) (f : Z l → ℝ) (hf : Measurable f) (bf : ∃ M, ∀ z, |f z| ≤ M) :
    |jump β α l v f| ≤ jump β α l v (fun z => |f z|) := by
  have : IsProbabilityMeasure _ := mark_prob l hB
  obtain ⟨M, hM⟩ := bf
  have hba : ∃ M', ∀ z, |(|f z|)| ≤ M' := ⟨M, fun z => by rw [abs_abs]; exact hM z⟩
  rw [jump_eq_JPlus_add_JMinus β α l hB v f hf ⟨M, hM⟩,
    jump_eq_JPlus_add_JMinus β α l hB v (fun z => |f z|) hf.abs hba]
  have h1 : |JPlus (β l) α l v f| ≤ JPlus (β l) α l v (fun z => |f z|) := by
    unfold JPlus
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1; funext x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wPlus_pos l α v _)]
  have h2 : |JMinus (β l) α l v f| ≤ JMinus (β l) α l v (fun z => |f z|) := by
    unfold JMinus
    rw [abs_div, abs_of_pos (rateIoc_pos l hB)]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) (rateIoc_pos l hB).le
    refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_pos (wMinus_pos l α v _)]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma walkAct_joint_meas_and_bdd {β : ℕ → ℝ} {α T C : ℝ} {l : ℕ}
    (hB : 0 < β l) (hα : 0 < α) (hC : 0 ≤ C) (n : ℕ) :
    (∀ {Ω : Type} [MeasurableSpace Ω] {t : Ω → Fin n → ℝ} {u : Ω → ℝ}
      {G : Ω → List Y → ℝ} {w : Ω → Z l},
      Measurable t → Measurable u → (∀ z, Measurable (fun ω => G ω z)) →
      (∃ M, ∀ ω z, |G ω z| ≤ M) → Measurable w →
      Measurable (fun ω => walkAct β α T C l n (t ω) (u ω) (G ω) (w ω))) ∧
    (∀ (t : Fin n → ℝ) (u : ℝ) (G : List Y → ℝ) {M : ℝ}, 0 ≤ M → (∀ z, |G z| ≤ M) →
      ∀ w : Z l, |walkAct β α T C l n t u G w| ≤ ((2 : ℝ) ^ (α + 1) * (1 + C)) ^ n * M) := by
  have : IsProbabilityMeasure _ := mark_prob l hB
  induction n with
  | zero =>
    constructor
    · intro Ω _ t u G w _ hu hG _ hw
      have hrate : Measurable (fun ω => rate β α l (w ω)) := (rate_meas β α l hB).comp hw
      have hhold : Measurable (fun ω => holdAct β α l (u ω) T (w ω)) := by
        unfold holdAct
        exact Real.continuous_exp.measurable.comp
          ((((measurable_const.max (measurable_const.sub hu)).neg)).mul hrate)
      have hGw : Measurable (fun ω => G ω [rank l (w ω)]) := by
        have hrew : (fun ω => G ω [rank l (w ω)]) =
            fun ω => ∑ σ : Equiv.Perm (X l),
              (if perm l (w ω) = σ then (1 : ℝ) else 0) * G ω [ranks l σ] := by
          funext ω
          rw [Finset.sum_eq_single (perm l (w ω))]
          · simp [rank_eq_ranks]
          · intro σ _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hrew]
        refine Finset.measurable_fun_sum _ fun σ _ => ?_
        exact ((permAnyMeas (fun τ => if τ = σ then (1 : ℝ) else 0)).comp hw).mul (hG [ranks l σ])
      refine Measurable.ite (measurableSet_le ((cntRatio_meas β l).comp hw) measurable_const)
        (hhold.mul hGw) measurable_const
    · intro t u G M hM hG w
      simp only [walkAct, pow_zero, one_mul]
      split_ifs
      · rw [abs_mul, abs_of_pos (holdAct_pos β α l u T w)]
        exact (mul_le_mul (holdAct_le_one hB u T w) (hG _) (abs_nonneg _) zero_le_one).trans (by simp)
      · rwa [abs_zero]
  | succ n ih =>
    obtain ⟨ih_m, ih_b⟩ := ih
    have hmeas_step : ∀ {Ω : Type} [MeasurableSpace Ω] {t : Ω → Fin (n + 1) → ℝ} {u : Ω → ℝ}
        {G : Ω → List Y → ℝ} {w : Ω → Z l},
        Measurable t → Measurable u → (∀ z, Measurable (fun ω => G ω z)) →
        (∃ M, ∀ ω z, |G ω z| ≤ M) → Measurable w →
        Measurable (fun ω => walkAct β α T C l (n + 1) (t ω) (u ω) (G ω) (w ω)) := by
      intro Ω _ t u G w ht hu hG hGb hw
      obtain ⟨M, hM⟩ := hGb
      let M' := max M 0
      have hM' : 0 ≤ M' := le_max_right _ _
      have hrate : Measurable (fun ω => rate β α l (w ω)) := (rate_meas β α l hB).comp hw
      have ht0 : Measurable (fun ω => t ω 0) := (measurable_pi_apply 0).comp ht
      have hts : Measurable (fun ω => fun i : Fin n => t ω i.succ) :=
        Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp ht
      have hhold : Measurable (fun ω => holdAct β α l (u ω) (t ω 0) (w ω)) := by
        unfold holdAct
        exact Real.continuous_exp.measurable.comp
          ((((measurable_const.max (ht0.sub hu)).neg)).mul hrate)
      have hpre_m (z : List Y) : Measurable (fun ω => preF (G ω) (rank l (w ω)) z) := by
        have hrew : (fun ω => preF (G ω) (rank l (w ω)) z) =
            fun ω => ∑ σ : Equiv.Perm (X l),
              (if perm l (w ω) = σ then (1 : ℝ) else 0) * G ω (ranks l σ :: z) := by
          funext ω
          rw [Finset.sum_eq_single (perm l (w ω))]
          · simp [preF, rank_eq_ranks]
          · intro σ _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hrew]
        refine Finset.measurable_fun_sum _ fun σ _ => ?_
        exact ((permAnyMeas (fun τ => if τ = σ then (1 : ℝ) else 0)).comp hw).mul (hG (ranks l σ :: z))
      let nxt (ω : Ω) (z : Z l) : ℝ :=
        walkAct β α T C l n (fun i => t ω i.succ) (t ω 0) (preF (G ω) (rank l (w ω))) z
      have hnxt_m (ω : Ω) : Measurable (nxt ω) :=
        ih_m measurable_const measurable_const (fun _ => measurable_const)
          ⟨M', fun _ z => (hM ω _).trans (le_max_left _ _)⟩ measurable_id
      have hnxt_b (ω : Ω) (z : Z l) : |nxt ω z| ≤ ((2 : ℝ) ^ (α + 1) * (1 + C)) ^ n * M' :=
        ih_b _ _ _ hM' (fun z => (hM ω _).trans (le_max_left _ _)) z
      have hj_eq (ω : Ω) : jump β α l (w ω) (nxt ω) =
          JPlus (β l) α l (w ω) (nxt ω) + JMinus (β l) α l (w ω) (nxt ω) :=
        jump_eq_JPlus_add_JMinus β α l hB (w ω) (nxt ω) (hnxt_m ω) ⟨_, hnxt_b ω⟩
      have hJP_m : Measurable (fun ω => JPlus (β l) α l (w ω) (nxt ω)) := by
        have hjoint : Measurable (fun p : (E l × ℝ) × Ω =>
            wPlus l α (w p.2) (p.1 :: w p.2) * nxt p.2 (p.1 :: w p.2)) := by
          refine (wPlus_meas α (hw.comp measurable_snd)
            (consMeas.comp (measurable_fst.prodMk (hw.comp measurable_snd)))).mul ?_
          exact ih_m (hts.comp measurable_snd) (ht0.comp measurable_snd)
            (fun z => (hpre_m z).comp measurable_snd)
            ⟨M', fun p z => (hM p.2 _).trans (le_max_left _ _)⟩
            (consMeas.comp (measurable_fst.prodMk (hw.comp measurable_snd)))
        exact hjoint.stronglyMeasurable.integral_prod_left'.measurable
      have hJM_m : Measurable (fun ω => JMinus (β l) α l (w ω) (nxt ω)) := by
        have hsum_k (k : ℕ) : Measurable (fun ω =>
            if (w ω).length = k then
              (∑ i : Fin k, wMinus l α (w ω) ((w ω).eraseIdx i.val) * nxt ω ((w ω).eraseIdx i.val)) /
                rateIoc l 0 (β l)
            else 0) := by
          refine Measurable.ite (measurableSet_eq_fun (lengthMeas.comp hw) measurable_const) ?_ measurable_const
          refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
          exact (wMinus_meas α hw ((eraseMeas i.val).comp hw)).mul
            (ih_m hts ht0 hpre_m ⟨M', fun ω z => (hM ω _).trans (le_max_left _ _)⟩
              ((eraseMeas i.val).comp hw))
        have htsum : (fun ω => JMinus (β l) α l (w ω) (nxt ω)) =
            fun ω => ∑' k : ℕ, if (w ω).length = k then
              (∑ i : Fin k, wMinus l α (w ω) ((w ω).eraseIdx i.val) * nxt ω ((w ω).eraseIdx i.val)) /
                rateIoc l 0 (β l)
            else 0 := by
          funext ω
          rw [tsum_eq_single (w ω).length (fun k hk => by simp [Ne.symm hk]), ite_eq_left rfl]
          rfl
        rw [htsum]
        exact measurable_tsum_of_summable hsum_k fun ω =>
          summable_of_ne_finset_zero (s := {(w ω).length}) fun k hk =>
            ite_eq_right (by simpa [eq_comm] using hk)
      have hjump_m : Measurable (fun ω => jump β α l (w ω) (nxt ω)) := by
        have : (fun ω => jump β α l (w ω) (nxt ω)) =
            fun ω => JPlus (β l) α l (w ω) (nxt ω) + JMinus (β l) α l (w ω) (nxt ω) :=
          funext hj_eq
        rw [this]; exact hJP_m.add hJM_m
      refine Measurable.ite (measurableSet_le ((cntRatio_meas β l).comp hw) measurable_const)
        (hhold.mul hjump_m) measurable_const
    refine ⟨hmeas_step, fun t u G M hM hG w => ?_⟩
    simp only [walkAct]
    split_ifs with hcw
    · rw [abs_mul, abs_of_pos (holdAct_pos β α l u (t 0) w)]
      have hnm : Measurable (walkAct β α T C l n (fun i => t i.succ) (t 0) (preF G (rank l w))) :=
        ih_m measurable_const measurable_const (fun _ => measurable_const) ⟨M, fun _ z => hG _⟩ measurable_id
      have hnb (z : Z l) : |walkAct β α T C l n (fun i => t i.succ) (t 0) (preF G (rank l w)) z| ≤
          ((2 : ℝ) ^ (α + 1) * (1 + C)) ^ n * M := ih_b _ _ _ hM (fun z => hG _) z
      have hj := jump_abs_le hB hα (by positivity) w _ hnm hnb
      calc holdAct β α l u (t 0) w * |jump β α l w _|
          ≤ 1 * ((2 : ℝ) ^ (α + 1) * (((2 : ℝ) ^ (α + 1) * (1 + C)) ^ n * M) * (1 + cntRatio β l w)) :=
            mul_le_mul (holdAct_le_one hB u (t 0) w) hj (abs_nonneg _) zero_le_one
        _ ≤ (2 : ℝ) ^ (α + 1) * (((2 : ℝ) ^ (α + 1) * (1 + C)) ^ n * M) * (1 + C) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ((2 : ℝ) ^ (α + 1) * (1 + C)) ^ (n + 1) * M := by rw [pow_succ']; ring
    · rw [abs_zero]; positivity

lemma walkAct_bdd {β : ℕ → ℝ} {α T C : ℝ} {l : ℕ} (hB : 0 < β l) (hα : 0 < α) (hC : 0 ≤ C)
    (n : ℕ) (t : Fin n → ℝ) (u : ℝ) (G : List Y → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hG : ∀ z, |G z| ≤ M) (w : Z l) :
    |walkAct β α T C l n t u G w| ≤ ((2 : ℝ) ^ (α + 1) * (1 + C)) ^ n * M :=
  (walkAct_joint_meas_and_bdd hB hα hC n).2 t u G hM hG w

lemma walkAct_meas {β : ℕ → ℝ} {α T C : ℝ} {l : ℕ} (hB : 0 < β l) (hα : 0 < α) (hC : 0 ≤ C)
    (n : ℕ) (t : Fin n → ℝ) (u : ℝ) (G : List Y → ℝ) (hGb : ∃ M, ∀ z, |G z| ≤ M) :
    Measurable (walkAct β α T C l n t u G) :=
  (walkAct_joint_meas_and_bdd hB hα hC n).1 measurable_const measurable_const
    (fun _ => measurable_const) (by obtain ⟨M, hM⟩ := hGb; exact ⟨M, fun _ z => hM z⟩) measurable_id

lemma walkAct_move {β : ℕ → ℝ} {α T C : ℝ} {l : ℕ} (hB : 0 < β l) (hα : 0 < α) (hC : 0 ≤ C)
    (n : ℕ) (t : Fin n → ℝ) (u : ℝ) {G₁ G₂ : List Y → ℝ}
    (h1b : ∃ M, ∀ z, |G₁ z| ≤ M) (h2b : ∃ M, ∀ z, |G₂ z| ≤ M)
    {δ : ℝ} (hδ : 0 ≤ δ) (h12 : ∀ z, |G₁ z - G₂ z| ≤ δ) (w : Z l) :
    |walkAct β α T C l n t u G₁ w - walkAct β α T C l n t u G₂ w| ≤
      ((2 : ℝ) ^ (α + 1) * (1 + C)) ^ n * δ := by
  induction n generalizing u G₁ G₂ w with
  | zero =>
    simp only [walkAct, pow_zero, one_mul]
    split_ifs
    · rw [← mul_sub, abs_mul, abs_of_pos (holdAct_pos β α l u T w)]
      exact (mul_le_mul (holdAct_le_one hB u T w) (h12 [rank l w]) (abs_nonneg _) zero_le_one).trans
        (by simp)
    · simpa using hδ
  | succ n ih =>
    simp only [walkAct]
    split_ifs with hcw
    · rw [← mul_sub, abs_mul, abs_of_pos (holdAct_pos β α l u (t 0) w)]
      obtain ⟨M₁, hM₁⟩ := h1b
      obtain ⟨M₂, hM₂⟩ := h2b
      let f₁ := walkAct β α T C l n (fun i => t i.succ) (t 0) (preF G₁ (rank l w))
      let f₂ := walkAct β α T C l n (fun i => t i.succ) (t 0) (preF G₂ (rank l w))
      have hm1 : Measurable f₁ := walkAct_meas hB hα hC n _ _ _ ⟨M₁, fun z => hM₁ _⟩
      have hm2 : Measurable f₂ := walkAct_meas hB hα hC n _ _ _ ⟨M₂, fun z => hM₂ _⟩
      have hb1 : ∃ M, ∀ z, |f₁ z| ≤ M :=
        ⟨_, fun z => walkAct_bdd hB hα hC n _ _ _ (le_max_right M₁ 0)
          (fun w' => (hM₁ _).trans (le_max_left _ _)) z⟩
      have hb2 : ∃ M, ∀ z, |f₂ z| ≤ M :=
        ⟨_, fun z => walkAct_bdd hB hα hC n _ _ _ (le_max_right M₂ 0)
          (fun w' => (hM₂ _).trans (le_max_left _ _)) z⟩
      rw [← jump_sub_of_bdd hB w f₁ f₂ hm1 hm2 hb1 hb2]
      have hdiff (z : Z l) : |f₁ z - f₂ z| ≤ ((2 : ℝ) ^ (α + 1) * (1 + C)) ^ n * δ :=
        ih _ _ ⟨M₁, fun z => hM₁ _⟩ ⟨M₂, fun z => hM₂ _⟩ (fun z => h12 _) z
      have hj := jump_abs_le hB hα (by positivity) w (fun z => f₁ z - f₂ z) (hm1.sub hm2) hdiff
      calc holdAct β α l u (t 0) w * |jump β α l w (fun z => f₁ z - f₂ z)|
          ≤ 1 * ((2 : ℝ) ^ (α + 1) * (((2 : ℝ) ^ (α + 1) * (1 + C)) ^ n * δ) * (1 + cntRatio β l w)) :=
            mul_le_mul (holdAct_le_one hB u (t 0) w) hj (abs_nonneg _) zero_le_one
        _ ≤ (2 : ℝ) ^ (α + 1) * (((2 : ℝ) ^ (α + 1) * (1 + C)) ^ n * δ) * (1 + C) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ((2 : ℝ) ^ (α + 1) * (1 + C)) ^ (n + 1) * δ := by rw [pow_succ']; ring
    · rw [sub_self, abs_zero]; positivity

lemma jump_perm_valid {β : ℕ → ℝ} {α : ℝ} {l : ℕ} (hB : 0 < β l)
    (h : Z l → ℝ) (hm : Measurable h) (hb : ∃ M, ∀ z, |h z| ≤ M)
    (hsym : ∀ u v : Z l, u.Perm v → valid u → h u = h v)
    {u v : Z l} (hp : u.Perm v) (hu : valid u) :
    jump β α l u h = jump β α l v h := by
  have : IsProbabilityMeasure _ := mark_prob l hB
  rw [jump_eq_JPlus_add_JMinus β α l hB u h hm hb, jump_eq_JPlus_add_JMinus β α l hB v h hm hb]
  have hv : valid v := (hp.map Prod.snd).nodup_iff.mp hu
  have hpu : perm l u = perm l v := perm_eq_of_perm u v hp hu
  have hJP : JPlus (β l) α l u h = JPlus (β l) α l v h := by
    unfold JPlus
    refine integral_congr_ae ?_
    have havoid (t : ℝ) : ∀ᵐ x ∂mark l (β l), x.2 ≠ t := by
      rw [ae_iff, mark, markIoc_raw l hB, smul_apply, smul_eq_mul]
      have h0 : (Measure.count.prod ((volume : Measure ℝ).restrict (Set.Ioc 0 (β l))))
          {x : E l × ℝ | ¬ x.2 ≠ t} = 0 := by
        have : {x : E l × ℝ | ¬ x.2 ≠ t} = Set.univ ×ˢ {t} := by ext x; simp
        rw [this, Measure.prod_prod, Measure.restrict_apply (measurableSet_singleton t),
          measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]
      rw [h0, mul_zero]
    have hall : ∀ᵐ x ∂mark l (β l), x.2 ∉ u.map Prod.snd := by
      have hfin : ∀ t ∈ (u.map Prod.snd).toFinset, ∀ᵐ x ∂mark l (β l), x.2 ≠ t :=
        fun t _ => havoid t
      filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hfin] with x hx hmem
      exact hx x.2 (List.mem_toFinset.mpr hmem) rfl
    filter_upwards [hall] with x hx
    have hvalx : valid (x :: u) := List.nodup_cons.mpr ⟨hx, hu⟩
    have hpx : (x :: u).Perm (x :: v) := List.Perm.cons x hp
    have hperm_x : perm l (x :: u) = perm l (x :: v) := perm_eq_of_perm _ _ hpx hvalx
    have hw_eq : wPlus l α u (x :: u) = wPlus l α v (x :: v) := by
      unfold wPlus cnt; rw [hpu, hperm_x]
    rw [hw_eq, hsym _ _ hpx hvalx]
  have hJM : JMinus (β l) α l u h = JMinus (β l) α l v h := by
    unfold JMinus
    congr 1
    have hu_nd : u.Nodup := List.Nodup.of_map Prod.snd hu
    have hv_nd : v.Nodup := hp.nodup_iff.mp hu_nd
    let σ : Fin u.length ≃ Fin v.length :=
      { toFun := fun i => ⟨v.idxOf u[i], List.idxOf_lt_length_iff.mpr (hp.subset (List.getElem_mem i.isLt))⟩
        invFun := fun j => ⟨u.idxOf v[j], List.idxOf_lt_length_iff.mpr (hp.symm.subset (List.getElem_mem j.isLt))⟩
        left_inv := fun i => by
          apply Fin.ext
          have hi : v.idxOf u[i] < v.length :=
            List.idxOf_lt_length_iff.mpr (hp.subset (List.getElem_mem i.isLt))
          change u.idxOf (v[v.idxOf u[i]]'hi) = i.val
          rw [List.getElem_idxOf hi]
          exact hu_nd.idxOf_getElem i.val i.isLt
        right_inv := fun j => by
          apply Fin.ext
          have hj : u.idxOf v[j] < u.length :=
            List.idxOf_lt_length_iff.mpr (hp.symm.subset (List.getElem_mem j.isLt))
          change v.idxOf (u[u.idxOf v[j]]'hj) = j.val
          rw [List.getElem_idxOf hj]
          exact hv_nd.idxOf_getElem j.val j.isLt }
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    have hget : v[(σ i).val] = u[i.val] := List.getElem_idxOf _
    have heu : u.eraseIdx i.val = u.erase u[i.val] := (List.Nodup.erase_getElem hu_nd i.val i.isLt).symm
    have hev : v.eraseIdx (σ i).val = v.erase u[i.val] := by
      rw [← hget]; exact (List.Nodup.erase_getElem hv_nd (σ i).val (σ i).isLt).symm
    have hpe : (u.eraseIdx i.val).Perm (v.eraseIdx (σ i).val) := by
      rw [heu, hev]; exact hp.erase u[i.val]
    have hve : valid (u.eraseIdx i.val) := by
      unfold valid
      exact hu.sublist ((List.eraseIdx_sublist u i.val).map Prod.snd)
    have hperme : perm l (u.eraseIdx i.val) = perm l (v.eraseIdx (σ i).val) :=
      perm_eq_of_perm _ _ hpe hve
    have hw_eq : wMinus l α u (u.eraseIdx i.val) = wMinus l α v (v.eraseIdx (σ i).val) := by
      unfold wMinus cnt; rw [hpu, hperme]
    rw [hw_eq, hsym _ _ hpe hve]
  rw [hJP, hJM]

lemma rate_perm_valid {β : ℕ → ℝ} {α : ℝ} {l : ℕ} (hB : 0 < β l)
    {u v : Z l} (hp : u.Perm v) (hu : valid u) :
    rate β α l u = rate β α l v :=
  jump_perm_valid hB (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩ (fun _ _ _ _ => rfl) hp hu

lemma walkAct_perm_valid {β : ℕ → ℝ} {α T C : ℝ} {l : ℕ} (hB : 0 < β l) (hα : 0 < α) (hC : 0 ≤ C)
    (n : ℕ) (t : Fin n → ℝ) (u : ℝ) (G : List Y → ℝ) (hGb : ∃ M, ∀ z, |G z| ≤ M)
    {w₁ w₂ : Z l} (hp : w₁.Perm w₂) (hw₁ : valid w₁) :
    walkAct β α T C l n t u G w₁ = walkAct β α T C l n t u G w₂ := by
  induction n generalizing u G w₁ w₂ with
  | zero =>
    have hcnt : cntRatio β l w₁ = cntRatio β l w₂ := by unfold cntRatio; rw [hp.length_eq]
    have hhold : holdAct β α l u T w₁ = holdAct β α l u T w₂ := by
      unfold holdAct; rw [rate_perm_valid hB hp hw₁]
    have hpe := perm_eq_of_perm w₁ w₂ hp hw₁
    have hr : rank l w₁ = rank l w₂ := by rw [rank_eq_ranks, rank_eq_ranks, hpe]
    simp only [walkAct, hcnt, hhold, hr]
  | succ n ih =>
    have hcnt : cntRatio β l w₁ = cntRatio β l w₂ := by unfold cntRatio; rw [hp.length_eq]
    have hhold : holdAct β α l u (t 0) w₁ = holdAct β α l u (t 0) w₂ := by
      unfold holdAct; rw [rate_perm_valid hB hp hw₁]
    simp only [walkAct, hcnt, hhold]
    split_ifs
    · refine congrArg (holdAct β α l u (t 0) w₂ * ·) ?_
      have hpe := perm_eq_of_perm w₁ w₂ hp hw₁
      have hr : rank l w₁ = rank l w₂ := by rw [rank_eq_ranks, rank_eq_ranks, hpe]
      rw [hr]
      obtain ⟨M, hM⟩ := hGb
      exact jump_perm_valid hB _ (walkAct_meas hB hα hC n _ _ _ ⟨M, fun z => hM _⟩)
        ⟨_, fun z => walkAct_bdd hB hα hC n _ _ _ (le_max_right M 0)
          (fun w' => (hM _).trans (le_max_left _ _)) z⟩
        (fun a b hab ha => ih (fun i => t i.succ) (t 0) (preF G (rank l w₂)) ⟨M, fun z => hM _⟩ hab ha) hp hw₁
    · rfl

/-! ### Unfolding `pieceAct` as a sector integral of `walkAct` -/

private lemma ufPathCons {n : ℕ} {a : ℝ} {t : Fin n → ℝ} (ht : ∀ i, a < t i)
    (x : Y) (w : List Y) (s : ℝ) :
    path (n + 1) (Fin.cons a t) (x :: w) s = if s < a then x else path n t w s := by
  unfold path
  by_cases hs : s < a
  · have h₀ : ∀ i, ¬ t i ≤ s := fun i => not_le.mpr (hs.trans (ht i))
    simp [-Finset.sum_boole, Finset.card_filter, Fin.sum_univ_succ, hs, not_le.mpr hs, h₀]
  · simp [-Finset.sum_boole, Finset.card_filter, Fin.sum_univ_succ, hs, le_of_not_gt hs, Nat.add_comm 1]

private lemma ufSwap {β : ℕ → ℝ} {α : ℝ} {l : ℕ} (hB : 0 < β l) (hα : 0 < α)
    {S : Type} [MeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ]
    (H : S → Z l → ℝ) (w : Z l)
    (hm : Measurable (Function.uncurry H)) {b : ℝ} (_hb0 : 0 ≤ b) (h : ∀ s z, |H s z| ≤ b) :
    jump β α l w (fun z => ∫ t, H t z ∂μ) = ∫ t, jump β α l w (H t) ∂μ := by
  have : IsProbabilityMeasure _ := mark_prob l hB
  have hnext_m : Measurable (fun z : Z l => ∫ t, H t z ∂μ) :=
    hm.stronglyMeasurable.integral_prod_left'.measurable
  have hnext_b (z : Z l) : |∫ t, H t z ∂μ| ≤ μ.real Set.univ * b := by
    rw [← Real.norm_eq_abs]
    have hi : Integrable (fun t => H t z) μ :=
      intBdd μ (hm.comp (measurable_id.prodMk measurable_const)) (fun t => h t z)
    have hmono := integral_mono hi.norm (integrable_const b)
      (fun t => (Real.norm_eq_abs _).le.trans (h t z))
    rw [integral_const, smul_eq_mul] at hmono
    exact (norm_integral_le_integral_norm _).trans hmono
  rw [jump_eq_JPlus_add_JMinus β α l hB w _ hnext_m ⟨_, hnext_b⟩]
  have hj_t (t : S) : jump β α l w (H t) = JPlus (β l) α l w (H t) + JMinus (β l) α l w (H t) :=
    jump_eq_JPlus_add_JMinus β α l hB w (H t)
      (hm.comp (measurable_const.prodMk measurable_id)) ⟨b, fun z => h t z⟩
  simp_rw [hj_t]
  let J (t : S) (x : E l × ℝ) : ℝ := wPlus l α w (x :: w) * H t (x :: w)
  have hmJ : Measurable (Function.uncurry J) :=
    (wPlus_meas α measurable_const (consMeas.comp (measurable_snd.prodMk measurable_const))).mul
      (hm.comp (measurable_fst.prodMk (consMeas.comp (measurable_snd.prodMk measurable_const))))
  have hbJ (p : S × (E l × ℝ)) : |J p.1 p.2| ≤ (2 : ℝ) ^ (α + 1) * b := by
    dsimp only [J]; rw [abs_mul, abs_of_pos (wPlus_pos l α w _)]
    exact mul_le_mul (wPlus_le l hα w _) (h p.1 _) (abs_nonneg _) (by positivity)
  have hiJ : Integrable (Function.uncurry J) (μ.prod (mark l (β l))) := intBdd _ hmJ hbJ
  have hJP : JPlus (β l) α l w (fun z => ∫ t, H t z ∂μ) = ∫ t, JPlus (β l) α l w (H t) ∂μ := by
    unfold JPlus
    have hpull (x : E l × ℝ) : wPlus l α w (x :: w) * ∫ t, H t (x :: w) ∂μ = ∫ t, J t x ∂μ := by
      rw [← integral_const_mul]
    simp_rw [hpull]
    exact (integral_integral_swap hiJ).symm
  have hi_er (i : Fin w.length) :
      Integrable (fun t => wMinus l α w (w.eraseIdx i.val) * H t (w.eraseIdx i.val)) μ :=
    (intBdd μ (hm.comp (measurable_id.prodMk measurable_const)) (fun t => h t _)).const_mul _
  have hJM : JMinus (β l) α l w (fun z => ∫ t, H t z ∂μ) = ∫ t, JMinus (β l) α l w (H t) ∂μ := by
    unfold JMinus
    rw [integral_div, integral_sum_fin _ fun i _ => hi_er i]
    congr 1; refine Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
  have hi_JP : Integrable (fun t => JPlus (β l) α l w (H t)) μ := hiJ.integral_prod_left
  have hi_JM : Integrable (fun t => JMinus (β l) α l w (H t)) μ :=
    (integrable_sum_fin _ fun i _ => hi_er i).div_const _
  rw [integral_add hi_JP hi_JM, hJP, hJM]

private lemma ufMeasCons {n : ℕ} (a : ℝ) :
    Measurable (fun t : Fin n → ℝ => (Fin.cons a t : Fin (n + 1) → ℝ)) := by
  refine Measurable.of_eval fun i => ?_
  cases i using Fin.cases with
  | zero => simp [measurable_const]
  | succ i => simpa using measurable_pi_apply i

private lemma ufTotal {β : ℕ → ℝ} {α T C : ℝ} {l : ℕ} (hB : 0 < β l) (hα : 0 < α)
    {F : (ℝ → Y) → ℝ} (n : ℕ) (u : ℝ) (hu : u ≤ T)
    (w : Z l) (q : ℝ → Y) (hq : ∀ s, u ≤ s → q s = rank l w)
    (G : (Fin n → ℝ) → List Y → ℝ) (hm : ∀ z, Measurable (fun t => G t z))
    (hg : ∀ t z, |G t z| ≤ 1)
    (he : ∀ t ∈ sector u T, ∀ z, (∀ y ∈ z, RefreshPath.State y) →
      G t (rank l w :: z) = F (fun s => if s < u then q s else path n t (rank l w :: z) s))
    (hcw : ((w.length : ℝ) + n) / Dval β l ≤ C) :
    actTerm β α T F l n u w q = ∫ t in sector (n := n) u T, walkAct β α T C l n t u (G t) w := by
  have hD : 0 < Dval β l := by rw [← rateIoc_zero_eq_Dval]; exact rateIoc_pos l hB
  induction n generalizing u w q with
  | zero =>
    have hc : cntRatio β l w ≤ C := by simpa [cntRatio] using hcw
    rw [sector_integral_zero]
    simp only [walkAct, ite_eq_left hc, holdAct, max_eq_right (sub_nonneg.mpr hu), actTerm,
      Function.iterate_zero, id_eq, actBase]
    congr 1
    have h0 : Fin.elim0 ∈ sector (n := 0) u T := ⟨fun {i} => Fin.elim0 i, fun i => Fin.elim0 i⟩
    rw [he Fin.elim0 h0 [] (fun _ h => by simp at h)]
    congr 1; funext s
    by_cases hs : s < u
    · simp [hs]
    · simp [hs, path, hq s (le_of_not_gt hs)]
  | succ n ih =>
    have hc : cntRatio β l w ≤ C :=
      le_trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) hD.le) hcw
    have hC : 0 ≤ C := (cntRatio_nonneg hB w).trans hc
    have hi : IntegrableOn (fun t => walkAct β α T C l (n + 1) t u (G t) w) (sector (n := n + 1) u T) := by
      have hm_walk : Measurable (fun t : Fin (n + 1) → ℝ => walkAct β α T C l (n + 1) t u (G t) w) :=
        (walkAct_joint_meas_and_bdd hB hα hC (n + 1)).1 measurable_id measurable_const hm
          ⟨1, hg⟩ measurable_const
      refine IntegrableOn.of_bound (sectorVol_lt_top u T) hm_walk.aestronglyMeasurable
        (((2 : ℝ) ^ (α + 1) * (1 + C)) ^ (n + 1)) ?_
      rw [ae_restrict_iff' (sectorMeas u T)]
      exact ae_of_all _ fun t _ => (Real.norm_eq_abs _).le.trans
        (by simpa using walkAct_bdd hB hα hC (n + 1) t u (G t) zero_le_one (hg t) w)
    rw [actTerm_succ, sector_integral_succ hu _ hi, intervalIntegral.integral_of_le hu,
      integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hu, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun a ha => ?_
    let G' : (Fin n → ℝ) → List Y → ℝ := fun t => preF (G (Fin.cons a t)) (rank l w)
    let H : (Fin n → ℝ) → Z l → ℝ := fun t => walkAct β α T C l n t a (G' t)
    have hm' (z : List Y) : Measurable (fun t => G' t z) := (hm (rank l w :: z)).comp (ufMeasCons a)
    have hg' (t : Fin n → ℝ) (z : List Y) : |G' t z| ≤ 1 := hg (Fin.cons a t) (rank l w :: z)
    have hmH : Measurable (Function.uncurry H) :=
      (walkAct_joint_meas_and_bdd hB hα hC n).1 measurable_fst measurable_const
        (fun z => (hm' z).comp measurable_fst) ⟨1, fun p z => hg' p.1 z⟩ measurable_snd
    have hbH (t : Fin n → ℝ) (z : Z l) : |H t z| ≤ ((2 : ℝ) ^ (α + 1) * (1 + C)) ^ n := by
      simpa using walkAct_bdd hB hα hC n t a (G' t) zero_le_one (hg' t) z
    have hJ (z : Z l) (hz : z.length ≤ w.length + 1) :
        actTerm β α T F l n a z (fun s => if s < a then q s else rank l z) =
        ∫ t in sector (n := n) a T, H t z := by
      refine ih a ha.2.le z _ (fun s hs => by simp [not_lt.mpr hs]) G' hm' hg' ?_ ?_
      · intro t ht z' hz'
        have hcons : Fin.cons a t ∈ sector (n := n + 1) u T := by
          refine ⟨?_, fun i => ?_⟩
          · intro i j hij
            cases i using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => exact absurd hij (lt_irrefl _)
              | succ j' => simpa using (ht.2 j').1
            | succ i' =>
              cases j using Fin.cases with
              | zero => exact absurd hij (Fin.not_lt_zero _)
              | succ j' => simpa using ht.1 (Fin.succ_lt_succ_iff.mp hij)
          · cases i using Fin.cases with
            | zero => simpa using ha
            | succ i' => exact ⟨ha.1.trans (ht.2 i').1, (ht.2 i').2⟩
        have hst_cons : ∀ y ∈ rank l z :: z', RefreshPath.State y := fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact rank_state l z
          · exact hz' y hy'
        rw [show G' t (rank l z :: z') = G (Fin.cons a t) (rank l w :: rank l z :: z') from rfl,
          he _ hcons _ hst_cons]
        congr 1; funext s
        rw [ufPathCons (fun i => (ht.2 i).1)]
        by_cases hsu : s < u
        · simp [hsu, hsu.trans ha.1]
        · by_cases hsa : s < a <;> simp [hsu, hsa, hq s (le_of_not_gt hsu)]
      · refine le_trans (div_le_div_of_nonneg_right ?_ hD.le) hcw
        have hz' : (z.length : ℝ) ≤ (w.length : ℝ) + 1 := by exact_mod_cast hz
        push_cast; linarith
    have hjump_eq : jump β α l w (fun z => actTerm β α T F l n a z (fun s => if s < a then q s else rank l z)) =
        jump β α l w (fun z => ∫ t in sector (n := n) a T, H t z) := by
      unfold jump
      congr 1; congr 1
      · congr 1; refine Finset.sum_congr rfl fun e _ => intervalIntegral.integral_congr fun c _ => ?_
        dsimp only; rw [hJ ((e, c) :: w) (by simp)]
      · refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only; rw [hJ (w.eraseIdx i.val) ((List.length_eraseIdx_le w i.val).trans (Nat.le_succ _))]
    have : IsFiniteMeasure (volume.restrict (sector (n := n) a T)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact sectorVol_lt_top a T⟩
    rw [hjump_eq, ufSwap hB hα (volume.restrict (sector (n := n) a T)) H w hmH (by positivity) hbH,
      ← integral_const_mul]
    refine setIntegral_congr_fun (sectorMeas a T) fun t _ => ?_
    simp only [walkAct, ite_eq_left hc, Fin.cons_zero, Fin.cons_succ, holdAct,
      max_eq_right (sub_nonneg.mpr ha.1.le)]
    rfl

private lemma measurable_indicator_of_continuousOn_open {X : Type} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {s : Set X} (hs : IsOpen s) {f : X → ℝ}
    (hf : ContinuousOn f s) : Measurable (s.indicator f) := by
  refine measurable_of_isOpen fun u hu => ?_
  have hpre : s.indicator f ⁻¹' u = (s ∩ f ⁻¹' u) ∪ (sᶜ ∩ (fun _ : X => (0 : ℝ)) ⁻¹' u) := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [hpre]
  have hopen : IsOpen (s ∩ f ⁻¹' u) := isOpen_iff_mem_nhds.mpr fun x hx => by
    have h1 : f ⁻¹' u ∈ nhdsWithin x s := hf x hx.1 (hu.mem_nhds hx.2)
    rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx.1)] at h1
    exact Filter.inter_mem (hs.mem_nhds hx.1) h1
  exact hopen.measurableSet.union
    (hs.measurableSet.compl.inter (measurable_const hu.measurableSet))

private def ufRead {n : ℕ} (T : ℝ) (F : (ℝ → Y) → ℝ) (t : Fin n → ℝ) (z : List Y) : ℝ :=
  (sector (n := n) 0 T).indicator (fun t => useF F t z) t

private lemma ufRead_meas {n : ℕ} {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    (z : List Y) : Measurable (fun t : Fin n → ℝ => ufRead T F t z) := by
  have hcont : ContinuousOn (fun t : Fin n → ℝ => useF F t z) (sector (n := n) 0 T) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun s hs hdist => ?_⟩
    rw [Real.dist_eq]
    have hst : ∀ i, |s i - t i| ≤ dist s t := fun i => (dist_le_pi_dist s t i).trans_eq rfl
    exact (sectorTime hT hF hs ht dist_nonneg hst z).trans_lt hdist
  exact measurable_indicator_of_continuousOn_open (sectorOpen 0 T) hcont

lemma pieceAct_eq_integral_walkAct {β : ℕ → ℝ} {α T C : ℝ} {l : ℕ}
    (hB : 0 < β l) (hα : 0 < α) (hT : 0 < T)
    {F : (ℝ → Y) → ℝ} (hF : JL T F) (n : ℕ) (w : Z l)
    (hcw : ((w.length : ℝ) + n) / Dval β l ≤ C) :
    pieceAct β α T F l n w = ∫ t in sector (n := n) 0 T, walkAct β α T C l n t 0 (useF F t) w := by
  have hg (t : Fin n → ℝ) (z : List Y) : |ufRead T F t z| ≤ 1 := by
    unfold ufRead
    by_cases ht : t ∈ sector (n := n) 0 T
    · rw [Set.indicator_of_mem ht]; exact hF.1 _
    · rw [Set.indicator_of_notMem ht, abs_zero]; exact zero_le_one
  unfold pieceAct
  refine (ufTotal hB hα n 0 hT.le w _ (fun _ _ => rfl) (ufRead T F) (ufRead_meas hT hF) hg ?_ hcw).trans ?_
  · intro t ht z hz
    simp only [ufRead, Set.indicator_of_mem ht, useF]
    have hmap : (rank l w :: z).map clipState = rank l w :: z := by
      trans (rank l w :: z).map id
      · refine List.map_congr_left fun y hy => ?_
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact clipState_eq_of_state (rank_state l w)
        · exact clipState_eq_of_state (hz y hy')
      · exact List.map_id _
    rw [hmap]
    congr 1; funext s
    by_cases hs : s < 0
    · have hempty : Finset.univ.filter (fun i : Fin n => t i ≤ s) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ => not_le.mpr (hs.trans (ht.2 i).1)
      simp [path, hempty, hs]
    · simp [hs]
  · refine setIntegral_congr_fun (sectorMeas 0 T) fun t ht => ?_
    have heq : ufRead T F t = useF F t := funext fun z => Set.indicator_of_mem ht _
    rw [heq]

lemma pieceAct_meas {β : ℕ → ℝ} {α T : ℝ} {l : ℕ} (hB : 0 < β l) (hα : 0 < α) (hT : 0 < T)
    {F : (ℝ → Y) → ℝ} (hF : JL T F) (n : ℕ) :
    Measurable (pieceAct β α T F l n) := by
  have hm_C (C : ℝ) (hC : 0 ≤ C) :
      Measurable (fun w : Z l => ∫ t in sector (n := n) 0 T, walkAct β α T C l n t 0 (useF F t) w) := by
    have : IsFiniteMeasure (volume.restrict (sector (n := n) 0 T)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact sectorVol_lt_top 0 T⟩
    have hm_joint : Measurable (fun p : (Fin n → ℝ) × Z l =>
        walkAct β α T C l n p.1 0 (ufRead T F p.1) p.2) :=
      (walkAct_joint_meas_and_bdd hB hα hC n).1 measurable_fst measurable_const
        (fun z => (ufRead_meas hT hF z).comp measurable_fst)
        ⟨1, fun p z => by
          unfold ufRead
          by_cases ht : p.1 ∈ sector (n := n) 0 T
          · rw [Set.indicator_of_mem ht]; exact hF.1 _
          · rw [Set.indicator_of_notMem ht, abs_zero]; exact zero_le_one⟩
        measurable_snd
    have heq (w : Z l) : (∫ t in sector (n := n) 0 T, walkAct β α T C l n t 0 (useF F t) w) =
        ∫ t in sector (n := n) 0 T, walkAct β α T C l n t 0 (ufRead T F t) w :=
      setIntegral_congr_fun (sectorMeas 0 T) fun t ht => by
        rw [show ufRead T F t = useF F t from funext fun z => Set.indicator_of_mem ht _]
    simp_rw [heq]
    exact hm_joint.stronglyMeasurable.integral_prod_left'.measurable
  refine measurable_of_tendsto_metrizable' (atTop : Filter ℕ)
    (fun k : ℕ => hm_C (k : ℝ) (Nat.cast_nonneg k)) ?_
  refine tendsto_pi_nhds.mpr fun w => tendsto_const_nhds.congr' ?_
  obtain ⟨K, hK⟩ := exists_nat_ge (((w.length : ℝ) + n) / Dval β l)
  filter_upwards [eventually_ge_atTop K] with k hk
  exact pieceAct_eq_integral_walkAct hB hα hT hF n w (hK.trans (Nat.cast_le.mpr hk))

lemma act_meas {β : ℕ → ℝ} {α T : ℝ} {l : ℕ} (hB : 0 < β l) (hα : 0 < α) (hT : 0 < T)
    {F : (ℝ → Y) → ℝ} (hF : JL T F) :
    Measurable (act β α T F l) := by
  have hrew : act β α T F l = fun w => ∑' n : ℕ, pieceAct β α T F l n w := rfl
  rw [hrew]
  exact measurable_tsum_of_summable (fun n => pieceAct_meas hB hα hT hF n)
    (fun w => pieceAct_summable hB hα hT hF.1 w)

/-! ### Part 3: Inductive L¹(eqLaw) convergence `walkAct → walkEff → pieceAct → act` -/

set_option maxHeartbeats 600000 in
lemma walkAct_tendsto_walkEff {β : ℕ → ℝ} (hβ : ∀ l, 0 < β l) (hAr : Ar β) (hTV : TVDecoupling β)
    {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (n : ℕ) :
    ∀ {u : ℝ} {t : Fin n → ℝ} {G : List Y → ℝ},
      0 ≤ u → u ≤ T → t ∈ sector u T → Obs G →
      Tendsto (fun l => ∫ w, |walkAct β α T 2 l n t u G w - walkEff α T n t u G (rank l w)|
        ∂eqLaw l (β l)) atTop (nhds 0) := by
  have hcnt := cntRatio_L1_tendsto_zero hβ hAr hTV
  have hrate := rate_L1_tendsto_zero hβ hAr hTV hα
  have hM0_pos : (0 : ℝ) < (2 : ℝ) ^ (α + 1) * 3 := by positivity
  have ha_pos := aRate_pos α
  induction n with
  | zero =>
    intro u t G _hu0 huT ht hG
    have hpt (l : ℕ) (w : Z l) :
        |walkAct β α T 2 l 0 t u G w - walkEff α T 0 t u G (rank l w)| ≤
        (T - u) * |rate β α l w - r_eff α (rank l w)| + |cntRatio β l w - 1| := by
      simp only [walkAct, walkEff]
      split_ifs with hcw
      · rw [← sub_mul, abs_mul]
        calc |holdAct β α l u T w - holdEff α u T (rank l w)| * |G [rank l w]|
            ≤ ((T - u) * |rate β α l w - r_eff α (rank l w)|) * 1 :=
              mul_le_mul (holdAct_sub_holdEff_le (hβ l) huT w) (hG.1 _) (abs_nonneg _) (by positivity)
          _ ≤ (T - u) * |rate β α l w - r_eff α (rank l w)| + |cntRatio β l w - 1| := by
              rw [mul_one]; linarith [abs_nonneg (cntRatio β l w - 1)]
      · have hgt : 2 < cntRatio β l w := lt_of_not_ge hcw
        have hc1 : 1 ≤ |cntRatio β l w - 1| := by rw [abs_of_pos (by linarith)]; linarith
        have hwe : |0 - holdEff α u T (rank l w) * G [rank l w]| ≤ 1 := by
          rw [zero_sub, abs_neg, abs_mul, abs_of_pos (holdEff_pos α u T _)]
          exact (mul_le_mul (holdEff_le_one α huT (rank_state l w)) (hG.1 _) (abs_nonneg _) zero_le_one).trans
            (by simp)
        have hr_nn : 0 ≤ (T - u) * |rate β α l w - r_eff α (rank l w)| :=
          mul_nonneg (sub_nonneg.mpr huT) (abs_nonneg _)
        linarith
    refine squeeze_zero (fun l => integral_nonneg fun _ => abs_nonneg _) (fun l => ?_)
      (by simpa using ((tendsto_const_nhds (x := T - u)).mul hrate).add hcnt)
    have : IsProbabilityMeasure _ := eqLaw_prob l (hβ l)
    have hmL : Measurable (fun w : Z l => |walkAct β α T 2 l 0 t u G w - walkEff α T 0 t u G (rank l w)|) :=
      ((walkAct_meas (hβ l) hα (by norm_num) 0 t u G ⟨1, hG.1⟩).sub
        (by
          have : (fun w : Z l => walkEff α T 0 t u G (rank l w)) =
              fun w => walkEff α T 0 t u G (ranks l (perm l w)) := funext fun w => by rw [rank_eq_ranks]
          rw [this]; exact permAnyMeas (fun π => walkEff α T 0 t u G (ranks l π)))).abs
    have hiL : Integrable (fun w : Z l => |walkAct β α T 2 l 0 t u G w - walkEff α T 0 t u G (rank l w)|)
        (eqLaw l (β l)) :=
      intBdd _ hmL (C := 2) fun w => by
        rw [abs_abs]
        have h1 := walkAct_bdd (T := T) (hβ l) hα (by norm_num : (0 : ℝ) ≤ 2) 0 t u G zero_le_one hG.1 w
        have h2 := walkEff_bound α huT ht zero_le_one hG.1 (rank_state l w)
        simp only [pow_zero, one_mul] at h1 h2
        exact (abs_sub _ _).trans (by linarith)
    have hi_r : Integrable (fun w : Z l => |rate β α l w - r_eff α (rank l w)|) (eqLaw l (β l)) := by
      have : IsProbabilityMeasure _ := mark_prob l (hβ l)
      have hi1 : Integrable (rate β α l) (eqLaw l (β l)) := by
        rw [integrable_eqLaw_iff l (hβ l)]
        have : IsProbabilityMeasure (law (mark l (β l)) (rateIoc l 0 (β l))) := baseLaw_prob l (hβ l)
        refine (((integrable_const (1 : ℝ)).add
          (lawLength_int (mark l (β l)) (rateIoc_pos l (hβ l)))).const_mul ((2 : ℝ) ^ (α + 1))).mono'
          (rate_meas β α l (hβ l)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (rate_nonneg (hβ l) w)]
        simpa [cntRatio, rateIoc_zero_eq_Dval] using rate_le_pow_cntRatio (hβ l) hα w
      have hi2 : Integrable (fun w : Z l => r_eff α (rank l w)) (eqLaw l (β l)) :=
        intBdd _ (by
          have : (fun w : Z l => r_eff α (rank l w)) = fun w => r_eff α (ranks l (perm l w)) :=
            funext fun w => by rw [rank_eq_ranks]
          rw [this]; exact permAnyMeas (fun π => r_eff α (ranks l π)))
          (C := aRate α) fun w => by
            rw [abs_of_pos (r_eff_bounds α (rank_state l w)).1]
            exact (r_eff_bounds α (rank_state l w)).2
      exact (hi1.sub hi2).abs
    have hi_c : Integrable (fun w : Z l => |cntRatio β l w - 1|) (eqLaw l (β l)) :=
      ((cntRatio_int l (hβ l)).sub (integrable_const 1)).abs
    have hi_rhs : Integrable (fun w : Z l => (T - u) * |rate β α l w - r_eff α (rank l w)| +
        |cntRatio β l w - 1|) (eqLaw l (β l)) := (hi_r.const_mul (T - u)).add hi_c
    have hmono := integral_mono hiL hi_rhs (hpt l)
    rwa [integral_add (hi_r.const_mul (T - u)) hi_c, integral_const_mul] at hmono
  | succ n ih =>
    intro u t G hu0 huT ht hG
    have hu0' : u ≤ t 0 := (ht.2 0).1.le
    have ht0_nn : 0 ≤ t 0 := hu0.trans hu0'
    have ht0T : t 0 ≤ T := (ht.2 0).2.le
    have ht' : (fun i : Fin n => t i.succ) ∈ sector (t 0) T :=
      ⟨fun i j hij => ht.1 (Fin.succ_lt_succ_iff.mpr hij),
       fun i => ⟨ht.1 (Fin.succ_pos i), (ht.2 i.succ).2⟩⟩
    let M0 : ℝ := (2 : ℝ) ^ (α + 1) * 3
    have hM0_eq : (2 : ℝ) ^ (α + 1) * (1 + 2) = M0 := by dsimp only [M0]; ring
    let K_eps : ℝ := M0 ^ (n + 1) + aRate α ^ (n + 1)
    have hKeps_pos : 0 < K_eps := by positivity
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (2 * K_eps)
    have hδ : 0 < δ := by positivity
    obtain ⟨A, hA⟩ := stateNet hδ
    -- For each y ∈ A, two L¹ terms go to 0:
    -- (1) jump_L1_tendsto_zero for h_y := walkEff n t' (t 0) (preF G y)
    -- (2) IH for preF G y
    let h_y (y : Y) : Y → ℝ := walkEff α T n (fun i => t i.succ) (t 0) (preF G y)
    have hjump_y (y : Y) : Tendsto (fun l => ∫ w,
        |jump β α l w (fun z => h_y y (rank l z)) - K_eff α (h_y y) (rank l w)| ∂eqLaw l (β l))
        atTop (nhds 0) :=
      jump_L1_tendsto_zero hβ hAr hTV hα (pow_nonneg ha_pos.le n) (L_eff_nonneg α hT.le n) (h_y y)
        (fun z hz => by
          have := walkEff_bound α ht0T ht' zero_le_one (G := preF G y) (fun w => hG.1 (y :: w)) hz
          simpa [h_y] using this)
        (fun z w hz hw => walkEff_lip_d1 α ht0_nn ht0T ht' (preF_obs hG y) hz hw)
    have hih_y (y : Y) : Tendsto (fun l => ∫ w,
        |walkAct β α T 2 l n (fun i => t i.succ) (t 0) (preF G y) w - h_y y (rank l w)|
        ∂eqLaw l (β l)) atTop (nhds 0) :=
      ih ht0_nn ht0T ht' (preF_obs hG y)
    let B_e : ℝ := M0 ^ n + aRate α ^ n
    have hBe_nn : 0 ≤ B_e := by positivity
    -- Combine finite sum over A plus rate + cntRatio into one scalar sequence → 0
    let remSeq (l : ℕ) : ℝ :=
      aRate α ^ (n + 1) * (∫ w, |cntRatio β l w - 1| ∂eqLaw l (β l)) +
      (t 0 - u) * M0 ^ (n + 1) * (∫ w, |rate β α l w - r_eff α (rank l w)| ∂eqLaw l (β l)) +
      ∑ y ∈ A, (M0 * (∫ w, |walkAct β α T 2 l n (fun i => t i.succ) (t 0) (preF G y) w -
          h_y y (rank l w)| ∂eqLaw l (β l)) +
        M0 * B_e * (∫ w, |cntRatio β l w - 1| ∂eqLaw l (β l)) +
        ∫ w, |jump β α l w (fun z => h_y y (rank l z)) - K_eff α (h_y y) (rank l w)| ∂eqLaw l (β l))
    have hrem_lim : Tendsto remSeq atTop (nhds 0) := by
      have h1 : Tendsto (fun l => aRate α ^ (n + 1) * ∫ w, |cntRatio β l w - 1| ∂eqLaw l (β l))
          atTop (nhds 0) := by simpa using (tendsto_const_nhds (x := aRate α ^ (n + 1))).mul hcnt
      have h2 : Tendsto (fun l => (t 0 - u) * M0 ^ (n + 1) *
          ∫ w, |rate β α l w - r_eff α (rank l w)| ∂eqLaw l (β l)) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (t 0 - u) * M0 ^ (n + 1))).mul hrate
      have h3 : Tendsto (fun l => ∑ y ∈ A,
          (M0 * (∫ w, |walkAct β α T 2 l n (fun i => t i.succ) (t 0) (preF G y) w -
            h_y y (rank l w)| ∂eqLaw l (β l)) +
          M0 * B_e * (∫ w, |cntRatio β l w - 1| ∂eqLaw l (β l)) +
          ∫ w, |jump β α l w (fun z => h_y y (rank l z)) - K_eff α (h_y y) (rank l w)| ∂eqLaw l (β l)))
          atTop (nhds 0) := by
        have hsum := tendsto_sum_fin A fun y _ =>
          ((((tendsto_const_nhds (x := M0)).mul (hih_y y)).add
            ((tendsto_const_nhds (x := M0 * B_e)).mul hcnt)).add (hjump_y y))
        simpa using hsum
      simpa [remSeq] using (h1.add h2).add h3
    obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp hrem_lim) (ε / 2) (half_pos hε)
    refine ⟨L₀, fun l hl => ?_⟩
    have : IsProbabilityMeasure _ := eqLaw_prob l (hβ l)
    have : IsProbabilityMeasure _ := mark_prob l (hβ l)
    have : IsProbabilityMeasure (law (mark l (β l)) (rateIoc l 0 (β l))) := baseLaw_prob l (hβ l)
    -- Pointwise upper bound on the integrand
    let e_y (y : Y) (z : Z l) : ℝ :=
      |walkAct β α T 2 l n (fun i => t i.succ) (t 0) (preF G y) z - h_y y (rank l z)|
    have hm_ey (y : Y) : Measurable (e_y y) :=
      ((walkAct_meas (hβ l) hα (by norm_num) n _ _ _ ⟨1, fun z => hG.1 _⟩).sub (by
        have : (fun z : Z l => h_y y (rank l z)) = fun z => h_y y (ranks l (perm l z)) :=
          funext fun z => by rw [rank_eq_ranks]
        rw [this]; exact permAnyMeas (fun π => h_y y (ranks l π)))).abs
    have hb_ey (y : Y) (z : Z l) : |e_y y z| ≤ B_e := by
      dsimp only [e_y, B_e]; rw [abs_abs]
      have h1 := walkAct_bdd (T := T) (hβ l) hα (by norm_num : (0 : ℝ) ≤ 2) n
        (fun i => t i.succ) (t 0) (preF G y) zero_le_one (fun w' => hG.1 _) z
      have h2 := walkEff_bound α ht0T ht' zero_le_one (G := preF G y) (fun w' => hG.1 _) (rank_state l z)
      rw [hM0_eq, mul_one] at h1; rw [mul_one] at h2
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hsym_ey (y : Y) : ∀ u₁ u₂ : Z l, u₁.Perm u₂ → valid u₁ → e_y y u₁ = e_y y u₂ := by
      intro u₁ u₂ hp hu₁
      dsimp only [e_y]
      rw [walkAct_perm_valid (T := T) (hβ l) hα (by norm_num : (0 : ℝ) ≤ 2) n
        (fun i => t i.succ) (t 0) (preF G y) ⟨1, fun z => hG.1 _⟩ hp hu₁,
        show rank l u₁ = rank l u₂ by rw [rank_eq_ranks, rank_eq_ranks, perm_eq_of_perm u₁ u₂ hp hu₁]]
    -- Key adjoint bound for each y ∈ A:
    -- ∫ w, jump w (e_y y) = ∫ w, rate w * e_y y w ≤ M0 * ∫ e_y y + M0 * B_e * ∫ |cntRatio - 1|
    have hadj_y (y : Y) :
        (∫ w, jump β α l w (e_y y) ∂eqLaw l (β l)) ≤
        M0 * (∫ w, e_y y w ∂eqLaw l (β l)) + M0 * B_e * (∫ w, |cntRatio β l w - 1| ∂eqLaw l (β l)) := by
      have hadj := eqLaw_jump_self_adjoint β α l (hβ l) hα (e_y y) (fun _ => 1)
        (hm_ey y) measurable_const ⟨B_e, hb_ey y⟩ ⟨1, fun _ => by simp⟩
        (hsym_ey y) (fun _ _ _ _ => rfl)
      simp only [one_mul] at hadj
      rw [hadj]
      have hpt_adj (w : Z l) : rate β α l w * e_y y w ≤
          M0 * e_y y w + M0 * B_e * |cntRatio β l w - 1| := by
        have hr_le := rate_le_pow_cntRatio (hβ l) hα w
        have he_nn : 0 ≤ e_y y w := abs_nonneg _
        have he_bd : e_y y w ≤ B_e := by simpa [e_y] using hb_ey y w
        by_cases hc : cntRatio β l w ≤ 2
        · have hr3 : rate β α l w ≤ M0 := hr_le.trans (by dsimp only [M0]; nlinarith)
          have h1 : rate β α l w * e_y y w ≤ M0 * e_y y w := mul_le_mul_of_nonneg_right hr3 he_nn
          have h2 : 0 ≤ M0 * B_e * |cntRatio β l w - 1| := by positivity
          linarith
        · have hgt : 2 < cntRatio β l w := lt_of_not_ge hc
          have h1c : 1 + cntRatio β l w ≤ 3 * |cntRatio β l w - 1| := by
            rw [abs_of_pos (by linarith)]; linarith
          have hr_c : rate β α l w ≤ M0 * |cntRatio β l w - 1| := by
            calc rate β α l w ≤ (2 : ℝ) ^ (α + 1) * (1 + cntRatio β l w) := hr_le
              _ ≤ (2 : ℝ) ^ (α + 1) * (3 * |cntRatio β l w - 1|) :=
                  mul_le_mul_of_nonneg_left h1c (by positivity)
              _ = M0 * |cntRatio β l w - 1| := by dsimp only [M0]; ring
          have h1 : rate β α l w * e_y y w ≤ M0 * B_e * |cntRatio β l w - 1| := by
            calc rate β α l w * e_y y w
                ≤ (M0 * |cntRatio β l w - 1|) * B_e := mul_le_mul hr_c he_bd he_nn (by positivity)
              _ = M0 * B_e * |cntRatio β l w - 1| := by ring
          have h2 : 0 ≤ M0 * e_y y w := by positivity
          linarith
      have hi_re : Integrable (fun w : Z l => rate β α l w * e_y y w) (eqLaw l (β l)) := by
        rw [integrable_eqLaw_iff l (hβ l)]
        refine (((integrable_const (1 : ℝ)).add
          (lawLength_int (mark l (β l)) (rateIoc_pos l (hβ l)))).const_mul ((2 : ℝ) ^ (α + 1) * B_e)).mono'
          ((rate_meas β α l (hβ l)).mul (hm_ey y)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rate_nonneg (hβ l) w)]
        calc rate β α l w * |e_y y w|
            ≤ ((2 : ℝ) ^ (α + 1) * (1 + cntRatio β l w)) * B_e :=
              mul_le_mul (rate_le_pow_cntRatio (hβ l) hα w) (hb_ey y w) (abs_nonneg _)
                (mul_nonneg (by positivity) (add_nonneg zero_le_one (cntRatio_nonneg (hβ l) w)))
          _ = (2 : ℝ) ^ (α + 1) * B_e * (1 + (w.length : ℝ) / rateIoc l 0 (β l)) := by
              rw [cntRatio, rateIoc_zero_eq_Dval]; ring
      have hi_e : Integrable (e_y y) (eqLaw l (β l)) := intBdd _ (hm_ey y) (hb_ey y)
      have hi_c : Integrable (fun w : Z l => |cntRatio β l w - 1|) (eqLaw l (β l)) :=
        ((cntRatio_int l (hβ l)).sub (integrable_const 1)).abs
      have hi_rhs : Integrable (fun w : Z l => M0 * e_y y w + M0 * B_e * |cntRatio β l w - 1|)
          (eqLaw l (β l)) := (hi_e.const_mul M0).add (hi_c.const_mul (M0 * B_e))
      have hmono := integral_mono hi_re hi_rhs hpt_adj
      rwa [integral_add (hi_e.const_mul M0) (hi_c.const_mul (M0 * B_e)),
        integral_const_mul, integral_const_mul] at hmono
    -- Pointwise bound on |walkAct (n+1) w - walkEff (n+1) (rank l w)|
    have hpt_main (w : Z l) :
        |walkAct β α T 2 l (n + 1) t u G w - walkEff α T (n + 1) t u G (rank l w)| ≤
        K_eps * δ +
        aRate α ^ (n + 1) * |cntRatio β l w - 1| +
        (t 0 - u) * M0 ^ (n + 1) * |rate β α l w - r_eff α (rank l w)| +
        ∑ y ∈ A, (jump β α l w (e_y y) +
          |jump β α l w (fun z => h_y y (rank l z)) - K_eff α (h_y y) (rank l w)|) := by
      have hsum_nn : 0 ≤ ∑ y ∈ A, (jump β α l w (e_y y) +
          |jump β α l w (fun z => h_y y (rank l z)) - K_eff α (h_y y) (rank l w)|) := by
        refine Finset.sum_nonneg fun y _ => add_nonneg ?_ (abs_nonneg _)
        have hpos := jump_abs_le_jump_abs (α := α) (hβ l) w (e_y y) (hm_ey y) ⟨B_e, hb_ey y⟩
        have heq : (fun z => |e_y y z|) = e_y y := funext fun z => abs_abs _
        rw [heq] at hpos
        exact (abs_nonneg _).trans hpos
      have hrate_nn : 0 ≤ (t 0 - u) * M0 ^ (n + 1) * |rate β α l w - r_eff α (rank l w)| := by
        have := sub_nonneg.mpr hu0'; positivity
      simp only [walkAct, walkEff]
      split_ifs with hcw
      · let fx := walkAct β α T 2 l n (fun i => t i.succ) (t 0) (preF G (rank l w))
        let gx := walkEff α T n (fun i => t i.succ) (t 0) (preF G (rank l w))
        have hsplit : holdAct β α l u (t 0) w * jump β α l w fx -
            holdEff α u (t 0) (rank l w) * K_eff α gx (rank l w) =
            (holdAct β α l u (t 0) w - holdEff α u (t 0) (rank l w)) * jump β α l w fx +
            holdEff α u (t 0) (rank l w) * (jump β α l w fx - K_eff α gx (rank l w)) := by ring
        rw [hsplit]
        have hA_bd : |(holdAct β α l u (t 0) w - holdEff α u (t 0) (rank l w)) * jump β α l w fx| ≤
            (t 0 - u) * M0 ^ (n + 1) * |rate β α l w - r_eff α (rank l w)| := by
          rw [abs_mul]
          have hfx_m : Measurable fx := walkAct_meas (hβ l) hα (by norm_num) n _ _ _ ⟨1, fun z => hG.1 _⟩
          have hfx_b (z : Z l) : |fx z| ≤ M0 ^ n := by
            have := walkAct_bdd (T := T) (hβ l) hα (by norm_num : (0 : ℝ) ≤ 2) n
              (fun i => t i.succ) (t 0) (preF G (rank l w)) zero_le_one (fun w' => hG.1 _) z
            rwa [hM0_eq, mul_one] at this
          have hj_bd : |jump β α l w fx| ≤ M0 ^ (n + 1) := by
            have := jump_abs_le (hβ l) hα (pow_nonneg hM0_pos.le n) w fx hfx_m hfx_b
            calc |jump β α l w fx| ≤ (2 : ℝ) ^ (α + 1) * M0 ^ n * (1 + cntRatio β l w) := this
              _ ≤ (2 : ℝ) ^ (α + 1) * M0 ^ n * 3 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = M0 ^ (n + 1) := by rw [pow_succ']; dsimp only [M0]; ring
          calc |holdAct β α l u (t 0) w - holdEff α u (t 0) (rank l w)| * |jump β α l w fx|
              ≤ ((t 0 - u) * |rate β α l w - r_eff α (rank l w)|) * M0 ^ (n + 1) :=
                mul_le_mul (holdAct_sub_holdEff_le (hβ l) hu0' w) hj_bd (abs_nonneg _) (by positivity)
            _ = (t 0 - u) * M0 ^ (n + 1) * |rate β α l w - r_eff α (rank l w)| := by ring
        -- Pick y ∈ A within δ of rank l w
        obtain ⟨y, hyA, hy_close⟩ := hA (rank l w) (rank_state l w)
        have hB_bd : |holdEff α u (t 0) (rank l w) * (jump β α l w fx - K_eff α gx (rank l w))| ≤
            K_eps * δ + (jump β α l w (e_y y) +
              |jump β α l w (fun z => h_y y (rank l z)) - K_eff α (h_y y) (rank l w)|) := by
          rw [abs_mul, abs_of_pos (holdEff_pos α u (t 0) _)]
          refine (mul_le_of_le_one_left (abs_nonneg _) (holdEff_le_one α hu0' (rank_state l w))).trans ?_
          let fy := walkAct β α T 2 l n (fun i => t i.succ) (t 0) (preF G y)
          have htri : |jump β α l w fx - K_eff α gx (rank l w)| ≤
              |jump β α l w fx - jump β α l w fy| +
              |jump β α l w fy - jump β α l w (fun z => h_y y (rank l z))| +
              |jump β α l w (fun z => h_y y (rank l z)) - K_eff α (h_y y) (rank l w)| +
              |K_eff α (h_y y) (rank l w) - K_eff α gx (rank l w)| := by
            calc |jump β α l w fx - K_eff α gx (rank l w)|
                ≤ |jump β α l w fx - jump β α l w fy| + |jump β α l w fy - K_eff α gx (rank l w)| :=
                  abs_sub_le _ _ _
              _ ≤ |jump β α l w fx - jump β α l w fy| +
                  (|jump β α l w fy - jump β α l w (fun z => h_y y (rank l z))| +
                   |jump β α l w (fun z => h_y y (rank l z)) - K_eff α gx (rank l w)|) :=
                  (add_le_add le_rfl (abs_sub_le _ _ _))
              _ ≤ |jump β α l w fx - jump β α l w fy| +
                  (|jump β α l w fy - jump β α l w (fun z => h_y y (rank l z))| +
                   (|jump β α l w (fun z => h_y y (rank l z)) - K_eff α (h_y y) (rank l w)| +
                    |K_eff α (h_y y) (rank l w) - K_eff α gx (rank l w)|)) :=
                  (add_le_add le_rfl (add_le_add le_rfl (abs_sub_le _ _ _)))
              _ = _ := by ring
          have h1 : |jump β α l w fx - jump β α l w fy| ≤ M0 ^ (n + 1) * δ := by
            have hm1 : Measurable fx := walkAct_meas (hβ l) hα (by norm_num) n _ _ _ ⟨1, fun z => hG.1 _⟩
            have hm2 : Measurable fy := walkAct_meas (hβ l) hα (by norm_num) n _ _ _ ⟨1, fun z => hG.1 _⟩
            have hb1 : ∃ M, ∀ z, |fx z| ≤ M := ⟨_, fun z => walkAct_bdd (hβ l) hα (by norm_num) n _ _ _ zero_le_one (fun w' => hG.1 _) z⟩
            have hb2 : ∃ M, ∀ z, |fy z| ≤ M := ⟨_, fun z => walkAct_bdd (hβ l) hα (by norm_num) n _ _ _ zero_le_one (fun w' => hG.1 _) z⟩
            rw [← jump_sub_of_bdd (hβ l) w fx fy hm1 hm2 hb1 hb2]
            have hdiff (z : Z l) : |fx z - fy z| ≤ M0 ^ n * δ := by
              have := walkAct_move (T := T) (hβ l) hα (by norm_num : (0 : ℝ) ≤ 2) n
                (fun i => t i.succ) (t 0)
                ⟨1, fun w' => hG.1 _⟩ ⟨1, fun w' => hG.1 _⟩ hδ.le (preF_dist hG hδ.le hy_close) z
              rwa [hM0_eq] at this
            have hj := jump_abs_le (hβ l) hα (by positivity) w (fun z => fx z - fy z) (hm1.sub hm2) hdiff
            calc |jump β α l w (fun z => fx z - fy z)|
                ≤ (2 : ℝ) ^ (α + 1) * (M0 ^ n * δ) * (1 + cntRatio β l w) := hj
              _ ≤ (2 : ℝ) ^ (α + 1) * (M0 ^ n * δ) * 3 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = M0 ^ (n + 1) * δ := by rw [pow_succ']; dsimp only [M0]; ring
          have h2 : |jump β α l w fy - jump β α l w (fun z => h_y y (rank l z))| ≤ jump β α l w (e_y y) := by
            have hm1 : Measurable fy := walkAct_meas (hβ l) hα (by norm_num) n _ _ _ ⟨1, fun z => hG.1 _⟩
            have hm2 : Measurable (fun z : Z l => h_y y (rank l z)) := by
              have : (fun z : Z l => h_y y (rank l z)) = fun z => h_y y (ranks l (perm l z)) :=
                funext fun z => by rw [rank_eq_ranks]
              rw [this]; exact permAnyMeas (fun π => h_y y (ranks l π))
            have hb1 : ∃ M, ∀ z, |fy z| ≤ M := ⟨_, fun z => walkAct_bdd (hβ l) hα (by norm_num) n _ _ _ zero_le_one (fun w' => hG.1 _) z⟩
            have hb2 : ∃ M, ∀ z, |h_y y (rank l z)| ≤ M := ⟨aRate α ^ n, fun z => by
              have := walkEff_bound α ht0T ht' zero_le_one (G := preF G y) (fun w' => hG.1 _) (rank_state l z)
              simpa [h_y] using this⟩
            rw [← jump_sub_of_bdd (hβ l) w fy (fun z => h_y y (rank l z)) hm1 hm2 hb1 hb2]
            exact jump_abs_le_jump_abs (hβ l) w (fun z => fy z - h_y y (rank l z))
              (show Measurable (fun z => fy z - h_y y (rank l z)) from hm1.sub hm2)
              ⟨B_e, fun z => by simpa [e_y, fy] using hb_ey y z⟩
          have h4 : |K_eff α (h_y y) (rank l w) - K_eff α gx (rank l w)| ≤ aRate α ^ (n + 1) * δ := by
            have hsub := K_eff_sub α (pow_nonneg ha_pos.le n) (pow_nonneg ha_pos.le n)
              (fun z hz => by
                have := walkEff_bound α ht0T ht' zero_le_one (G := preF G y) (fun w' => hG.1 _) hz
                simpa [h_y] using this)
              (fun z hz => by
                have := walkEff_bound α ht0T ht' zero_le_one (G := preF G (rank l w)) (fun w' => hG.1 _) hz
                simpa [gx] using this) (rank_state l w)
              (fun i => ⟨cut_int_of_lip (L_eff_nonneg α hT.le n)
                  (fun z₁ z₂ hz₁ hz₂ => walkEff_lip_d1 α ht0_nn ht0T ht' (preF_obs hG y) hz₁ hz₂) (rank_state l w) i,
                cut_int_of_lip (L_eff_nonneg α hT.le n)
                  (fun z₁ z₂ hz₁ hz₂ => walkEff_lip_d1 α ht0_nn ht0T ht' (preF_obs hG (rank l w)) hz₁ hz₂) (rank_state l w) i⟩)
            rw [← hsub]
            have hdiff (z : Y) (hz : RefreshPath.State z) : |h_y y z - gx z| ≤ aRate α ^ n * δ :=
              walkEff_move α ht0_nn ht0T ht' (preF_obs hG y) (preF_obs hG (rank l w)) hδ.le
                (fun w' => by rw [abs_sub_comm]; exact preF_dist hG hδ.le hy_close w') hz
            exact (K_eff_bound_aRate α (by positivity) hdiff (rank_state l w)).trans_eq (by rw [pow_succ']; ring)
          have hKeps_eq : M0 ^ (n + 1) * δ + aRate α ^ (n + 1) * δ = K_eps * δ := by dsimp only [K_eps]; ring
          calc |jump β α l w fx - K_eff α gx (rank l w)|
              ≤ |jump β α l w fx - jump β α l w fy| +
                |jump β α l w fy - jump β α l w (fun z => h_y y (rank l z))| +
                |jump β α l w (fun z => h_y y (rank l z)) - K_eff α (h_y y) (rank l w)| +
                |K_eff α (h_y y) (rank l w) - K_eff α gx (rank l w)| := htri
            _ ≤ M0 ^ (n + 1) * δ + jump β α l w (e_y y) +
                |jump β α l w (fun z => h_y y (rank l z)) - K_eff α (h_y y) (rank l w)| +
                aRate α ^ (n + 1) * δ := add_le_add (add_le_add (add_le_add h1 h2) le_rfl) h4
            _ = K_eps * δ + (jump β α l w (e_y y) +
                |jump β α l w (fun z => h_y y (rank l z)) - K_eff α (h_y y) (rank l w)|) := by
                rw [← hKeps_eq]; ring
        have hy_le_sum : jump β α l w (e_y y) +
            |jump β α l w (fun z => h_y y (rank l z)) - K_eff α (h_y y) (rank l w)| ≤
            ∑ y' ∈ A, (jump β α l w (e_y y') +
              |jump β α l w (fun z => h_y y' (rank l z)) - K_eff α (h_y y') (rank l w)|) :=
          Finset.single_le_sum
            (f := fun y' => jump β α l w (e_y y') +
              |jump β α l w (fun z => h_y y' (rank l z)) - K_eff α (h_y y') (rank l w)|)
            (fun y' _ => add_nonneg (by
              have hpos := jump_abs_le_jump_abs (α := α) (hβ l) w (e_y y') (hm_ey y') ⟨B_e, hb_ey y'⟩
              have heq : (fun z => |e_y y' z|) = e_y y' := funext fun z => abs_abs _
              rw [heq] at hpos; exact (abs_nonneg _).trans hpos) (abs_nonneg _)) hyA
        have hc_nn : 0 ≤ aRate α ^ (n + 1) * |cntRatio β l w - 1| := by positivity
        calc |(holdAct β α l u (t 0) w - holdEff α u (t 0) (rank l w)) * jump β α l w fx +
              holdEff α u (t 0) (rank l w) * (jump β α l w fx - K_eff α gx (rank l w))|
            ≤ |(holdAct β α l u (t 0) w - holdEff α u (t 0) (rank l w)) * jump β α l w fx| +
              |holdEff α u (t 0) (rank l w) * (jump β α l w fx - K_eff α gx (rank l w))| := abs_add_le _ _
          _ ≤ (t 0 - u) * M0 ^ (n + 1) * |rate β α l w - r_eff α (rank l w)| +
              (K_eps * δ + (jump β α l w (e_y y) +
                |jump β α l w (fun z => h_y y (rank l z)) - K_eff α (h_y y) (rank l w)|)) :=
              (add_le_add hA_bd hB_bd)
          _ ≤ (t 0 - u) * M0 ^ (n + 1) * |rate β α l w - r_eff α (rank l w)| +
              (K_eps * δ + ∑ y' ∈ A, (jump β α l w (e_y y') +
                |jump β α l w (fun z => h_y y' (rank l z)) - K_eff α (h_y y') (rank l w)|)) :=
              (add_le_add le_rfl (add_le_add le_rfl hy_le_sum))
          _ = K_eps * δ + (t 0 - u) * M0 ^ (n + 1) * |rate β α l w - r_eff α (rank l w)| +
              ∑ y' ∈ A, (jump β α l w (e_y y') +
                |jump β α l w (fun z => h_y y' (rank l z)) - K_eff α (h_y y') (rank l w)|) := by ring
          _ ≤ K_eps * δ + aRate α ^ (n + 1) * |cntRatio β l w - 1| +
              (t 0 - u) * M0 ^ (n + 1) * |rate β α l w - r_eff α (rank l w)| +
              ∑ y' ∈ A, (jump β α l w (e_y y') +
                |jump β α l w (fun z => h_y y' (rank l z)) - K_eff α (h_y y') (rank l w)|) :=
              (add_le_add (add_le_add (le_add_of_nonneg_right hc_nn) le_rfl) le_rfl)
      · have hgt : 2 < cntRatio β l w := lt_of_not_ge hcw
        have hc1 : 1 ≤ |cntRatio β l w - 1| := by rw [abs_of_pos (by linarith)]; linarith
        have hwe : |0 - holdEff α u (t 0) (rank l w) *
            K_eff α (walkEff α T n (fun i => t i.succ) (t 0) (preF G (rank l w))) (rank l w)| ≤
            aRate α ^ (n + 1) := by
          rw [zero_sub, abs_neg]
          have := walkEff_bound α huT ht zero_le_one (G := G) hG.1 (rank_state l w)
          simpa [walkEff] using this
        have h1 : aRate α ^ (n + 1) ≤ aRate α ^ (n + 1) * |cntRatio β l w - 1| :=
          le_mul_of_one_le_right (pow_nonneg ha_pos.le _) hc1
        have hk_nn : 0 ≤ K_eps * δ := by positivity
        calc |0 - holdEff α u (t 0) (rank l w) *
              K_eff α (walkEff α T n (fun i => t i.succ) (t 0) (preF G (rank l w))) (rank l w)|
            ≤ aRate α ^ (n + 1) := hwe
          _ ≤ aRate α ^ (n + 1) * |cntRatio β l w - 1| := h1
          _ ≤ K_eps * δ + aRate α ^ (n + 1) * |cntRatio β l w - 1| := le_add_of_nonneg_left hk_nn
          _ ≤ K_eps * δ + aRate α ^ (n + 1) * |cntRatio β l w - 1| +
              (t 0 - u) * M0 ^ (n + 1) * |rate β α l w - r_eff α (rank l w)| :=
              le_add_of_nonneg_right hrate_nn
          _ ≤ _ := le_add_of_nonneg_right hsum_nn
    -- Integrate hpt_main over eqLaw l (β l)
    have hi_lhs : Integrable (fun w : Z l =>
        |walkAct β α T 2 l (n + 1) t u G w - walkEff α T (n + 1) t u G (rank l w)|) (eqLaw l (β l)) := by
      refine intBdd _ (((walkAct_meas (hβ l) hα (by norm_num) (n + 1) t u G ⟨1, hG.1⟩).sub (by
        have : (fun w : Z l => walkEff α T (n + 1) t u G (rank l w)) =
            fun w => walkEff α T (n + 1) t u G (ranks l (perm l w)) := funext fun w => by rw [rank_eq_ranks]
        rw [this]; exact permAnyMeas (fun π => walkEff α T (n + 1) t u G (ranks l π)))).abs) (C := M0 ^ (n + 1) + aRate α ^ (n + 1)) fun w => by
        rw [abs_abs]
        have h1 := walkAct_bdd (T := T) (hβ l) hα (by norm_num : (0 : ℝ) ≤ 2) (n + 1) t u G zero_le_one hG.1 w
        have h2 := walkEff_bound α huT ht zero_le_one hG.1 (rank_state l w)
        rw [hM0_eq, mul_one] at h1; rw [mul_one] at h2
        exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hi_c : Integrable (fun w : Z l => |cntRatio β l w - 1|) (eqLaw l (β l)) :=
      ((cntRatio_int l (hβ l)).sub (integrable_const 1)).abs
    have hi_r : Integrable (fun w : Z l => |rate β α l w - r_eff α (rank l w)|) (eqLaw l (β l)) := by
      have hi1 : Integrable (rate β α l) (eqLaw l (β l)) := by
        rw [integrable_eqLaw_iff l (hβ l)]
        refine (((integrable_const (1 : ℝ)).add
          (lawLength_int (mark l (β l)) (rateIoc_pos l (hβ l)))).const_mul ((2 : ℝ) ^ (α + 1))).mono'
          (rate_meas β α l (hβ l)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (rate_nonneg (hβ l) w)]
        simpa [cntRatio, rateIoc_zero_eq_Dval] using rate_le_pow_cntRatio (hβ l) hα w
      have hi2 : Integrable (fun w : Z l => r_eff α (rank l w)) (eqLaw l (β l)) :=
        intBdd _ (by
          have : (fun w : Z l => r_eff α (rank l w)) = fun w => r_eff α (ranks l (perm l w)) :=
            funext fun w => by rw [rank_eq_ranks]
          rw [this]; exact permAnyMeas (fun π => r_eff α (ranks l π)))
          (C := aRate α) fun w => by
            rw [abs_of_pos (r_eff_bounds α (rank_state l w)).1]
            exact (r_eff_bounds α (rank_state l w)).2
      exact (hi1.sub hi2).abs
    have hi_j_ey (y : Y) : Integrable (fun w : Z l => jump β α l w (e_y y)) (eqLaw l (β l)) := by
      have hj_eq (w : Z l) : jump β α l w (e_y y) = JPlus (β l) α l w (e_y y) + JMinus (β l) α l w (e_y y) :=
        jump_eq_JPlus_add_JMinus β α l (hβ l) w (e_y y) (hm_ey y) ⟨B_e, hb_ey y⟩
      have hjm : Measurable (fun w : Z l => jump β α l w (e_y y)) := by
        have : (fun w : Z l => jump β α l w (e_y y)) =
            fun w => JPlus (β l) α l w (e_y y) + JMinus (β l) α l w (e_y y) := funext hj_eq
        rw [this]
        have h1 : Measurable (fun w : Z l => JPlus (β l) α l w (e_y y)) :=
          ((wPlus_meas α measurable_snd (consMeas.comp (measurable_fst.prodMk measurable_snd))).mul
            ((hm_ey y).comp (consMeas.comp (measurable_fst.prodMk measurable_snd)))).stronglyMeasurable.integral_prod_left'.measurable
        have h2 : Measurable (fun w : Z l => JMinus (β l) α l w (e_y y)) := by
          rw [listMeas]; intro m
          have he (v : Fin m → E l × ℝ) : JMinus (β l) α l (List.ofFn v) (e_y y) =
              (∑ i : Fin m, wMinus l α (List.ofFn v) ((List.ofFn v).eraseIdx i.val) *
                e_y y ((List.ofFn v).eraseIdx i.val)) / rateIoc l 0 (β l) := by
            unfold JMinus; congr 1; exact Fintype.sum_equiv (finCongr List.length_ofFn) _ _ (fun _ => rfl)
          simp_rw [he]
          exact (Finset.measurable_fun_sum _ fun i _ =>
            (wMinus_meas α ofFnMeas ((eraseMeas i.val).comp ofFnMeas)).mul
              ((hm_ey y).comp ((eraseMeas i.val).comp ofFnMeas))).div_const _
        exact h1.add h2
      rw [integrable_eqLaw_iff l (hβ l)]
      refine (((integrable_const (1 : ℝ)).add
        (lawLength_int (mark l (β l)) (rateIoc_pos l (hβ l)))).const_mul ((2 : ℝ) ^ (α + 1) * B_e)).mono'
        hjm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs]
      calc |jump β α l w (e_y y)| ≤ (2 : ℝ) ^ (α + 1) * B_e * (1 + cntRatio β l w) :=
            jump_abs_le (hβ l) hα hBe_nn w (e_y y) (hm_ey y) (hb_ey y)
        _ = (2 : ℝ) ^ (α + 1) * B_e * (1 + (w.length : ℝ) / rateIoc l 0 (β l)) := by
            rw [cntRatio, rateIoc_zero_eq_Dval]
    have hi_j_hy (y : Y) : Integrable (fun w : Z l =>
        |jump β α l w (fun z => h_y y (rank l z)) - K_eff α (h_y y) (rank l w)|) (eqLaw l (β l)) := by
      have hm_hy : Measurable (fun z : Z l => h_y y (rank l z)) := by
        have : (fun z : Z l => h_y y (rank l z)) = fun z => h_y y (ranks l (perm l z)) :=
          funext fun z => by rw [rank_eq_ranks]
        rw [this]; exact permAnyMeas (fun π => h_y y (ranks l π))
      have hb_hy (z : Z l) : |h_y y (rank l z)| ≤ aRate α ^ n := by
        have := walkEff_bound α ht0T ht' zero_le_one (G := preF G y) (fun w' => hG.1 _) (rank_state l z)
        simpa [h_y] using this
      have hj_eq (w : Z l) : jump β α l w (fun z => h_y y (rank l z)) =
          JPlus (β l) α l w (fun z => h_y y (rank l z)) + JMinus (β l) α l w (fun z => h_y y (rank l z)) :=
        jump_eq_JPlus_add_JMinus β α l (hβ l) w _ hm_hy ⟨_, hb_hy⟩
      have hjm : Measurable (fun w : Z l => jump β α l w (fun z => h_y y (rank l z))) := by
        have : (fun w : Z l => jump β α l w (fun z => h_y y (rank l z))) =
            fun w => JPlus (β l) α l w (fun z => h_y y (rank l z)) +
              JMinus (β l) α l w (fun z => h_y y (rank l z)) := funext hj_eq
        rw [this]
        have h1 : Measurable (fun w : Z l => JPlus (β l) α l w (fun z => h_y y (rank l z))) :=
          ((wPlus_meas α measurable_snd (consMeas.comp (measurable_fst.prodMk measurable_snd))).mul
            (hm_hy.comp (consMeas.comp (measurable_fst.prodMk measurable_snd)))).stronglyMeasurable.integral_prod_left'.measurable
        have h2 : Measurable (fun w : Z l => JMinus (β l) α l w (fun z => h_y y (rank l z))) := by
          rw [listMeas]; intro m
          have he (v : Fin m → E l × ℝ) : JMinus (β l) α l (List.ofFn v) (fun z => h_y y (rank l z)) =
              (∑ i : Fin m, wMinus l α (List.ofFn v) ((List.ofFn v).eraseIdx i.val) *
                h_y y (rank l ((List.ofFn v).eraseIdx i.val))) / rateIoc l 0 (β l) := by
            unfold JMinus; congr 1; exact Fintype.sum_equiv (finCongr List.length_ofFn) _ _ (fun _ => rfl)
          simp_rw [he]
          exact (Finset.measurable_fun_sum _ fun i _ =>
            (wMinus_meas α ofFnMeas ((eraseMeas i.val).comp ofFnMeas)).mul
              (hm_hy.comp ((eraseMeas i.val).comp ofFnMeas))).div_const _
        exact h1.add h2
      have hi_j : Integrable (fun w : Z l => jump β α l w (fun z => h_y y (rank l z))) (eqLaw l (β l)) := by
        rw [integrable_eqLaw_iff l (hβ l)]
        refine (((integrable_const (1 : ℝ)).add
          (lawLength_int (mark l (β l)) (rateIoc_pos l (hβ l)))).const_mul
            ((2 : ℝ) ^ (α + 1) * aRate α ^ n)).mono'
          hjm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
        rw [Real.norm_eq_abs]
        calc |jump β α l w (fun z => h_y y (rank l z))|
            ≤ (2 : ℝ) ^ (α + 1) * aRate α ^ n * (1 + cntRatio β l w) :=
              jump_abs_le (hβ l) hα (pow_nonneg ha_pos.le n) w _ hm_hy hb_hy
          _ = (2 : ℝ) ^ (α + 1) * aRate α ^ n * (1 + (w.length : ℝ) / rateIoc l 0 (β l)) := by
              rw [cntRatio, rateIoc_zero_eq_Dval]
      have hi_k : Integrable (fun w : Z l => K_eff α (h_y y) (rank l w)) (eqLaw l (β l)) :=
        intBdd _ (by
          have : (fun w : Z l => K_eff α (h_y y) (rank l w)) = fun w => K_eff α (h_y y) (ranks l (perm l w)) :=
            funext fun w => by rw [rank_eq_ranks]
          rw [this]; exact permAnyMeas (fun π => K_eff α (h_y y) (ranks l π))) (C := aRate α ^ (n + 1)) fun w =>
          (K_eff_bound_aRate α (pow_nonneg ha_pos.le n) (fun z hz => by
            have := walkEff_bound α ht0T ht' zero_le_one (G := preF G y) (fun w' => hG.1 _) hz
            simpa [h_y] using this) (rank_state l w)).trans_eq (by rw [pow_succ'])
      exact (hi_j.sub hi_k).abs
    have hi_j_both (y : Y) : Integrable (fun w : Z l => jump β α l w (e_y y) +
        |jump β α l w (fun z => h_y y (rank l z)) - K_eff α (h_y y) (rank l w)|) (eqLaw l (β l)) :=
      (hi_j_ey y).add (hi_j_hy y)
    have hi_sum : Integrable (fun w : Z l => ∑ y ∈ A, (jump β α l w (e_y y) +
        |jump β α l w (fun z => h_y y (rank l z)) - K_eff α (h_y y) (rank l w)|)) (eqLaw l (β l)) :=
      integrable_sum_fin A fun y _ => hi_j_both y
    have hi_12 : Integrable (fun w : Z l => K_eps * δ + aRate α ^ (n + 1) * |cntRatio β l w - 1|)
        (eqLaw l (β l)) := (integrable_const (K_eps * δ)).add (hi_c.const_mul (aRate α ^ (n + 1)))
    have hi_123 : Integrable (fun w : Z l => K_eps * δ + aRate α ^ (n + 1) * |cntRatio β l w - 1| +
        (t 0 - u) * M0 ^ (n + 1) * |rate β α l w - r_eff α (rank l w)|) (eqLaw l (β l)) :=
      hi_12.add (hi_r.const_mul ((t 0 - u) * M0 ^ (n + 1)))
    have hi_all : Integrable (fun w : Z l => K_eps * δ + aRate α ^ (n + 1) * |cntRatio β l w - 1| +
        (t 0 - u) * M0 ^ (n + 1) * |rate β α l w - r_eff α (rank l w)| +
        ∑ y ∈ A, (jump β α l w (e_y y) +
          |jump β α l w (fun z => h_y y (rank l z)) - K_eff α (h_y y) (rank l w)|)) (eqLaw l (β l)) :=
      hi_123.add hi_sum
    have hmono := integral_mono hi_lhs hi_all hpt_main
    rw [integral_add hi_123 hi_sum, integral_add hi_12 (hi_r.const_mul ((t 0 - u) * M0 ^ (n + 1))),
      integral_add (integrable_const (K_eps * δ)) (hi_c.const_mul (aRate α ^ (n + 1))),
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul, integral_const_mul,
      integral_sum_fin A fun y _ => hi_j_both y] at hmono
    have hsum_le : (∑ y ∈ A, ∫ w, (jump β α l w (e_y y) +
        |jump β α l w (fun z => h_y y (rank l z)) - K_eff α (h_y y) (rank l w)|) ∂eqLaw l (β l)) ≤
        ∑ y ∈ A, (M0 * (∫ w, e_y y w ∂eqLaw l (β l)) +
          M0 * B_e * (∫ w, |cntRatio β l w - 1| ∂eqLaw l (β l)) +
          ∫ w, |jump β α l w (fun z => h_y y (rank l z)) - K_eff α (h_y y) (rank l w)| ∂eqLaw l (β l)) := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [integral_add (hi_j_ey y) (hi_j_hy y)]
      exact add_le_add (hadj_y y) le_rfl
    have hrem_lt : remSeq l < ε / 2 := by
      have h := hL₀ l hl
      rw [Real.dist_eq, sub_zero] at h
      exact (le_abs_self _).trans_lt h
    have hKeps_δ : K_eps * δ = ε / 2 := by dsimp only [δ]; field_simp [hKeps_pos.ne']
    have hnn : 0 ≤ ∫ w, |walkAct β α T 2 l (n + 1) t u G w - walkEff α T (n + 1) t u G (rank l w)|
        ∂eqLaw l (β l) := integral_nonneg fun _ => abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    dsimp only [remSeq, e_y] at hrem_lt hsum_le
    linarith only [hmono, hsum_le, hrem_lt, hKeps_δ]

lemma pieceAct_tendsto_pieceEff {β : ℕ → ℝ} (hβ : ∀ l, 0 < β l) (hAr : Ar β) (hTV : TVDecoupling β)
    {α T : ℝ} (hα : 0 < α) (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F) (n : ℕ) :
    Tendsto (fun l => ∫ w, |pieceAct β α T F l n w - pieceEff α T F n (rank l w)|
      ∂eqLaw l (β l)) atTop (nhds 0) := by
  let M0 : ℝ := (2 : ℝ) ^ (α + 1) * 3
  have hM0_eq : (2 : ℝ) ^ (α + 1) * (1 + 2) = M0 := by dsimp only [M0]; ring
  have ha_pos := aRate_pos α
  -- Step 1: ∫_sector ∫_w |walkAct 2 - walkEff| → 0 by dominated convergence
  have hsec_lim : Tendsto (fun l => ∫ t in sector (n := n) 0 T,
      ∫ w, |walkAct β α T 2 l n t 0 (useF F t) w - walkEff α T n t 0 (useF F t) (rank l w)|
        ∂eqLaw l (β l)) atTop (nhds 0) := by
    have : IsFiniteMeasure (volume.restrict (sector (n := n) 0 T)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact sectorVol_lt_top 0 T⟩
    have hzero : (0 : ℝ) = ∫ _t in sector (n := n) 0 T, (0 : ℝ) := by simp
    conv_rhs => rw [hzero]
    refine tendsto_integral_of_dominated_convergence (f := fun _ : Fin n → ℝ => (0 : ℝ))
      (fun _ => M0 ^ n + aRate α ^ n)
      ?_ (integrable_const (μ := volume.restrict (sector (n := n) 0 T)) (M0 ^ n + aRate α ^ n)) ?_ ?_
    · intro l
      have : IsProbabilityMeasure _ := eqLaw_prob l (hβ l)
      have hm_act : Measurable (fun p : (Fin n → ℝ) × Z l =>
          walkAct β α T 2 l n p.1 0 (ufRead T F p.1) p.2) :=
        (walkAct_joint_meas_and_bdd (hβ l) hα (by norm_num) n).1 measurable_fst measurable_const
          (fun z => (ufRead_meas hT hF z).comp measurable_fst)
          ⟨1, fun p z => by
            unfold ufRead
            by_cases ht : p.1 ∈ sector (n := n) 0 T
            · rw [Set.indicator_of_mem ht]; exact hF.1 _
            · rw [Set.indicator_of_notMem ht, abs_zero]; exact zero_le_one⟩
          measurable_snd
      have hm_eff : Measurable (fun p : (Fin n → ℝ) × Z l =>
          (sector (n := n) 0 T).indicator (fun t => walkEff α T n t 0 (useF F t) (rank l p.2)) p.1) := by
        have hrew : (fun p : (Fin n → ℝ) × Z l =>
            (sector (n := n) 0 T).indicator (fun t => walkEff α T n t 0 (useF F t) (rank l p.2)) p.1) =
            fun p => ∑ σ : Equiv.Perm (X l), (if perm l p.2 = σ then (1 : ℝ) else 0) *
              (sector (n := n) 0 T).indicator (fun t => walkEff α T n t 0 (useF F t) (ranks l σ)) p.1 := by
          funext p
          rw [Finset.sum_eq_single (perm l p.2)]
          · simp [rank_eq_ranks]
          · intro σ _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hrew]
        refine Finset.measurable_fun_sum _ fun σ _ => ?_
        exact ((permAnyMeas (fun τ => if τ = σ then (1 : ℝ) else 0)).comp measurable_snd).mul
          ((measurable_indicator_of_continuousOn_open (sectorOpen 0 T)
            (walkEff_cont_sector α hT hF (ranks_state l σ))).comp measurable_fst)
      have hm_int : Measurable (fun t : Fin n → ℝ => ∫ w,
          |walkAct β α T 2 l n t 0 (ufRead T F t) w -
            (sector (n := n) 0 T).indicator (fun t => walkEff α T n t 0 (useF F t) (rank l w)) t|
          ∂eqLaw l (β l)) :=
        (hm_act.sub hm_eff).abs.stronglyMeasurable.integral_prod_right'.measurable
      refine hm_int.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem (sectorMeas 0 T)] with t ht
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      dsimp only
      rw [show ufRead T F t = useF F t from funext fun z => Set.indicator_of_mem ht _,
        Set.indicator_of_mem ht]
    · intro l
      have : IsProbabilityMeasure _ := eqLaw_prob l (hβ l)
      filter_upwards [ae_restrict_mem (sectorMeas 0 T)] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      have hm_w : Measurable (fun w : Z l =>
          |walkAct β α T 2 l n t 0 (useF F t) w - walkEff α T n t 0 (useF F t) (rank l w)|) :=
        ((walkAct_meas (hβ l) hα (by norm_num) n t 0 (useF F t) ⟨1, fun _ => hF.1 _⟩).sub (by
          have : (fun w : Z l => walkEff α T n t 0 (useF F t) (rank l w)) =
              fun w => walkEff α T n t 0 (useF F t) (ranks l (perm l w)) := funext fun w => by rw [rank_eq_ranks]
          rw [this]; exact permAnyMeas (fun π => walkEff α T n t 0 (useF F t) (ranks l π)))).abs
      have hbd (w : Z l) : |walkAct β α T 2 l n t 0 (useF F t) w - walkEff α T n t 0 (useF F t) (rank l w)| ≤
          M0 ^ n + aRate α ^ n := by
        have h1 := walkAct_bdd (T := T) (hβ l) hα (by norm_num : (0 : ℝ) ≤ 2) n t 0 (useF F t) zero_le_one (fun _ => hF.1 _) w
        have h2 := walkEff_bound α hT.le ht zero_le_one (G := useF F t) (fun _ => hF.1 _) (rank_state l w)
        rw [hM0_eq, mul_one] at h1; rw [mul_one] at h2
        exact (abs_sub _ _).trans (add_le_add h1 h2)
      have hmono := integral_mono (intBdd (eqLaw l (β l)) hm_w (fun w => by rw [abs_abs]; exact hbd w))
        (integrable_const (μ := eqLaw l (β l)) (M0 ^ n + aRate α ^ n)) hbd
      rwa [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hmono
    · filter_upwards [ae_restrict_mem (sectorMeas 0 T)] with t ht
      exact walkAct_tendsto_walkEff hβ hAr hTV hα hT n le_rfl hT.le ht (useF_obs hF t)
  -- Step 2: Combine with bad event ((w.length + n) / Dval β l > 2)
  have hD_lim := Ar_Dval_tendsto_atTop hβ hAr
  have hev_n : ∀ᶠ l in atTop, (n : ℝ) / Dval β l ≤ 1 / 2 := by
    have h := tendsto_const_nhds (x := (n : ℝ)) |>.div_atTop hD_lim
    filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with l hl
    exact hl.le
  let B_bad : ℝ := 1 + (T ^ n / (n.factorial : ℝ)) * M0 ^ n
  have hBbad_nn : 0 ≤ B_bad := by positivity
  have hcnt := cntRatio_L1_tendsto_zero hβ hAr hTV
  refine squeeze_zero' (Eventually.of_forall fun l => integral_nonneg fun _ => abs_nonneg _) ?_
    (by simpa using ((tendsto_const_nhds (x := 2 * B_bad)).mul hcnt).add hsec_lim)
  filter_upwards [hev_n] with l hnl
  have : IsProbabilityMeasure _ := eqLaw_prob l (hβ l)
  have : IsFiniteMeasure (volume.restrict (sector (n := n) 0 T)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact sectorVol_lt_top 0 T⟩
  let W2 (w : Z l) : ℝ := ∫ t in sector (n := n) 0 T, walkAct β α T 2 l n t 0 (useF F t) w
  have hm_act : Measurable (fun p : (Fin n → ℝ) × Z l =>
      walkAct β α T 2 l n p.1 0 (ufRead T F p.1) p.2) :=
    (walkAct_joint_meas_and_bdd (hβ l) hα (by norm_num) n).1 measurable_fst measurable_const
      (fun z => (ufRead_meas hT hF z).comp measurable_fst)
      ⟨1, fun p z => by
        unfold ufRead
        by_cases ht : p.1 ∈ sector (n := n) 0 T
        · rw [Set.indicator_of_mem ht]; exact hF.1 _
        · rw [Set.indicator_of_notMem ht, abs_zero]; exact zero_le_one⟩
      measurable_snd
  have hm_eff : Measurable (fun p : (Fin n → ℝ) × Z l =>
      (sector (n := n) 0 T).indicator (fun t => walkEff α T n t 0 (useF F t) (rank l p.2)) p.1) := by
    have hrew : (fun p : (Fin n → ℝ) × Z l =>
        (sector (n := n) 0 T).indicator (fun t => walkEff α T n t 0 (useF F t) (rank l p.2)) p.1) =
        fun p => ∑ σ : Equiv.Perm (X l), (if perm l p.2 = σ then (1 : ℝ) else 0) *
          (sector (n := n) 0 T).indicator (fun t => walkEff α T n t 0 (useF F t) (ranks l σ)) p.1 := by
      funext p
      rw [Finset.sum_eq_single (perm l p.2)]
      · simp [rank_eq_ranks]
      · intro σ _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrew]
    refine Finset.measurable_fun_sum _ fun σ _ => ?_
    exact ((permAnyMeas (fun τ => if τ = σ then (1 : ℝ) else 0)).comp measurable_snd).mul
      ((measurable_indicator_of_continuousOn_open (sectorOpen 0 T)
        (walkEff_cont_sector α hT hF (ranks_state l σ))).comp measurable_fst)
  have hprod_int : Integrable (fun p : (Fin n → ℝ) × Z l =>
      |walkAct β α T 2 l n p.1 0 (ufRead T F p.1) p.2 -
        (sector (n := n) 0 T).indicator (fun t => walkEff α T n t 0 (useF F t) (rank l p.2)) p.1|)
      ((volume.restrict (sector (n := n) 0 T)).prod (eqLaw l (β l))) := by
    refine intBdd _ (hm_act.sub hm_eff).abs (C := M0 ^ n + aRate α ^ n) fun p => ?_
    rw [abs_abs]
    have h1 : |walkAct β α T 2 l n p.1 0 (ufRead T F p.1) p.2| ≤ M0 ^ n := by
      have := walkAct_bdd (T := T) (hβ l) hα (by norm_num : (0 : ℝ) ≤ 2) n p.1 0 (ufRead T F p.1) zero_le_one
        (fun z => by
          unfold ufRead
          by_cases ht : p.1 ∈ sector (n := n) 0 T
          · rw [Set.indicator_of_mem ht]; exact hF.1 _
          · rw [Set.indicator_of_notMem ht, abs_zero]; exact zero_le_one) p.2
      rwa [hM0_eq, mul_one] at this
    have h2 : |(sector (n := n) 0 T).indicator (fun t => walkEff α T n t 0 (useF F t) (rank l p.2)) p.1| ≤
        aRate α ^ n := by
      by_cases ht : p.1 ∈ sector (n := n) 0 T
      · rw [Set.indicator_of_mem ht]
        have := walkEff_bound α hT.le ht zero_le_one (G := useF F p.1) (fun _ => hF.1 _) (rank_state l p.2)
        rwa [mul_one] at this
      · rw [Set.indicator_of_notMem ht, abs_zero]; positivity
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hW2_diff (w : Z l) : |W2 w - pieceEff α T F n (rank l w)| ≤
      ∫ t in sector (n := n) 0 T,
        |walkAct β α T 2 l n t 0 (useF F t) w - walkEff α T n t 0 (useF F t) (rank l w)| := by
    dsimp only [W2, pieceEff]
    have hi1 : IntegrableOn (fun t : Fin n → ℝ => walkAct β α T 2 l n t 0 (useF F t) w) (sector (n := n) 0 T) := by
      have heq : Set.EqOn (fun t => walkAct β α T 2 l n t 0 (useF F t) w)
          (fun t => walkAct β α T 2 l n t 0 (ufRead T F t) w) (sector (n := n) 0 T) := fun t ht => by
        dsimp only
        rw [show ufRead T F t = useF F t from funext fun z => Set.indicator_of_mem ht _]
      refine (IntegrableOn.of_bound (sectorVol_lt_top 0 T)
        (hm_act.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (M0 ^ n) ?_).congr_fun
        heq.symm (sectorMeas 0 T)
      rw [ae_restrict_iff' (sectorMeas 0 T)]
      exact ae_of_all _ fun t ht => (Real.norm_eq_abs _).le.trans (by
        dsimp only [Function.comp_apply, id_eq]
        rw [show ufRead T F t = useF F t from funext fun z => Set.indicator_of_mem ht _]
        simpa [hM0_eq] using walkAct_bdd (T := T) (hβ l) hα (by norm_num : (0 : ℝ) ≤ 2) n t 0 (useF F t) zero_le_one (fun _ => hF.1 _) w)
    have hi2 : IntegrableOn (fun t : Fin n → ℝ => walkEff α T n t 0 (useF F t) (rank l w)) (sector (n := n) 0 T) := by
      refine IntegrableOn.of_bound (sectorVol_lt_top 0 T)
        ((walkEff_cont_sector α hT hF (rank_state l w)).aestronglyMeasurable (sectorMeas 0 T)) (aRate α ^ n) ?_
      rw [ae_restrict_iff' (sectorMeas 0 T)]
      exact ae_of_all _ fun t ht => (Real.norm_eq_abs _).le.trans (by
        have := walkEff_bound α hT.le ht zero_le_one (G := useF F t) (fun _ => hF.1 _) (rank_state l w)
        rwa [mul_one] at this)
    rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans_eq (by simp only [Real.norm_eq_abs])
  have hbad_diff (w : Z l) : |pieceAct β α T F l n w - W2 w| ≤ 2 * B_bad * |cntRatio β l w - 1| := by
    by_cases hgood : ((w.length : ℝ) + n) / Dval β l ≤ 2
    · rw [pieceAct_eq_integral_walkAct (hβ l) hα hT hF n w hgood, sub_self, abs_zero]
      positivity
    · have hgt : 2 < ((w.length : ℝ) + n) / Dval β l := lt_of_not_ge hgood
      rw [add_div] at hgt
      have hc_gt : 3 / 2 < cntRatio β l w := by unfold cntRatio; linarith
      have hc1 : 1 ≤ 2 * |cntRatio β l w - 1| := by rw [abs_of_pos (by linarith)]; linarith
      have hW2_bd : |W2 w| ≤ (T ^ n / (n.factorial : ℝ)) * M0 ^ n := by
        dsimp only [W2]; rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hi1 : IntegrableOn (fun t : Fin n → ℝ => walkAct β α T 2 l n t 0 (useF F t) w) (sector (n := n) 0 T) := by
          have heq : Set.EqOn (fun t => walkAct β α T 2 l n t 0 (useF F t) w)
              (fun t => walkAct β α T 2 l n t 0 (ufRead T F t) w) (sector (n := n) 0 T) := fun t ht => by
            dsimp only
            rw [show ufRead T F t = useF F t from funext fun z => Set.indicator_of_mem ht _]
          refine (IntegrableOn.of_bound (sectorVol_lt_top 0 T)
            (hm_act.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (M0 ^ n) ?_).congr_fun
            heq.symm (sectorMeas 0 T)
          rw [ae_restrict_iff' (sectorMeas 0 T)]
          exact ae_of_all _ fun t ht => (Real.norm_eq_abs _).le.trans (by
            dsimp only [Function.comp_apply, id_eq]
            rw [show ufRead T F t = useF F t from funext fun z => Set.indicator_of_mem ht _]
            simpa [hM0_eq] using walkAct_bdd (T := T) (hβ l) hα (by norm_num : (0 : ℝ) ≤ 2) n t 0 (useF F t) zero_le_one (fun _ => hF.1 _) w)
        have hle := setIntegral_mono_on hi1.norm
          (integrableOn_const (C := M0 ^ n) (hs := (sectorVol_lt_top 0 T).ne)) (sectorMeas 0 T)
          (fun t _ => (Real.norm_eq_abs _).le.trans (by
            simpa [hM0_eq] using walkAct_bdd (T := T) (hβ l) hα (by norm_num : (0 : ℝ) ≤ 2) n t 0 (useF F t) zero_le_one (fun _ => hF.1 _) w))
        rwa [setIntegral_const, smul_eq_mul, Measure.real, sector_vol_eq n hT] at hle
      have h12 : |pieceAct β α T F l n w - W2 w| ≤ B_bad :=
        (abs_sub _ _).trans (add_le_add (pieceAct_bdd (hβ l) hα hT hF.1 n w) hW2_bd)
      nlinarith
  have hpt (w : Z l) : |pieceAct β α T F l n w - pieceEff α T F n (rank l w)| ≤
      2 * B_bad * |cntRatio β l w - 1| +
      ∫ t in sector (n := n) 0 T,
        |walkAct β α T 2 l n t 0 (ufRead T F t) w -
          (sector (n := n) 0 T).indicator (fun t => walkEff α T n t 0 (useF F t) (rank l w)) t| := by
    have hcongr : (∫ t in sector (n := n) 0 T,
        |walkAct β α T 2 l n t 0 (useF F t) w - walkEff α T n t 0 (useF F t) (rank l w)|) =
        ∫ t in sector (n := n) 0 T,
        |walkAct β α T 2 l n t 0 (ufRead T F t) w -
          (sector (n := n) 0 T).indicator (fun t => walkEff α T n t 0 (useF F t) (rank l w)) t| :=
      setIntegral_congr_fun (sectorMeas 0 T) fun t ht => by
        rw [show ufRead T F t = useF F t from funext fun z => Set.indicator_of_mem ht _,
          Set.indicator_of_mem ht]
    rw [← hcongr]
    exact (abs_sub_le (pieceAct β α T F l n w) (W2 w) (pieceEff α T F n (rank l w))).trans
      (add_le_add (hbad_diff w) (hW2_diff w))
  have hi_L : Integrable (fun w : Z l => |pieceAct β α T F l n w - pieceEff α T F n (rank l w)|)
      (eqLaw l (β l)) :=
    intBdd _ (((pieceAct_meas (hβ l) hα hT hF n).sub (by
      have : (fun w : Z l => pieceEff α T F n (rank l w)) = fun w => pieceEff α T F n (ranks l (perm l w)) :=
        funext fun w => by rw [rank_eq_ranks]
      rw [this]; exact permAnyMeas (fun π => pieceEff α T F n (ranks l π)))).abs) (C := 1 + (aRate α * T) ^ n / (n.factorial : ℝ)) fun w => by
      rw [abs_abs]
      exact (abs_sub _ _).trans (add_le_add (pieceAct_bdd (hβ l) hα hT hF.1 n w)
        (pieceEff_bound α hT hF n (rank_state l w)))
  have hi_c : Integrable (fun w : Z l => |cntRatio β l w - 1|) (eqLaw l (β l)) :=
    ((cntRatio_int l (hβ l)).sub (integrable_const 1)).abs
  have hi_R2 : Integrable (fun w : Z l => ∫ t in sector (n := n) 0 T,
      |walkAct β α T 2 l n t 0 (ufRead T F t) w -
        (sector (n := n) 0 T).indicator (fun t => walkEff α T n t 0 (useF F t) (rank l w)) t|)
      (eqLaw l (β l)) := hprod_int.integral_prod_right
  have hi_rhs : Integrable (fun w : Z l => 2 * B_bad * |cntRatio β l w - 1| +
      ∫ t in sector (n := n) 0 T,
        |walkAct β α T 2 l n t 0 (ufRead T F t) w -
          (sector (n := n) 0 T).indicator (fun t => walkEff α T n t 0 (useF F t) (rank l w)) t|)
      (eqLaw l (β l)) := (hi_c.const_mul (2 * B_bad)).add hi_R2
  have hmono := integral_mono hi_L hi_rhs hpt
  have hsw := (integral_integral_swap (μ := volume.restrict (sector (n := n) 0 T)) (ν := eqLaw l (β l))
    (f := fun t w => |walkAct β α T 2 l n t 0 (ufRead T F t) w -
      (sector (n := n) 0 T).indicator (fun t => walkEff α T n t 0 (useF F t) (rank l w)) t|) hprod_int).symm
  rw [integral_add (hi_c.const_mul (2 * B_bad)) hi_R2, integral_const_mul, hsw] at hmono
  have hswap_congr : (∫ t in sector (n := n) 0 T, ∫ w,
      |walkAct β α T 2 l n t 0 (ufRead T F t) w -
        (sector (n := n) 0 T).indicator (fun t => walkEff α T n t 0 (useF F t) (rank l w)) t|
      ∂eqLaw l (β l)) =
      ∫ t in sector (n := n) 0 T, ∫ w,
        |walkAct β α T 2 l n t 0 (useF F t) w - walkEff α T n t 0 (useF F t) (rank l w)|
      ∂eqLaw l (β l) :=
    setIntegral_congr_fun (sectorMeas 0 T) fun t ht =>
      integral_congr_ae (ae_of_all _ fun w => by
        dsimp only
        rw [show ufRead T F t = useF F t from funext fun z => Set.indicator_of_mem ht _,
          Set.indicator_of_mem ht])
  rwa [hswap_congr] at hmono

theorem act_tendsto_ideal_L1 {β : ℕ → ℝ} (hβ : ∀ l, 0 < β l) (hAr : Ar β) (hTV : TVDecoupling β)
    {α T : ℝ} (hα : 0 < α) (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F) :
    Tendsto (fun l => ∫ w, |act β α T F l w - ideal α T F (rank l w)| ∂eqLaw l (β l))
      atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_lim : Tendsto (fun N : ℕ => 2 * ((aRate α * T) ^ N / (N.factorial : ℝ)))
      atTop (nhds 0) := by
    have h0 := (Real.summable_pow_div_factorial (aRate α * T)).tendsto_atTop_zero
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul h0
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (half_pos hε)
  have htail_lt : 2 * ((aRate α * T) ^ N / (N.factorial : ℝ)) < ε / 2 := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hsum_lim : Tendsto (fun l =>
      (∑ n ∈ Finset.range N, ∫ w, |pieceAct β α T (fun _ => 1) l n w -
          pieceEff α T (fun _ => 1) n (rank l w)| ∂eqLaw l (β l)) +
      (∑ n ∈ Finset.range N, ∫ w, |pieceAct β α T F l n w -
          pieceEff α T F n (rank l w)| ∂eqLaw l (β l))) atTop (nhds 0) := by
    have h1 := tendsto_sum_fin (Finset.range N) fun n _ =>
      pieceAct_tendsto_pieceEff hβ hAr hTV hα hT (JL_one T) n
    have h2 := tendsto_sum_fin (Finset.range N) fun n _ =>
      pieceAct_tendsto_pieceEff hβ hAr hTV hα hT hF n
    simpa using h1.add h2
  obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp hsum_lim) (ε / 2) (half_pos hε)
  refine ⟨L₀, fun l hl => ?_⟩
  have : IsProbabilityMeasure _ := eqLaw_prob l (hβ l)
  have hpt (w : Z l) : |act β α T F l w - ideal α T F (rank l w)| ≤
      2 * ((aRate α * T) ^ N / (N.factorial : ℝ)) +
      (∑ n ∈ Finset.range N, |pieceAct β α T (fun _ => 1) l n w -
          pieceEff α T (fun _ => 1) n (rank l w)|) +
      (∑ n ∈ Finset.range N, |pieceAct β α T F l n w - pieceEff α T F n (rank l w)|) := by
    have h1 := act_rest (hβ l) hα hT hF.1 N w
    have h2 := ideal_sub_trunc_pieceEff_le α hT hF N (rank_state l w)
    have h3 := ideal_sub_trunc_pieceEff_le α hT (JL_one T) N (rank_state l w)
    rw [ideal_one α hT (rank_state l w)] at h3
    have h3' : 1 - ∑ n ∈ Finset.range N, pieceEff α T (fun _ => 1) n (rank l w) ≤
        (aRate α * T) ^ N / (N.factorial : ℝ) := (abs_le.mp h3).2
    have hdiff_F : |∑ n ∈ Finset.range N, pieceAct β α T F l n w -
        ∑ n ∈ Finset.range N, pieceEff α T F n (rank l w)| ≤
        ∑ n ∈ Finset.range N, |pieceAct β α T F l n w - pieceEff α T F n (rank l w)| := by
      rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
    have hdiff_1 : (∑ n ∈ Finset.range N, pieceEff α T (fun _ => 1) n (rank l w)) -
        (∑ n ∈ Finset.range N, pieceAct β α T (fun _ => 1) l n w) ≤
        ∑ n ∈ Finset.range N, |pieceAct β α T (fun _ => 1) l n w -
          pieceEff α T (fun _ => 1) n (rank l w)| := by
      rw [← Finset.sum_sub_distrib]
      refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
      refine Finset.sum_congr rfl fun n _ => abs_sub_comm _ _
    have htri := abs_sub_le (act β α T F l w) (∑ n ∈ Finset.range N, pieceAct β α T F l n w)
      (ideal α T F (rank l w))
    have htri2 := abs_sub_le (∑ n ∈ Finset.range N, pieceAct β α T F l n w)
      (∑ n ∈ Finset.range N, pieceEff α T F n (rank l w)) (ideal α T F (rank l w))
    rw [abs_sub_comm (∑ n ∈ Finset.range N, pieceEff α T F n (rank l w))] at htri2
    linarith
  have hi_L : Integrable (fun w : Z l => |act β α T F l w - ideal α T F (rank l w)|) (eqLaw l (β l)) :=
    intBdd _ (((act_meas (hβ l) hα hT hF).sub (by
      have : (fun w : Z l => ideal α T F (rank l w)) = fun w => ideal α T F (ranks l (perm l w)) :=
        funext fun w => by rw [rank_eq_ranks]
      rw [this]; exact permAnyMeas (fun π => ideal α T F (ranks l π)))).abs) (C := 2) fun w => by
      rw [abs_abs]
      exact (abs_sub _ _).trans (by linarith [act_bdd (hβ l) hα hT hF.1 w, ideal_bound α hT hF (rank_state l w)])
  have hi_1 (n : ℕ) : Integrable (fun w : Z l =>
      |pieceAct β α T (fun _ => 1) l n w - pieceEff α T (fun _ => 1) n (rank l w)|) (eqLaw l (β l)) :=
    intBdd _ (((pieceAct_meas (hβ l) hα hT (JL_one T) n).sub (by
      have : (fun w : Z l => pieceEff α T (fun _ => 1) n (rank l w)) =
          fun w => pieceEff α T (fun _ => 1) n (ranks l (perm l w)) := funext fun w => by rw [rank_eq_ranks]
      rw [this]; exact permAnyMeas (fun π => pieceEff α T (fun _ => 1) n (ranks l π)))).abs) (C := 1 + (aRate α * T) ^ n / (n.factorial : ℝ)) fun w => by
      rw [abs_abs]
      exact (abs_sub _ _).trans (add_le_add (pieceAct_bdd (hβ l) hα hT (fun _ => by simp) n w)
        (pieceEff_bound α hT (JL_one T) n (rank_state l w)))
  have hi_F (n : ℕ) : Integrable (fun w : Z l =>
      |pieceAct β α T F l n w - pieceEff α T F n (rank l w)|) (eqLaw l (β l)) :=
    intBdd _ (((pieceAct_meas (hβ l) hα hT hF n).sub (by
      have : (fun w : Z l => pieceEff α T F n (rank l w)) =
          fun w => pieceEff α T F n (ranks l (perm l w)) := funext fun w => by rw [rank_eq_ranks]
      rw [this]; exact permAnyMeas (fun π => pieceEff α T F n (ranks l π)))).abs) (C := 1 + (aRate α * T) ^ n / (n.factorial : ℝ)) fun w => by
      rw [abs_abs]
      exact (abs_sub _ _).trans (add_le_add (pieceAct_bdd (hβ l) hα hT hF.1 n w)
        (pieceEff_bound α hT hF n (rank_state l w)))
  have hi_s1 : Integrable (fun w : Z l => ∑ n ∈ Finset.range N,
      |pieceAct β α T (fun _ => 1) l n w - pieceEff α T (fun _ => 1) n (rank l w)|) (eqLaw l (β l)) :=
    integrable_sum_fin (Finset.range N) fun n _ => hi_1 n
  have hi_sF : Integrable (fun w : Z l => ∑ n ∈ Finset.range N,
      |pieceAct β α T F l n w - pieceEff α T F n (rank l w)|) (eqLaw l (β l)) :=
    integrable_sum_fin (Finset.range N) fun n _ => hi_F n
  have hi_12 : Integrable (fun w : Z l => 2 * ((aRate α * T) ^ N / (N.factorial : ℝ)) +
      ∑ n ∈ Finset.range N, |pieceAct β α T (fun _ => 1) l n w -
        pieceEff α T (fun _ => 1) n (rank l w)|) (eqLaw l (β l)) :=
    (integrable_const _).add hi_s1
  have hi_all : Integrable (fun w : Z l => 2 * ((aRate α * T) ^ N / (N.factorial : ℝ)) +
      (∑ n ∈ Finset.range N, |pieceAct β α T (fun _ => 1) l n w -
        pieceEff α T (fun _ => 1) n (rank l w)|) +
      (∑ n ∈ Finset.range N, |pieceAct β α T F l n w - pieceEff α T F n (rank l w)|)) (eqLaw l (β l)) :=
    hi_12.add hi_sF
  have hmono := integral_mono hi_L hi_all hpt
  rw [integral_add hi_12 hi_sF, integral_add (integrable_const _) hi_s1,
    integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
    integral_sum_fin (Finset.range N) fun n _ => hi_1 n,
    integral_sum_fin (Finset.range N) fun n _ => hi_F n] at hmono
  have hsum_lt : (∑ n ∈ Finset.range N, ∫ w, |pieceAct β α T (fun _ => 1) l n w -
        pieceEff α T (fun _ => 1) n (rank l w)| ∂eqLaw l (β l)) +
      (∑ n ∈ Finset.range N, ∫ w, |pieceAct β α T F l n w -
        pieceEff α T F n (rank l w)| ∂eqLaw l (β l)) < ε / 2 := by
    have h := hL₀ l hl
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hnn : 0 ≤ ∫ w, |act β α T F l w - ideal α T F (rank l w)| ∂eqLaw l (β l) :=
    integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end FerroBridge
