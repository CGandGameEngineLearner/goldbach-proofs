import Mathlib
import Conjectures.Bsd.ClosureUpperWaveBV1

/-! Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
HeckeWeil E1 files Zeros, LogBound and Hadamard, adapted to the platform Root and Entire. -/

noncomputable section

open Set Filter Topology
open scoped Classical

namespace Conjectures.Bsd.UwbHadamardAux

open Complex Metric
open Conjectures.Bsd.HwCoreMega.E1

lemma logDeriv_dist {f : ℂ → ℂ} {a z : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hd : DifferentiableOn ℂ f (ball a (4 * R))) (hn : ∀ w ∈ ball a (4 * R), f w ≠ 0)
    (hb : ∀ w ∈ ball a (4 * R), ‖f w‖ ≤ ‖f a‖ * Real.exp M)
    (hz : dist z a < R) :
    dist (logDeriv f z) (logDeriv f a) ≤ (8 * M / R ^ 2) * dist z a := by
  have h4 : 0 < 4 * R := by positivity
  have ha := mem_ball_self (x := a) h4
  have hD : DifferentiableOn ℂ (logDeriv f) (ball a (4 * R)) :=
    (hd.deriv isOpen_ball).div hd hn
  obtain ⟨F, hF⟩ := hD.isExactOn_ball
  have hv (w) (hw : w ∈ ball a (4 * R)) :
      HasDerivAt (fun x => f x * exp (-F x)) 0 w := by
    convert! (hd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.mul
      ((hF w hw).neg.cexp) using 1
    rw [logDeriv_apply]; field_simp [hn w hw]; ring
  have hc (w) (hw : w ∈ ball a (4 * R)) :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a (4 * R)).isPreconnected
      (fun w hw => (hv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hv w hw).deriv) ha hw
  have hre (w) (hw : w ∈ ball a (4 * R)) : (F w - F a).re ≤ M := by
    have h := (congrArg norm (hc w hw)).le
    simp only [norm_mul, norm_exp, neg_re] at h
    have h' := h.trans (mul_le_mul_of_nonneg_right (hb w hw) (Real.exp_pos _).le)
    rw [mul_assoc, ← Real.exp_add, mul_le_mul_iff_right₀ (norm_pos_iff.mpr (hn a ha)),
      Real.exp_le_exp] at h'
    rw [sub_re]; linarith
  have hf : DifferentiableOn ℂ F (ball a (4 * R)) :=
    fun w hw => (hF w hw).differentiableAt.differentiableWithinAt
  have half (w) (hw : w ∈ ball a (2 * R)) : dist (F w) (F a) ≤ 2 * M := by
    have hmap : MapsTo (fun y => y + a) (ball (0 : ℂ) (4 * R)) (ball a (4 * R)) := by
      intro y hy; simpa [mem_ball, dist_eq_norm] using hy
    have hwd : ‖w - a‖ < 2 * R := by simpa [mem_ball, dist_eq_norm] using hw
    have h := borelCaratheodory_zero hM
      ((hf.comp (by fun_prop) hmap).sub_const (F a))
      (fun y hy => hre _ (hmap hy)) h4
      (mem_ball_zero_iff.mpr (show ‖w - a‖ < 4 * R by linarith)) (by simp)
    simp only [Function.comp_apply, sub_add_cancel] at h
    rw [dist_eq_norm]
    apply h.trans
    rw [div_le_iff₀ (by linarith)]
    gcongr; linarith
  have sub : ball a R ⊆ ball a (4 * R) := ball_subset_ball (by linarith)
  have first (w) (hw : w ∈ ball a R) : ‖logDeriv f w‖ ≤ 4 * M / R := by
    have hs : ball w R ⊆ ball a (2 * R) := by
      intro y hy; rw [mem_ball] at hy hw ⊢; linarith [dist_triangle y w a]
    rw [← (hF w (sub hw)).deriv]
    refine norm_deriv_le_div_of_mapsTo_ball (hf.mono (hs.trans
      (ball_subset_ball (by linarith)))) ?_ hR
    intro y hy
    rw [mem_closedBall]
    linarith [dist_triangle_right (F y) (F w) (F a), half y (hs hy),
      half w (hs (mem_ball_self hR))]
  rw [show 8 * M / R ^ 2 = (4 * M / R + 4 * M / R) / R by ring]
  refine dist_le_div_mul_dist_of_mapsTo_ball (hD.mono sub) ?_ hz
  intro w hw
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sub_le ..).trans (add_le_add (first w hw) (first a (mem_ball_self hR)))

variable {f : ℂ → ℂ}

lemma root_zero (r : Root f) : f r.val = 0 :=
  apply_eq_zero_of_analyticOrderNatAt_ne_zero (Nat.ne_zero_of_lt r.idx.isLt)

variable (f) in
def atVal (z : ℂ) : Finset (Root f) :=
  Finset.univ.map ⟨fun i : Fin (analyticOrderNatAt f z) => ⟨z, i⟩, by intro i j h; cases h; rfl⟩

variable (f) in
lemma card_atVal (z) : (atVal f z).card = analyticOrderNatAt f z := by simp [atVal]

@[simp] lemma mem_atVal {r : Root f} {z} : r ∈ atVal f z ↔ r.val = z := by
  rw [atVal, Finset.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩; rfl
  · rintro rfl; exact ⟨r.idx, Finset.mem_univ _, rfl⟩

lemma ana (hf : Entire f) : AnalyticOnNhd ℂ f univ :=
  hf.diff.differentiableOn.analyticOnNhd isOpen_univ

lemma finite_ord (hf : Entire f) (z) : analyticOrderAt f z ≠ ⊤ := by
  rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z (fun _ => ana hf _ trivial)]
  obtain ⟨x, hx⟩ := hf.ne
  rintro e; rw [e] at hx; exact hx rfl

lemma pos_iff (hf : Entire f) (z) : 0 < analyticOrderNatAt f z ↔ f z = 0 := by
  rw [Nat.pos_iff_ne_zero, ← Nat.cast_ne_zero (R := ℕ∞),
    Nat.cast_analyticOrderNatAt (finite_ord hf _)]
  exact (ana hf z trivial).analyticOrderAt_ne_zero

lemma finite (hf : Entire f) {s} (hs : IsCompact s) : {r : Root f | r.val ∈ s}.Finite := by
  obtain ⟨x, hx⟩ := hf.ne
  have h := hs.finite_sdiff_of_mem_codiscreteWithin (codiscreteWithin_mono (subset_univ _)
    ((ana hf).preimage_zero_mem_codiscreteWithin hx trivial isConnected_univ))
  apply (h.preimage' (f := Root.val) ?_).subset
  · exact fun r hr => ⟨hr, not_not_intro (root_zero r)⟩
  · intro z _
    convert (atVal f z).finite_toSet using 1
    ext; simp

lemma split (hf : Entire f) {a} (ha : f a = 0) : ∃ g, Entire g ∧ (∀ z, f z = (z - a) * g z) ∧
    ∀ z, analyticOrderNatAt f z = (if a = z then 1 else 0) + analyticOrderNatAt g z := by
  have eq (z) : f z = (z - a) * dslope f a z := by
    simpa [ha] using (sub_smul_dslope f a z).symm
  have hg : Entire (dslope f a) := by
    constructor
    · rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]
      exact hf.diff.differentiableOn
    · obtain ⟨x, hx⟩ := hf.ne
      rw [eq] at hx
      exact ⟨x, right_ne_zero_of_mul hx⟩
  refine ⟨_, hg, eq, fun z => ?_⟩
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add,
    Nat.cast_analyticOrderNatAt (finite_ord hf z),
    Nat.cast_analyticOrderNatAt (finite_ord hg z)]
  have h : analyticOrderAt f z = analyticOrderAt (fun w => w - a) z +
      analyticOrderAt (dslope f a) z := by
    rw [← analyticOrderAt_mul (by fun_prop) (ana hg z trivial)]
    congr 1
    exact funext eq
  rw [h]
  congr 1
  split
  · subst z
    simp
  · next hn =>
    rw [Nat.cast_zero]
    exact analyticOrderAt_eq_zero.mpr (Or.inr (sub_ne_zero.mpr (Ne.symm hn)))

lemma factor (hf : Entire f) (s : Finset (Root f)) : ∃ g, Entire g ∧
    (∀ z, f z = (∏ r ∈ s, (z - r.val)) * g z) ∧
    ∀ z, analyticOrderNatAt g z = (atVal f z \ s).card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, hf, by simp, by simp [card_atVal]⟩
  | @insert r s hr ih =>
    obtain ⟨g, hg, eq, n⟩ := ih
    obtain ⟨k, hk, eq', n'⟩ := split hg (a := r.val) (by
      rw [← pos_iff hg, n]
      exact Finset.card_pos.mpr ⟨r, by simp [hr]⟩)
    refine ⟨_, hk, fun z => ?_, fun z => ?_⟩
    · rw [eq, eq', Finset.prod_insert hr]
      ring
    · have t : atVal f z \ insert r s = (atVal f z \ s).erase r := by
        ext; simp; tauto
      rw [t, Finset.card_erase_eq_ite]
      simp [hr, ← n, n']
      split <;> omega

def disk (hf : Entire f) (a : ℂ) (r : ℝ) : Finset (Root f) :=
  (finite hf (isCompact_closedBall a r)).toFinset

lemma mem_disk (hf : Entire f) {a R r} : r ∈ disk hf a R ↔ dist r.val a ≤ R := by
  simp [disk, mem_closedBall]

lemma tendsto_disk (hf : Entire f) (a) : Tendsto (disk hf a) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  have e (r : Root f) (_ : r ∈ s) : ∀ᶠ R in atTop, r ∈ disk hf a R := by
    simp only [mem_disk]
    apply eventually_ge_atTop
  exact (s.eventually_all.2 e)

lemma factor_disk (hf : Entire f) (a : ℂ) (R : ℝ) : ∃ g, Entire g ∧
    (∀ z, f z = (∏ r ∈ disk hf a R, (z - r.val)) * g z) ∧
    ∀ z ∈ ball a R, g z ≠ 0 := by
  obtain ⟨g, hg, eq, n⟩ := factor hf (disk hf a R)
  refine ⟨_, hg, eq, fun z hz => ?_⟩
  rw [Ne, ← pos_iff hg, n, Finset.card_pos]
  rintro ⟨r, hr⟩
  rw [Finset.mem_sdiff, mem_atVal, mem_disk] at hr
  exact hr.2 (hr.1 ▸ (mem_ball.mp hz).le)

lemma small_disk (h : SmallGrowth f) {a} (ha : f a ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, ∀ z ∈ sphere a (8 * R), ‖f z‖ ≤ ‖f a‖ * Real.exp (δ * R ^ 2) := by
  obtain ⟨C, hC⟩ := h (δ / 162) (by positivity)
  have ha' : 0 < ‖f a‖ := norm_pos_iff.mpr ha
  filter_upwards [eventually_ge_atTop ‖a‖, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2 * (C - Real.log ‖f a‖) / δ)] with R hr h1 hc z hz
  rw [mem_sphere] at hz
  have hu : ‖z‖ ≤ 9 * R := by
    have := dist_triangle z a 0; rw [hz, dist_zero_right, dist_zero_right] at this; linarith
  apply (hC z).trans
  rw [← Real.exp_log ha', ← Real.exp_add, Real.exp_le_exp]
  have : ‖z‖ ^ 2 ≤ (9 * R) ^ 2 := by gcongr
  rw [div_le_iff₀ hδ] at hc
  nlinarith [show δ * R ≤ δ * R ^ 2 by gcongr; nlinarith]

lemma approx (hf : Entire f) (hs : SmallGrowth f) {a b : ℂ} (ha : f a ≠ 0) (hb : f b ≠ 0) :
    Tendsto (fun R : ℝ =>
      ∑ r ∈ disk hf a (4 * R), ((a - r.val)⁻¹ - (b - r.val)⁻¹))
    atTop (𝓝 (logDeriv f a - logDeriv f b)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := ε / (8 * (dist b a + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [small_disk hs ha hδ, eventually_gt_atTop (dist b a)] with R hh hz
  have hR : 0 < R := dist_nonneg.trans_lt hz
  obtain ⟨g, hg, eq, hn⟩ := factor_disk hf a (4 * R)
  let s := disk hf a (4 * R)
  let P := fun z => ∏ r ∈ s, (z - r.val)
  change ∀ z, f z = P z * g z at eq
  have hp : 0 < ‖P a‖ := by
    rw [eq] at ha
    exact norm_pos_iff.mpr (left_ne_zero_of_mul ha)
  have hg' (w) (hw : w ∈ ball a (4 * R)) : ‖g w‖ ≤ ‖g a‖ * Real.exp (δ * R ^ 2) := by
    refine norm_le_of_forall_mem_frontier_norm_le (U := ball a (8 * R)) isBounded_ball
      hg.diff.diffContOnCl ?_ (subset_closure (ball_subset_ball (by linarith) hw))
    intro z hz
    rw [frontier_ball _ (by positivity)] at hz
    rw [← mul_le_mul_iff_right₀ hp]
    specialize hh z hz
    rw [eq, eq, norm_mul, norm_mul, mul_assoc] at hh
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hh
    simp only [P, norm_prod, ← dist_eq_norm]
    refine Finset.prod_le_prod₀ (fun _ _ => dist_nonneg) (fun r hr => ?_)
    rw [dist_comm a]
    linarith only [(mem_disk hf).mp hr, mem_sphere.mp hz, dist_triangle z r.val a]
  have key := logDeriv_dist hR (by positivity) hg.diff.differentiableOn hn hg' hz
  have hd (z) (hz : f z ≠ 0) :
      logDeriv f z = (∑ r ∈ s, (z - r.val)⁻¹) + logDeriv g z := by
    rw [eq] at hz
    calc
      _ = logDeriv P z + logDeriv g z :=
        (congrArg (fun h => logDeriv h z) (funext eq)).trans
          (logDeriv_mul z (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)
            (by fun_prop) (hg.diff z))
      _ = _ := by
        unfold P
        rw [logDeriv_fun_prod (f := fun (r : Root f) z => z - r.val)
          (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hz)) (by intros; fun_prop)]
        simp [logDeriv_apply]
  rw [hd a ha, hd b hb, Finset.sum_sub_distrib, dist_eq_norm]
  rw [dist_eq_norm] at key
  apply lt_of_le_of_lt (le_trans _ key)
  · unfold δ; field_simp; nlinarith
  · apply le_of_eq; congr 1; abel

lemma reflect_re (s : ℂ) : (reflect s).re = 1 - s.re := by simp [reflect]

lemma kernel_le_re {s ρ : ℂ} (hs : 1 < s.re) (hρ : 0 ≤ ρ.re) :
    ((s - ρ)⁻¹).re ≤ (splitKernel s ρ).re := by
  rw [splitKernel, sub_re, le_sub_self_iff, inv_re]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (normSq_nonneg _)
  simp [reflect]; linarith

lemma kernel_nonneg {s ρ : ℂ} (hs : 1 < s.re) (hρ : ρ.re ∈ Icc (0 : ℝ) 1) :
    0 ≤ (splitKernel s ρ).re := by
  apply le_trans _ (kernel_le_re hs hρ.1)
  rw [inv_re, sub_re]
  exact div_nonneg (by linarith [hρ.2]) (normSq_nonneg _)

lemma hadamard (hf : Entire f) (h : SmallGrowth f)
    (strip : ∀ ρ, f ρ = 0 → ρ.re ∈ Icc (0 : ℝ) 1)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun r : Root f => (splitKernel s r.val).re)
      (logDeriv f s - logDeriv f (reflect s)).re := by
  let k (r : Root f) := splitKernel s r.val
  let v := logDeriv f s - logDeriv f (reflect s)
  let d (R : ℝ) := disk hf s (4 * R)
  have ha : f s ≠ 0 := fun e => hs.not_ge (strip s e).2
  have hb : f (reflect s) ≠ 0 := by
    intro e
    have hr := (strip _ e).1
    rw [reflect_re] at hr; linarith
  have hc : Tendsto d atTop atTop :=
    (tendsto_disk hf _).comp (tendsto_id.const_mul_atTop (by norm_num))
  have ht : Tendsto (fun R => ∑ r ∈ d R, k r) atTop (𝓝 v) := approx hf h ha hb
  have hn (r) : 0 ≤ (k r).re := kernel_nonneg hs (strip _ (root_zero r))
  have hm : Monotone (fun t => ∑ r ∈ t, (k r).re) := fun _ _ h =>
    Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => hn _)
  apply (tendsto_iff_tendsto_subseq_of_monotone hm hc).mpr
  simpa only [Function.comp_def, re_sum] using continuous_re.continuousAt.tendsto.comp ht

end Conjectures.Bsd.UwbHadamardAux

theorem Conjectures.Bsd.UpperWbE1HadamardStrip : (Conjectures.Bsd.UpperWaveBV1.WaveBE1HadamardStrip) := by
  intro f hf h strip s hs
  exact Conjectures.Bsd.UwbHadamardAux.hadamard hf h strip hs
