import Conjectures.TriangleLogSaving.Br01.Z03Cube
import Conjectures.TriangleLogSaving.Br01.Z08Wave

section PartAverage
noncomputable section
namespace Osc
open Complex MeasureTheory Filter

lemma prob_bound {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} [IsProbabilityMeasure μ] {C : ℝ} {f : X → E}
    (he : ∀ x, ‖f x‖ ≤ C) : ‖∫ x, f x ∂μ‖ ≤ C := by
  exact (norm_integral_le_of_norm_le (integrable_const C)
    (Eventually.of_forall he)).trans_eq (by simp)

lemma avg_diff {f g : ℝ → ℂ} {D : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t, ‖f t - g t‖ ≤ D) :
    ‖(∫ t, f t ∂unitLaw) - (∫ t, g t ∂unitLaw)‖ ≤ D := by
  rw [← integral_sub (unit_int hf) (unit_int hg)]
  exact prob_bound hd

def Anti {H : Type} [Neg H] (f : ℝ → H) := ∀ t, f (t+1/2) = -f t
lemma Anti.zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsAddTorsionFree E]
    {f : ℝ → E} (h : Anti f) : (∫ t, f t ∂unitLaw) = 0 := by
  have he := flip_int id h
  simp only [id,integral_neg] at he
  exact (neg_eq_self.mp he)

variable {u : ℝ → Draw} {b : ℝ}

structure Axis (u : ℝ → Draw) (b : ℝ) : Prop where
  ct : Continuous u
  flip : Anti u
  bound : ∀ t, ‖u t‖ ≤ b

lemma Axis.nn (h : Axis u b) : 0 ≤ b := (norm_nonneg _).trans (h.bound 0)
lemma Axis.x (h : Axis u b) (t : ℝ) : |(u t).1| ≤ b := (draw_abs (h.bound _)).1
lemma Axis.y (h : Axis u b) (t : ℝ) : ‖(u t).2.1‖ ≤ b := (draw_abs (h.bound _)).2.1
lemma Axis.z (h : Axis u b) (t : ℝ) : ‖(u t).2.2‖ ≤ b := (draw_abs (h.bound _)).2.2
lemma Axis.ax (h : Axis u b) : Anti (fun t => ((u t).1:ℂ)) := fun t => by dsimp only; rw [h.flip]; simp
lemma Axis.ay (h : Axis u b) : Anti (fun t => (u t).2.1) := fun t => by dsimp only; rw [h.flip];rfl
lemma Axis.az (h : Axis u b) : Anti (fun t => (u t).2.2) := fun t => by dsimp only; rw [h.flip];rfl

lemma stats_nn (u : ℝ → Draw) : 0 ≤ (stats u).1 :=
  integral_nonneg (fun _ => by positivity)

lemma Axis.statsBound (h : Axis u b) : ‖stats u‖ ≤ b^2 := by
  simp only [stats,Prod.norm_def,max_le_iff]
  refine ⟨prob_bound (fun t => ?_),prob_bound (fun t => ?_),
    prob_bound (fun t => ?_),prob_bound (fun t => ?_)⟩
  · rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    nlinarith [sq_abs (u t).1,pow_le_pow_left₀ (abs_nonneg _) (h.x t) 2]
  · rw [norm_mul,norm_real,Real.norm_eq_abs,pow_two]
    exact mul_le_mul (h.x t) (h.y t) (norm_nonneg _) h.nn
  · rw [norm_mul,norm_real,Real.norm_eq_abs,pow_two]
    exact mul_le_mul (h.x t) (h.z t) (norm_nonneg _) h.nn
  rw [pow_two]; exact Jet.bound_mul (h.y t) (h.z t)
end Osc
end
end PartAverage

section PartAxisP
noncomputable section
namespace Osc
open MeasureTheory Complex
variable {u : ℝ → Draw} {b : ℝ} {x : ℝ → ℝ} {y : ℝ → ℂ}

lemma avg_one (hx : Continuous x) (ha : Anti (fun t => (x t:ℂ))) (hb : ∀ t, |x t| ≤ b) :
    ‖(∫ t, cis (x t) ∂unitLaw) - (1 - ((∫ t, (x t^2/2:ℝ) ∂unitLaw):ℂ))‖ ≤ b^3 := by
  let g (t : ℝ) := 1 + (x t:ℂ)*I - ((x t^2/2:ℝ):ℂ)
  have he : (∫ t, g t ∂unitLaw) = 1 - ((∫ t, (x t^2/2:ℝ) ∂unitLaw):ℂ) := by
    unfold g
    rw [integral_sub (unit_int (by fun_prop)) (unit_int (by fun_prop)),integral_add
      (integrable_const _) (unit_int (by fun_prop)),integral_mul_const,ha.zero,integral_complex_ofReal (f := fun t => x t^2/2)]
    simp only [zero_mul,add_zero,integral_const,probReal_univ,one_smul]
  rw [← he]
  apply avg_diff (cis_cont.comp hx) (by unfold g; fun_prop)
  intro t
  dsimp only [Function.comp_def,g]
  push_cast
  rw [show cis (x t) - (1 + (x t:ℂ)*I - (x t:ℂ)^2/2) =
      cis (x t) - 1 - (x t:ℂ)*I + (x t:ℂ)^2/2 by ring]
  exact (cis_three _).trans (pow_le_pow_left₀ (abs_nonneg _) (hb _) 3)

lemma avg_tilt (hx : Continuous x) (hy : Continuous y) (ha : Anti y)
    (hb : ∀ t, |x t| ≤ b) (hc : ∀ t, ‖y t‖ ≤ b) :
    ‖∫ t, y t*cis (x t) ∂unitLaw‖ ≤ b^2 := by
  nth_rw 1 [← sub_zero (∫ t, y t*cis (x t) ∂unitLaw)]
  rw [← ha.zero]
  refine avg_diff (hy.mul (cis_cont.comp hx)) hy (fun t => ?_)
  rw [← mul_sub_one,pow_two]
  exact Jet.bound_mul (hc t) ((cis_one _).trans (hb t))

lemma avg_slope (hx : Continuous x) (hy : Continuous y) (ha : Anti y)
    (hb : ∀ t, |x t| ≤ b) (hc : ∀ t, ‖y t‖ ≤ b) :
    ‖(∫ t, y t*cis (x t) ∂unitLaw) - I*(∫ t, (x t:ℂ)*y t ∂unitLaw)‖ ≤ b^3 := by
  let g t := y t + I*((x t:ℂ)*y t)
  have he : (∫ t, g t ∂unitLaw) = I*(∫ t, (x t:ℂ)*y t ∂unitLaw) := by
    unfold g
    rw [integral_add (unit_int hy) (unit_int (by fun_prop)),integral_const_mul,ha.zero,zero_add]
  rw [← he]
  refine avg_diff (hy.mul (cis_cont.comp hx)) (by unfold g; fun_prop) (fun t => ?_)
  dsimp only [Function.comp_def,g]
  rw [show y t*cis (x t) - (y t + I*((x t:ℂ)*y t)) = y t*(cis (x t)-1-x t*I) by ring,
    show b^3 = b*b^2 by ring]
  exact Jet.bound_mul (hc t) ((cis_two _).trans (pow_le_pow_left₀ (abs_nonneg _) (hb t) 2))
end Osc
end
end PartAxisP

section PartTangent
noncomputable section
namespace Osc
open Complex

def tangent (v : Cov) : Jet :=
  ⟨1-(v.1:ℂ),I*v.2.1,I*v.2.2.1,v.2.2.2⟩

lemma tangent_error {v : Cov} {s : ℝ} (hq : 0 ≤ v.1) (hs : ‖v‖ ≤ s) :
    (Jet.diff (tangent v) (normal v)).Cap (2*s^2) (2*s^2) (2*s^2) := by
  have hx : v.1 ≤ s := (le_abs_self _).trans ((norm_fst_le v).trans hs)
  have ha : ‖v.2.1‖ ≤ s := (norm_fst_le _).trans ((norm_snd_le _).trans hs)
  have hb : ‖v.2.2.1‖ ≤ s := (norm_fst_le _).trans ((norm_snd_le _).trans ((norm_snd_le _).trans hs))
  have hd : ‖v.2.2.2‖ ≤ s := (norm_snd_le _).trans ((norm_snd_le _).trans ((norm_snd_le _).trans hs))
  let e := (Real.exp (-v.1):ℂ)
  have he : ‖e‖ ≤ 1 := by
    rw [norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq)
  have ho : ‖1-e‖ ≤ s := by
    rw [norm_sub_rev,← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs]
    exact (heat_small hq).1.trans hx
  have hlin (w : ℂ) (hw : ‖w‖ ≤ s) : ‖I*w-I*w*e‖ ≤ 2*s^2 := by
    rw [← mul_one_sub]
    exact (Jet.bound_mul (Jet.bound_mul norm_I.le hw) ho).trans (by nlinarith)
  refine ⟨?_,hlin _ ha,hlin _ hb,?_⟩
  · change ‖1-(v.1:ℂ)-e‖ ≤ _
    rw [norm_sub_rev,sub_sub_eq_add_sub,add_sub_right_comm,← ofReal_one,← ofReal_sub,
      ← ofReal_add,norm_real,Real.norm_eq_abs]
    exact (heat_small hq).2.trans (by nlinarith)
  change ‖v.2.2.2-(v.2.2.2-v.2.1*v.2.2.1)*e‖ ≤ _
  rw [sub_mul,← sub_add,← mul_one_sub]
  exact (Jet.bound_add (Jet.bound_mul hd ho) (Jet.bound_mul (Jet.bound_mul ha hb) he)).trans_eq
    (by ring)
end Osc
end
end PartTangent

section PartOneJet
noncomputable section
namespace Osc
open MeasureTheory Complex
variable {u : ℝ → Draw} {b : ℝ}

lemma Axis.actual_bdd (h : Axis u b) :
    (actual unitLaw u).Bdd (b^2) := by
  refine ⟨prob_bound (fun t => (cis_norm _).le),avg_tilt h.ct.fst h.ct.snd.fst h.ay h.x h.y,
    avg_tilt h.ct.fst h.ct.snd.snd h.az h.x h.z,prob_bound (fun t => ?_)⟩
  exact (Jet.bound_mul (Jet.bound_mul (h.y t) (h.z t)) (cis_norm _).le).trans
    (by rw [mul_one,← pow_two]; exact le_add_of_nonneg_right (sq_nonneg _))

lemma Axis.taylor (h : Axis u b) :
    (Jet.diff (actual unitLaw u) (tangent (stats u))).Cap (b^3) (b^3) (b^3) := by
  simp only [actual,avgJet,token,tangent,stats,Jet.diff]
  have ho := avg_one (x := fun t => (u t).1) h.ct.fst h.ax h.x
  rw [integral_complex_ofReal (f := fun t => (u t).1^2/2)] at ho
  refine ⟨ho,avg_slope h.ct.fst h.ct.snd.fst h.ay h.x h.y,
    avg_slope h.ct.fst h.ct.snd.snd h.az h.x h.z,?_⟩
  have hc := h.ct.snd.fst.mul h.ct.snd.snd
  refine avg_diff (hc.mul (cis_cont.comp h.ct.fst)) hc (fun t => ?_)
  change ‖(u t).2.1*(u t).2.2*cis (u t).1-(u t).2.1*(u t).2.2‖ ≤ b^3
  rw [← mul_sub_one,pow_succ b 2,pow_two]
  exact Jet.bound_mul (Jet.bound_mul (h.y t) (h.z t)) ((cis_one _).trans (h.x _))

lemma Jet.split_diff (a b c : Jet) :
    diff a c = plus (diff a b) (diff b c) := by
  apply Jet.ext <;> simp [diff,plus]

def toll (b : ℝ) := b^3 + 2*(b^2)^2

lemma Axis.match (h : Axis u b) :
    Jet.Match (actual unitLaw u) (normal (stats u)) (b^2) (toll b) := by
  have hx := h.nn
  refine Jet.Match.mk_simple (sq_nonneg _) (by unfold toll; positivity)
    h.actual_bdd (normal_bdd (stats_nn _) h.statsBound) ?_
  rw [Jet.split_diff _ (tangent (stats u))]
  exact h.taylor.sum (tangent_error (stats_nn _) h.statsBound)
end Osc
end
end PartOneJet

section PartAddJet
noncomputable section
namespace Osc
open MeasureTheory Complex Filter

def Jet.Integrates {X : Type} [MeasurableSpace X] (μ : Measure X) (j : X → Jet) :=
  Integrable (fun x => (j x).p) μ ∧ Integrable (fun x => (j x).l) μ ∧
  Integrable (fun x => (j x).r) μ ∧ Integrable (fun x => (j x).m) μ

lemma avg_dot {X : Type} [MeasurableSpace X] {μ : Measure X} {j : X → Jet}
    (hi : Jet.Integrates μ j) (a : Jet) :
    avgJet μ (fun x => (j x).dot a) = (avgJet μ j).dot a := by
  obtain ⟨hp,hl,hr,hm⟩ := hi
  apply Jet.ext <;> simp only [avgJet,Jet.dot]
  · rw [integral_mul_const]
  · rw [integral_add (hl.mul_const _) (hp.mul_const _),integral_mul_const,integral_mul_const]
  · rw [integral_add (hr.mul_const _) (hp.mul_const _),integral_mul_const,integral_mul_const]
  have h1 : Integrable (fun x => (j x).m*a.p + (j x).p*a.m) μ :=
    (hm.mul_const _).add (hp.mul_const _)
  have h2 : Integrable (fun x => (j x).m*a.p + (j x).p*a.m + (j x).l*a.r) μ :=
    h1.add (hl.mul_const _)
  rw [integral_add h2 (hr.mul_const _),integral_add h1 (hl.mul_const _),
    integral_add (hm.mul_const _) (hp.mul_const _)]
  simp only [integral_mul_const]

lemma token_ct {X : Type} [TopologicalSpace X] {u : X → Draw} (hu : Continuous u) :
    Continuous (fun x => (token (u x)).p) ∧ Continuous (fun x => (token (u x)).l) ∧
    Continuous (fun x => (token (u x)).r) ∧ Continuous (fun x => (token (u x)).m) :=
  ⟨cis_cont.comp hu.fst,hu.snd.fst.mul (cis_cont.comp hu.fst),
    hu.snd.snd.mul (cis_cont.comp hu.fst),(hu.snd.fst.mul hu.snd.snd).mul (cis_cont.comp hu.fst)⟩

lemma resample_jet {ι : Type} [Fintype ι] [DecidableEq ι] {u : (ι → ℝ) → Draw}
    (hu : Continuous u) (i : ι) :
    actual (cube ι) u = avgJet (cube ι) (fun x =>
      actual unitLaw (fun t => u (Function.update x i t))) := by
  obtain ⟨hp,hl,hr,hm⟩ := token_ct hu
  exact Jet.ext (resample i hp) (resample i hl) (resample i hr) (resample i hm)

lemma actual_add {ι : Type} [Fintype ι] [DecidableEq ι] {u : (ι → ℝ) → Draw}
    {v : ℝ → Draw} {w : (ι → ℝ) → Draw} (hu : Continuous u) (hv : Continuous v)
    (hw : Continuous w) (i : ι) (he : ∀ x t, u (Function.update x i t) = v t + w x) :
    actual (cube ι) u = (actual unitLaw v).dot (actual (cube ι) w) := by
  obtain ⟨hp,hl,hr,hm⟩ := token_ct hv
  have hi : Jet.Integrates unitLaw (fun t => token (v t)) :=
    ⟨unit_int hp,unit_int hl,unit_int hr,unit_int hm⟩
  obtain ⟨h₀,h₁,h₂,h₃⟩ := token_ct hw
  have hj : Jet.Integrates (cube ι) (fun x => token (w x)) :=
    ⟨cube_int h₀,cube_int h₁,cube_int h₂,cube_int h₃⟩
  rw [resample_jet hu i,Jet.dot_comm,actual,← avg_dot hj]
  refine congrArg (avgJet _) (funext fun x => ?_)
  simp only [he,actual,token_add]
  rw [avg_dot hi,Jet.dot_comm]
end Osc
end
end PartAddJet

section PartJetSum
noncomputable section
namespace Osc
open MeasureTheory Finset
variable {ι α : Type} [Fintype ι] {s : Finset α} {j : α → ι}
  {u : α → ℝ → Draw} {b : α → ℝ}

lemma actual_zero : actual (cube ι) (fun _ => 0) = Jet.id := by
  apply Jet.ext <;> simp [actual,avgJet,token_zero,Jet.id]

def draws (s : Finset α) (j : α → ι) (u : α → ℝ → Draw) (x : ι → ℝ) : Draw :=
  ∑ a ∈ s, u a (x (j a))

omit [Fintype ι] in
lemma draws_ct (hu : ∀ a ∈ s, Axis (u a) (b a)) : Continuous (draws s j u) :=
  continuous_finsetSum _ (fun i hi => (hu i hi).ct.comp (continuous_apply _))

lemma draws_add [DecidableEq α] {a : α} (ha : a ∉ s)
    (hj : Set.InjOn j (↑(insert a s):Set α)) (hu : ∀ i ∈ insert a s, Axis (u i) (b i)) :
    actual (cube ι) (draws (insert a s) j u) =
      (actual unitLaw (u a)).dot (actual (cube ι) (draws s j u)) := by
  classical
  refine actual_add (draws_ct hu) (hu _ (mem_insert_self _ _)).ct
    (draws_ct fun i hi => hu _ (mem_insert_of_mem hi)) (j a) ?_
  intro x t
  rw [draws,sum_insert ha,Function.update_self,draws]
  refine congrArg (u a t + ·) (sum_congr rfl (fun i hi => ?_))
  have hn : j i ≠ j a := fun he => ha ((hj (mem_insert_of_mem hi)
    (mem_insert_self _ _) he) ▸ hi)
  rw [Function.update_of_ne hn]

lemma jet_sum (hj : Set.InjOn j (s:Set α)) (hu : ∀ i ∈ s, Axis (u i) (b i)) :
    Jet.Match (actual (cube ι) (draws s j u)) (normal (∑ i ∈ s, stats (u i)))
      (∑ i ∈ s, (b i)^2) (∑ i ∈ s, toll (b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show draws ∅ j u = (fun _ => 0) by ext1; simp [draws],actual_zero]
    simp only [sum_empty,normal_zero]
    exact Jet.Match.start
  | @insert i s hi ih =>
    rw [draws_add hi hj hu,sum_insert hi,sum_insert hi,sum_insert hi,normal_add]
    exact (hu _ (mem_insert_self _ _)).match.step
      (ih (hj.mono (by exact subset_insert i s)) (fun j hj => hu j (mem_insert_of_mem hj)))

lemma stats_sum_nn (s : Finset α) (u : α → ℝ → Draw) :
    0 ≤ (∑ i ∈ s, stats (u i)).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact le_rfl
  | insert i s hi ih => rw [sum_insert hi];exact add_nonneg (stats_nn _) ih

lemma stats_sum_norm (hu : ∀ i ∈ s, Axis (u i) (b i)) :
    ‖∑ i ∈ s, stats (u i)‖ ≤ ∑ i ∈ s, (b i)^2 :=
  (norm_sum_le _ _).trans (sum_le_sum (fun i hi => (hu i hi).statsBound))
end Osc
end
end PartJetSum
