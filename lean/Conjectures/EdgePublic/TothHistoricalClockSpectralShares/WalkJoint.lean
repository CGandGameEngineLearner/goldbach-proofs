import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.WalkTime

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace HC10
open Path765 Win490 Air495 Usha414
variable {d l n : ℕ} {β η p : ℝ} {f g : Air495.Y → ℝ}

def probes (n : ℕ) (g f : Y → ℝ) (i : Fin (n+1)) (x : Y) : ℝ :=
  (if i = 0 then g x else 1) * (if i = Fin.last n then f x else 1)

lemma probesOK (n : ℕ) (hg : Continuous g) (hgb : ∀ x, |g x| ≤ 1)
    (hf : Continuous f) (hfb : ∀ x, |f x| ≤ 1) (i : Fin (n+1)) :
    Continuous (probes n g f i) ∧ ∀ x, |probes n g f i x| ≤ 1 := by
  constructor
  · unfold probes
    split_ifs <;> fun_prop
  · intro x
    rw [probes,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ?_
    · split <;> [exact hgb _; exact abs_one.le]
    · split <;> [exact hfb _; exact abs_one.le]

lemma probeProd (n : ℕ) (g f : Y → ℝ) (x : Fin (n+1) → Y) :
    ∏ j, probes n g f j (x j) = g (x 0) * f (x (Fin.last n)) := by
  simp only [probes, Finset.prod_mul_distrib]
  simp

lemma probeJoint (d l n : ℕ) (β : ℝ) (g f : Y → ℝ) :
    joint d l n β (probes n g f) =
      avg d l β (fun σ => g (ranks d l σ) * Hide801.walk (Hide801.flat d l) n f σ) := by
  unfold joint
  congr 1
  funext σ
  rw [← readActual,actual,← mul_div_assoc,Finset.mul_sum]
  apply congrArg (fun x : ℝ => x / ((d:ℝ)*V d l)^n)
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [probeProd,readLast]
  simp

lemma probeTail (n : ℕ) (g f : Y → ℝ) :
    (fun j : Fin (n+1) => probes (n+1) g f j.succ) = probes n (fun _ => 1) f := by
  funext j x
  simp [probes,← Fin.succ_last,Fin.succ_inj]

lemma probeFold (p η : ℝ) (n : ℕ) (g f : Y → ℝ) (x : Y) (hx : RefreshPath.State x) :
    colFold p η (probes n g f) (List.finRange (n+1)) x =
      g (fun i => η*x i) * ((RefreshPath.op p)^[n] (fun y => f (fun i => η*y i))) x := by
  induction n generalizing g x with
  | zero =>
    simp [colFold,List.finRange_succ,probes,RefreshPath.op_one p x hx]
  | succ n ih =>
    have hs : colFold p η (probes (n+1) g f) (List.finRange (n+2)) x =
        probes (n+1) g f 0 (fun i => η*x i) *
        RefreshPath.op p (colFold p η (fun j : Fin (n+1) => probes (n+1) g f j.succ)
          (List.finRange (n+1))) x := by
      unfold colFold
      rw [List.finRange_succ (n:=n+1),List.foldr_cons,List.foldr_map]
    rw [hs,probeTail,Function.iterate_succ_apply']
    have hh : (0:Fin (n+2)) ≠ Fin.last (n+1) := by
      intro he
      have hv := congrArg Fin.val he
      simp at hv
    rw [show probes (n+1) g f 0 (fun i => η*x i) = g (fun i => η*x i) by simp [probes,hh]]
    congr 1
    exact RefreshPath.op_congr (fun y hy => by
      rw [ih (fun _ => 1) y hy,one_mul]) p x hx

variable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {P : Θ → Y}

def JointLaw (d : ℕ) (β η p : ℝ) {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ)
    (P : Θ → Y) : Prop :=
  ∀ n (F : Fin (n+1) → Y → ℝ), (∀ j, Continuous (F j) ∧ ∀ x, |F j x| ≤ 1) →
    Tendsto (fun l => joint d l n β F) atTop (𝓝 (idealMean ν P p η n F))

omit [IsProbabilityMeasure ν] in
lemma pureJoint (hh : ∀ᵐ θ ∂ν, RefreshPath.State (P θ)) (J : JointLaw d β η p ν P)
    (n : ℕ) (hg : Continuous g) (hgb : ∀ x, |g x| ≤ 1)
    (hf : Continuous f) (hfb : ∀ x, |f x| ≤ 1) :
    Tendsto (fun l => avg d l β (fun σ => g (ranks d l σ) *
      Hide801.walk (Hide801.flat d l) n f σ)) atTop
      (𝓝 (∫ θ, g (fun i => η * P θ i) *
        ((RefreshPath.op p)^[n] (fun y => f (fun i => η * y i))) (P θ) ∂ν)) := by
  have ht := J n _ (probesOK n hg hgb hf hfb)
  have eq : idealMean ν P p η n (probes n g f) =
      ∫ θ, g (fun i => η * P θ i) *
        ((RefreshPath.op p)^[n] (fun y => f (fun i => η * y i))) (P θ) ∂ν :=
    integral_congr_ae (hh.mono fun θ hθ => probeFold p η n g f _ hθ)
  rw [eq] at ht
  simpa only [probeJoint] using ht

omit [IsProbabilityMeasure ν] in
lemma fnJoint (H : Heat d β η p) (hh : ∀ᵐ θ ∂ν, RefreshPath.State (P θ))
    (J : JointLaw d β η p ν P)
    (n : ℕ) (hg : Continuous g) (hgb : ∀ x, |g x| ≤ 1)
    (hf : Continuous f) (hfb : ∀ x, |f x| ≤ 1) :
    Tendsto (fun l => ∫ z, g (score z) * fn η p f n (score z) ∂clocks d l β) atTop
      (𝓝 (∫ θ, g (fun i => η * P θ i) *
        ((RefreshPath.op p)^[n] (fun y => f (fun i => η * y i))) (P θ) ∂ν)) := by
  have hlim := pureJoint hh J n hg hgb hf hfb
  have hclose := closeDist H (Hide801.flat_prob H.hd)
    ((Mark783.volInf H.hd).const_div_atTop 1) (flatBound H.hd) n hf hfb
  apply paramsNear hlim hclose
  refine Eventually.of_forall fun l => ?_
  have hb (x) : |g x * fn η p f n x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hgb _)).trans (fn_bound H hf hfb _ _)
  rw [baseCollect H.hb (startAvg d l H.hd H.hb) (fun x => g x * fn η p f n x)
    (scoreAny (fun x => g x * fn η p f n x)) hb]
  simp only [fn_rank]
  rw [← avg_sub]
  refine (avg_abs_le d l H.hb.le _).trans (avg_mono d l β H.hb.le _ _ ?_)
  intro σ
  rw [← mul_sub,abs_mul,abs_sub_comm]
  exact mul_le_of_le_one_left (abs_nonneg _) (hgb _)

def avg0 (d l : ℕ) (β : ℝ) (f : Y → ℝ) := ∫ z, f (score z) ∂clocks d l β
def pdVal (ν : Measure Θ) (P : Θ → Y) (η : ℝ) (f : Y → ℝ) :=
  ∫ θ, f (fun i => η * P θ i) ∂ν

omit [IsProbabilityMeasure ν] in
lemma fnStatic (H : Heat d β η p) (hh : ∀ᵐ θ ∂ν, RefreshPath.State (P θ))
    (J : JointLaw d β η p ν P) (hf : Continuous f) (hfb : ∀ x, |f x| ≤ 1) :
    Tendsto (fun l => avg0 d l β f) atTop (𝓝 (pdVal ν P η f)) := by
  have h := fnJoint H hh J 0 (g:=fun _ => 1) continuous_const (fun _ => abs_one.le) hf hfb
  simpa only [avg0,pdVal,fn,ite_true,one_mul,Function.iterate_zero_apply] using h

lemma fnCentered (H : Heat d β η p) (hh : ∀ᵐ θ ∂ν, RefreshPath.State (P θ))
    (J : JointLaw d β η p ν P) (hP : Measurable P)
    (hf : Continuous f) (hfb : ∀ x, |f x| ≤ 1) (n : ℕ) :
    Tendsto (fun l => ∫ z, (f (score z) - avg0 d l β f) * fn η p f n (score z)
      ∂clocks d l β) atTop
      (𝓝 (∫ θ, (f (fun i => η * P θ i) - pdVal ν P η f) *
        ((RefreshPath.op p)^[n] (fun y => f (fun i => η * y i))) (P θ) ∂ν)) := by
  let a := pdVal ν P η f
  have ha : |a| ≤ 1 := intPay ν (f:=fun θ => f (fun i => η * P θ i))
    (hf.measurable.comp (measurable_pi_iff.mpr fun i =>
      measurable_const.mul ((measurable_pi_apply i).comp hP))) fun _ => hfb _
  let g (x) := (f x-a) / 2
  have hg (x) : |g x| ≤ 1 := by
    unfold g
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith [abs_sub (f x) a,hfb x]
  have h₁ := (fnJoint H hh J n (g:=g) (by unfold g; fun_prop) hg hf hfb).const_mul 2
  have alg (x y : ℝ) : 2 * ((x-a)/2*y) = (x-a)*y := by ring
  simp only [g,←integral_const_mul,alg] at h₁
  have h₂ := ((fnStatic H hh J hf hfb).const_sub a).abs
  rw [show a - pdVal ν P η f = 0 from sub_self _,abs_zero] at h₂
  refine paramsNear h₁ h₂ (Eventually.of_forall fun l => ?_)
  have := clockProb d l H.hd H.hb
  have hi (u : ℝ) : Integrable (fun z => (f (score z)-u) * fn η p f n (score z))
      (clocks d l β) := by
    refine intBdd _ (scoreAny (fun x => (f x-u)*fn η p f n x)) (C:=1+|u|) fun z => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (fn_bound H hf hfb _ _)).trans
      ((abs_sub _ _).trans (add_le_add (hfb _) le_rfl))
  rw [←integral_sub (hi _) (hi a)]
  refine intPay _ (scoreAny (fun x =>
    (f x - avg0 d l β f)*fn η p f n x - (f x-a)*fn η p f n x)) ?_
  intro z
  rw [← sub_mul,sub_sub_sub_cancel_left,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (fn_bound H hf hfb _ _)

lemma center_sq {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {g : A → ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) :
    (∫ x, (g x - ∫ y, g y ∂μ)^2 ∂μ) = ∫ x, (g x - ∫ y, g y ∂μ)*g x ∂μ := by
  let a := ∫ y, g y ∂μ
  have hu : Integrable (fun x => g x-a) μ := (intBdd μ hg hb).sub (integrable_const a)
  have hv : Integrable (fun x => (g x-a)*g x) μ := by
    refine intBdd _ ((hg.sub measurable_const).mul hg) (C:=1+|a|) fun x => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans
      ((abs_sub _ _).trans (add_le_add (hb _) le_rfl))
  have hz : (∫ x, (g x-a) ∂μ) = 0 := by
    rw [integral_sub (intBdd μ hg hb) (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self _
  simp_rw [pow_two, mul_sub (g _ - ∫ y, g y ∂μ)]
  rw [integral_sub hv (hu.mul_const _),integral_mul_const,hz,zero_mul,sub_zero]

lemma fnVariance (H : Heat d β η p) (hh : ∀ᵐ θ ∂ν, RefreshPath.State (P θ))
    (J : JointLaw d β η p ν P) (hP : Measurable P)
    (hf : Continuous f) (hfb : ∀ x, |f x| ≤ 1) :
    Tendsto (fun l => ∫ z, (f (score z) - avg0 d l β f)^2 ∂clocks d l β) atTop
      (𝓝 (∫ θ, (f (fun i => η * P θ i) - pdVal ν P η f)^2 ∂ν)) := by
  have hp : Measurable (fun θ => f (fun i => η * P θ i)) :=
    hf.measurable.comp (measurable_pi_iff.mpr fun i =>
      measurable_const.mul ((measurable_pi_apply i).comp hP))
  unfold pdVal
  rw [center_sq ν hp (fun _ => hfb _)]
  refine (fnCentered H hh J hP hf hfb 0).congr' (Eventually.of_forall fun l => ?_)
  have := clockProb d l H.hd H.hb
  exact (center_sq (clocks d l β) (scoreAny f) (fun _ => hfb _)).symm

end HC10
end
