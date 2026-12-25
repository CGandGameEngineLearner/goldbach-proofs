import Mathlib
import Conjectures.Bsd.ClosureUpperWaveCV1

/- SPDX-License-Identifier: Apache-2.0
Proof of Conjectures.Bsd.UpperWcGaussTiltChernoff
(Conjectures.Bsd.UpperWaveCV1.Gauss.WaveCGaussTiltChernoff).
Ported and adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
(OAI/NumberTheory/HeckeWeil/M/Gauss modules, Apache-2.0).
-/

noncomputable section

namespace UpperWcGaussTiltChernoffProof

open ProbabilityTheory MeasureTheory Real Filter Set
open Conjectures.Bsd.UpperWaveCV1.Gauss

section CenteredLemmas

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

private lemma centered_law (h : Centered P X) :
    HasLaw X (gaussianReal 0 Var[X; P].toNNReal) P where
  aemeasurable := h.gaussian.aemeasurable
  map_eq := by rw [h.gaussian.map_eq_gaussianReal, h.mean]

private lemma centered_mgf_eq (h : Centered P X) (t : ℝ) :
    mgf X P t = exp (Var[X; P] * t ^ 2 / 2) := by
  rw [mgf_gaussianReal (centered_law h), zero_mul, zero_add,
    coe_toNNReal _ (variance_nonneg ..)]

private lemma centered_exp_int (h : Centered P X) (t : ℝ) :
    Integrable (fun ω => exp (t * X ω)) P := by
  have := h.gaussian.isProbabilityMeasure
  rw [← mgf_pos_iff, centered_mgf_eq h]
  exact exp_pos _

private lemma map_eq_mgf [IsProbabilityMeasure P] {Λ : Type*} [MeasurableSpace Λ]
    {Q : Measure Λ} [IsFiniteMeasure Q] {Z : Λ → ℝ}
    (xm : AEMeasurable X P) (zm : AEMeasurable Z Q)
    (xp : ∀ t, 0 < mgf X P t) (h : ∀ t, mgf X P t = mgf Z Q t) :
    P.map X = Q.map Z := by
  apply Measure.ext_of_complexMGF_eq xm zm
  funext z
  apply eqOn_complexMGF_of_mgf (funext h)
  have hu : integrableExpSet X P = univ := eq_univ_of_forall fun t => mgf_pos_iff.mp (xp t)
  simp [hu]

private lemma tilted_mgf (P : Measure Ω) (X Y : Ω → ℝ) (t v : ℝ) :
    mgf Y (P.tilted fun ω => t * X ω) v =
      mgf (t • X + v • Y) P 1 / mgf X P t := by
  conv_lhs => rw [mgf, integral_tilted_mul_eq_mgf]
  conv_rhs => lhs; rw [mgf]
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, exp_add]
  ring

end CenteredLemmas

section RVHelpers

variable {ι : Type*}

private def rvZero : RV ι := ⟨0, (rvSpan ι).zero_mem⟩

private def rvAdd (X Y : RV ι) : RV ι := ⟨X.val + Y.val, (rvSpan ι).add_mem X.property Y.property⟩

private def rvSum {α : Type*} (A : Finset α) (f : α → RV ι) : RV ι :=
  ⟨∑ i ∈ A, (f i).val, (rvSpan ι).sum_mem fun i _ => (f i).property⟩

private lemma rvZero_eval (ω : Sample ι) : RV.eval (rvZero : RV ι) ω = 0 := rfl

private lemma rvAdd_eval (X Y : RV ι) (ω : Sample ι) :
    RV.eval (rvAdd X Y) ω = RV.eval X ω + RV.eval Y ω := rfl

private lemma rvNeg_eval (X : RV ι) (ω : Sample ι) :
    RV.eval (RV.neg X) ω = -RV.eval X ω := rfl

private lemma rvSmul_eval (r : ℝ) (X : RV ι) (ω : Sample ι) :
    RV.eval (RV.smul r X) ω = r * RV.eval X ω := rfl

private lemma coord_eval (i : ι) (ω : Sample ι) :
    RV.eval (coord i) ω = ω i := rfl

private lemma rvSum_eval {α : Type*} (A : Finset α) (f : α → RV ι) (ω : Sample ι) :
    RV.eval (rvSum A f) ω = ∑ i ∈ A, RV.eval (f i) ω := by
  simp only [RV.eval, rvSum, Finset.sum_apply]

private lemma rv_induction {p : RV ι → Prop}
    (hcoord : ∀ i : ι, p (coord i))
    (hzero : p rvZero)
    (hadd : ∀ x y, p x → p y → p (rvAdd x y))
    (hsmul : ∀ (r : ℝ) x, p x → p (RV.smul r x))
    (X : RV ι) : p X := by
  refine Submodule.span_induction (p := fun x hx => p ⟨x, hx⟩) ?_ hzero
    (fun _ _ hx hy => hadd ⟨_, hx⟩ ⟨_, hy⟩) (fun r _ hx => hsmul r ⟨_, hx⟩) X.property
  rintro _ ⟨i, rfl⟩
  exact hcoord i

private lemma rv_measurable (X : RV ι) : Measurable (RV.eval X) := by
  refine rv_induction (fun i => measurable_pi_apply i) measurable_const
    (fun _ _ hx hy => hx.add hy) (fun _ _ hx => measurable_const.mul hx) X

end RVHelpers

section ModelLemmas

variable {ι κ J : Type*}

private lemma model_L2 (S : Model ι) (X : RV ι) : MemLp (RV.eval X) 2 S.P :=
  (S.normal X).gaussian.memLp_two

private lemma model_symm (S : Model ι) (X Y : RV ι) : S.c X Y = S.c Y X :=
  covariance_comm (RV.eval X) (RV.eval Y)

private lemma model_c_zero_left (S : Model ι) (Z : RV ι) : S.c rvZero Z = 0 :=
  covariance_zero_left

private lemma model_c_neg_left (S : Model ι) (X Z : RV ι) : S.c (RV.neg X) Z = -S.c X Z :=
  covariance_neg_left

private lemma model_c_neg_right (S : Model ι) (Z X : RV ι) : S.c Z (RV.neg X) = -S.c Z X :=
  covariance_neg_right

private lemma model_c_smul_left (S : Model ι) (r : ℝ) (X Z : RV ι) :
    S.c (RV.smul r X) Z = r * S.c X Z :=
  covariance_smul_left r

private lemma model_c_smul_right (S : Model ι) (r : ℝ) (Z X : RV ι) :
    S.c Z (RV.smul r X) = r * S.c Z X :=
  covariance_smul_right r

private lemma model_c_add_left (S : Model ι) (X Y Z : RV ι) :
    S.c (rvAdd X Y) Z = S.c X Z + S.c Y Z := by
  have := S.prob
  exact covariance_add_left (model_L2 S X) (model_L2 S Y) (model_L2 S Z)

private lemma model_c_add_right (S : Model ι) (Z X Y : RV ι) :
    S.c Z (rvAdd X Y) = S.c Z X + S.c Z Y := by
  have := S.prob
  exact covariance_add_right (model_L2 S Z) (model_L2 S X) (model_L2 S Y)

private lemma model_c_sum_left {α : Type*} (S : Model ι) (A : Finset α) (f : α → RV ι) (Z : RV ι) :
    S.c (rvSum A f) Z = ∑ i ∈ A, S.c (f i) Z := by
  classical
  induction A using Finset.induction with
  | empty =>
    have h0 : rvSum (∅ : Finset α) f = rvZero := Subtype.ext (by simp [rvSum, rvZero])
    rw [h0, Finset.sum_empty, model_c_zero_left]
  | @insert i A hi ih =>
    have h1 : rvSum (insert i A) f = rvAdd (f i) (rvSum A f) :=
      Subtype.ext (by simp [rvSum, rvAdd, Finset.sum_insert hi])
    rw [h1, Finset.sum_insert hi, model_c_add_left, ih]

private lemma model_c_sum_right {α : Type*} (S : Model ι) (Z : RV ι) (A : Finset α) (f : α → RV ι) :
    S.c Z (rvSum A f) = ∑ i ∈ A, S.c Z (f i) := by
  rw [model_symm, model_c_sum_left]
  exact Finset.sum_congr rfl fun i _ => model_symm S (f i) Z

private lemma model_variance_eq (S : Model ι) (X : RV ι) : Var[RV.eval X; S.P] = S.c X X :=
  (covariance_self (rv_measurable X).aemeasurable).symm

private lemma model_law (S : Model ι) (X : RV ι) :
    HasLaw (RV.eval X) (gaussianReal 0 (S.c X X).toNNReal) S.P := by
  rw [← model_variance_eq S X]
  exact centered_law (S.normal X)

private lemma model_mgf_eq (S : Model ι) (X : RV ι) (r : ℝ) :
    mgf (RV.eval X) S.P r = exp (S.c X X * r ^ 2 / 2) := by
  rw [centered_mgf_eq (S.normal X), model_variance_eq]

private lemma coeffs [Fintype J] (L : StrongDual ℝ (J → ℝ)) :
    ∃ a : J → ℝ, ∀ x, L x = ∑ j, a j * x j := by
  classical
  let e (j : J) : J → ℝ := fun k => if j = k then 1 else 0
  refine ⟨fun j => L (e j), fun x => ?_⟩
  have h : x = ∑ j, x j • e j := by
    ext j
    simp [Finset.sum_apply, e]
  conv_lhs => rw [h, map_sum]
  simp [mul_comm]

private lemma sample_ext {P Q : Measure (Sample ι)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ (I : Finset ι) (a : I → ℝ),
      P.map (fun ω => ∑ j : I, a j * ω j) = Q.map (fun ω => ∑ j : I, a j * ω j)) :
    P = Q := by
  let F (I : Finset ι) : Measure (I → ℝ) := P.map I.restrict
  have hp : IsProjectiveLimit P F := fun _ => rfl
  apply hp.unique
  intro I
  unfold F
  symm
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨a, ha⟩ := coeffs L
  have e : L ∘ I.restrict = fun ω : Sample ι => ∑ j : I, a j * ω j := funext fun ω => ha _
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable I.measurable_restrict,
    Measure.map_map L.continuous.measurable I.measurable_restrict, e, h]

private lemma sample_ext_RV {P Q : Measure (Sample ι)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ X : RV ι, P.map (RV.eval X) = Q.map (RV.eval X)) :
    P = Q := by
  apply sample_ext
  intro I a
  have e : (fun ω => ∑ j : I, a j * ω j) = RV.eval (rvSum Finset.univ fun j : I => RV.smul (a j) (coord j.val)) := by
    funext ω
    rw [rvSum_eval]
    refine Finset.sum_congr rfl fun j _ => ?_
    rfl
  rw [e, h]

private lemma model_process (S : Model ι) (X : J → RV ι) :
    IsGaussianProcess (fun j => RV.eval (X j)) S.P := by
  have := S.prob
  refine ⟨fun I => ?_⟩
  let f (ω : Sample ι) (j : I) := RV.eval (X j) ω
  have m : Measurable f := measurable_pi_iff.mpr fun j => rv_measurable (X j)
  refine ⟨m.aemeasurable, ⟨fun L => ?_⟩⟩
  obtain ⟨a, ha⟩ := coeffs L
  have h : HasGaussianLaw L (S.P.map f) := by
    have e : L ∘ f = RV.eval (rvSum Finset.univ fun j : I => RV.smul (a j) (X j)) := by
      funext ω
      rw [Function.comp_apply, ha, rvSum_eval]
      refine Finset.sum_congr rfl fun j _ => rfl
    refine ⟨L.continuous.measurable.aemeasurable, ?_⟩
    rw [Measure.map_map L.continuous.measurable m, e]
    exact (S.normal _).gaussian.isGaussian_map
  exact h.map_eq_gaussianReal

private lemma model_families (S : Model ι) (T : Model κ) (X : J → RV ι) (Y : J → RV κ)
    (h : ∀ i j, S.c (X i) (X j) = T.c (Y i) (Y j)) :
    IdentDistrib (fun ω i => RV.eval (X i) ω) (fun ω i => RV.eval (Y i) ω) S.P T.P := by
  have := S.prob
  have := T.prob
  have mX : Measurable (fun ω i => RV.eval (X i) ω) := measurable_pi_iff.mpr fun i => rv_measurable (X i)
  have mY : Measurable (fun ω i => RV.eval (Y i) ω) := measurable_pi_iff.mpr fun i => rv_measurable (Y i)
  refine ⟨mX.aemeasurable, mY.aemeasurable, sample_ext ?_⟩
  intro I a
  have mlin : Measurable (fun x : Sample J => ∑ j : I, a j * x j) :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j.val)
  let SX : RV ι := rvSum Finset.univ fun j : I => RV.smul (a j) (X j)
  let SY : RV κ := rvSum Finset.univ fun j : I => RV.smul (a j) (Y j)
  have eX : (fun x : Sample J => ∑ j : I, a j * x j) ∘ (fun ω i => RV.eval (X i) ω) = RV.eval SX := by
    funext ω; rw [Function.comp_apply, rvSum_eval]; rfl
  have eY : (fun x : Sample J => ∑ j : I, a j * x j) ∘ (fun ω i => RV.eval (Y i) ω) = RV.eval SY := by
    funext ω; rw [Function.comp_apply, rvSum_eval]; rfl
  rw [Measure.map_map mlin mX, Measure.map_map mlin mY, eX, eY,
    (model_law S SX).map_eq, (model_law T SY).map_eq]
  have hcov : S.c SX SX = T.c SY SY := by
    simp only [SX, SY, model_c_sum_left, model_c_sum_right, model_c_smul_left, model_c_smul_right, h]
  rw [hcov]

private lemma model_indep {K : Type*} (S : Model ι) (X : J → RV ι) (Y : K → RV ι)
    (h : ∀ i j, S.c (X i) (Y j) = 0) :
    (fun ω i => RV.eval (X i) ω) ⟂ᵢ[S.P] (fun ω j => RV.eval (Y j) ω) := by
  have := S.prob
  refine IsGaussianProcess.indepFun_of_covariance_eq_zero ?_
    (fun i => (rv_measurable (X i)).aemeasurable)
    (fun j => (rv_measurable (Y j)).aemeasurable) h
  convert! model_process S (Sum.elim X Y) using 1
  funext i
  cases i <;> rfl

private lemma shift_meas (S : Model ι) (X : RV ι) : Measurable (S.shift X) := by
  unfold Model.shift
  exact measurable_pi_iff.mpr fun i => (measurable_pi_apply i).add_const _

private lemma eval_shift (S : Model ι) (X Y : RV ι) (ω : Sample ι) :
    RV.eval Y (S.shift X ω) = RV.eval Y ω + S.c Y X := by
  refine rv_induction (p := fun Y => RV.eval Y (S.shift X ω) = RV.eval Y ω + S.c Y X)
    (fun _ => rfl) ?_ ?_ ?_ Y
  · rw [rvZero_eval, rvZero_eval, model_c_zero_left]; ring
  · intro U V hU hV
    rw [rvAdd_eval, hU, hV, rvAdd_eval, model_c_add_left]; ring
  · intro r U hU
    rw [rvSmul_eval, hU, rvSmul_eval, model_c_smul_left, mul_add]

private lemma shift_law (S : Model ι) (X : RV ι) :
    S.P.map (S.shift X) = S.P.tilted (fun ω => RV.eval X ω) := by
  have := S.prob
  have h1 : (fun ω => (1 : ℝ) * RV.eval X ω) = fun ω => RV.eval X ω := by
    funext ω; exact one_mul _
  rw [← h1]
  have : IsProbabilityMeasure (S.P.tilted fun ω => (1 : ℝ) * RV.eval X ω) :=
    isProbabilityMeasure_tilted (centered_exp_int (S.normal X) 1)
  apply sample_ext_RV
  intro Y
  rw [Measure.map_map (rv_measurable Y) (shift_meas S X),
    show RV.eval Y ∘ S.shift X = fun ω => RV.eval Y ω + S.c Y X from funext (eval_shift S X Y)]
  have hmeasY : Measurable (fun ω => RV.eval Y ω + S.c Y X) :=
    (rv_measurable Y).add_const (S.c Y X)
  apply map_eq_mgf hmeasY.aemeasurable (rv_measurable Y).aemeasurable
  · intro t
    rw [mgf_add_const, model_mgf_eq]
    positivity
  intro t
  rw [mgf_add_const, model_mgf_eq, tilted_mgf]
  have hsum : ((1 : ℝ) • RV.eval X + t • RV.eval Y) = RV.eval (rvAdd X (RV.smul t Y)) := by
    funext ω; simp [rvAdd_eval, rvSmul_eval]
  rw [hsum, model_mgf_eq, model_mgf_eq, ← exp_add, ← exp_sub]
  congr 1
  simp only [model_c_add_left, model_c_add_right, model_c_smul_left, model_c_smul_right,
    model_symm S X Y]
  ring

private lemma prob_shift (S : Model ι) (X : RV ι) {A : Set (Sample ι)} (h : MeasurableSet A) :
    S.P.real (S.shift X ⁻¹' A) =
      ∫ ω in A, exp (RV.eval X ω - S.c X X / 2) ∂S.P := by
  have := S.prob
  have h1 : (fun ω => (1 : ℝ) * RV.eval X ω) = fun ω => RV.eval X ω := by
    funext ω; exact one_mul _
  rw [measureReal_def, ← Measure.map_apply (shift_meas S X) h, shift_law S X, ← h1,
    tilted_mul_apply_eq_ofReal_integral_mgf' h, model_mgf_eq, one_pow, mul_one]
  simp_rw [one_mul, ← exp_sub]
  exact ENNReal.toReal_ofReal (integral_nonneg (fun _ => (exp_pos _).le))

private lemma upper (S : Model ι) (X : RV ι) {A B : Set (Sample ι)} {u : ℝ} (h : MeasurableSet A)
    (high : ∀ ω ∈ A, S.c X X / 2 - RV.eval X ω ≤ u)
    (inc : ∀ ω, S.shift X ω ∈ A → ω ∈ B) :
    S.P.real A ≤ exp u * S.P.real B := by
  have := S.prob
  rw [← inv_mul_le_iff₀ (exp_pos _), ← exp_neg]
  calc
    exp (-u) * S.P.real A = ∫ _ in A, exp (-u) ∂S.P := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ S.P.real (S.shift X ⁻¹' A) := by
      rw [prob_shift S X h]
      refine setIntegral_mono_on (integrableOn_const ..) ?_ h
        (fun ω hw => exp_le_exp.mpr (by linarith [high ω hw]))
      simp_rw [exp_sub]
      apply Integrable.integrableOn
      apply Integrable.div_const
      simpa using centered_exp_int (S.normal X) 1
    _ ≤ _ := measureReal_mono (fun ω => inc ω)

private lemma lower (S : Model ι) (X : RV ι) {A B : Set (Sample ι)} {u : ℝ} (h : MeasurableSet A)
    (low : ∀ ω ∈ A, u ≤ -(S.c X X / 2) - RV.eval X ω)
    (inc : ∀ ω ∈ A, S.shift X ω ∈ B) :
    exp u * S.P.real A ≤ S.P.real B := by
  rw [← le_inv_mul_iff₀ (exp_pos _), ← exp_neg]
  refine upper S (RV.neg X) h (fun ω hw => ?_) ?_
  · rw [model_c_neg_left, model_c_neg_right, neg_neg, rvNeg_eval]
    linarith [low ω hw]
  · intro ω hw
    have e : S.shift X (S.shift (RV.neg X) ω) = ω := by
      funext i
      simp only [Model.shift, model_c_neg_right]
      ring
    exact e ▸ inc _ hw

private lemma chernoff (S : Model ι) (X : RV ι) {A : Set (Sample ι)} {u : ℝ}
    (high : ∀ ω ∈ A, S.c X X / 2 - RV.eval X ω ≤ u) :
    S.P.real A ≤ exp u := by
  have := S.prob
  let E := {ω | S.c X X / 2 - RV.eval X ω ≤ u}
  refine (measureReal_mono (show A ⊆ E from fun ω => high ω)).trans ?_
  have hE : MeasurableSet E :=
    measurableSet_le (measurable_const.sub (rv_measurable X)) measurable_const
  simpa using upper S X (A := E) (B := univ) (u := u) hE (fun _ h => h) (by simp)

private lemma chernoff_at (S : Model ι) (X : RV ι) {A : Set (Sample ι)} {a v : ℝ}
    (a0 : 0 ≤ a) (v0 : 0 < v) (var : S.c X X ≤ v) (high : ∀ ω ∈ A, a ≤ RV.eval X ω) :
    S.P.real A ≤ exp (-a ^ 2 / (2 * v)) := by
  refine chernoff S (RV.smul (a / v) X) (fun ω hw => ?_)
  rw [model_c_smul_left, model_c_smul_right, rvSmul_eval]
  calc
    a / v * (a / v * S.c X X) / 2 - a / v * RV.eval X ω
        ≤ a / v * (a / v * v) / 2 - a / v * a := by gcongr; exact high ω hw
    _ = -a ^ 2 / (2 * v) := by field_simp; ring

private lemma chernoff_abs (S : Model ι) (X : RV ι) {A : Set (Sample ι)} {a v : ℝ}
    (a0 : 0 ≤ a) (v0 : 0 < v) (var : S.c X X ≤ v) (high : ∀ ω ∈ A, a ≤ |RV.eval X ω|) :
    S.P.real A ≤ 2 * exp (-a ^ 2 / (2 * v)) := by
  have := S.prob
  rw [two_mul]
  have h : A ⊆ {ω | a ≤ RV.eval X ω} ∪ {ω | a ≤ RV.eval (RV.neg X) ω} :=
    fun ω hw => le_sup_iff.mp (high ω hw)
  refine (measureReal_mono h).trans ((measureReal_union_le ..).trans ?_)
  exact add_le_add
    (chernoff_at S X a0 v0 var (fun _ h => h))
    (chernoff_at S (RV.neg X) a0 v0 (by rw [model_c_neg_left, model_c_neg_right, neg_neg]; exact var)
      (fun _ h => h))

private lemma model_agree (S T : Model ι) (X : J → RV ι) {A : Set (Sample ι)}
    (h : ∀ i j, S.c (X i) (X j) = T.c (X i) (X j))
    (hA : MeasurableSet[sees X] A) : S.P.real A = T.P.real A := by
  obtain ⟨_, e, rfl⟩ := hA
  rw [measureReal_def, (model_families S T X X h).measure_mem_eq e]
  rfl

private lemma model_independent {K : Type*} (S : Model ι) (X : J → RV ι) (Y : K → RV ι)
    {A B : Set (Sample ι)} (h : ∀ i j, S.c (X i) (Y j) = 0)
    (hA : MeasurableSet[sees X] A) (hB : MeasurableSet[sees Y] B) :
    S.P.real (A ∩ B) = S.P.real A * S.P.real B := by
  obtain ⟨_, a, rfl⟩ := hA
  obtain ⟨_, b, rfl⟩ := hB
  simp only [measureReal_def, (model_indep S X Y h).measure_inter_preimage_eq_mul _ _ a b,
    ENNReal.toReal_mul]

private lemma model_shift_iff (S : Model ι) (X : J → RV ι) (Y : RV ι) {A : Set (Sample ι)}
    (h : ∀ i, S.c (X i) Y = 0) (hA : MeasurableSet[sees X] A) (ω : Sample ι) :
    S.shift Y ω ∈ A ↔ ω ∈ A := by
  obtain ⟨E, _, rfl⟩ := hA
  have heq : (fun j => RV.eval (X j) (S.shift Y ω)) = fun j => RV.eval (X j) ω := by
    funext j
    rw [eval_shift, h j]
    ring
  simp only [Set.mem_preimage, heq]

end ModelLemmas

end UpperWcGaussTiltChernoffProof

theorem Conjectures.Bsd.UpperWcGaussTiltChernoff : (Conjectures.Bsd.UpperWaveCV1.Gauss.WaveCGaussTiltChernoff) := by
  intro ι S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X
    exact UpperWcGaussTiltChernoffProof.shift_law S X
  · intro X A hA
    exact UpperWcGaussTiltChernoffProof.prob_shift S X hA
  · intro X A B u hA hhigh hinc
    exact UpperWcGaussTiltChernoffProof.upper S X hA hhigh hinc
  · intro X A B u hA hlow hinc
    exact UpperWcGaussTiltChernoffProof.lower S X hA hlow hinc
  · intro X A a v ha hv hvar hhigh
    exact UpperWcGaussTiltChernoffProof.chernoff_abs S X ha hv hvar hhigh
  · intro J T X A hcov hA
    exact UpperWcGaussTiltChernoffProof.model_agree S T X hcov hA
  · intro J K X Y A B hcov hA hB
    exact UpperWcGaussTiltChernoffProof.model_independent S X Y hcov hA hB
  · intro J X Y A hcov hA ω
    exact UpperWcGaussTiltChernoffProof.model_shift_iff S X Y hcov hA ω
