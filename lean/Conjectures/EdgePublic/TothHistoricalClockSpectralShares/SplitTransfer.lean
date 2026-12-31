import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.SplitThin

noncomputable section
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory Air495
open scoped Classical
namespace HC10
variable {d l m : ℕ} {β : ℝ} {q : E d l × ℝ → Fin m}

namespace Thin

lemma zavg_eq (hd : 3 ≤ d) (hβ : 0 < β) (F : Z d l → ℝ) (hm : Measurable F)
    (hb : ∃ C, ∀ z, |F z| ≤ C) : zAvg β F = ∫ w, F w ∂clocks d l β :=
  startAvg d l hd hβ F hm hb

def given (β : ℝ) (q : E d l × ℝ → Fin m) (f : Air495.Y → ℝ) (S : Finset (Fin m)) (z : Z d l) :=
  zAvg β (fun y => f (score (join q S z y)))

lemma given_eq (hd : 3 ≤ d) (hβ : 0 < β) (hq : Measurable q)
    (f : Air495.Y → ℝ) (hf : ∀ y, |f y| ≤ 1) (S : Finset (Fin m)) (z : Z d l) :
    given β q f S z = ∫ y, f (score (join q S z y)) ∂clocks d l β :=
  zavg_eq hd hβ (fun y => f (score (join q S z y)))
    ((scoreAny f).comp ((join_meas hq S).comp (measurable_const.prodMk measurable_id)))
    ⟨1, fun _ => hf _⟩

lemma given_meas (hd : 3 ≤ d) (hβ : 0 < β) (hq : Measurable q)
    (f : Air495.Y → ℝ) (hf : ∀ y, |f y| ≤ 1) (S : Finset (Fin m)) :
    Measurable (given β q f S) := by
  let _ := clockProb d l hd hβ
  rw [funext (given_eq hd hβ hq f hf S)]
  exact ((scoreAny f).comp (join_meas hq S)).stronglyMeasurable.integral_prod_right'.measurable

lemma given_bound (hd : 3 ≤ d) (hβ : 0 < β) (hq : Measurable q)
    (f : Air495.Y → ℝ) (hf : ∀ y, |f y| ≤ 1) (S : Finset (Fin m)) (z : Z d l) :
    |given β q f S z| ≤ 1 := by
  let _ := clockProb d l hd hβ
  rw [given_eq hd hβ hq f hf S z]
  exact intPay _ ((scoreAny f).comp ((join_meas hq S).comp (measurable_const.prodMk measurable_id)))
    (fun _ => hf _)

lemma projection (hd : 3 ≤ d) (hβ : 0 < β) (hq : Measurable q)
    (f : Air495.Y → ℝ) (hf : ∀ y, |f y| ≤ 1) (S : Finset (Fin m)) {w : Z d l} (hw : valid w) :
    proj (cells (mark d l β) (vol d l β) q) S (liftF f) (block q w) = given β q f S w := by
  let _ := markProb d l hd hβ
  have hm : Measurable (fun y : Vec m (Z d l) =>
      liftF f (fun j => if j ∈ S then block q w j else y j)) := by
    apply (lift_meas d l m f).comp
    apply Measurable.of_eval
    intro i
    by_cases h : i ∈ S
    · simp only [ite_eq_left h]
      exact measurable_const
    · simp only [ite_eq_right h]
      exact measurable_pi_apply i
  rw [proj, given_eq hd hβ hq f hf S w, ← split_law _ _ q (markVolPos d l hd hβ) hq,
    integral_map (block_meas q hq).aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [valid_append_ae hd hβ hw] with v hv
  have h := (flat_perm q (join q S w v)).symm
  rw [join_block q S w v] at h
  exact congrArg f (scorePerm _ _ h (join_valid q S hv)).symm

lemma diff_meas {A : Type} [MeasurableSpace A] (μ : Fin m → Measure A)
    [∀ j, IsProbabilityMeasure (μ j)] (S : Finset (Fin m)) {F : Vec m A → ℝ} (hF : Measurable F) :
    Measurable (fun x => (diff μ S F x)^2) := by
  refine Measurable.pow_const (Finset.measurable_fun_sum _ fun B _ => Measurable.const_mul ?_ _) _
  have hm : Measurable (fun p : Vec m A × Vec m A => fun i => if i ∈ B then p.1 i else p.2 i) := by
    apply Measurable.of_eval
    intro i
    by_cases h : i ∈ B
    · simp only [ite_eq_left h]
      exact (measurable_pi_apply i).comp measurable_fst
    · simp only [ite_eq_right h]
      exact (measurable_pi_apply i).comp measurable_snd
  exact (hF.comp hm).stronglyMeasurable.integral_prod_right'.measurable

def square (β : ℝ) (q : E d l × ℝ → Fin m) (f : Air495.Y → ℝ) (A : Finset (Fin m)) (w : Z d l) :=
  (∑ S ∈ A.powerset, (-1 : ℝ)^(A.card-S.card) * given β q f S w)^2

lemma square_avg (hd : 3 ≤ d) (hβ : 0 < β) (hq : Measurable q)
    (f : Air495.Y → ℝ) (hf : ∀ y, |f y| ≤ 1) (A : Finset (Fin m)) :
    (∫ x, (diff (cells (mark d l β) (vol d l β) q) A (liftF f) x)^2
      ∂Measure.pi (cells (mark d l β) (vol d l β) q)) = zAvg β (square β q f A) := by
  let _ := markProb d l hd hβ
  have hm : Measurable (square β q f A) :=
    Measurable.pow_const (Finset.measurable_fun_sum _ fun S _ =>
      (given_meas hd hβ hq f hf S).const_mul _) _
  have hb : ∃ C, ∀ w, |square β q f A w| ≤ C := by
    refine ⟨(A.powerset.card : ℝ)^2, fun w => ?_⟩
    rw [square, abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have hu : (A.powerset.card : ℝ) = ∑ _S ∈ A.powerset, (1 : ℝ) := by simp
    rw [hu]
    refine Finset.sum_le_sum fun S _ => ?_
    simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
      given_bound hd hβ hq f hf S w
  have hs : zAvg β (square β q f A) = ∫ w, square β q f A w ∂clocks d l β :=
    zavg_eq hd hβ (square β q f A) hm hb
  rw [hs, ← split_law _ _ q (markVolPos d l hd hβ) hq,
    integral_map (block_meas q hq).aemeasurable
      (diff_meas _ A (lift_meas d l m f)).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [clocks_valid d l hd hβ] with w hw
  simp only [diff, square, projection hd hβ hq f hf _ hw]

lemma rms_start (hd : 3 ≤ d) (hβ : 0 < β) (hq : Measurable q)
    (f : Air495.Y → ℝ) (hf : ∀ y, |f y| ≤ 1) :
    rms (cells (mark d l β) (vol d l β) q) (liftF f) =
      zAvg β (fun z : Z d l => (f (score z) - zAvg β (fun w : Z d l => f (score w)))^2) := by
  let C := ∫ w, f (score w) ∂clocks d l β
  have ha : zAvg β (fun w : Z d l => f (score w)) = C :=
    zavg_eq hd hβ (fun w : Z d l => f (score w)) (scoreAny f) ⟨1, fun _ => hf _⟩
  let g (y : Air495.Y) := (f y - C)^2
  have hg : ∀ y, |g y| ≤ (1+|C|)^2 := by
    intro y
    unfold g
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_left (hf y) _)) _
  rw [rms, ha, lift_avg hd hβ hq f ⟨1,hf⟩]
  exact (lift_avg hd hβ hq g ⟨_,hg⟩).trans
    (zavg_eq hd hβ (fun w : Z d l => g (score w)) (scoreAny g) ⟨_,fun _ => hg _⟩).symm

end Thin

theorem transfer_share (hd : 3 ≤ d) (hβ : 0 < β) (hq : Measurable q)
    (f : Air495.Y → ℝ) (hf : ∀ y, |f y| ≤ 1) :
    let F := fun z : Z d l => f (score z)
    let V0 := zAvg β (fun z => (F z - zAvg β F)^2)
    let cond := fun (A : Finset (Fin m)) (z : Z d l) =>
      let keep := fun p => decide (q p ∈ A)
      zAvg β (fun y => F (z.filter keep ++ y.filter (fun p => !(keep p))))
    let p := fun A : Finset (Fin m) => if A = ∅ then 0 else zAvg β (fun z =>
      (∑ U ∈ A.powerset, (-1:ℝ)^(A.card-U.card)*cond U z)^2)/V0
    let μ := cells (mark d l β) (vol d l β) q
    rms μ (liftF f) = V0 ∧ ∀ A, share μ (liftF f) A = p A := by
  refine ⟨Thin.rms_start hd hβ hq f hf, fun A => ?_⟩
  dsimp only
  rw [share, Thin.square_avg hd hβ hq f hf A, Thin.rms_start hd hβ hq f hf]
  rfl

end HC10
end
