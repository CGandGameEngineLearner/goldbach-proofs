module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.AlgebraMapIff

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.ToRealLeOfLeOfRealLeInfTheory
open ClosedSubmoduleSystem SubalgebraIsFractionRingCondition

theorem antitoneGt_3 {m : ℝ} (hm : 0 ≤ m) : Antitone fun b : ℝ => if b < 0 then m else 0 := fun x y h => by
  by_cases hy : y < 0
  · simp [hy, h.trans_lt hy]
  · simp only [hy, ite_false]
    positivity

theorem integralLeMul_5 {V l : ℝ → ℝ} {B φ : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B) (hφ : 0 ≤ φ)
    (anti : Antitone l) (inc : ∀ t, l t ≤ V t - V (t - φ)) {a c : ℝ} (h : a ≤ c) :
    ∫ t in a..c, l t ≤ φ * (B - V (a - φ)) := by
  have int : ∀ x y, IntervalIntegrable V volume x y := fun _ _ => mono.intervalIntegrable
  have isIntegralIff : IntervalIntegrable (fun t => V (t - φ)) volume a c :=
    Monotone.intervalIntegrable fun _ _ h => mono (sub_le_sub_right h φ)
  have sum := intervalIntegral.integral_mono_on h anti.intervalIntegrable ((int a c).sub isIntegralIff) fun t _ => inc t
  rw [intervalIntegral.integral_sub (int a c) isIntegralIff, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm (int _ _) (int _ _) (int _ _),
    intervalIntegral.integral_symm (a - φ) a, intervalIntegral.integral_symm (c - φ) c] at sum
  have top := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self c hφ) (int _ _) intervalIntegrable_const
    fun t _ => le t
  have bottomImpl := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self a hφ) intervalIntegrable_const
    (int _ _) fun t ht => mono ht.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at top bottomImpl
  linarith

theorem integralLeB_2 {V l : ℝ → ℝ} {B φ m : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B)
    (hφ : 0 < φ) (hm : 0 ≤ m) (tail : Tendsto (fun t => V (-t) + t * m) atTop (𝓝 0)) (anti : Antitone l)
    (inc : ∀ t, l t ≤ V t - V (t - φ)) (int : Integrable fun t => l t / φ - if t < 0 then m else 0) :
    (∫ t, (l t / φ - if t < 0 then m else 0)) - m * φ ≤ B := by
  have lim := intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id
  have lim' := (tail.comp (tendsto_atTop_add_const_right _ φ tendsto_id)).const_sub (B + m * φ)
  rw [sub_zero] at lim'
  refine sub_le_iff_le_add.2 (le_of_tendsto_of_tendsto lim lim' ((eventually_ge_atTop 0).mono fun c hc => ?_))
  have hc' : -c ≤ 0 := neg_nonpos.2 hc
  have main := integralLeMul_5 mono le hφ.le anti inc (hc'.trans hc)
  rw [← div_le_iff₀' hφ, ← neg_add'] at main
  simp only [id, Function.comp_apply]
  rw [intervalIntegral.integral_sub (anti.intervalIntegrable.div_const φ) (antitoneGt_3 hm).intervalIntegrable,
    stepEqIoc hc' hc (antitoneGt_3 hm), intervalIntegral.integral_div]
  linarith

variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {n S : T.Sub ι}

private def integralIdentity_33 (n : T.Sub ι) (t : ℝ) : ℝ := T.toLatticeSystem.logIndex (n ⊓ T.scale (-t) (T.o.pow ι))

private theorem infMemMem (hn : n ∈ T.L ι) (t : ℝ) : n ⊓ T.scale t (T.o.pow ι) ∈ T.L ι :=
  (T.L ι).inf_mem hn (hSTendstoMem t (T.pow_mem ι))

private theorem monotoneInProof_38 (hn : n ∈ T.L ι) : Monotone (integralIdentity_33 n) := fun _ _ h =>
  integralIdentityBound (infMemMem hn _) (infMemMem hn _) (inf_le_inf_left n (subAddCancelSubNonnegLe (neg_le_neg h) hSSIdentityMem))

private theorem subBound_47 (hn : n ∈ T.L ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t φ : ℝ}
    (le : T.scale (-t) S ≤ n) (hφ : 0 ≤ φ) : T.normLeN S φ ≤ integralIdentity_33 n t - integralIdentity_33 n (t - φ) := by
  have low : T.scale (-(t - φ)) (T.o.pow ι) ≤ T.scale (-t) (T.o.pow ι) := subAddCancelSubNonnegLe (by linarith) hSSIdentityMem
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (monotoneInProof_38 hn (sub_le_self t hφ))) ?_
  rw [integralIdentity_33, integralIdentity_33, ← relEqENNReal_12 (infMemMem hn _) (infMemMem hn _) (inf_le_inf_left n low),
    ← relEqENNReal (-t) hS (toRealAddMem φ), addIdentity_61, show -t + φ = -(t - φ) by ring]
  refine (T.relBound_3 (le_inf le ((monotoneInProof _ hS hSSIdentityMem).2 ho)) _).trans_eq (T.relIdentity_3 ?_)
  rw [← inf_assoc, inf_right_comm n _ n, inf_idem]

private theorem tendstoGtCard_3 (hn : n ∈ T.L ι) :
    Tendsto (fun t => integralIdentity_33 n (-t) + t * Fintype.card ι) atTop (𝓝 0) := by
  have lim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails n hn) (fun _ => zero_le)
      fun _ => le_add_self)
  simpa only [ENNReal.toReal_zero, neg_zero] using lim.neg.congr fun t => by
    have ht := hSTendstoMem t (T.pow_mem ι)
    rw [Function.comp_apply, ← T.rel_inf, inf_comm, relEqENNReal_12 ht (infMemMem hn t) inf_le_right,
      ENNReal.toReal_ofReal (sub_nonneg.2 (integralIdentityBound ht (infMemMem hn t) inf_le_right)), integralIdentityIdentity_6 t (T.pow_mem ι),
      LatticeSystem.integralIdentityEqZero, integralIdentity_33, neg_neg]
    ring

theorem cardBound_73 (hn : n ∈ T.L ι) {A : ℝ → T.Sub ι} (hA : ∀ b, A b ∈ T.C ι)
    (ho : ∀ b, A b ≤ T.o.pow ι) (anti : Antitone A) (le : ∀ b, T.scale (-b) (A b) ≤ n) {φ : ℝ} (hφ : 0 < φ)
    (int : Integrable fun b => T.normLeN (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    (∫ b, (T.normLeN (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0)) - Fintype.card ι * φ ≤
      T.toLatticeSystem.logIndex n :=
  integralLeB_2 (monotoneInProof_38 hn) (fun _ => integralIdentityBound hn (infMemMem hn _) inf_le_left) hφ
    (Nat.cast_nonneg _) (tendstoGtCard_3 hn) (fun x _ h => eNNRealToRealMonoLe (ho x) (anti h) hφ.le)
    (fun b => subBound_47 hn (hA b) (ho b) (le b) hφ.le) int

end ArithmeticProofFramework.ToRealLeOfLeOfRealLeInfTheory
