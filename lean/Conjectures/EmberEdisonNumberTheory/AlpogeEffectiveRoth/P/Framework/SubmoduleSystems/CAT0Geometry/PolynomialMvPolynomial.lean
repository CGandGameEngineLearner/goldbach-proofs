module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.FilterEqLim
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.SupportLeUniv
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.UnivEqProj
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.CAT0Ultralimits.MetricSpaceDist

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]
open RadialMetricAction
def DegMatrixCondition (deg : L → EReal) (h : L2Filtration L) : Prop :=
  (∀ S, deg S ≤ (conePairing (ofLatticeElement S) h : ℝ)) ∧ ∀ a, deg (h.step a) = (conePairing (ofLatticeElement (h.step a)) h : ℝ)
structure DegERealBotData (deg : L → EReal) : Prop where
  bot : deg ⊥ = 0
  top : deg ⊤ ≠ ⊥
  ne_top : ∀ a, deg a ≠ ⊤
  sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)
  existsIdealWellFoundedGt : @UpperSemicontinuous L _ (RealValuedLattice.metricSpaceInProof (L := L)).toUniformSpace.toTopologicalSpace _ deg
private theorem DegERealBotData.degBoundInProof_8 {deg : L → EReal} (hd : DegERealBotData deg) : ∃ P : Sublattice L, (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧
    ∀ a ∈ P, ∀ b ∈ P, (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have fin : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := fun a b ha hb =>
    EReal.add_ne_bot_iff.1 (ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (hd.sup a b))
  refine ⟨⟨{S | deg S ≠ ⊥}, fun a ha b hb => (fin a b ha hb).1, fun a ha b hb => (fin a b ha hb).2⟩,
    fun _ => .rfl, fun a ha b hb => ?_⟩
  have := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).1, ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).2] at this
  exact_mod_cast this
private theorem DegERealBotData.eRealLeDeg {deg : L → EReal} (hd : DegERealBotData deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, RealValuedLattice.rankDistance S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) : (c : EReal) ≤ deg T := by
  let _ := RealValuedLattice.metricSpaceInProof (L := L)
  by_contra! lt
  obtain ⟨c', h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.1 lt
  obtain ⟨δ, hδ, isOpenMemTarget⟩ := Metric.eventually_nhds_iff.1 (hd.existsIdealWellFoundedGt T c' h₁)
  obtain ⟨S, h₃, h₄⟩ := h (min δ (c - c')) (lt_min hδ (sub_pos.2 (EReal.coe_lt_coe_iff.1 h₂)))
  have := EReal.coe_lt_coe_iff.1 (h₄.trans (isOpenMemTarget (h₃.trans_le (min_le_left _ _))))
  linarith [min_le_right δ (c - c')]
theorem DegERealBotData.degBoundInProof_10 {deg : L → EReal} (hd : DegERealBotData deg) (B : ℝ) (hB : ∀ x : L2Filtration L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → integratedDegree (fun S => (deg S).toReal) x ≤ B * radius x) :
    ∃ h : L2Filtration L, DegMatrixCondition deg h ∧ radius h ≤ |B| := by
  obtain ⟨P, mem, sup⟩ := hd.degBoundInProof_8
  have coe : ∀ S ∈ P, ((deg S).toReal : EReal) = deg S := fun S hS => EReal.coe_toReal (hd.ne_top S) ((mem S).1 hS)
  have hB' : ∀ x : L2Filtration L, (Set.range x.step).Finite → (∀ a, x.step a ∈ P) →
      integratedDegree (fun S => (deg S).toReal) x ≤ B * radius x := fun x hx hx' => hB x hx fun a => (mem _).1 (hx' a)
  have bot : ⊥ ∈ P := (mem _).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (mem _).2 hd.top
  have h0 : (deg ⊥).toReal = 0 := by simp [hd.bot]
  have real : ValBotLintegralLiminfLeTheory.SublatticeBotMemTopMemIioData P fun S => (deg S).toReal := by
    refine ⟨bot, top, h0, sup, fun T c isOpenMemTarget => ?_, |B| * √(totalRank L), fun S hS => ?_⟩
    · have le : (c : EReal) ≤ deg T := hd.eRealLeDeg fun ε hε =>
        let ⟨S, hS, h₁, h₂⟩ := isOpenMemTarget ε hε
        ⟨S, h₁, (EReal.coe_lt_coe_iff.2 h₂).trans_eq (coe S hS)⟩
      have hT : T ∈ P := (mem T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) le)
      exact ⟨hT, EReal.coe_le_coe_iff.1 (le.trans_eq (coe T hT).symm)⟩
    · exact (ValBotLintegralLiminfLeTheory.mulBoundInProof_101 h0 bot top hB' hS).trans (mul_le_mul (le_abs_self B)
        (Real.sqrt_le_sqrt (leTopOrdNonnegLe S)) (Real.sqrt_nonneg _) (abs_nonneg B))
  obtain ⟨h, le, eq, norm⟩ := real.filterEqLim hB'
  refine ⟨h, ⟨fun S => ?_, fun a => by rw [← (eq a).2, coe _ (eq a).1]⟩, norm⟩
  rcases eq_or_ne (deg S) ⊥ with e | e
  · rw [e]; exact bot_le
  · exact (coe S ((mem S).2 e)).ge.trans (EReal.coe_le_coe_iff.2 (le S ((mem S).2 e)))
private theorem eRealEqSum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]
theorem degBoundInProof_10 (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (existsIdealWellFoundedGt : @UpperSemicontinuous L _ (RealValuedLattice.metricSpaceInProof (L := L)).toUniformSpace.toTopologicalSpace _ deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : L2Filtration L), Antitone S →
      (∀ z, conePairing z x = ∑ i, w i * conePairing z (ofLatticeElement (S i)) - c * z.firstMoment) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * radius x : ℝ)) :
    ∃ h : L2Filtration L, DegMatrixCondition deg h := by
  refine (DegERealBotData.degBoundInProof_10 ⟨h0, h1, hT, sup, existsIdealWellFoundedGt⟩ B fun x fin hx => ?_).imp fun _ => And.left
  obtain ⟨n, β, hβ, top, chain⟩ := strictMonoEqStep fin
  let w : Fin (n + 1) → ℝ≥0 := Fin.cons (β 0).toNNReal fun i => (β i.succ - β i.castSucc).toNNReal
  have sum : ∀ f : L → ℝ, f ⊥ = 0 →
      integratedDegree f x = ∑ i, w i * f (x.step (β i)) - (-β 0).toNNReal * f ⊤ := fun f hf => by
    rw [ValBotLintegralLiminfLeTheory.succIdentity_4 hβ top chain fin hf, Fin.sum_univ_succ, top]
    simp only [w, Fin.cons_zero, Fin.cons_succ, Real.coe_toNNReal',
      fun i : Fin n => max_eq_left (sub_nonneg.2 (hβ i.castSucc_lt_succ).le)]
    linear_combination -f ⊤ * max_zero_sub_max_neg_zero_eq_self (β 0)
  have key := hB (n + 1) (fun i => x.step (β i)) w (-β 0).toNNReal x (x.anti.comp_monotone hβ.monotone) fun z => by
    rw [matrixIdentity, degIdentityTopIdentityGt, sum _ (ValBotLintegralLiminfLeTheory.matrixEqZero_16 z), topIdentity_3]
    simp only [matrixIdentity z]
  rw [sum _ (by simp [h0]), ← EReal.coe_le_coe_iff]
  refine le_of_eq_of_le ?_ key
  rw [EReal.coe_sub, ← eRealEqSum, EReal.coe_mul, EReal.coe_toReal (hT _) h1]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, EReal.coe_toReal (hT _) (hx _)])
def polynomialMvPolynomial_2 (deg : L → EReal) (h x : L2Filtration L) : ℝ≥0∞ :=
  ∫⁻ a, (((conePairing (ofLatticeElement (x.step a)) h : ℝ) : EReal) - deg (x.step a)).toENNReal
variable {deg totalDegreeLeMul : L → EReal} {h h' : L2Filtration L}
theorem DegMatrixCondition.addEqRange (H : DegMatrixCondition deg h)
    (existsIdealWellFoundedGt : @UpperSemicontinuous L _ (RealValuedLattice.metricSpaceInProof (L := L)).toUniformSpace.toTopologicalSpace _ deg) :
    deg ⊤ = (h.firstMoment : ℝ) := by
  let _ := RealValuedLattice.metricSpaceInProof (L := L)
  refine le_antisymm (topIdentity_3 h ▸ H.1 ⊤) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  have d1 : Tendsto (fun n : ℕ => RealValuedLattice.rankDistance (h.step (-n)) ⊤) atTop (𝓝 0) := by
    simpa only [RealValuedLattice.subIdentity_3 le_top, totalRank, sub_self] using (tendstoGtStep_4 h).const_sub (totalRank L)
  have lim : Tendsto (fun n : ℕ => conePairing (ofLatticeElement (h.step (-n))) h) atTop (𝓝 h.firstMoment) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => topIdentity_3 h ▸ matrixTopIdentity (h.step (-n)) ⊤ h) ?_)
    simpa using d1.sqrt.const_mul (radius h)
  refine le_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp lim) ?_
  filter_upwards [(tendsto_iff_dist_tendsto_zero.2 d1).eventually (existsIdealWellFoundedGt ⊤ c hc)] with n hn
  exact (H.2 _).ge.trans hn.le
private theorem eRealIff {e : ℝ} {g : EReal} {r : ℝ} (hr : 0 ≤ r) :
    ((e : EReal) - g).toENNReal ≤ ENNReal.ofReal r ↔ ((e - r : ℝ) : EReal) ≤ g := by
  induction g with
  | bot => simp [-EReal.coe_sub]
  | top => simp
  | coe g => rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ENNReal.ofReal_le_ofReal_iff hr, EReal.coe_le_coe_iff,
      sub_le_comm]
private theorem DegMatrixCondition.matrixGt_61 (hd : DegERealBotData deg) (H : DegMatrixCondition deg h) :
    ValBotLintegralLiminfLeTheory.BotTopRankBoundLiminfData fun S => (((conePairing (ofLatticeElement S) h : ℝ) : EReal) - deg S).toENNReal := by
  refine ⟨by simp [ValBotLintegralLiminfLeTheory.matrixEqZero_16, hd.bot], by simp [H.addEqRange hd.existsIdealWellFoundedGt, topIdentity_3], ?_⟩
  let _ := RealValuedLattice.metricSpaceInProof (L := L)
  have cont : Continuous fun S : L => conePairing (ofLatticeElement S) h := continuous_iff_continuousAt.2 fun T => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun S => matrixTopIdentity S T h) ?_)
    have lim : Tendsto (fun S => RealValuedLattice.rankDistance S T) (𝓝 T) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
    simpa using lim.sqrt.const_mul (radius h)
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_
  induction c with
  | top => simp
  | coe r =>
    convert (upperSemicontinuous_iff_IsClosed_hypograph.1 hd.existsIdealWellFoundedGt).preimage
      (continuous_id.prodMk (continuous_coe_real_ereal.comp (cont.sub (continuous_const (y := (r : ℝ)))))) using 1
    ext S
    simpa using eRealIff r.coe_nonneg
theorem DegMatrixCondition.lowerSemicontinuousDeg (hd : DegERealBotData deg) (H : DegMatrixCondition deg h) : LowerSemicontinuous (polynomialMvPolynomial_2 deg h) :=
  (H.matrixGt_61 hd).lowerSemicontinuousInProof_2
theorem DegMatrixCondition.rangeLtDeg (hd : DegERealBotData deg) (H : DegMatrixCondition deg h) (x : L2Filtration L) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : L2Filtration L, (Set.range y.step).Finite ∧ (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < ε ∧ polynomialMvPolynomial_2 deg h y ≤ polynomialMvPolynomial_2 deg h x := (H.matrixGt_61 hd).existsIsAlgebraicEval x hε
end L2Filtration

end ArithmeticProofFramework
