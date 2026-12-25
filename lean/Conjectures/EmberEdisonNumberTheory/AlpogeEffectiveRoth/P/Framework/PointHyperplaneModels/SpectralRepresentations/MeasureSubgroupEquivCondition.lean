module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.Shift

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}

structure MeasureSubgroupEquivCondition (X P₀ : PointHyperplaneModel a) (lo : ℝ) (D : Set ℝ) where
  E : ℝ → PointHyperplaneModel a
  Q : ℝ → PointHyperplaneModel a
  compatInProof : Compatible P₀ X
  base : ∀ t ∈ D, Compatible (E t) X
  hMem_14 : ∀ t ∈ D, Compatible (E t) P₀
  compat : ∀ s ∈ D, ∀ t ∈ D, Compatible (E s) (E t)
  mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (E s) (E t)
  supportIdentity : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → pairing (E s) (E t) = pairing (E s) (E s)
  bot : ∀ t ∈ D, t < lo → pairing (E t) (E t) = 0
  top : ∀ t ∈ D, p * lo ≤ t → Eqv (E t) P₀
  sum : ∀ t ∈ D, IsBoxSum P₀ (((p : ℝ≥0) - 1) • E t) (Q t)
  lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t)
  upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)

namespace MeasureSubgroupEquivCondition
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X P₀ : PointHyperplaneModel a} {lo : ℝ} {D : Set ℝ} (R : MeasureSubgroupEquivCondition X P₀ lo D)
theorem monoCompatLe {s t} (hs : s ∈ D) (ht : t ∈ D) (h : s ≤ t) : pairing (R.E s) (R.E s) ≤ pairing (R.E t) (R.E t) := by
  have h₁ := (R.mono s hs t ht h).leAddOfNonnegRightValueNonnegLe (R.compat s hs t ht) (topConstSmul _)
  rwa [R.supportIdentity s hs t ht h] at h₁
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem sumInProof_12 {t} (ht : t ∈ D) {W} (h₀ : Compatible P₀ W) (h : Compatible (R.E t) W) : Compatible (R.Q t) W :=
  (R.sum t ht).topBoxCondition h₀ (xIdentitySmul h _)

theorem differentiableAtIdentity {u : ℕ → ℝ} (hu : Antitone u) (hD : ∀ k, u k ∈ D) :
    ∃ Y, subfieldInProof_3 (fun k => R.E (u k)) Y ∧ ∀ W, (∀ k, Compatible (R.E (u k)) W) → Compatible Y W := by
  let G : ℕ → ℝ := fun k => pairing (R.E (u k)) (R.E (u k))
  have hG : Antitone G := fun i j h => R.monoCompatLe (hD j) (hD i) (hu h)
  have hlim := tendsto_atTop_ciInf hG ⟨0, by rintro _ ⟨k, rfl⟩; exact valueNonneg_76 _⟩
  have hCauchySeqEqBy : CauchySeq fun k => (R.E (u k)).f 0 := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (ε ^ 2) (by positivity)
    refine ⟨N, fun k hk => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have h₁ := (abs_lt.1 (hN k hk)).1
    rw [distEqAdd, R.supportIdentity _ (hD k) _ (hD N) (hu hk)]
    simp only [G] at h₁
    linarith
  obtain ⟨Y, h₁, h₂, h₃⟩ := existsLimSig _ (fun m k => R.compat _ (hD m) _ (hD k)) hCauchySeqEqBy
  exact ⟨Y, ⟨h₁, h₂⟩, h₃⟩

include R in
theorem wittVectorIdentity_32 (hD : Dense D) : ∃ R' : MeasureSubgroupEquivCondition X P₀ lo univ,
    ∀ t, ContinuousWithinAt (fun t => pairing (R'.E t) (R'.E t)) (Ici t) t := by
  choose u hu hCoeffEqMulValInv hut using fun t => hD.exists_seq_strictAnti_tendsto t
  choose E hE hEcImpl using fun t => R.differentiableAtIdentity (hu t).antitone fun k => (hCoeffEqMulValInv t k).2
  have uD : ∀ t k, u t k ∈ D := fun t k => (hCoeffEqMulValInv t k).2
  have unitsEqMul : ∀ t k, t < u t k := fun t k => (hCoeffEqMulValInv t k).1
  have ev : ∀ {t d}, t < d → ∀ᶠ k in atTop, u t k < d := fun {t d} h => (hut t).eventually (gt_mem_nhds h)
  have continuousGtFderiv : ∀ t, ∀ d ∈ D, Compatible (E t) (R.E d) := fun t d hd => hEcImpl t _ fun k => R.compat _ (uD t k) d hd
  have subalgebraMatrixOfReal : ∀ s t, Compatible (E s) (E t) := fun s t => hEcImpl s _ fun k => (continuousGtFderiv t _ (uD s k)).symm
  have c₀ : ∀ t, Compatible (E t) P₀ := fun t => hEcImpl t _ fun k => R.hMem_14 _ (uD t k)
  have isUnitComap : ∀ t m k, Compatible (R.E (u t m)) (R.E (u t k)) := fun t m k => R.compat _ (uD t m) _ (uD t k)
  have le₁ : ∀ t, ∀ d ∈ D, t < d → Le (E t) (R.E d) := fun t d hd h =>
    eventuallyAtTopLeAddLeft ((ev h).mono fun k hk => R.mono _ (uD t k) d hd hk.le) (isUnitComap t)
      (fun m _ => R.compat _ (uD t m) d hd) (fun _ _ => topConstSmul _) (hE t) (constIdentity_4 _)
  have le₂ : ∀ t, ∀ d ∈ D, d ≤ t → Le (R.E d) (E t) := fun t d hd h =>
    eventuallyAtTopLeAddLeft (.of_forall fun k => R.mono d hd _ (uD t k) (h.trans (unitsEqMul t k).le)) (fun _ _ => topConstSmul _)
      (fun _ k => R.compat d hd _ (uD t k)) (isUnitComap t) (constIdentity_4 _) (hE t)
  have hCompat_3 : ∀ t, ∀ d ∈ D, t < d → pairing (E t) (R.E d) = pairing (E t) (E t) := fun t d hd h =>
    tendsto_nhds_unique ((hE t).tendstoGtAtTop_4 _) ((hE t).tendstoGtAtTop_9.congr'
      ((ev h).mono fun k hk => (R.supportIdentity _ (uD t k) d hd hk.le).symm))
  have sq₁ : ∀ t, ∀ d ∈ D, t < d → pairing (E t) (E t) ≤ pairing (R.E d) (R.E d) := fun t d hd h =>
    le_of_tendsto (hE t).tendstoGtAtTop_9 ((ev h).mono fun k hk => R.monoCompatLe (uD t k) hd hk.le)
  have hs : ∀ t, Compatible P₀ (((p : ℝ≥0) - 1) • E t) := fun t => boxCondition (c₀ t).symm _
  have hQ : ∀ t, subfieldInProof_3 (fun k => R.Q (u t k)) (P₀.box _ (hs t)) := fun t =>
    subfieldInProof_61 (fun k => R.sum _ (uD t k)) (boxConditionBox _) (constIdentity_4 _) (limIdentity_2 tendsto_const_nhds (hE t))
  have hSumIdentity_27 : ∀ t k, Compatible (R.Q (u t k)) X := fun t k => R.sumInProof_12 (uD t k) R.compatInProof (R.base _ (uD t k))
  have hCompat : ∀ t m k, Compatible (R.Q (u t m)) (R.Q (u t k)) := fun t m k =>
    R.sumInProof_12 (uD t m) (R.sumInProof_12 (uD t k) (topConstSmul _) (R.hMem_14 _ (uD t k))).symm
      (R.sumInProof_12 (uD t k) (R.hMem_14 _ (uD t m)).symm (isUnitComap t k m)).symm
  let R' : MeasureSubgroupEquivCondition X P₀ lo univ :=
    { E := E
      Q := fun t => P₀.box _ (hs t)
      compatInProof := R.compatInProof
      base := fun t _ => hEcImpl t _ fun k => R.base _ (uD t k)
      hMem_14 := fun t _ => c₀ t
      compat := fun s _ t _ => subalgebraMatrixOfReal s t
      mono := fun s _ t _ h => by
        rcases h.eq_or_lt with rfl | h
        · exact Le.reflImpl _
        · obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
          exact (le₁ s d hd h₁).trans (le₂ t d hd h₂.le) (subalgebraMatrixOfReal s t)
      supportIdentity := fun s _ t _ h => by
        have := (hE t).tendstoGtAtTop_4 (E s)
        simp only [matrixIdentityEq_4 _ (E s), hCompat_3 s _ (uD t _) (h.trans_lt (unitsEqMul t _))] at this
        exact (tendsto_nhds_unique tendsto_const_nhds this).symm
      bot := fun t _ h => by
        obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
        exact le_antisymm ((sq₁ t d hd h₁).trans (R.bot d hd h₂).le) (valueNonneg_76 _)
      top := fun t _ h => by
        have h₁ := fun k => R.top _ (uD t k) (h.trans (unitsEqMul t k).le)
        obtain ⟨hf, hh⟩ := hE t
        simp only [(h₁ _).1] at hf
        simp only [(h₁ _).2] at hh
        exact ⟨(tendsto_nhds_unique tendsto_const_nhds hf).symm, (tendsto_nhds_unique tendsto_const_nhds hh).symm⟩
      sum := fun t _ => boxConditionBox _
      lower := fun t _ =>
        eventuallyAtTopLeAddLeft (.of_forall fun k => R.lower _ (uD t k)) (fun _ _ => (topConstSmul X).smul _ _)
          (fun _ k => xIdentitySmul (hSumIdentity_27 t k).symm _) (hCompat t)
          (limIdentity_2 ((continuous_real_toNNReal.tendsto _).comp ((hut t).min tendsto_const_nhds)) (constIdentity_4 X)) (hQ t)
      upper := fun t _ h =>
        eventuallyAtTopLeAddLeft (.of_forall fun k => R.upper _ (uD t k) (h.trans (unitsEqMul t k).le)) (hCompat t)
          (fun m _ => boxCondition (hSumIdentity_27 t m) _) (fun _ _ => (topConstSmul X).smul _ _) (hQ t)
          (limIdentity_2 ((continuous_real_toNNReal.tendsto _).comp ((hut t).const_mul _)) (constIdentity_4 X)) }
  refine ⟨R', fun t => tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs using hc.trans_le (R'.monoCompatLe trivial trivial hs)
  · obtain ⟨k, hk⟩ := ((hE t).tendstoGtAtTop_9.eventually (gt_mem_nhds hc)).exists
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (unitsEqMul t k))] with s hs using (sq₁ s _ (uD t k) hs).trans_lt hk
end MeasureSubgroupEquivCondition

end ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
