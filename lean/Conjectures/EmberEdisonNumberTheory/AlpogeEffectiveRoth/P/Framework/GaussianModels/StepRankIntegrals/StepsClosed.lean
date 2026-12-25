module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.ExistsLogCard

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub RadialMetricAction

namespace FiniteMassSubmoduleSystem
section Classes
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {𝒲 matrixSub_16 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

def StepCondition_5 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (y : M.F) : Prop := ∀ a, y.step a ∈ 𝒲 Unit

theorem StepCondition_5.aevalIff (c : SubmoduleSystem.ClosedImpl 𝒲) : StepCondition_5 𝒲 0 := fun a => by
  rw [L2Filtration.stepEqBot]
  split_ifs
  exacts [c.coneInProof_10 Unit, c.bot Unit]
theorem StepCondition_5.smul (c : SubmoduleSystem.ClosedImpl 𝒲) {y : M.F} (hy : StepCondition_5 𝒲 y) (t : ℝ≥0) : StepCondition_5 𝒲 (t • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RadialMetricAction.valueEqZero_3]; exact StepCondition_5.aevalIff c
  · exact fun a => L2Filtration.stepBoundInProof ht y a ▸ hy _
theorem StepCondition_5.mvPolynomialPolynomial_2 (C : M.SubAntiAntitoneCastSuccLeSuccData) (c : Fin C.n → ℝ) {y : M.F} (hy : StepCondition_5 𝒲 y) :
    StepCondition_5 (C.subInProof_113 𝒲) (C.mvPolynomialPolynomial_2 c y) := fun _ => ⟨_, fun _ => hy _, rfl⟩
theorem StepCondition_5.stepCondition_4 (C : M.SubAntiAntitoneCastSuccLeSuccData) {y : M.F} (hy : StepCondition_5 𝒲 y) : StepCondition_5 (C.subInProof_118 𝒲) (C.stepCondition_4 y) :=
  fun _ => ⟨_, hy _, rfl⟩

def SubAntiAntitoneCastSuccLeSuccData.StepSubmoduleSystemCondition (C : M.SubAntiAntitoneCastSuccLeSuccData) (z : M.F) : Prop := ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a
theorem SubAntiAntitoneCastSuccLeSuccData.StepSubmoduleSystemCondition.zModIff {C : M.SubAntiAntitoneCastSuccLeSuccData} {z : M.F} (hC : C.StepSubmoduleSystemCondition z) (c : SubmoduleSystem.ClosedImpl 𝒲) (hz : StepCondition_5 𝒲 z) (j) :
    C.c j ∈ 𝒲 Unit := by
  rcases hC j with e | e | ⟨a, e⟩ <;> rw [e]
  exacts [c.coneInProof_10 Unit, c.bot Unit, hz a]
theorem existsExactsInl (T : M.F) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ (C : M.SubAntiAntitoneCastSuccLeSuccData) (c : Fin C.n → ℝ), C.StepSubmoduleSystemCondition T ∧ radius (C.mvPolynomialPolynomial_2 c (ϱ • T)) ≤ η := by
  obtain ⟨C, c, hC, hc⟩ := stepBoundInProof_23 (ϱ • T) hη
  refine ⟨C, c, fun j => ?_, hc⟩
  rcases hC j with e | e | ⟨a, e⟩
  exacts [.inl e, .inr (.inl e), by
    rcases eq_or_ne ϱ 0 with rfl | h
    · rw [e, RadialMetricAction.valueEqZero_3, L2Filtration.stepEqBot]
      split_ifs <;> simp
    · exact .inr (.inr ⟨_, e.trans (L2Filtration.stepBoundInProof h T a)⟩)]

variable (h : M.Indep 𝒲 matrixSub_16) (c : SubmoduleSystem.ClosedImpl 𝒲) (c' : SubmoduleSystem.ClosedImpl matrixSub_16)
include h c c'
theorem Indep.elimShiftEq {x y z : M.F} (hx : StepCondition_5 𝒲 x) (hy : StepCondition_5 𝒲 y) (hz : StepCondition_5 matrixSub_16 z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine L2Filtration.zIdentityAddIdentityEq fun s a t => ?_
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s hb ih =>
    have mem : (s.sup fun b => x.step b ⊓ y.step (a - b)) ∈ 𝒲 Unit :=
      Finset.sup_induction (c.bot Unit) c.sup fun _ _ => c.inf _ (hx _) _ (hy _)
    have e := h.supLeInfLeInfRightEq c c' (c.inf _ (hx b) _ (hy (a - b))) mem (hz t)
    rw [nIdentity] at e
    rw [Finset.sup_cons, Finset.sup_cons, e]
    exact sup_le_sup_left ih _

variable {C : M.SubAntiAntitoneCastSuccLeSuccData} (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include hC
theorem SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_6 (l : Fin C.n → ℝ) {y z : M.F} (hy : StepCondition_5 𝒲 y) (hz : StepCondition_5 matrixSub_16 z) :
    C.mvPolynomialPolynomial_2 l (y ⊞₂ z) = C.mvPolynomialPolynomial_2 l y ⊞₂ C.stepCondition_4 z := by
  rw [← C.lBound, C.addIdentity_73 l 0 fun j a b => SubAntiAntitoneCastSuccLeSuccData.lowInfLeInfLeftLe h c c' hC j (hy a) (hz b), add_zero]
theorem SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_9 {y z : M.F} (hy : StepCondition_5 matrixSub_16 y) (hz : StepCondition_5 matrixSub_16 z) :
    C.stepCondition_4 (y ⊞₂ z) = C.stepCondition_4 y ⊞₂ C.stepCondition_4 z := by
  refine (L2Filtration.zIdentity_6 (fun a b => ?_) (by simp only [C.stepConditionIdentity_5, L2Filtration.addIdentity, le_refl])).symm
  rw [C.stepConditionEqStep, C.stepConditionEqStep, C.stepConditionEqStep, ← SubAntiAntitoneCastSuccLeSuccData.monotoneMapInfLeEq_2 h c c' hC (hy a) (hz b)]
  exact (C.subInProof_32 Unit).monotone (L2Filtration.stepBoundInProof_3 y z a b)
end Classes

section Degree
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  {v : Matrix ρ κ ℤ} (hm : M.mass = 1) (hvImpl : GaussianRealCondition v) (C : M.SubAntiAntitoneCastSuccLeSuccData) (l : Fin C.n → ℝ)
include hm

theorem SubAntiAntitoneCastSuccLeSuccData.subZeroSubLe {V : M.F} (hV : V.firstMoment = 0) : |C.existsLogCard l| ≤ radius (C.mvPolynomialPolynomial_2 l V) := by
  have := L2Filtration.sqEqSqValueNonnegLe (L := C.grImpl.Sub Unit) (C.topIdentityBotLeEq.trans hm) (C.mvPolynomialPolynomial_2 l V)
  rwa [C.subIdentity_54, hV, zero_sub, abs_neg] at this

include hvImpl
theorem SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_8 (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => C.mvPolynomialPolynomial_2 l (y i)) β = jd v (fun i => C.stepCondition_4 (y i)) β - Fintype.card ρ * C.existsLogCard l := by
  have h₁ := cardBound_27 (C.topIdentityBotLeEq.trans hm) hvImpl (C.mvPolynomialPolynomial_2 l 0) (fun i => C.mvPolynomialPolynomial_2 0 (y i)) β
  have h₂ := cardBound_27 (C.topIdentityBotLeEq.trans hm) hvImpl (C.mvPolynomialPolynomial_2 (-l) 0) (fun i => C.mvPolynomialPolynomial_2 l (y i)) β
  have e : C.existsLogCard (-l) = -C.existsLogCard l := by simp [SubAntiAntitoneCastSuccLeSuccData.existsLogCard]
  simp only [C.addIdentity_248, add_zero, neg_add_cancel, C.subIdentity_54, L2Filtration.valueEqZero_6, e] at h₁ h₂
  simp only [C.lBound] at h₁ h₂
  linarith

variable {η : ℝ} (hη : |C.existsLogCard l| ≤ η)
include hη
theorem SubAntiAntitoneCastSuccLeSuccData.cardBound_206 (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => C.mvPolynomialPolynomial_2 l (y i)) β ≤ jd v y β + Fintype.card ρ * η := by
  have h₁ : jd v (fun i => C.stepCondition_4 (y i)) β ≤ jd v y β := integralMonoIntegrableLe hm hvImpl C.mapLeCellBound y β
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).1 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.stepConditionIdentity_8 hm hvImpl]
  linarith
theorem SubAntiAntitoneCastSuccLeSuccData.cardBound_218 {T : M.F} (hT : T.firstMoment = 0) (sumLeMul : ∀ a, T.rankMeasure {a} = 0) (hC : C.StepSubmoduleSystemCondition T) (y : κ → M.F)
    (β : κ → ℝ) {L : ℝ} (hL : ∀ τ : ℝ≥0, L ≤ jd v (fun i => τ • T ⊞₂ y i) β) :
    L - Fintype.card ρ * η ≤ jd v (fun i => C.mvPolynomialPolynomial_2 l (y i)) β := by
  have h₁ : L ≤ jd v (fun i => C.stepCondition_4 (y i)) β := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨τ, hτ⟩ := (atTopGe hm hvImpl hT sumLeMul C hC y β ε hε).exists
    exact (hL τ).trans hτ
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).2 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.stepConditionIdentity_8 hm hvImpl]
  linarith
end Degree

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {𝒲 matrixSub_16 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

structure SubMassClosedStepsData (𝒲 matrixSub_16 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (T T' : M.F) (ϱ : ℝ≥0) (η : ℝ) where
  N : FiniteMassSubmoduleSystem.{u} K
  mass : N.mass = 1
  𝒱 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  subInProof_60 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  closed : SubmoduleSystem.ClosedImpl 𝒱
  closed' : SubmoduleSystem.ClosedImpl subInProof_60
  indep : N.Indep 𝒱 subInProof_60
  G : M.F → N.F
  G' : M.F → N.F
  steps : ∀ y, StepCondition_5 𝒲 y → StepCondition_5 𝒱 (G y)
  steps' : ∀ y, StepCondition_5 matrixSub_16 y → StepCondition_5 subInProof_60 (G' y)
  small : radius (G (ϱ • T)) ≤ η
  qNeAeval : radius (G' (ϱ • T')) ≤ η
  upper : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, GaussianRealCondition v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, StepCondition_5 𝒲 (y i)) → (∀ i, StepCondition_5 matrixSub_16 (y' i)) →
      jd v (fun i => G (y i) ⊞₂ G' (y' i)) β ≤ jd v (fun i => y i ⊞₂ y' i) β + 2 * (Fintype.card ρ * η)
  lower : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, GaussianRealCondition v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, StepCondition_5 𝒲 (y i)) → (∀ i, StepCondition_5 matrixSub_16 (y' i)) →
      (∀ (σ : ℝ≥0) i, StepCondition_5 matrixSub_16 (σ • T' ⊞₂ y' i)) → ∀ L : ℝ,
      (∀ τ σ : ℝ≥0, L ≤ jd v (fun i => (τ • T ⊞₂ y i) ⊞₂ (σ • T' ⊞₂ y' i)) β) →
      L - 2 * (Fintype.card ρ * η) ≤ jd v (fun i => G (y i) ⊞₂ G' (y' i)) β

theorem hCHl (hm : M.mass = 1) (h : M.Indep 𝒲 matrixSub_16) (c : SubmoduleSystem.ClosedImpl 𝒲) (c' : SubmoduleSystem.ClosedImpl matrixSub_16) {T T' : M.F}
    (hT : StepCondition_5 𝒲 T) (hT' : StepCondition_5 matrixSub_16 T') (m₀ : T.firstMoment = 0) (m₀' : T'.firstMoment = 0) (sumLeMul : ∀ a, T.rankMeasure {a} = 0)
    (na' : ∀ a, T'.rankMeasure {a} = 0) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) : Nonempty (SubMassClosedStepsData 𝒲 matrixSub_16 T T' ϱ η) := by
  obtain ⟨C, l, hC, hl⟩ := existsExactsInl T ϱ hη
  obtain ⟨C', l', hC', hl'⟩ := existsExactsInl (C.stepCondition_4 T') ϱ hη
  have maxInProof_6 := hC.zModIff c hT
  have hm₁ := C.topIdentityBotLeEq.trans hm
  have h₁ : C.grImpl.Indep (C.subInProof_118 matrixSub_16) (C.subInProof_113 𝒲) := Indep.symm (SubAntiAntitoneCastSuccLeSuccData.indepInProof_18 h c maxInProof_6)
  have c₁ := SubAntiAntitoneCastSuccLeSuccData.submoduleSystemClosed_2 c maxInProof_6
  have c₁' := SubAntiAntitoneCastSuccLeSuccData.submoduleSystemClosed h c c' maxInProof_6
  have hHCIdentity_3 := hC'.zModIff c₁' (hT'.stepCondition_4 C)
  have subMembership : |C.existsLogCard l| ≤ η := (C.subZeroSubLe hm l (by rw [L2Filtration.mulIdentity_2, m₀, mul_zero])).trans hl
  have nBound_8 : |C'.existsLogCard l'| ≤ η :=
    (C'.subZeroSubLe hm₁ l' (by rw [L2Filtration.mulIdentity_2, C.stepConditionIdentity_5, m₀', mul_zero])).trans hl'
  have split : ∀ {y y' : M.F}, StepCondition_5 𝒲 y → StepCondition_5 matrixSub_16 y' →
      C'.stepCondition_4 (C.mvPolynomialPolynomial_2 l y) ⊞₂ C'.mvPolynomialPolynomial_2 l' (C.stepCondition_4 y') = C'.mvPolynomialPolynomial_2 l' (C.mvPolynomialPolynomial_2 l (y ⊞₂ y')) := fun hy hy' => by
    rw [SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_6 h c c' maxInProof_6 l hy hy', boxMidIdentityEq (C.mvPolynomialPolynomial_2 l _),
      SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_6 h₁ c₁' c₁ hHCIdentity_3 l' (hy'.stepCondition_4 C) (hy.mvPolynomialPolynomial_2 C l), boxMidIdentityEq]
  refine ⟨{
    N := C'.grImpl
    mass := C'.topIdentityBotLeEq.trans hm₁
    𝒱 := C'.subInProof_118 (C.subInProof_113 𝒲)
    subInProof_60 := C'.subInProof_113 (C.subInProof_118 matrixSub_16)
    closed := SubAntiAntitoneCastSuccLeSuccData.submoduleSystemClosed h₁ c₁' c₁ hHCIdentity_3
    closed' := SubAntiAntitoneCastSuccLeSuccData.submoduleSystemClosed_2 c₁' hHCIdentity_3
    indep := Indep.symm (SubAntiAntitoneCastSuccLeSuccData.indepInProof_18 h₁ c₁' hHCIdentity_3)
    G y := C'.stepCondition_4 (C.mvPolynomialPolynomial_2 l y)
    G' y := C'.mvPolynomialPolynomial_2 l' (C.stepCondition_4 y)
    steps y hy := (hy.mvPolynomialPolynomial_2 C l).stepCondition_4 C'
    steps' y hy := (hy.stepCondition_4 C).mvPolynomialPolynomial_2 C' l'
    small := (C'.stepConditionIdentity _).trans_le hl
    qNeAeval := by rwa [C.stepConditionIdentity_3]
    upper := fun hvImpl y y' β hy hy' => ?_
    lower := fun hvImpl y y' β hy hy' hs L hL => ?_ }⟩
  · simp only [fun i => split (hy i) (hy' i)]
    linarith [C'.cardBound_206 hm₁ hvImpl l' nBound_8 (fun i => C.mvPolynomialPolynomial_2 l (y i ⊞₂ y' i)) β,
      C.cardBound_206 hm hvImpl l subMembership (fun i => y i ⊞₂ y' i) β]
  · simp only [fun i => split (hy i) (hy' i)]
    rw [two_mul, ← sub_sub]
    refine C'.cardBound_218 hm₁ hvImpl l' nBound_8 ((C.stepConditionIdentity_5 T').trans m₀') (fun a => by rw [C.stepConditionIdentity_2, na']) hC' _ β
      fun σ => ?_
    have e : ∀ i, σ • C.stepCondition_4 T' ⊞₂ C.mvPolynomialPolynomial_2 l (y i ⊞₂ y' i) = C.mvPolynomialPolynomial_2 l (y i ⊞₂ (σ • T' ⊞₂ y' i)) := fun i => by
      rw [SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_6 h c c' maxInProof_6 l (hy i) (hy' i), SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_6 h c c' maxInProof_6 l (hy i) (hs σ i),
        SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_9 h c c' maxInProof_6 (hT'.smul c' σ) (hy' i), C.stepConditionIdentity_3, boxMidIdentityEq (C.mvPolynomialPolynomial_2 l _),
        boxMidIdentityEq (C.mvPolynomialPolynomial_2 l _),
        h₁.elimShiftEq c₁' c₁ ((hT'.stepCondition_4 C).smul c₁' σ) ((hy' i).stepCondition_4 C) ((hy i).mvPolynomialPolynomial_2 C l)]
    simp only [e]
    refine C.cardBound_218 hm hvImpl l subMembership m₀ sumLeMul hC _ β fun τ => ?_
    simp only [fun i => (h.elimShiftEq c c' (hT.smul c τ) (hy i) (hs σ i)).symm]
    exact hL τ σ

end FiniteMassSubmoduleSystem
end ArithmeticProofFramework
