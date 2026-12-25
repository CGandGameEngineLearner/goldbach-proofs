module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.SumLeData2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.Lift
open RadialMetricAction IsCompleteCAT0

def subgroupInProof_23 {Γ : Type} (Z : MixedSampleSpace → Γ) (I : Finset MixedAlphabetIndex) : Subgroup mixedRenamingGroup where
  carrier := {g | moveVar g Z = Z ∧ Renaming g.1 I}
  mul_mem' hg hh := ⟨setoidIff_2.2 (mul_mem (setoidIff_2.1 hg.1) (setoidIff_2.1 hh.1)), hg.2.mul hh.2⟩
  one_mem' := ⟨rfl, Renaming.ackMembership I⟩
  inv_mem' hg := ⟨setoidIff_2.2 (inv_mem (setoidIff_2.1 hg.1)), hg.2.fderivIdentity⟩

theorem subgroupInProof_26 {Γ : Type} (Z : MixedSampleSpace → Γ) (I : Finset MixedAlphabetIndex) : Finite (subgroupInProof_23 Z I) :=
  haveI := subgroupEquiv_11 I
  Finite.of_injective (fun g : subgroupInProof_23 Z I => (⟨g.1.1, g.2.2⟩ : subgroupEquiv_7 I)) fun _ _ h =>
    Subtype.ext (Subtype.ext (Subtype.mk.inj h))

section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [MulAction mixedRenamingGroup X] [IsIsometricSMul mixedRenamingGroup X]
  [SMulCommClass mixedRenamingGroup ℝ≥0 X]

abbrev projInProof (S : Subgroup mixedRenamingGroup) (u : X) : X := proj {y | ∀ g ∈ S, g • y = y} u

theorem mulActionFixedPoints (S : Subgroup mixedRenamingGroup) : IsClosedConvexNonempty {y : X | ∀ g ∈ S, g • y = y} :=
  (isClosedIdentity_2 (S : Set mixedRenamingGroup)).1.projIdentitySmul (isClosedIdentity_2 (S : Set mixedRenamingGroup)).2
theorem distBound_59 (S : Subgroup mixedRenamingGroup) (u u' : X) : dist (projInProof S u) (projInProof S u') ≤ dist u u' := by
  simpa only [NNReal.coe_one, one_mul] using (lipschitzWithProj (mulActionFixedPoints S)).dist_le_mul u u'

theorem distBound_27 {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I in atTop, dist (projInProof (subgroupInProof_23 Z I) u) (projFixedByStabilizer Z u) ≤ ε := by
  obtain ⟨I, -, hI⟩ := existsDistProj hZImpl u hε ∅
  filter_upwards [eventually_ge_atTop I] with I' hI'
  have e : {y : X | ∀ g ∈ subgroupInProof_23 Z I', g • y = y} = {y | ∀ g : mixedRenamingGroup, moveVar g Z = Z → Renaming g.1 I' → g • y = y} :=
    Set.ext fun _ => ⟨fun h g h₁ h₂ => h g ⟨h₁, h₂⟩, fun h g hg => h g hg.1 hg.2⟩
  rw [projInProof, e]
  exact hI I' hI'

def liftInProof_7 {S : Subgroup mixedRenamingGroup} {N : ℕ} (θ : Fin N → S) (u : X) (i : ℕ) : X :=
  if h : i < N then (θ ⟨i, h⟩).1 • u else u

theorem distLePow (S : Subgroup mixedRenamingGroup) [Fintype S] {u : X} {R : ℝ} (hu : radius u ≤ R) {N : ℕ} (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (spanToList (liftInProof_7 θ u) N) (projInProof S u) ^ 2) ≤ R ^ 2 / N := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine (distLePow_16 S u hN).trans ?_
  gcongr
  exact valueNonneg u
end Cone

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {C₀ : ℕ}

theorem unfoldExactsEq (P) {S : Subgroup mixedRenamingGroup} {N : ℕ} (θ : Fin N → S) (v : A.M.F) (i : ℕ) :
    A.reduceFiltration P (liftInProof_7 θ v i) = liftInProof_7 θ (A.reduceFiltration P v) i := by
  unfold liftInProof_7
  split_ifs
  exacts [resIdentity_7 P _ v, rfl]

private theorem powBoundInProof_183 {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have hAlgebraMapNeZero : 0 < l := by linarith
  have inlInr : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring

theorem bLeIsRat_2 (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (S : Subgroup mixedRenamingGroup) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (projInProof S v) ≤ 2 * s.tiImpl c ∧
      EvalGtNcardCondition (2 * s.tiImpl c) fun p : submoduleInProof_12 C₀ s.J => dist (A.reduceFiltration p.1 w) (projInProof S (A.reduceFiltration p.1 v)) ≤ 2 * s.tiImpl c := by
  obtain ⟨C', hC'⟩ := bLeIsRat_3 hA h₀ (5 * c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [hC', cLeLam 3, antitoneStrictBound] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B hvImpl hR hB
  have := Fintype.ofFinite S
  have h1 : 1 ≤ s.lam := by linarith
  set N := ⌈s.lam ^ (5 * c + 1)⌉₊
  have low : s.lam ^ (5 * c + 1) ≤ N := Nat.le_ceil _
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have up : (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have : (N : ℝ) < s.lam ^ (5 * c + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ s.lam ^ (5 * c + 1) := one_le_pow₀ h1
    rw [pow_succ s.lam (5 * c + 1)]
    nlinarith
  have hv0Impl : radius v ≤ R := (hvImpl.range.filterLeB A.mass).1
  have small := powBoundInProof_183 hl ((valueNonneg v).trans hv0Impl) hR low
  have hOneBound_28 : s.tiImpl c ≤ 1 := by simpa [Sc.tiImpl] using anti (Nat.zero_le c)
  have hAddEqAnti : s.tiImpl (5 * c + 2) ≤ s.tiImpl c := anti (by omega)
  obtain ⟨θ, hθ, hPMembership_2⟩ := EvalGtNcardCondition.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (spanToList (liftInProof_7 θ v) N) (projInProof S v) ^ 2)
    (fun θ p => dist (spanToList (liftInProof_7 θ (A.reduceFiltration p.1 v)) N) (projInProof S (A.reduceFiltration p.1 v)) ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (distLePow S hv0Impl hN) (pos c)
    (EvalGtNcardCondition.filterCondition le_rfl fun p => distLePow S ((resIdentity_2 p.1 v).2.trans_le hv0Impl) hN)
  have rat : ∀ i < N, IsRat d (liftInProof_7 θ v i) R B := fun i hi => by
    rw [liftInProof_7, dite_eq_left hi]
    exact hvImpl.g hA _
  obtain ⟨w, hw, isOpenMemTarget, hMeanRat⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (hMeanRat.depGt hPMembership_2).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (spanToList (liftInProof_7 θ v) N) (projInProof S v) ≤ s.tiImpl c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) hOneBound_28).trans small))
    linarith [dist_triangle w (spanToList (liftInProof_7 θ v) N) (projInProof S v)]
  · simp only [unfoldExactsEq] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.reduceFiltration p.1 w) (spanToList (liftInProof_7 θ (A.reduceFiltration p.1 v)) N) (projInProof S (A.reduceFiltration p.1 v))]

end ArithmeticProofFramework.ResidueGeometry.Lift
