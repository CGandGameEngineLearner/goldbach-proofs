module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.IdealDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.NumberFieldEqOne
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.PderivEqZero

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep naturalInProof_37 : ι → ℕ} {K : Type} [Field K]

variable (p K dep naturalInProof_37) in
def depInProof_49 : idealMvPowerSeries K naturalInProof_37 →ₐ[K] idealMvPowerSeries K dep := ev K naturalInProof_37 (Pt.valuationBound_3 (fun l => dep l - naturalInProof_37 l) (aevalIdentity p dep K))

variable (p K dep) in
def grpOver : MvPolynomial ι K →ₐ[K] idealMvPowerSeries K dep := aeval fun l => (aevalIdentity p dep K l).coeff 0 ^ p ^ (dep l - 1)

theorem idealDepMembership_2 {c : ℝ} {Q R : idealMvPowerSeries K dep} (h : R ∈ idealDep p c Q) (I : ProjectiveVarietiesCondition dep) : D p K I R ∈ idealDep p (c + asIdealEqP p 1 I) Q :=
  FinsuppWeightTheory.idealDepMembership h I

theorem idealDepBound_2 {c c' : ℝ} {Q R : idealMvPowerSeries K dep} (h : R ∈ idealDep p c Q) : idealDep p c' R ≤ idealDep p (c + c') Q := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨I, hI, rfl⟩
  exact FinsuppWeightTheory.idealDepBound (by linarith) Q (idealDepMembership_2 h I)

omit [Fintype ι] [DecidableEq ι] in
private theorem depIdentity_82 [CharP K p] (h : ∀ l, naturalInProof_37 l ≤ dep l) (v : elimInr naturalInProof_37) :
    depInProof_49 p dep naturalInProof_37 K (X v) = X (FinsuppWeightTheory.mvPolynomialIdentity_12 h v) ^ p ^ (dep v.1.1 - naturalInProof_37 v.1.1) := by
  rw [depInProof_49, depEqCoeff, Pt.valuationBound_3, WittVector.iterate_frobenius_coeff, ← FinsuppWeightTheory.aevalIdentityEqZero (p := p) (FinsuppWeightTheory.mvPolynomialIdentity_12 h v)]
  rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem grpOverEqDep (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    grpOver p dep K (X l) = X (FinsuppWeightTheory.numberFieldEqOne h0 l) ^ p ^ (dep l - 1) := by
  rw [grpOver, aeval_X, ← FinsuppWeightTheory.aevalIdentityEqZero (p := p) (FinsuppWeightTheory.numberFieldEqOne h0 l)]
  rfl

theorem depMemIdealDep [CharP K p] (h : ∀ l, naturalInProof_37 l ≤ dep l) {c : ℝ} {Q R : idealMvPowerSeries K naturalInProof_37} (hR : R ∈ idealDep p c Q) :
    depInProof_49 p dep naturalInProof_37 K R ∈ idealDep p c (depInProof_49 p dep naturalInProof_37 K Q) :=
  FinsuppWeightTheory.comapIdealMem (depIdentity_82 h) hR

theorem depEqGrpOver [CharP K p] (h : ∀ l, naturalInProof_37 l ≤ dep l) (h0 : ∀ l, 1 ≤ naturalInProof_37 l) (f : MvPolynomial ι K) :
    depInProof_49 p dep naturalInProof_37 K (grpOver p naturalInProof_37 K f) = grpOver p dep K f := by
  have : (depInProof_49 p dep naturalInProof_37 K).comp (grpOver p naturalInProof_37 K) = grpOver p dep K := by
    refine algHom_ext fun l => ?_
    have he : dep l - naturalInProof_37 l + (naturalInProof_37 l - 1) = dep l - 1 := by
      have := h l
      have := h0 l
      omega
    rw [AlgHom.comp_apply, grpOverEqDep h0, map_pow, depIdentity_82 h, grpOverEqDep fun l => (h0 l).trans (h l), ← pow_mul, ← pow_add]
    exact congrArg (fun k => X _ ^ p ^ k) he
  exact DFunLike.congr_fun this f

theorem grpOverMemSubmoduleDep (h0 : ∀ l, 1 ≤ dep l) {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    grpOver p dep K f ∈ submoduleDep_2 p dep K 1 δ := by
  refine depIffSupport_2.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := FinsuppWeightTheory.bMemMonomial (grpOverEqDep h0) hb
  rw [FinsuppWeightTheory.depFinsupp h0]
  exact congrArg Nat.cast (hf (mem_support_iff.1 ha))

theorem submoduleDepDistinct [CharP K p] [Infinite K] {y : elimInr dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : idealMvPowerSeries K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ submoduleDep_2 p dep K 1 γ) (hs : Q ∈ supported K {u : elimInr dep | u ≠ y}) :
    ∃ (Q' : idealMvPowerSeries K (Function.update dep y.1.1 y.1.2)) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ submoduleDep_2 p _ K 1 γ' ∧ γ' ≤ γ ∧
      depInProof_49 p dep _ K Q' ∈ idealDep p 1 Q := by
  obtain ⟨R, γ', hR, hSpanGtCone, hγ', extInProof_16, hRs, hR0Impl⟩ := FinsuppWeightTheory.pderivEqZero_8 hy hQ hγ hs
  have hle : ∀ l, Function.update dep y.1.1 y.1.2 l ≤ dep l := fun l => by
    by_cases hl : l = y.1.1
    · rw [hl, Function.update_self]; omega
    · rw [Function.update_of_ne hl]
  obtain ⟨Q', hQ', hQR⟩ := FinsuppWeightTheory.existsBaseChangeToAffine (depIdentity_82 hle) hSpanGtCone
    (fun b hb w hw => by
      have hw2Impl := w.2
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self] at hw
        rw [hl] at hw2Impl
        obtain rfl : w = y := Subtype.ext (Prod.ext hl (by omega))
        exact FinsuppWeightTheory.supportedIffSupport.1 hRs b hb
      · rw [Function.update_of_ne hl] at hw
        omega)
    (fun b hb w => by
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self, ← hy, Nat.add_sub_cancel_left, pow_one]
        exact FinsuppWeightTheory.pDivisibility (hR0Impl w hl) hb
      · rw [Function.update_of_ne hl, Nat.sub_self, pow_zero]
        exact one_dvd _)
  refine ⟨Q', γ', ?_, hQ', hγ', hQR ▸ extInProof_16⟩
  rintro rfl
  exact hR (by rw [← hQR, map_zero])

omit [DecidableEq ι] in
private theorem hNeIsHomogeneous_2 (h1 : ∀ l, dep l = 1) {Q : idealMvPowerSeries K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ submoduleDep_2 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ grpOver p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := FinsuppWeightTheory.supportIdentity_3 (grpOverEqDep (p := p) h0) (R := Q) fun b _ =>
    FinsuppWeightTheory.neZeroLeLog (fun l l' hl => congrArg (fun w : elimInr dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have hNeInProof : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have hdegImpl : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← FinsuppWeightTheory.depFinsupp (p := p) h0]
    exact depIffSupport_2.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 hNeInProof
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, hNeInProof, fun b hb => ?_, hdegImpl a ha, hh⟩
  exact_mod_cast (hdegImpl b (mem_support_iff.2 hb)).trans (hdegImpl a ha).symm

private theorem elimIdentity_18 [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : idealMvPowerSeries K dep} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ submoduleDep_2 p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : idealMvPowerSeries K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ submoduleDep_2 p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ depInProof_49 p dep _ K Q' ∈ idealDep p 2 Q := by
  let y : elimInr dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, hSymplecticGroupMembership, hle₁, hPowBound_73, hs₁⟩ := depDistinct hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := submoduleDepDistinct hy hy0 hQ₁ hSymplecticGroupMembership hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := FinsuppWeightTheory.valueNonneg_67 hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact idealDepBound_2 hPowBound_73 hD'

theorem mvPolynomialNeIsHomogeneous_2 (S N₁ : ℕ) : ∃ κ : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : idealMvPowerSeries K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ submoduleDep_2 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ grpOver p dep K h ∈ idealDep p (2 * S) Q := by
  induction S generalizing N₁ with
  | zero =>
    refine ⟨N₁, fun p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomogeneous_2 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (hLe_74.trans_le hN), FinsuppWeightTheory.qMemIdealDep (by positivity) _⟩
  | succ S ih =>
    obtain ⟨κ, hκ⟩ := ih ((N₁ + 1) * N₁)
    refine ⟨max N₁ κ, fun p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomogeneous_2 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (hLe_74.trans_le hN)), FinsuppWeightTheory.qMemIdealDep (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have hl2Impl : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := elimIdentity_18 hl2Impl hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, h0Impl, hS'⟩ := FinsuppWeightTheory.updateLeS h0 hl2Impl hS
    obtain ⟨h, δ, hh, hδ, hMulBound_30, hb⟩ := hκ p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' h0Impl hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right hMulBound_30, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depEqGrpOver hle h0Impl h, h2]
    exact idealDepBound_2 hD (depMemIdealDep hle hb)

theorem rMemSubmodule {c γ δ : ℝ} {Q R : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep_2 p dep K 1 γ) (hR : R ∈ submoduleDep_2 p dep K 1 δ)
    (h : R ∈ idealDep p c Q) :
    R ∈ Submodule.span K {x | ∃ I : ProjectiveVarietiesCondition dep, asIdealEqP p 1 I ≤ c ∧ ∃ A ∈ submoduleDep p dep K 1 δ, x = D p K I Q * A} := by
  have hc := FinsuppWeightTheory.depMemSubmodule (δ := δ) hQ h 1
  rwa [mul_one, FinsuppWeightTheory.depEqQ_2 hR] at hc

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
