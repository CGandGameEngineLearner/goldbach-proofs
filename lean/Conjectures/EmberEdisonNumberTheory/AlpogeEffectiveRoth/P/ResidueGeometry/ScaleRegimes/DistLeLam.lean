module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SubmoduleZMod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction ENNRealIsDenseTheory ShareDistSmulTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {Γ Δ : Type} {n : ℕ}

theorem submoduleInProof_7.isOpenMemTarget {lam η : ℝ} {T : TowerConstantsImpl W n lam η} {q : ℕ} [NeZero q] {j δ e} {yo hAlgebraMapEqRingHom : (MixedSampleSpace → ZMod q) → W.M.F}
    (h : submoduleInProof_7 T j δ yo) (h' : Eqv hAlgebraMapEqRingHom) {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) (hd : dist (yo X) (hAlgebraMapEqRingHom X) ≤ e) :
    submoduleInProof_7 T j (δ + 2 * e) hAlgebraMapEqRingHom := by
  have all : ∀ X', IsUniformLocal X' → dist (yo X') (hAlgebraMapEqRingHom X') ≤ e := fun X' hX' => (distIdentity_64 h.eqv h' hX hX').trans_le hd
  refine ⟨h', fun X' hX' E hE hi => ?_, fun E E' hE => ?_⟩
  · refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((distBound_18 _ _ _).trans
      (dist_comm (yo X') _ ▸ all X' hX')) (h.totalDegreeIffEval X' hX' E hE hi)
      ((distBound_18 _ _ _).trans (all X' hX'))).trans_eq ?_)
    ring
  · refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((distBound_17 _ _ _).trans
      (dist_comm (yo _) _ ▸ all _ (addGt_2 hE))) (h.up E E' hE)
      ((distBound_17 _ _ _).trans (all E (indepIff.1 hE).1))).trans_eq ?_)
    ring

namespace ShareDistSmulTheory
variable [W.IsDense]
omit [NeZero p] in
theorem submoduleMatrixMulIdentityEq [Fintype Γ] [AddCommGroup Γ] (hp : 7 ≤ p) {l θ ϱ : ℝ≥0} (hLamBound_3 : θ + ϱ = 3 * l) {X₀ C : MixedSampleSpace → Γ}
    {Z : MixedSampleSpace → Δ} (h₀ : IsUniformLocal X₀) (hi : Indep X₀ Z) (hC : IsDeterminedBy C Z) {y : Fin 3 → W.M.F} (hy : ∀ v, IsFixedByStabilizer Z (y v))
    {g : mixedRenamingGroup} (g₀ : moveVar g X₀ = X₀) (maxInProof_7 : moveVar g C = fun ω => C ω + X₀ ω)
    (gy : ∀ v, g • (l • entropyFiltration W X₀ ⊞₂ y v) = l • entropyFiltration W X₀ ⊞₂ y v) :
    g • projFixedByStabilizer C (isDenseSubmodule θ y) ⊞₂ ϱ • entropyFiltration W X₀ = projFixedByStabilizer C (isDenseSubmodule θ y) ⊞₂ ϱ • entropyFiltration W X₀ := by
  have submoduleZMod_2 : ∀ c : ℝ≥0, IsFixedByStabilizer X₀ (c • entropyFiltration W X₀) := submoduleMatrix_7 (submoduleMatrix_3 h₀.1)
  have split : (isDenseSubmodule θ fun v => l • entropyFiltration W X₀ ⊞₂ y v) = ϱ • entropyFiltration W X₀ ⊞₂ isDenseSubmodule θ y := by
    rw [isDenseSubmodule, mulIdentity_104 (injectiveGtAlgebraicClosure hp) h₀ hi hy, Nat.cast_ofNat, ← hLamBound_3, lamSubmoduleIdentity h₀ hi (injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) hy 6) le_self_add,
      add_tsub_cancel_left]
  have keep := submoduleLocGt hp (h₀.1.evalEqZero hi.2.1) (y := fun v => l • entropyFiltration W X₀ ⊞₂ y v)
    (fun v => submoduleMatrixGt ((submoduleZMod_2 l).mono (submoduleInjective _ _)) ((hy v).mono (submoduleInjective_2 _ _))) θ g
  simp only [gy, split] at keep
  have part : moveVar g (pairVariables X₀ C) = pairVariables X₀ fun ω => C ω + X₀ ω := 
    funext fun ω => Prod.ext (congrFun g₀ ω) (congrFun maxInProof_7 ω)
  have := distBound_57 (g := g) (Z := pairVariables X₀ C) (part ▸ by traceDivisibilityY) (part ▸ fun ω ω' e => ?_)
    (ϱ • entropyFiltration W X₀ ⊞₂ isDenseSubmodule θ y)
  · rw [keep, dist_self, dist_le_zero, distBoundUIdentityEq hi hC ((matrixCondition h₀.1).smul ϱ) (submoduleZMod_2 ϱ) (submoduleLoc hp hi.2.1 hy θ),
      isometrySmulLipschitzWithEq, submoduleZMod_2 ϱ g g₀] at this
    rw [boxMidIdentityEq, this, boxMidIdentityEq]
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (by rw [e₁])))

variable {s : Sc} {T : TowerConstantsImpl W n s.lam s.subringMembership} {κ ℓ : ℝ} (ok : SubringLamCondition (p ^ n) s.lam s.subringMembership (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : PairFilterLogUpdateCommData s (p ^ n) q q')
include ok hj
omit hp in
theorem distLeLam_3 {E E' : MixedSampleSpace → ZMod (p ^ n)} {V : MixedSampleSpace → ℤ} (h : FilterPrimesPrimesCondition s E V) (h' : FilterPrimesPrimesCondition s E' V) :
    dist (s.lamIdentity • T.G j E) (s.lamIdentity • T.G j E') ≤ s.lam * κ := by
  simpa only [Sc.lamIdentity, ok.lamIdentity_12] using ok.binEntropyBound.distLeMul_2 (eqvSmul (T.eqvReflSubmoduleMatrix j hj.le).eqv s.lamIdentity)
    ((T.diffHj j hj.le).smul s.lamIdentity) h.1 h'.1 (powBoundInProof_59 h h')

include hp sz
section OnePointZModCondition
variable {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) (hi : Indep B.X (pairVariables E B.Y)) {spanUniv_3 : W.M.F}
  (hysImpl : spanUniv_3 = isDenseSubmodule (toNNRealSubmodule_3 s.subringMembership s.lam) fun v => s.lamIdentity • entropyFiltration W (submoduleZMod_4 B (toNNRealSubmodule v)) ⊞₂ s.lamIdentity • T.G j E)
include hE hi hysImpl
theorem lamGtZMod (hSubmoduleDistinct : eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : radius (polynomialIff spanUniv_3) ≤ π) :
    IndepDistCondition (3 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π) + 2 * s.lam * κ) (T.q j) (submoduleZMod_4 B 6)
      (fun x => (x.val : ZMod (p ^ n))) (projFixedByStabilizer (submoduleZMod_4 B 6) spanUniv_3) := by
  have hZInclusion_2 := submoduleZMod_62 B (submoduleInjective B.X (pairVariables E B.Y)) (zInProof_2 (submoduleInjective_2 _ _) (submoduleInjective_2 _ _))
  have hUXY : IsDeterminedBy E (pairVariables B.X (pairVariables E B.Y)) := by traceDivisibilityY
  have hSubmoduleIdentity_28 : IsDeterminedBy (submoduleInProof_2 (p ^ n) (lieLeNorm B.X)) (pairVariables B.X (pairVariables E B.Y)) := by traceDivisibilityY
  have small : ∀ v : ℕ, v ≤ 6 →
      eventProbability (fun ω => isHomogeneousMemAlgebraMap (submoduleInProof_2 _ (lieLeNorm B.X)) E v ω ≠ ((submoduleZMod_4 B v ω).val : ZMod (p ^ n))) ≤ 2 * s.J⁻¹ ^ 4 := fun v hvImpl => by
    have := sz.submoduleLePow_3 B (valueEqZero_28 (A := fun ω => submoduleInProof_2 (p ^ n) (lieLeNorm B.X) ω ≠ _) fun _ h => h rfl).le hSubmoduleDistinct hvImpl
    simp only [submoduleInProof_2, lieLeNorm, Int.cast_natCast] at this ⊢
    linarith [sz.share, sz.powNonneg]
  have hSmallIdentity_7 := small 6 le_rfl
  rw [Nat.cast_ofNat] at hSmallIdentity_7
  refine lamSpanUniv ok hp hj (.inl rfl) (hi.1.evalEqZero hi.2.1) hE hUXY hSubmoduleIdentity_28 (c := fun v => s.lamIdentity • entropyFiltration W (submoduleZMod_4 B (toNNRealSubmodule v)))
    (fun v => submoduleMatrix_7 ((submoduleMatrix_3 (hi.1.locInProof _)).mono (hZInclusion_2 _)) _) (fun v L hL iL => ?_) hysImpl hπ (hZInclusion_2 6) hSmallIdentity_7
  have hf := eqvSmul (T.eqvReflInd j hj).eqv s.lamIdentity
  have le := (T.valuationLeOne_2 j hj).smul s.lamIdentity
  have tiImpl := addIdentity_10 hf le hL (indepInProof_2 iL (hZInclusion_2 (toNNRealSubmodule v))) fun x => (x.val : ZMod (p ^ n))
  have dimInProof := ok.binEntropyBound.distLeMul_2 hf le (shift hL iL (shiftZMod_2 hSubmoduleIdentity_28 hUXY (toNNRealSubmodule v))).1
    (shift (f := fun ω => ((submoduleZMod_4 B (toNNRealSubmodule v) ω).val : ZMod (p ^ n))) hL iL fun _ _ e => by simp only [hZInclusion_2 _ _ _ e]).1
    ((measureRealMonoSubmoduleLe fun ω h e => h (congrArg (L ω + ·) e)).trans (small _ (revertNeZeroLe v)))
  rw [show (s.lamIdentity : ℝ) = s.lam from ok.lamIdentity_12] at dimInProof
  exact le_trans (tiImpl ▸ distBound_17 _ _ _) dimInProof

theorem submoduleZModGtArithmetic : DistSubmoduleCondition 0 (locInProof_3 (submoduleZMod_4 B 6) (projFixedByStabilizer (submoduleZMod_4 B 6) spanUniv_3)) fun X => hiN s.subringMembership s.lam • entropyFiltration W X := by
  have hZInclusion_2 := submoduleZMod_62 B (submoduleInjective B.X (pairVariables E B.Y)) (zInProof_2 (submoduleInjective_2 _ _) (submoduleInjective_2 _ _))
  have eqvInProof_51 : ∀ v, IsUniformLocal (submoduleZMod_4 B v) := fun v => (indepIff.1 (sz.submoduleZMod_18 B v)).1
  have submoduleZMod_2 : ∀ v, IsFixedByStabilizer (pairVariables B.X (pairVariables E B.Y)) (s.lamIdentity • entropyFiltration W (submoduleZMod_4 B v)) := fun v =>
    submoduleMatrix_7 ((submoduleMatrix_3 (eqvInProof_51 v).1).mono (hZInclusion_2 v)) _
  have subgroupInProof_16 : IsFixedByStabilizer (pairVariables B.X (pairVariables E B.Y)) (s.lamIdentity • T.G j E) :=
    submoduleMatrix_7 (((T.eqvReflSubmoduleMatrix j hj.le).eqv.aevalEqU hE).mono (by traceDivisibilityY)) _
  obtain ⟨X₀, h₀, i₀⟩ := isRatLeSqrt (ZMod q) (hi.1.evalEqZero hi.2.1)
  obtain ⟨g, mvPolynomialInl, univIdentityMemSpan⟩ := addIdentity_34 (f := X₀) (indepIff.1 (B.valuationIdentity_2 sz.two sz.vIdentity_2)).1 (i₀.elimInProof hi).2
    (submoduleInjective _ _)
  have g₀ : moveVar g X₀ = X₀ := vIdentity univIdentityMemSpan (submoduleInjective _ _)
  have inlInProof_2 : moveVar g E = E := vIdentity univIdentityMemSpan (by traceDivisibilityY)
  have inrLeValuation := submoduleZModIdentity_6 B mvPolynomialInl (vIdentity univIdentityMemSpan (by traceDivisibilityY))
  have hSubmoduleZModEqIndep : ∀ v, IsUniformLocal (pairVariables (submoduleZMod_4 B v) X₀) := fun v => finTwoArrowEquivLinearIndependent (eqvInProof_51 v) h₀ (indepInProof_2 i₀ (hZInclusion_2 v)).symm
  have keep := submoduleMatrixMulIdentityEq hp ok.lamIdentity_15 h₀ i₀ (hZInclusion_2 6) (fun v => submoduleMatrixGt (submoduleZMod_2 (toNNRealSubmodule v)) subgroupInProof_16) g₀ (inrLeValuation 6) fun v => by
    rw [(distIdentity_3 i₀ ((matrixCondition h₀.1).smul _) (submoduleMatrix_7 (submoduleMatrix_3 h₀.1) _) (submoduleZMod_2 _) subgroupInProof_16).2, isometrySmulLipschitzWithEq, Sc.lamIdentity, ← boxIdentity,
      smul_comm g, smul_comm g, isometrySmulLipschitzWithEq, locIdentity g h₀.1, locIdentity g (eqvInProof_51 _).1, (T.eqvReflSubmoduleMatrix j hj.le).eqv g _ hE, g₀, inlInProof_2, inrLeValuation,
      boxMidIdentityEq (entropyFiltration W X₀), submoduleInProof_68 _ _ (hSubmoduleZModEqIndep _), boxMidIdentityEq (entropyFiltration W X₀)]
  obtain ⟨eqv, base⟩ := eqvEqY (eqvInProof_51 6) (submoduleMatrix_11 (submoduleZMod_4 B 6) spanUniv_3)
  refine sumInProof_3 eqv (eqvSmul eqvSubmodule _) (hSubmoduleZModEqIndep 6) ?_
  rw [← inrLeValuation, locIdentity_6 (submoduleMatrix_11 _ spanUniv_3), base, hysImpl, keep, dist_self]

theorem submoduleLam_2 (hSubmoduleDistinct : eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : radius (polynomialIff spanUniv_3) ≤ π) :
    submoduleInProof_7 T j (5 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π)) (locInProof_3 (submoduleZMod_4 B 6) (projFixedByStabilizer (submoduleZMod_4 B 6) spanUniv_3)) := by
  have eqvInProof_51 := (indepIff.1 (sz.submoduleZMod_18 B 6)).1
  refine ⟨(eqvEqY eqvInProof_51 (submoduleMatrix_11 _ spanUniv_3)).1, fun X' hX' L hL iL => ?_,
    fun X X' hX => (submoduleZModGtArithmetic ok hp hj B sz hE hi hysImpl X X' hX).trans ?_⟩
  · obtain ⟨g, rfl⟩ := algebraicNumbersEqConj eqvInProof_51 hX'
    rw [locIdentity_6 (submoduleMatrix_11 _ spanUniv_3)]
    exact (hEHi_2 (T.hLtInProof_2 j hj).eqv (lamGtZMod ok hp hj B sz hE hi hysImpl hSubmoduleDistinct hπ) g L hL iL).trans_eq (by ring)
  · have := ok.valueNonneg_39
    have := ok.valueNonneg_49
    positivity
end OnePointZModCondition

theorem distLeLam : ∃ z : W.M.F, IsFixedByStabilizer (pairVariables B.X B.Y) z ∧
    (∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.Y) → dist z (s.lamIdentity • entropyFiltration W B.X ⊞₂ s.lamIdentity • T.G j E) ≤ 2 * (s.lam * κ)) ∧
    ∀ π, radius (polynomialIff (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z)) ≤ π →
      submoduleInProof_7 T j (17 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * (π + 6 * (s.lam * κ))))
        (locInProof_3 B.submoduleZMod_5 (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z))) := by
  have uXY := B.valuationIdentity_2 sz.two sz.vIdentity_2
  obtain ⟨eqvInProof_51, setoidInProof_20, hIndepIffUXY⟩ := indepIff.1 uXY
  obtain ⟨E₀, h₀, p₀⟩ := sz.subMemQ B.Y setoidInProof_20
  obtain ⟨E, hE, hi, pE⟩ := existsSubmoduleZMod (V := submoduleInProof_2 _ (lieLeNorm B.Y)) hIndepIffUXY.symm (by traceDivisibilityY) h₀
  have hat : FilterPrimesPrimesCondition s E (lieLeNorm B.Y) := ⟨hE, (pE.trans p₀).trans (by linarith [sz.share, sz.powNonneg])⟩
  set z := projFixedByStabilizer (pairVariables B.X B.Y) (s.lamIdentity • entropyFiltration W B.X ⊞₂ s.lamIdentity • T.G j E)
  have subringInProof_8 : IsFixedByStabilizer (pairVariables B.X B.Y) z := submoduleMatrix_11 _ _
  have isOpenMemTarget : ∀ E', FilterPrimesPrimesCondition s E' (lieLeNorm B.Y) → dist z (s.lamIdentity • entropyFiltration W B.X ⊞₂ s.lamIdentity • T.G j E') ≤ 2 * (s.lam * κ) :=
    fun E' hEImpl => by
      have h₁ := distBound_30 (pairVariables B.X B.Y) (s.lamIdentity • entropyFiltration W B.X ⊞₂ s.lamIdentity • T.G j E) (δ := s.lam * κ) fun g hg => by
        rw [isometrySmulLipschitzWithEq, submoduleMatrix_7 (submoduleMatrix_3 eqvInProof_51.1) _ g (vIdentity hg (submoduleInjective _ _)), smul_comm g,
          (T.eqvReflSubmoduleMatrix j hj.le).eqv g _ hE]
        exact (distBound_18 _ _ _).trans (distLeLam_3 ok hj (locInProof_7 hat uXY.1 (by traceDivisibilityY) hg) hat)
      have h₂ := (distBound_18 (s.lamIdentity • entropyFiltration W B.X) _ _).trans (distLeLam_3 (T := T) ok hj hat hEImpl)
      linarith [dist_triangle_left z (s.lamIdentity • entropyFiltration W B.X ⊞₂ s.lamIdentity • T.G j E') (s.lamIdentity • entropyFiltration W B.X ⊞₂ s.lamIdentity • T.G j E)]
  refine ⟨z, subringInProof_8, isOpenMemTarget, fun π hπ => ?_⟩
  set spanUniv_3 := isDenseSubmodule (toNNRealSubmodule_3 s.subringMembership s.lam) fun v => s.lamIdentity • entropyFiltration W (submoduleZMod_4 B (toNNRealSubmodule v)) ⊞₂ s.lamIdentity • T.G j E with hysImpl
  have hSubmoduleZModIdentity_3 := (indepIff.1 (sz.submoduleZMod_18 B 6)).1
  have close : dist spanUniv_3 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z) ≤ 6 * (s.lam * κ) := by
    refine (distBound_42 hp (uXY.1.evalEqZero hE.1) uXY.1 (fun v => submoduleMatrixGt (submoduleMatrix_7 ((submoduleMatrix_3 (eqvInProof_51.1.locInProof _)).mono
      (zInProof_2 (submoduleZMod_62 B (submoduleInjective _ _) (submoduleInjective_2 _ _) _) (submoduleInjective _ _))) _)
      (submoduleMatrix_7 (((T.eqvReflSubmoduleMatrix j hj.le).eqv.aevalEqU hE).mono (submoduleInjective_2 _ _)) _)) (fun v => smulMono B subringInProof_8 _) _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * (s.lam * κ)) fun v _ => ?_).trans_eq (by simp; ring))
    have := isOpenMemTarget _ (sz.locBox B hat (toNNRealSubmodule v))
    rwa [← _root_.dist_smul (B.g (toNNRealSubmodule v)), isometrySmulLipschitzWithEq, smul_comm (B.g _), smul_comm (B.g _), locIdentity _ eqvInProof_51.1,
      (T.eqvReflSubmoduleMatrix j hj.le).eqv _ _ (hE.locInProof _), zIdentity_7, dist_comm] at this
  have main := submoduleLam_2 ok hp hj B sz hE hi.symm hysImpl (pE.trans p₀) ((distBound_16 _ _).trans (add_le_add hπ close))
  obtain ⟨eqv, base⟩ := eqvEqY hSubmoduleZModIdentity_3 (submoduleMatrix_11 (submoduleZMod_4 B 6) (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z))
  refine (main.isOpenMemTarget eqv hSubmoduleZModIdentity_3 (e := 6 * (s.lam * κ)) ?_).mono (le_of_eq (by ring))
  rw [base, (eqvEqY hSubmoduleZModIdentity_3 (submoduleMatrix_11 _ spanUniv_3)).2]
  exact (distBound_12 _ _ _).trans close

end ShareDistSmulTheory
end ArithmeticProofFramework.ResidueGeometry
