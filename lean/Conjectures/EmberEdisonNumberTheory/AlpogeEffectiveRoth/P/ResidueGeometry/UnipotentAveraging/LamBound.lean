module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SubIffFamCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.SplittingSteps.ArithmeticSubIff3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.PrimeFactorsBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.DistBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.RankFuncCarrier

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction MatrixTranslateIsSymmPhaseCases

theorem EvalGtNcardCondition.addBound_154 {C₀ : ℕ} {J ε ε' : ℝ} {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → submoduleInProof_12 C₀ J → ℝ)
    {m B₀ B τ : ℝ} (h₀ : ∀ θ, -m ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 < ε) (hτ : 0 < τ)
    (hB0 : 0 ≤ B) (hB : EvalGtNcardCondition ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ B₀ + τ * B ∧ EvalGtNcardCondition (ε + ε') fun p => f θ p ≤ (B + (B₀ + m) / τ) / ε := by
  classical
  have := Fintype.ofFinite (submoduleInProof_12 C₀ J)
  set good : Finset (submoduleInProof_12 C₀ J) := Finset.univ.filter fun p => (𝔼 θ, f θ p) ≤ B
  let F : Θ → ℝ := fun θ => 𝔼 p ∈ good, f θ p
  have F₀ : ∀ θ, 0 ≤ F θ := fun θ => Finset.expect_nonneg fun p _ => h θ p
  have mean : (𝔼 θ, F θ) ≤ B := by
    rw [Finset.expect_comm]
    rcases good.eq_empty_or_nonempty with hg | hg
    · simpa [hg] using hB0
    · exact Finset.expect_le hg fun p hp => (Finset.mem_filter.1 hp).2
  have both : (𝔼 θ, (f₀ θ + τ * F θ)) ≤ B₀ + τ * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    gcongr
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty both
  refine ⟨θ, by linarith [mul_nonneg hτ.le (F₀ θ)], ?_⟩
  have small : F θ ≤ B + (B₀ + m) / τ := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hτ]
    linarith [h₀ θ]
  have card : ((good.filter fun p => (B + (B₀ + m) / τ) / ε < f θ p).card : ℝ) ≤ ε * good.card := by
    refine UltrafilterTendstoAtTopRepData.filterLeM _ _ (fun p _ => h θ p) (div_nonneg ((F₀ θ).trans small) hε.le) (by positivity) ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hε.ne', ← Finset.card_mul_expect, mul_comm]
    exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)
  have powLeMul_4 : EvalGtNcardCondition ε fun p => p ∈ good → f θ p ≤ (B + (B₀ + m) / τ) / ε := by
    refine imageLeTrans _ (card.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)
    gcongr
    exact submoduleInProof_12.finrankLeNcard good
  exact (powLeMul_4.depGt hB).mono le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ} (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem distLeMul_33 (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCondition s n C₀ j) (G : A.M.F), InitCondition d 𝒮 B G (s.erImpl a) (s.lam ^ c) → dist G (projFixedByStabilizer B.Y G) ≤ 3 * s.erImpl a := by
  filter_upwards [bLeDist hA h₀ 1, arithmeticSubIff n (le_trans (by norm_num) h₀), MatrixPosCardBitsData.hat, valuePos_13 h₀, mulBoundInProof_7 1 a,
    antitoneStrictBound, evalEqDep 4, aevalIdentity_9 2 1, lamBound 1 c, cBound 1] with s hd mulEqCard hat hP tiImpl erImpl ht hl hJImpl hJ₁ 𝒮 j hj B G hG
  have size : s.algebraMapIdentity n C₀ ≤ s.logHeightLeFinrank_2 n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have valuationIdentity_2 : IsUniformLocal B.Y := (indepIff.1 (B.valuationIdentity_2 (s.leAddLeftLamIdentityLe ..) (s.leAddLeftLamIdentityLe ..))).2.1
  have hSizeIdentity_7 := mulEqCard _ B.Y size valuationIdentity_2
  refine distBound_30 B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.eqvReflSubmoduleMatrix j hj.le).eqv) hSizeIdentity_7.1 g
  rw [show moveVar g (lieLeNorm B.Y) = lieLeNorm (moveVar g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have xLeAdd_2 : s.erImpl a ≤ 1 / 4 := (erImpl.2.1 ha).trans (by rw [Sc.erImpl, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.depGt hG.lift).depGt read).jLeFinrank (by linarith) hP
  obtain ⟨E, hE⟩ := hat hSizeIdentity_7 p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.reduceFiltration p.1 (g • G)) (A.reduceFiltration p.1 G) ((𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E))]
omit hA h₀ in
set_option linter.unusedVariables false in
theorem logDetIdentity {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (hq : 2 ≤ q) (hq' : 2 ≤ q') {y G z₀ u : A.M.F}
    {ϱ : ℝ≥0} {κ ε m : ℝ} (hy : y.firstMoment = 0) (hG : G.firstMoment = 0) (distInProof_15 : dist y (projFixedByStabilizer B.X y) ≤ κ)
    (evalAlgebraMapInProof_5 : dist G (projFixedByStabilizer B.Y G) ≤ ε) (off : ∃ I, RenamingDisjointCondition I G ∧ coordIndex q B.naturalInProof_3 ∉ I) (hz : dist z₀ (y ⊞₂ ϱ • G) ≤ κ)
    (pos : conePairing z₀ (projFixedByStabilizer B.Y G) ≤ conePairing u (projFixedByStabilizer B.Y G)) (hu : |u.firstMoment| ≤ κ) (hκ : κ ≤ 1) (hm : radius y + ϱ * radius G + 1 ≤ m) :
    radius (projFixedByStabilizer B.X u) ^ 2 ≤ radius y ^ 2 - (radius z₀ ^ 2 - radius u ^ 2) + ϱ ^ 2 * ε ^ 2 + 20 * κ * m := by
  have indep : Indep B.X B.Y := (indepIff.1 (B.valuationIdentity_2 hq hq')).2.2
  have infinitePlaceInProof : 0 ≤ κ := dist_nonneg.trans hz
  have realInProof_75 : (0 : ℝ) ≤ ϱ := ϱ.2
  obtain ⟨mvPolynomialBound_4, hErr_12⟩ := submoduleMatrixIsClosed (X := A.M.F) B.X
  obtain ⟨ratFunc_6, hRatFunc_13⟩ := submoduleMatrixIsClosed (X := A.M.F) B.Y
  have supportIdentity : ∀ x : A.M.F, conePairing x (projFixedByStabilizer B.X y) = 0 → |conePairing x y| ≤ radius x * κ := fun x hx => by
    simpa [hx] using (matrixLeDist_2 x y (projFixedByStabilizer B.X y)).trans (mul_le_mul_of_nonneg_left distInProof_15 (valueNonneg x))
  have hPowEqAeval : |conePairing G y| ≤ radius G * κ := by
    obtain ⟨I, hI, hX⟩ := off
    exact supportIdentity G (matrixEqZero_6 (Finset.disjoint_singleton_right.2 hX) (matrixCondition_2 hG) hI
      (projIdentityRenamingZIdentity (dependsOnCoord q B.naturalInProof_3) y))
  have hSupportIdentityIdentity := supportIdentity _ (matrixEqZero_3 indep.symm (matrixCondition_2 (valueEqZero_100 B.Y hG)) (submoduleMatrix_11 _ _) (submoduleMatrix_11 _ _))
  have distIdentity_47 : radius (projFixedByStabilizer B.Y G) ^ 2 = radius G ^ 2 - dist G (projFixedByStabilizer B.Y G) ^ 2 := projEqDist ratFunc_6 hRatFunc_13 G
  have short : radius (projFixedByStabilizer B.Y G) ≤ radius G := projBound ratFunc_6 hRatFunc_13 G
  have low : ϱ * radius (projFixedByStabilizer B.Y G) ^ 2 - 2 * κ * radius (projFixedByStabilizer B.Y G) ≤ conePairing u (projFixedByStabilizer B.Y G) := by
    have self : conePairing G (projFixedByStabilizer B.Y G) = radius (projFixedByStabilizer B.Y G) ^ 2 := (projIdentity ratFunc_6 hRatFunc_13 G).2.1
    have box := matrixBound (projFixedByStabilizer B.Y G) y (ϱ • G)
    have evalBoundInProof := (matrixLeDist (projFixedByStabilizer B.Y G) (y ⊞₂ ϱ • G) z₀).trans
      (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hz) (valueNonneg _))
    rw [matrixIdentity_2, matrixIdentity _ G, self] at box
    rw [matrixIdentity _ z₀] at evalBoundInProof
    linarith [(abs_le.1 hSupportIdentityIdentity).1]
  have submoduleInProof_179 : _ ≤ radius (projFixedByStabilizer B.Y u) ^ 2 := powLeProj ratFunc_6 hRatFunc_13 (submoduleMatrix_11 B.Y G) realInProof_75 (by positivity) low
  have split : radius (projFixedByStabilizer B.X u) ^ 2 + radius (projFixedByStabilizer B.Y u) ^ 2 ≤ radius u ^ 2 + radius (polynomialIff u) ^ 2 :=
    starIdentity isClosedInProof_2.1 isClosedInProof_2.2 mvPolynomialBound_4 hErr_12 ratFunc_6 hRatFunc_13 (fun x hx => by
      rw [show IsCompleteCAT0.proj _ x = polynomialIff x from polynomialIffIdentity_4 indep hx]
      exact (projIdentity isClosedInProof_2.1 isClosedInProof_2.2 x).1) u
  have inv : radius (polynomialIff u) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (valueNonneg _) ((distBound_16 u).trans hu) 2
  have hErr_7 := powEqMatrix y (ϱ • G)
  have hErr_6 := spanLeCard y (ϱ • G)
  rw [valuationIdentity_3] at hErr_7 hErr_6
  rw [matrixIdentity_2, matrixIdentity y] at hErr_7
  have up : radius z₀ ^ 2 ≤ (radius (y ⊞₂ ϱ • G) + κ) ^ 2 :=
    pow_le_pow_left₀ (valueNonneg _) ((distBound_15 _ _).trans (add_le_add_right hz _)) 2
  have hε : dist G (projFixedByStabilizer B.Y G) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ dist_nonneg evalAlgebraMapInProof_5 2
  have y₀ := valueNonneg y
  have G₀ : 0 ≤ ϱ * radius G := mul_nonneg realInProof_75 (valueNonneg G)
  have e₁ : κ * (ϱ * radius (projFixedByStabilizer B.Y G)) ≤ κ * m := by gcongr; nlinarith
  have e₂ : κ * radius (y ⊞₂ ϱ • G) ≤ κ * m := by gcongr; linarith
  have e₃ : ϱ * conePairing G y ≤ κ * m := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 hPowEqAeval).2 realInProof_75
    have : κ * (ϱ * radius G) ≤ κ * m := by gcongr; linarith
    linarith
  have e₄ : κ * κ ≤ κ * m := by gcongr; linarith
  have e₅ := mul_le_mul_of_nonneg_left hε (sq_nonneg (ϱ : ℝ))
  have e₆ : 0 ≤ κ * m := le_trans (mul_self_nonneg κ) e₄
  rw [distIdentity_47] at submoduleInProof_179
  linarith
omit hA in
private theorem injectiveLeErr : ∀ᶠ s : Sc in subIff_2, ∀ (r : ℕ) (z : Fin (s.boxSubmoduleZMod C₀ + 1) → A.M.F)
    (err : submoduleInProof_12 C₀ s.J → (Fin (2 * r) → Fin (s.boxSubmoduleZMod C₀ + 1)) → ℝ), (r : ℝ) * s.polynomialMvPolynomial 16 ≤ s.lam ^ 4 →
    (∀ i, StepStepConditionCondition (z i) (s.polynomialMvPolynomial 16) (r * s.polynomialMvPolynomial 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.polynomialMvPolynomial 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (boxSubmoduleZMod_2 ℚ ∘ σ) ∧
      radius (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ 0) ^ 2 -
        (𝔼 i, conePairing (z i) (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ (boxSubmoduleZMod_2 ℚ i))) ≤ 1 ∧
      EvalGtNcardCondition (s.tiImpl 1) fun p => err p σ ≤ 1 ∧ Function.Injective (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1) ∘ σ) ∧
        ∀ v, boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1) (σ v) ≠ 0 := by
  filter_upwards [mulLeLam_2 h₀, cLeLam 11, valuePos_13 h₀, antitoneStrictBound] with s sizes hl hP anti r z err hr hz e₀ e₁
  obtain ⟨count, -, many, prime⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have pos : 0 < s.polynomialMvPolynomial 16 := by rw [← NNReal.coe_pos, lamIdentity_5 l₀.le]; exact anti.2.2.1 16
  have inj : Function.Injective (boxSubmoduleZMod_2 ℚ : Fin (s.boxSubmoduleZMod C₀ + 1) → ℚ) := fun i i' e =>
    Fin.ext (Nat.succ_injective (Nat.cast_injective e))
  have cellInProof : 5 * r * (s.polynomialMvPolynomial 16 : ℝ) ^ 2 ≤ 5 * s.tiImpl 12 :=
    calc 5 * r * (s.polynomialMvPolynomial 16 : ℝ) ^ 2 = 5 * (s.polynomialMvPolynomial 16 * (r * s.polynomialMvPolynomial 16)) := by ring
      _ ≤ 5 * (s.polynomialMvPolynomial 16 * s.lam ^ 4) := by gcongr
      _ = 5 * s.tiImpl 12 := by rw [lamIdentity_5 l₀.le, lamIdentity_8 l₀ 12 4]
  have elimNeZero := (injectiveDataLePow A.mass pos (cardInProof_37 inj) (by
    rw [Fintype.card_fin, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast many) hz).trans cellInProof
  have low : ∀ σ, -s.lam ^ 8 ≤ radius (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ 0) ^ 2 -
      (𝔼 i, conePairing (z i) (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ (boxSubmoduleZMod_2 ℚ i))) +
      injectiveData_2 A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ := fun σ => by
    have : (𝔼 i, conePairing (z i) (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ (boxSubmoduleZMod_2 ℚ i))) ≤ s.lam ^ 4 * s.lam ^ 4 :=
      Finset.expect_le Finset.univ_nonempty fun i _ => ((le_abs_self _).trans (matrixLeMul _ _)).trans
        (mul_le_mul (((hz i).2.filterLeB A.mass).1.trans hr) (((stepConditionInjectiveData A.mass σ _).filterLeB A.mass).1.trans hr)
          (valueNonneg _) (by positivity))
    linarith [injectiveDataNonneg A.mass (ν := boxSubmoduleZMod_2 ℚ) (ϑ := s.polynomialMvPolynomial 16) (z := z) σ,
      sq_nonneg (radius (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ 0))]
  have mean : ∀ p : submoduleInProof_12 C₀ s.J, (𝔼 σ, (err p σ + 2 * injectiveInProof_38 (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1)) σ)) ≤ 6 * s.tiImpl 12 := fun p => by
    have p₀ : (0 : ℝ) < (p.1 : ℕ) := Nat.cast_pos.2 p.1.2.pos
    have hInjectiveIdentity_25 : (𝔼 σ : Fin (2 * r) → Fin (s.boxSubmoduleZMod C₀ + 1), injectiveInProof_38 (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1)) σ) ≤ _ :=
      injectiveLePow_2 (addGt_22 (K := AlgebraicClosureZMod p.1) p.1 p.1.2.pos (by have := (prime p).2; omega)) (2 * r)
    have nodes : (((2 * r : ℕ) : ℝ) ^ 2 / 2 + (2 * r : ℕ)) * (2 / (p.1 : ℕ)) ≤ s.tiImpl 12 / 2 := by
      have h₁ : (r : ℝ) ^ 2 ≤ s.lam ^ 40 := (pow_le_pow_left₀ r.cast_nonneg count 2).trans_eq (by ring)
      have h₂ : (r : ℝ) ≤ s.lam ^ 40 := count.trans (pow_le_pow_right₀ l₁ (by norm_num))
      have h₃ : s.tiImpl 12 * s.lam ^ 52 = s.lam ^ 40 := by unfold Sc.tiImpl; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (prime p).1 (anti.2.2.1 12).le
      rw [← mul_div_assoc, div_le_iff₀ p₀]
      push_cast
      linarith
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    linarith [(e₁ p).trans cellInProof, hInjectiveIdentity_25.trans nodes]
  obtain ⟨σ, h₁, h₂⟩ := EvalGtNcardCondition.addBound_154 _ (fun σ p => err p σ + 2 * injectiveInProof_38 (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1)) σ) (τ := s.lam ^ 11) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg two_pos.le (injectiveNonneg σ))) elimNeZero (anti.2.2.1 1) (by positivity)
    (mul_nonneg (by norm_num) (anti.2.2.1 12).le) (EvalGtNcardCondition.filterCondition le_rfl mean)
  have t₁ : s.tiImpl 12 * s.lam ^ 11 = s.tiImpl 1 := lamIdentity_8 l₀ 1 11
  have t₂ : s.tiImpl 1 * s.lam = 1 := by rw [Sc.tiImpl, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₃ : s.tiImpl 12 ≤ s.tiImpl 1 := anti.2.2.2 (by norm_num)
  have t₄ : 11 * s.tiImpl 1 ≤ 1 := by nlinarith [anti.2.2.1 1]
  have small : (6 * s.tiImpl 12 + (5 * s.tiImpl 12 + s.lam ^ 8) / s.lam ^ 11) / s.tiImpl 1 ≤ 1 := by
    have h₃ : s.lam ^ 8 * 11 ≤ s.lam ^ 10 := by
      rw [show s.lam ^ 10 = s.lam ^ 8 * s.lam ^ 2 by ring]
      gcongr
      nlinarith
    have h₄ : s.tiImpl 1 * s.lam ^ 11 = s.lam ^ 10 := by rw [pow_succ', ← mul_assoc, t₂, one_mul]
    have h₅ : 1 ≤ s.lam ^ 8 := one_le_pow₀ l₁
    rw [div_le_one (anti.2.2.1 1), ← le_sub_iff_add_le', div_le_iff₀ (by positivity), sub_mul, mul_assoc, t₁, h₄]
    linarith
  have good : EvalGtNcardCondition (s.tiImpl 1) fun p => err p σ ≤ 1 ∧ Function.Injective (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1) ∘ σ) ∧
      ∀ v, boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1) (σ v) ≠ 0 := h₂.mono (add_zero _).le fun p hp =>
    ⟨by linarith [injectiveNonneg (ν := boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1)) σ], injectiveNeZero_2 (by linarith [e₀ p σ])⟩
  obtain ⟨p, -, hp, -⟩ := good.jLeFinrank (by linarith) hP
  refine ⟨σ, inj.comp hp.of_comp, ?_, good⟩
  linarith [injectiveDataNonneg A.mass (ν := boxSubmoduleZMod_2 ℚ) (ϑ := s.polynomialMvPolynomial 16) (z := z) σ]
omit hA in
private theorem errGtLam (a' : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCondition s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), InitCondition d 𝒮 B G ς D' → MvPolynomialSmallAevalIsLeftData d 𝒮 B y R D ε →
    RankFuncCarrier d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → radius y ≤ 2 * s.t * s.lam → (r : ℝ) * s.polynomialMvPolynomial 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : submoduleInProof_12 C₀ s.J → (Fin (2 * r) → Fin (s.boxSubmoduleZMod C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.polynomialMvPolynomial 16 : ℝ) ^ 2) ∧ EvalGtNcardCondition (ε + ς + s.tiImpl 16) fun p =>
        StepCondition (u p) (R + 2 * s.lam * s.t) ∧
        submoduleInProof_7 (𝒮 p).T j (ε * s.lam + s.erImpl a' * s.lam) (locInProof_3 B.X (projFixedByStabilizer B.X (u p))) ∧
        ∀ σ, Function.Injective (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1) ∘ σ) →
          dist (injectiveData (A.res p.1).mass (boxSubmoduleZMod_2 _) (s.polynomialMvPolynomial 16) r (fun i => B.g (i + 1) • A.reduceFiltration p.1 z₀) σ 0)
            ((𝒮 p).evalEqZero_2 (u p)) ≤ √(err p σ) + (ε * s.lam + hiN s.subringMembership s.lam * ς + 3 * s.tiImpl 16) + 1 := by
  classical
  filter_upwards [arithmeticSubIff_12 n h₀ a', evalEqDep 3, cLeLam 0] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  obtain ⟨supportLeLog, card, good⟩ := (hy.shadow.depGt hG.lift).depGt hz.red
  have one : ∀ p : submoduleInProof_12 C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.boxSubmoduleZMod C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.polynomialMvPolynomial 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ supportLeLog →
        StepCondition u (R + 2 * s.lam * s.t) ∧ submoduleInProof_7 (𝒮 p).T j (ε * s.lam + s.erImpl a' * s.lam) (locInProof_3 B.X (projFixedByStabilizer B.X u)) ∧
        ∀ σ, Function.Injective (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1) ∘ σ) →
          dist (injectiveData (A.res p.1).mass (boxSubmoduleZMod_2 _) (s.polynomialMvPolynomial 16) r (fun i => B.g (i + 1) • A.reduceFiltration p.1 z₀) σ 0)
            ((𝒮 p).evalEqZero_2 u) ≤ √(err σ) + (ε * s.lam + hiN s.subringMembership s.lam * ς + 3 * s.tiImpl 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ supportLeLog
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, isOpenMemTarget⟩, lift⟩, red⟩ := good p hp
    have size : radius (yo B.X) ≤ s.t ^ 2 * s.lam := by
      have h₁ := distBound_15 ((𝒮 p).evalEqZero_2 (yo B.X)) (A.reduceFiltration p.1 y)
      rw [((𝒮 p).coneIdentityMatrixIdentityEq _).2, (resIdentity_2 p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * s.t + ε) * s.lam ≤ s.t ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + hiN s.subringMembership s.lam * ς + 3 * s.tiImpl 16) r (A.reduceFiltration p.1 z₀) sh range size hz.low hr
      ((stepConditionRes p.1).2 hz.cellInProof) fun E hE => by
        have box := distBound (A.reduceFiltration p.1 y) (hiN s.subringMembership s.lam • A.reduceFiltration p.1 G) ((𝒮 p).evalEqZero_2 (yo B.X))
          (hiN s.subringMembership s.lam • (𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E))
        rw [RadialMetricAction.distIdentity] at box
        rw [(𝒮 p).coneIdentityMatrixEq, (𝒮 p).isometryDistEqEq]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (hiN s.subringMembership s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, supportLeLog, card, e₂⟩
private theorem powLeLam_10 (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCondition s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), InitCondition d 𝒮 B G (s.erImpl a) (s.lam ^ c) →
    MvPolynomialSmallAevalIsLeftData d 𝒮 B y R D ε → RankFuncCarrier d C₀ s y G R D' r z₀ → radius y ≤ 2 * s.t * s.lam → radius u ≤ s.lam ^ 4 →
    u.firstMoment = z₀.firstMoment → conePairing z₀ (projFixedByStabilizer B.Y G) ≤ conePairing u (projFixedByStabilizer B.Y G) → dist y' (projFixedByStabilizer B.X u.shiftByNegFirstMoment) ≤ s.tiImpl 16 →
    Ψ ≤ radius z₀ ^ 2 - radius u ^ 2 + 2 → radius y' ^ 2 ≤ radius y ^ 2 - Ψ + 40 * s.erImpl a * s.lam ^ 2 := by
  filter_upwards [distLeMul_33 hA h₀ a c ha, evalEqDep 3, aevalIdentity_9 140 1, cLeLam 10, oneLeLam_2 a, antitoneStrictBound]
    with s famZMod_3 ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos isOpenMemTarget hΨ
  have l₀ : 0 < s.lam := by linarith
  have ϱ := arithmeticLeLam l₀.le (by linarith)
  have t₁ : s.tiImpl 1 * s.lam = 1 := by rw [Sc.tiImpl, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₂ : s.tiImpl 2 * s.lam = s.tiImpl 1 := by simpa using lamIdentity_8 l₀ 1 1
  have t₃ : s.tiImpl 3 * s.lam = s.tiImpl 2 := by simpa using lamIdentity_8 l₀ 2 1
  have t₄ : s.tiImpl 16 ≤ s.tiImpl 3 := anti.2.2.2 (by norm_num)
  have t₅ : s.tiImpl 16 * s.lam ^ 4 ≤ s.tiImpl 1 := (lamIdentity_8 l₀ 12 4).trans_le (anti.2.2.2 (by norm_num))
  have p₁ := anti.2.2.1 1
  have p₃ := anti.2.2.1 3
  have hAntiIdentity_2 := anti.2.2.1 16
  have hMulIdentity_85 : 10 * s.tiImpl 1 ≤ 1 := by nlinarith
  have cellInProof : 3 * s.tiImpl 16 ≤ s.tiImpl 2 := by nlinarith
  have realInProof_41 : radius G ≤ s.t + 1 := (hG.rat.range.filterLeB A.mass).1
  have total : radius y + hiN s.subringMembership s.lam * radius G + 1 ≤ 7 * s.t * s.lam := by
    have := mul_le_mul ϱ realInProof_41 (valueNonneg G) (by positivity)
    nlinarith
  have contDiffAtIdentity := logDetIdentity B (s.leAddLeftLamIdentityLe ..) (s.leAddLeftLamIdentityLe ..) hy.rat.mean hG.rat.mean hy.hDistBound_3 (famZMod_3 𝒮 j hj B G hG)
    hG.off (hz.isOpenMemTarget.trans cellInProof) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.tiImpl 2 * (7 * s.t * s.lam) ≤ 1 :=
    calc 20 * s.tiImpl 2 * (7 * s.t * s.lam) = s.tiImpl 2 * s.lam * (140 * s.t ^ 1) := by ring
      _ ≤ s.tiImpl 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (hiN s.subringMembership s.lam : ℝ) ^ 2 * (3 * s.erImpl a) ^ 2 ≤ 36 * s.erImpl a * s.lam ^ 2 :=
    have := anti.1 a
    calc _ = (hiN s.subringMembership s.lam : ℝ) ^ 2 * (9 * s.erImpl a * s.erImpl a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * s.erImpl a * 1) := by gcongr; exact anti.2.1          (Nat.zero_le a)
      _ = 36 * s.erImpl a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ s.erImpl a * s.lam ^ 2 := by nlinarith
  have close : radius y' ≤ radius (projFixedByStabilizer B.X u) + 3 * s.tiImpl 16 := by
    have h₁ := (distBound_34 B.X u.shiftByNegFirstMoment u).trans_eq (distIdentity_7 u)
    rw [mean] at h₁
    linarith [distBound_15 y' (projFixedByStabilizer B.X u.shiftByNegFirstMoment), distBound_15 (projFixedByStabilizer B.X u.shiftByNegFirstMoment) (projFixedByStabilizer B.X u), hz.mean]
  have short : radius (projFixedByStabilizer B.X u) ≤ s.lam ^ 4 := (projBound (submoduleMatrixIsClosed B.X).1 (submoduleMatrixIsClosed B.X).2 u).trans hu
  have e₄ := pow_le_pow_left₀ (valueNonneg _) close 2
  have e₅ := mul_le_mul_of_nonneg_left short hAntiIdentity_2.le
  have e₆ : s.tiImpl 16 * s.tiImpl 16 ≤ s.tiImpl 1 * s.tiImpl 1 :=
    mul_self_le_mul_self hAntiIdentity_2.le (anti.2.2.2 (by norm_num))
  have e₇ : s.tiImpl 1 * (10 * s.tiImpl 1) ≤ s.tiImpl 1 * 1 := by gcongr
  linarith
theorem lamBound_26 (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCondition s n C₀ j) (G y : A.M.F) (R D ε : ℝ), InitCondition d 𝒮 B G (s.erImpl a) (s.lam ^ c) → MvPolynomialSmallAevalIsLeftData d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → radius y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ MvPolynomialSmallAevalIsLeftData d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.erImpl a') ∧
      radius y' ^ 2 ≤ radius y ^ 2 - Ψ + s.erImpl a' * s.lam ^ 2 ∧ MatrixAlgCondition B y G (s.erImpl a') (3 * √Ψ + 1) := by
  refine ⟨a' + 1, fun c => ?_⟩
  obtain ⟨C₁, label⟩ := dLeLam hA h₀ c
  obtain ⟨C₂, proj⟩ := bLeIsRat (n := n) hA h₀ 16
  refine ⟨C₁ + C₂ + 43, ?_⟩
  filter_upwards [label, proj, errGtLam (d := d) (n := n) h₀ a', injectiveLeErr (A := A) h₀, injectiveBound hA h₀,
    powLeLam_10 (n := n) hA h₀ (a' + 1) c (by omega), mulLeLam_2 h₀, evalEqDep 2, aevalIdentity_9 4 1, cLeLam 10, lamBound 3 (C₁ + 42),
    cBound 2, antitoneStrictBound, powBoundInProof_19 40 0 a', oneLeLam_2 (a' + 1), mulBoundInProof_7 4 (a' + 1)]
    with s label proj labelProj nodes prodEqCard drop sizes ht hl hl' hJImpl hJ' anti erImpl one tiImpl
      𝒮 j hj B G y R D ε hG hy hR hD hε hn
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have finrankEqSubmodule : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have pos : 0 < s.polynomialMvPolynomial 16 := by rw [← NNReal.coe_pos, lamIdentity_5 l₀.le]; exact anti.2.2.1 16
  have hMulIdentity_85 : ∀ k, 1 ≤ k → s.tiImpl k ≤ 1 / 10 := fun k hk =>
    (anti.2.2.2 hk).trans (by rw [Sc.tiImpl, pow_one, one_div]; gcongr)
  have hErr := hMulIdentity_85 16 (by norm_num)
  have lt : 20 ≤ s.lam * s.t := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at erImpl hl
  have hAntiIdentity := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.polynomialMvPolynomial 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * s.t) ≤ s.lam ^ 2 := by rw [sq]; gcongr
    have h₂ : s.lam ^ 3 * 10 ≤ s.lam ^ 4 := by rw [pow_succ _ 3]; gcongr
    linarith [hz.high, finrankEqSubmodule (show 2 ≤ 3 by norm_num), pow_nonneg l₀.le 3]
  have hr' : (r : ℝ) * s.polynomialMvPolynomial 16 ≤ s.lam ^ 4 := by linarith
  obtain ⟨uo, err, e₀, e₁, shadow⟩ := labelProj 𝒮 j hj B G y z₀ R D _ _ ε _ r hG hy hz hε hn hr'
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err hr'
    (fun i => (stepCondition_3 _).2 hz.cellInProof) e₀ e₁
  have c₁ := finrankEqSubmodule (show C₁ ≤ C₁ + 42 by omega)
  have c₂ := finrankEqSubmodule (show 42 ≤ C₁ + 42 by omega)
  have J₂ : s.J * 2 ≤ s.J ^ 2 := by rw [sq]; gcongr
  obtain ⟨fin, height, red⟩ := prodEqCard r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.cellInProof hr'
    (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)]) inj
  have psi := injectiveDataMass (W := A.toGaussianGeometry) (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r (fun i => B.g (i + 1)) z₀ σ
  set ξ := injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r (fun i => B.g (i + 1) • z₀) σ
  have mean : (ξ 0).firstMoment = z₀.firstMoment := injectiveDataIdentity A.mass pos inj z₀ hz.cellInProof (fun i a => A.rank_act _ _ _) 0
  have small : |(ξ 0).firstMoment| ≤ 2 * s.tiImpl 16 := mean ▸ hz.mean
  have range : StepCondition (ξ 0) (r * s.polynomialMvPolynomial 16) := stepConditionInjectiveData A.mass σ 0
  obtain ⟨y', rat, isOpenMemTarget, lift⟩ := proj 𝒮 B.X (ξ 0).shiftByNegFirstMoment _ _ uo ⟨_, dependsOnCoord _ _⟩ (IsRat.isMaximalIffAlgebraMap hA fin range)
    (by linarith [finrankEqSubmodule (show 4 ≤ 16 by norm_num)]) (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)])
  refine ⟨y', 𝔼 i : Fin (s.boxSubmoduleZMod C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (boxSubmoduleZMod_2 ℚ i)) ^ 2,
    Finset.expect_nonneg fun _ _ => sq_nonneg _, ⟨rat.mono (by linarith [hz.high]) ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h₁ : s.lam ^ (C₁ + C₂ + 42) * 10 ≤ s.lam ^ (C₁ + C₂ + 43) := by rw [pow_succ _ (C₁ + C₂ + 42)]; gcongr
    linarith [hz.ht, finrankEqSubmodule (show C₁ + 42 ≤ C₁ + C₂ + 42 by omega), finrankEqSubmodule (show C₂ ≤ C₁ + C₂ + 42 by omega),
      pow_nonneg l₀.le C₂]
  · exact (IsCompleteCAT0.distBound_14 ((submoduleMatrixIsClosed B.X).1.projIdentitySmul (submoduleMatrixIsClosed B.X).2) y' (submoduleMatrix_11 B.X _)).trans
      (isOpenMemTarget.trans (anti.2.2.2 (by norm_num)))
  ·
    have valuationIdentity_2 : IsUniformLocal B.X := (indepIff.1 (B.valuationIdentity_2 (s.leAddLeftLamIdentityLe ..) (s.leAddLeftLamIdentityLe ..))).1
    refine (((shadow.depGt good).depGt red).depGt lift).mono ?_ fun p ⟨⟨⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩, h₇⟩, h₈⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num)]
    have read := (eqvEqY valuationIdentity_2 (submoduleMatrix_11 B.X (uo p))).2
    refine ⟨_, h₂.mono (add_mul _ _ _).ge, ?_, ?_⟩ <;> rw [read]
    · exact (h₁.projSubmoduleMatrix B.X).mono (by linarith)
    have d₁ := (distBound_3 p.1 (ξ 0).shiftByNegFirstMoment (ξ 0)).trans_eq (distIdentity_7 _)
    have d₂ := h₇ h₅ 0 fun v => Nat.cast_zero.trans_ne (h₆ v).symm
    have d₃ := h₃ σ h₅
    have rationalInProof_4 : √(err p σ) ≤ 1 := Real.sqrt_le_one.2 h₄
    have hRedIdentity_3 := mul_le_mul_of_nonneg_right (arithmeticLeLam l₀.le (by linarith)) hAntiIdentity.le
    have rationalInProof_5 := mul_le_mul_of_nonneg_right erImpl l₀.le
    rw [Nat.cast_zero, Nat.cast_zero] at d₂
    have chain := (dist_triangle4 _ _ _ _).trans (add_le_add_three (d₁.trans small) d₂ d₃)
    refine (h₈.trans (add_le_add_left chain _)).trans ?_
    linarith [hMulIdentity_85 21 (by norm_num)]
  ·
    have product : conePairing z₀ (projFixedByStabilizer B.Y G) ≤ conePairing (ξ 0) (projFixedByStabilizer B.Y G) :=
      matrixBound_38 A.mass pos inj z₀ _ hz.cellInProof (fun i a => by
        rw [stepIdentity_22, ← matrixIdentity_11 (B.g (i + 1)) (L2Filtration.ofLatticeElement (z₀.step a)), submoduleMatrix_11 B.Y G _ (B.mvPolynomialInl_2 _)]) 0
    refine (drop 𝒮 j hj B G y z₀ (ξ 0) y' R D _ ε _ r hG hy hz hn ((range.filterLeB A.mass).1.trans hr') mean product
      isOpenMemTarget (psi.trans_le (by linarith))).trans ?_
    linarith [mul_le_mul_of_nonneg_right erImpl (sq_nonneg s.lam)]
  ·
    obtain ⟨count, -, -, prime⟩ := sizes r hr'
    refine ((good.depGt red).depGt hz.red).mono ?_ fun p ⟨⟨⟨_, h₁, _⟩, h₂⟩, h₃⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num), anti.2.2.1 1]
    have mvPolynomialLeFinrank : 8 * (2 * r) ≤ (p.1 : ℕ) := by
      have : ((8 * (2 * r) : ℕ) : ℝ) ≤ (p.1 : ℕ) := by
        push_cast
        linarith [(prime p).1, finrankEqSubmodule (show 20 ≤ 52 by norm_num)]
      exact_mod_cast this
    have move := distBound_56 p.1 mvPolynomialLeFinrank (prime p).2 B.g_add z₀ ξ _ _ (h₂ h₁)
    refine (dist_triangle4 _ (B.g p.1 • A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 z₀) _).trans ?_
    rw [_root_.dist_smul, dist_comm _ (A.reduceFiltration p.1 z₀)]
    linarith [hMulIdentity_85 21 (by norm_num)]

end ArithmeticProofFramework.ResidueGeometry
