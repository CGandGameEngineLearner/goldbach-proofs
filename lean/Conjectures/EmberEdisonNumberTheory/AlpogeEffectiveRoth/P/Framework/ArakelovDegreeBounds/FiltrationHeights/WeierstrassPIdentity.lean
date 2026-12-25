module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.ExistsIdealMvPolynomial
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SchemeSetting
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelBound

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsSubTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix ClosedSubmoduleSystem

theorem integralIdentityLeRel {T : ClosedSubmoduleSystem} {S n : T.toSubmoduleSystem.Sub Unit} (hS : T.IsPure S) (hn : n ∈ T.L Unit) :
    T.limUnderAtTop_2 S n - T.toLatticeSystem.logIndex n ≤ (T.rel T.o (n ⊔ S)).toReal := by
  have ho : T.o ∈ T.L Unit := ZeroNeTopSupMemTheory.submoduleSystemSubMem_2
  have lim := (tendstoGtComapDistinct hS hn).sub (tendstoGtComapDistinct hS ho)
  rw [valueEqZero_163 hS, sub_zero] at lim
  refine le_of_tendsto (lim.sub_const _) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  obtain ⟨hltImpl, hnφ⟩ := comapDistinctEqIntegralIdentity_2 hS hn φ
  obtain ⟨hFinrankEqBy_5, hCoords_2⟩ := comapDistinctEqIntegralIdentity_2 hS ho φ
  have le : S ≤ T.scale (-φ) S := (sIdentity hS.1).ge.trans (subAddCancelSubNonnegLe (neg_nonpos.2 hφ) hS.1)
  have h₁ := T.relLeENNReal T.o (n ⊔ S) (T.scale (-φ) S)
  rw [sup_assoc, sup_eq_right.2 le] at h₁
  have h₂ := ENNReal.toReal_mono (ZeroNeTopSupMemTheory.relDistinct (T.L_le_C _ ho)
    ((relIff ((T.C _).sup_mem (T.L_le_C _ hn) hS.1)).2
      (ne_top_of_le_ne_top (T.fin _ hn).2 (T.relBound _ le_sup_left)))) h₁
  have h₃ := comapDistinctEqIntegralIdentity hFinrankEqBy_5 hltImpl
  have h₄ : 0 ≤ (T.rel (n ⊔ T.scale (-φ) S) (T.o ⊔ T.scale (-φ) S)).toReal := ENNReal.toReal_nonneg
  rw [hnφ, hCoords_2, LatticeSystem.integralIdentityEqZero]
  simp only [comapDistinct, SubmoduleSystem.Sub.nIdentity] at h₃ ⊢
  linarith

variable {A : ArithmeticGaussianGeometry} (ℓ : Nat.Primes) {y z : A.M.F} {R₀ R₁ e : ℕ} {u : ℤ}

def weierstrassPIdentity (q : ℕ) (y : A.M.F) (R₀ j : ℕ) : (A.pl ℓ).T.toSubmoduleSystem.Sub Unit :=
  (A.pl ℓ).T.scale (q * (R₀ - j)) ((A.pl ℓ).realizeFiltration ((q : ℝ≥0) • y)).pt.1

theorem coordsMem (q j : ℕ) : weierstrassPIdentity ℓ q y R₀ j ∈ (A.pl ℓ).T.L Unit := hSTendstoMem _ ((A.pl ℓ).realizeFiltration _).pt.2

theorem grpOverEqAdd (q j : ℕ) (S : A.M.Sub Unit) :
    (A.pl ℓ).T.limUnderAtTop_2 (A.realize ℓ S) (weierstrassPIdentity ℓ q y R₀ j) - (A.pl ℓ).T.toLatticeSystem.logIndex (weierstrassPIdentity ℓ q y R₀ j) =
      A.grpOverPrimes ℓ S ((A.pl ℓ).isUnitIffEval ((q : ℝ≥0) • y)) + q * ((1 - FiniteMassSubmoduleSystem.rank S) * (R₀ - j - y.firstMoment)) := by
  have hν := ((A.pl ℓ).isUnitIffEval ((q : ℝ≥0) • y)).pt.2
  have e : weierstrassPIdentity ℓ q y R₀ j = (A.pl ℓ).T.scale (-(-(q * (R₀ - j - y.firstMoment)))) ((A.pl ℓ).isUnitIffEval ((q : ℝ≥0) • y)).pt.1 := by
    rw [GeometryPlace.negNegPreStepEq, ← singleEqMul _ _ ((A.pl ℓ).T.L_le_C _ ((A.pl ℓ).realizeFiltration _).pt.2), L2Filtration.mulIdentity_2, weierstrassPIdentity]
    congr 1
    push_cast
    ring
  have integralIdentity : (A.pl ℓ).T.toLatticeSystem.logIndex ((A.pl ℓ).isUnitIffEval ((q : ℝ≥0) • y)).pt.1 = 0 := ((A.pl ℓ).integralIdentityIdentity _ y).2.1
  rw [e, addIdentity_30 (A.isPure_and_localRank_eq_rank ℓ S).1 hν, integralIdentityIdentity_6 _ hν, integralIdentity, (A.isPure_and_localRank_eq_rank ℓ S).2, grpOverPrimes, Fintype.card_unit]
  push_cast
  ring

theorem grpOverLePadicValInt_3 (hy : A.IsFiniteStepGenerated y) (hu : u ≠ 0) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) {i j : ℕ} {w : ℤ} (hw : u ^ (i - j) ∣ w) :
    (A.realize ℓ (y.step (R₀ - i))).map (w • (1 : Matrix Unit Unit ℤ)) ≤ weierstrassPIdentity ℓ (padicValInt ℓ u) y R₀ j := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  set q := padicValInt ℓ u with hq
  have hq₀ : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 fun h => by
    simp [hq, padicValInt.eq_zero_iff, ℓ.2.ne_one, hu, hℓ] at h
  have hC := (A.isPure_and_localRank_eq_rank ℓ (y.step (R₀ - i))).1.1
  obtain ⟨w, rfl⟩ := hw
  have val : padicValInt ℓ (u ^ (i - j)) = (i - j) * q := by
    rw [padicValInt, Int.natAbs_pow, padicValNat.pow, hq, padicValInt]
  have h₂ : (q : ℝ) * (R₀ - j) + -(q * (R₀ - i)) ≤ ((i - j) * q : ℕ) := by
    have : (i : ℝ) ≤ (i - j : ℕ) + j := by exact_mod_cast le_tsub_add
    have := mul_le_mul_of_nonneg_left this q.cast_nonneg
    push_cast
    linarith
  have h₃ := ((A.pl ℓ).isLUB_realizeFiltration _ (hy.smul q).1).1 ⟨q * (R₀ - i), rfl⟩
  simp only [L2Filtration.stepBoundInProof hq₀, NNReal.coe_natCast, ← A.realize_eq_pl] at h₃
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hq₀)] at h₃
  rw [mul_comm, mul_smul]
  refine (matrixLeS _ _ _).trans (le_trans ?_
    ((monotoneInProof _ ((A.pl ℓ).T.scale_mem_C _ _ hC) ((A.pl ℓ).T.L_le_C _ ((A.pl ℓ).realizeFiltration _).pt.2)).2 h₃))
  rw [← singleEqMul _ _ hC, A.map_smul_eq_scale_padicValInt ℓ _ hC _ (pow_ne_zero _ hu), val]
  exact subAddCancelSubNonnegLe h₂ hC

theorem grpOverMembership_3 {ι : Type} [Fintype ι] {U : ι → A.M.Sub Unit} {x} (hx : x ∈ (A.realize ℓ (BinaryForms.piSubspace U)).1) (j : ι) :
    (fun _ : Unit => x j) ∈ (A.realize ℓ (U j)).1 := by
  rw [grpOverEqUniv] at hx
  exact comapSubmoduleIff_4.1 (infIff.1 hx j (Finset.mem_univ j))

theorem grpOverIdentity_24 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) :
    A.realize ℓ (existsIdealMvPolynomial (intMatrixCast ℚ g) y R₀ e) = (A.realize ℓ (aevalEqZero_4 y R₀ e)).map (BinaryForms.symPowMatrix g e) := by
  have split : BinaryForms.symPowMatrix g.adjugate e * BinaryForms.symPowMatrix g e = 1 := by
    rw [← BinaryForms.matrixIdentity_16, mul_adjugate, hg, one_smul, BinaryForms.matrixEqOne_3]
  rw [← grpOverIdentity_3 ℓ split, existsIdealMvPolynomial]
  exact congrArg (fun t => A.realize ℓ (SubmoduleSystem.Sub.map t _)) (BinaryForms.matrixIdentity_35 (Int.castRingHom ℚ) g e).symm

variable (d : ArakelovDegree A) {Γ : A.M.Sub (Fin e)} {g : Matrix (Fin 2) (Fin 2) ℤ} {r : Matrix (Fin (2 * R₁)) (Fin e) ℤ}
include d

theorem padicValIntLeFromCols (hΓ : A.IsStepGenerated Γ) (hy : A.IsFiniteStepGenerated y) (hz : A.IsFiniteStepGenerated z) (hR : BinaryForms.IsIntegerStepWithin z R₁) (hg : g.det = 1)
    (le : Γ ≤ existsIdealMvPolynomial (intMatrixCast ℚ g) y R₀ e)
    (top : rationalImage (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (directSumSubspace Γ (BinaryForms.mulEqPrime z R₁)) = ⊤)
    (hu : u ≠ 0) (dvd : ∀ j i, u ^ (i.1 - j.1) ∣ (r * BinaryForms.symPowMatrix g e) j i) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) :
    (A.pl ℓ).b z ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • y)) +
        padicValInt ℓ u * ∑ j, subInProof_50 z R₁ j * (R₀ - j - y.firstMoment) ≤
      A.localImageDefect ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (directSumSubspace Γ (BinaryForms.mulEqPrime z R₁)) := by
  have fin := matrixDistinct ℓ (d.summable (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) _
    (submoduleSystemDirectSumSubmodules hΓ (submoduleSystem fun j : Fin (2 * R₁) => hz.2 (R₁ - j))))
  have image : (A.realize ℓ Γ).map r ≤ (A.realize ℓ (aevalEqZero_4 y R₀ e)).map (r * BinaryForms.symPowMatrix g e) := by
    rw [← SubmoduleSystem.Sub.hIdentity, ← grpOverIdentity_24 ℓ hg]
    exact monoIdentity r ((A.realize ℓ).mono le)
  have coords := (A.pl ℓ).T.relBound_50 (A.pl ℓ).T.o
    (fun j : Fin (2 * R₁) => weierstrassPIdentity ℓ (padicValInt ℓ u) y R₀ j ⊔ A.realize ℓ (z.step (R₁ - j)))
    (X := (A.realize ℓ Γ).map r ⊔ A.realize ℓ (BinaryForms.mulEqPrime z R₁)) fun x hx j => by
      obtain ⟨f, hf, s, hs, rfl⟩ := addIff_3.1 hx
      obtain ⟨c, hc, rfl⟩ := image hf
      exact addIff_3.2 ⟨_, arithmeticActionMembership j (grpOverMembership_3 ℓ hc) fun i => grpOverLePadicValInt_3 ℓ hy hu hℓ (dvd j i), _,
        grpOverMembership_3 ℓ hs j, rfl⟩
  have tau : A.localImageDefectENNReal ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (directSumSubspace Γ (BinaryForms.mulEqPrime z R₁)) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow _) ((A.realize ℓ Γ).map r ⊔ A.realize ℓ (BinaryForms.mulEqPrime z R₁)) := by
    rw [localImageDefectENNReal, show SubmoduleSystem.Sub.map _ _ = _ from top, subIdentity_2, A.realize_directSum, directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS]
  rw [← tau] at coords
  rw [iocIdentity_3 ℓ hR _ ((A.pl ℓ).integralIdentityIdentity _ y).2.1, iocEqRange R₁ fun a => A.grpOverPrimes ℓ (z.step a) _, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine le_trans ?_ (ENNReal.toReal_mono fin coords)
  rw [ENNReal.toReal_sum fun j hj => ne_top_of_le_ne_top fin
    ((Finset.single_le_sum (fun _ _ => zero_le) hj).trans coords)]
  exact Finset.sum_le_sum fun j _ => (grpOverEqAdd ℓ _ j _).ge.trans
    (integralIdentityLeRel (A.isPure_and_localRank_eq_rank ℓ _).1 (coordsMem ℓ _ _))

theorem mvPolynomialLeLog_3 (hΓ : A.IsStepGenerated Γ) (hy : A.IsFiniteStepGenerated y) (hz : A.IsFiniteStepGenerated z) (hR : BinaryForms.IsIntegerStepWithin z R₁) (hg : g.det = 1)
    (le : Γ ≤ existsIdealMvPolynomial (intMatrixCast ℚ g) y R₀ e)
    (top : rationalImage (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (directSumSubspace Γ (BinaryForms.mulEqPrime z R₁)) = ⊤)
    {u : ℕ} (hu : u ≠ 0) (dvd : ∀ j i, (u : ℤ) ^ (i.1 - j.1) ∣ (r * BinaryForms.symPowMatrix g e) j i) :
    A.mvPolynomialInProof_4 u z y + Real.log u * ∑ j, subInProof_50 z R₁ j * (R₀ - j - y.firstMoment) ≤ ∑ ℓ ∈ idealNeZero u, Real.log ℓ *
      A.localImageDefect ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (directSumSubspace Γ (BinaryForms.mulEqPrime z R₁)) := by
  rw [mvPolynomialEqIco hu, ← logIdentity_18 hu, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rw [logPadicValInt, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (padicValIntLeFromCols ℓ d hΓ hy hz hR hg le top (Int.natCast_ne_zero.2 hu) dvd
    (Int.natCast_dvd_natCast.2 ((asIdealIff hu).1 hℓ))) (Real.log_natCast_nonneg _)

end FromColsSubTheory
end ArithmeticProofFramework
