module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.DepRPos
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

private theorem monoMapInfLeLe {L : Type*} [CompleteRankLattice L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (hZImpl : Z ≤ Y ⊔ V' ⊔ T) : val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' := sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := RealValuedLattice.strictMonotoneLe (inf_le_inf_left E hZImpl)
  have h₂ := RealValuedLattice.subLeAdd E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := RealValuedLattice.val_sup_add_val_inf (Y ⊔ V') T
  have h₄ := CompleteRankLattice.padicValRatNonneg ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    RealValuedLattice.strictMonotoneLe (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith

section measurabilityInProof
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem polynomialIdentity_46 {g : M.toSubmoduleSystem.subalgebraEnd} {f : Polynomial K} (hf : f.coeff 0 = 1) {n : ℕ} {A : M.Sub Unit}
    (hA : A ≤ Sub.subInProof_18 (g ^ n) ⊥) : rank (A.subInProof_3 (Polynomial.aeval g f) : M.Sub Unit) = rank A := by
  have isRelPrimeBind : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have h := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at h
    linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := isRelPrimeBind.pow_right (n := n)
  have one : Polynomial.aeval g a * Polynomial.aeval g f + Polynomial.aeval g b * g ^ n = 1 := by
    simpa using congrArg (Polynomial.aeval g) hab
  have bot : A ⊓ Sub.subInProof_18 (Polynomial.aeval g f) ⊥ = ⊥ := by
    refine le_bot_iff.1 ((Sub.aIdentity_4 _).ge.trans ?_)
    rw [← one]
    refine (Sub.addBound_11 _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.mulIdentity_15] <;>
      refine (Sub.monotoneLLe _ ((Sub.galoisConnectionSub _).l_le ?_)).trans (Sub.subEqBot_5 _).le
    exacts [inf_le_right, inf_le_left.trans hA]
  rw [subIdentity_6 (Polynomial.aeval g f) A, bot, FiniteMassSubmoduleSystem.rank_bot, add_zero]

private theorem polynomialLeB {g : M.toSubmoduleSystem.subalgebraEnd} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.subInProof_18 (g ^ n) ⊥) (h : ∀ i ≤ n, A.subInProof_3 (g ^ i) ≤ B) : A.subInProof_3 (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.sumLeB fun i _ => (Sub.smulMemLe _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.mulIdentity_15]
    exact ((Sub.monotoneLLe _ ((Sub.galoisConnectionSub _).l_le hA)).trans (Sub.subEqBot_5 _).le).trans bot_le
end measurabilityInProof

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace SubringGenEvalCanData
variable (S : SubringGenEvalCanData dep)

private theorem submoduleLtAdd : (S.submoduleInProof_35 : ℝ) < S.P.N + 1 := Nat.ceil_lt_add_one S.valuePos_7.le

private theorem posCardLe : 8 ≤ S.P.N := by
  have h₁ := S.factorialBoundValuePosLe
  have h₂ := S.ok.cardDepLe
  have h₃ := S.ok.ε_pos
  have h₄ : (0 : ℝ) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε := by positivity
  rw [S.ok.variableChangeEq] at h₁
  nlinarith [S.valuePos_7]

private theorem measurableSetBound_6 (c : ℝ) :
    MeasurableSet (S.P.subringPadicAlgCl ∩ {ω | ∀ β' : WittCoordinatePolynomials.elimInr dep, S.P.y ω β' ≤ c}) := by
  have := S.P.measurableSubring (B := WittCoordinatePolynomials.elimInr dep)
  refine S.P.measurableSetSubring_2.inter ?_
  measurability

private theorem valueNonneg_185 {ω : subringInProof (WittCoordinatePolynomials.elimInr dep)} (h : ω ∈ S.P.subringPadicAlgCl) (β : WittCoordinatePolynomials.elimInr dep) :
    0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have h₁ := (h.1 β).2
  simp only [morGt] at h₁
  exact ⟨(h.2 β).1, by simp only [IdealIndRenameBindData.y]; linarith⟩

private theorem fIffLeCard : (existsCastSubmatrix (fIff dep) S.κ).real (S.P.subringPadicAlgCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submoduleInProof_35 + 2}) ≤
    2 * (S.P.r * (3 * S.P.N) ^ Fintype.card (WittCoordinatePolynomials.elimInr dep)) := by
  have hN := S.posCardLe
  have hNBound_4 := S.submoduleLtAdd
  let G : Set (WittCoordinatePolynomials.elimInr dep → ℝ) := Set.Icc 0 fun _ => 3 * S.P.N
  have sub : S.P.subringPadicAlgCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submoduleInProof_35 + 2} ⊆ S.P.subringInProof_55 G := fun ω h =>
    ⟨h.1.1, fun β => (S.valueNonneg_185 h.1 β).1, fun β => by linarith [(S.valueNonneg_185 h.1 β).2, h.2 β]⟩
  have integralIdentity : volume.real G = (3 * S.P.N) ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal fun _ => by simp only [Pi.zero_apply]; linarith]
    simp
  have flat := S.ok.hMulBound_9 G measurableSet_Icc fun x hx β => ⟨hx.1 β, by linarith [hx.2 β]⟩
  rw [integralIdentity] at flat
  have pos : 0 ≤ S.P.r * (3 * S.P.N) ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) := by have := S.ok.r_pos; positivity
  have small : 10 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε ≤ 1 := by nlinarith [S.ok.cardDepLe, S.ok.ε_pos]
  refine (measureReal_mono sub).trans ?_
  nlinarith [(abs_le.1 flat).2, mul_le_mul_of_nonneg_right small pos]

private theorem cellLeCard (β : WittCoordinatePolynomials.elimInr dep) :
    rank (S.X.C.cell (S.P.subringPadicAlgCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submoduleInProof_35 + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submoduleInProof_35)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep))) := by
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.submoduleInProof_35 - 2) _ S.P.s (S.measurableSetBound_6 _) S.ok.hValueNonneg_16
    fun ω h => ⟨?_, ?_⟩).trans ?_
  · have := h.2 β
    simp only [IdealIndRenameBindData.y] at this
    linarith
  · obtain ⟨h₀, h₁⟩ := S.valueNonneg_185 h.1 β
    have completionIdentity := S.ok.completionIdentity β
    simp only [IdealIndRenameBindData.y] at h₁
    have hj : (0 : ℝ) < (fIff dep β : ℝ) + 1 := by positivity
    have key : (ω β).1 + (fIff dep β * (ω β).1 + (ω β).2) / (fIff dep β + 1) + (S.P.A + S.P.Δ) / (fIff dep β + 1) ≤
        2 * (S.P.A + S.P.Δ) := by
      rw [add_assoc, ← add_div, ← le_sub_iff_add_le', div_le_iff₀ hj]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (fIff dep β)) (h₀.trans h₁.le)]
    linarith [S.submoduleLtAdd, S.valuePos_7]
  · rw [S.X.law]
    refine (mul_le_mul_of_nonneg_left S.fIffLeCard (Real.exp_pos _).le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left S.ok.small S.ok.r_pos.le]

theorem liftLeCard (β : WittCoordinatePolynomials.elimInr dep) :
    rank (S.m.lift (S.X.C.cell (S.P.subringPadicAlgCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submoduleInProof_35 + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submoduleInProof_35))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep)) := by
  have meet := S.cellLeCard β
  set E := S.X.C.cell (S.P.subringPadicAlgCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submoduleInProof_35 + 2}) with hE
  set Y := S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submoduleInProof_35) with hY
  let T : Set (subringInProof (WittCoordinatePolynomials.elimInr dep)) := {ω | ∃ β, S.P.R ≤ (ω β).2}
  have hT : MeasurableSet T := by measurability
  have hV := S.P.measurableSetSubring_4 (B := WittCoordinatePolynomials.elimInr dep)
  have hK : S.X.submoduleMatrix_5 S.P ≤ S.X.C.cell S.P.subringInProof_49ᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.hCellIdentity_2 _ _ hV.compl hT]
    refine S.X.C.cellBound (S.P.measurableSetSubring.diff S.P.measurableSetSubring_2) (hV.compl.union hT)
      (LE.le.eventuallySubset fun ω h => ?_)
    by_contra hω
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, T, Set.mem_ofPred_eq, not_exists, not_le] at hω
    exact h.2 ⟨hω.1, fun β' => ⟨(h.1 β').2, hω.2 β'⟩⟩
  have keep : Y = Y ⊓ S.X.C.cell S.P.subringInProof_49 ⊔ Y ⊓ S.X.C.cell S.P.subringInProof_49ᶜ :=
    S.X.singleIdentity_26 β _ {v | ∀ β', S.P.A ≤ v β' ∧ v β' < S.P.A + S.P.Δ} (by measurability)
  have logInProof : rank (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.submoduleMatrix_5 S.P)) ≤ rank (E ⊓ Y) + val (S.X.C.cell T) :=
    monoMapInfLeLe (S.X.C.isComplCell hV) keep
      (S.X.C.cellBound (S.measurableSetBound_6 _) hV (LE.le.eventuallySubset fun ω h => h.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left hK)
  rw [S.X.C.hCellEqReal T hT, S.X.law] at logInProof
  rw [← S.m.hLiftIdentity Y, ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.logLePow _).trans ?_
  have pos : 0 ≤ S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep)) := measureReal_nonneg.trans S.ok.tail
  linarith [powLePowLeftSuccLeSuccLe (inf_le_left : E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.submoduleMatrix_5 S.P) ⊓ S.X.M S.P ≤ _), S.ok.tail,
    valueNonneg_5 (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.submoduleMatrix_5 S.P) ⊓ S.X.submoduleMatrix_5 S.P)]

private theorem mulIdentityEqMvPolynomial (β : WittCoordinatePolynomials.elimInr dep) (i : ℕ) :
    S.mulIdentity β ^ i = S.h.μ (MvPolynomial.X β ^ (S.p ^ β.1.2 * i)) := by
  rw [mulIdentity, ← pow_mul, map_pow]

private theorem mulIdentityBound (β : WittCoordinatePolynomials.elimInr dep) (i : ℕ) {H H' : Set (WittCoordinatePolynomials.elimInr dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.comapInProof d' β = S.comapInProof d β + i → (∀ β' ≠ β, S.comapInProof d' β' = S.comapInProof d β') → d' ∈ H') :
    (S.m.a.G.intermediateFieldGt H).subInProof_3 (S.mulIdentity β ^ i) ≤ S.m.a.G.intermediateFieldGt H' := by
  have mv := S.mvPolynomialMonomial_2 (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [← MvPolynomial.X_pow_eq_monomial, ← mulIdentityEqMvPolynomial] at mv
  refine (S.m.a.G.sBoundSubIdentityLe (fun d => (?_ : _ = _ * S.m.a.G.π d).trans (congrArg (· * _) (mv d))) H).trans
    (S.m.a.G.sBoundSubLe ?_)
  · rw [mul_assoc, S.m.a.G.idem]
  · rintro _ ⟨d, hd, rfl⟩ -
    refine h d hd _ ?_ fun β' hβ => ?_
    · have hp : (S.p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.hp.out.ne_zero
      simp only [WittCellGeometry.comapInProof, Pi.add_apply, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp [WittCellGeometry.comapInProof, Finsupp.single_eq_of_ne hβ]

private theorem comapLeLift : S.m.a.G.intermediateFieldGt {d | ∀ β', S.comapInProof d β' ≤ 2 * S.submoduleInProof_35} ≤
    S.m.lift (S.X.C.cell (S.P.subringPadicAlgCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submoduleInProof_35 + 2})) := by
  refine S.m.a.G.coordLeWithZero fun d hd => (S.m.liftBound_2 d).trans (S.m.mono (S.X.C.cellBound ?_ (S.measurableSetBound_6 _)
    (LE.le.eventuallySubset fun ω h => ⟨h.1, fun β' => ?_⟩)))
  · have := S.P.measurableSubring (B := WittCoordinatePolynomials.elimInr dep)
    refine S.P.measurableSetSubring_2.inter ?_
    measurability
  · linarith [(abs_le.1 (h.2 β')).2, hd β']

private theorem depComap (β : WittCoordinatePolynomials.elimInr dep) {J : S.m.N.toSubmoduleSystem.subalgebraEnd}
    (hJImpl : J ∈ WittCoordinatePolynomials.iteratedPreimage S.p (intermediateFieldAlgebraicClosure S.p) (dep := WittCoordinatePolynomials.elimInrDep dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.ddImpl + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.intermediateFieldGt {d | S.comapInProof d β ≤ S.submoduleInProof_35}).subInProof_3
      (idealSpan S.m.a.T (WittCoordinatePolynomials.wittVector_2 S.p (intermediateFieldAlgebraicClosure S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submoduleInProof_35)) := by
  have aevalIdentityEqCard : aevalIdentity_3 {β} = Pi.single β 1 := by
    funext β'
    simp [aevalIdentity_3, Pi.single_apply]
  rw [Sub.mulIdentity_15, ← aevalIdentityEqCard]
  refine (Sub.monotoneLLe _ (S.depSubmodule_2 hJImpl _)).trans (S.m.a.G.sBound_3 ?_)
  rintro _ ⟨d, hd, w, hw, rfl⟩
  refine S.m.move _ _ _ _ ?_
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.ddImpl + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  have hw' : (w β : ℝ) / (S.p : ℝ) ^ (S.ddImpl + β.1.2) ≤ 2 := (div_le_iff₀ hp).2 (by exact_mod_cast hw.1)
  have add : S.comapInProof (d + w) β = S.comapInProof d β + (w β : ℝ) / (S.p : ℝ) ^ (S.ddImpl + β.1.2) := by
    simp only [WittCellGeometry.comapInProof, Pi.add_apply, Nat.cast_add, add_div]
  rw [Finset.sum_singleton]
  linarith [show S.comapInProof d β ≤ S.submoduleInProof_35 from hd]

theorem subLeCard_4 (β : WittCoordinatePolynomials.elimInr dep) :
    rank (Sub.subInProof_18 (S.mulIdentity β ^ S.submoduleInProof_35) ⊥ ⊓ S.m.a.G.intermediateFieldGt {d | S.comapInProof d β ≤ S.submoduleInProof_35 ∧ ∀ β', S.comapInProof d β' ≤ 2 * S.submoduleInProof_35}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep)) := by
  obtain ⟨J, hJImpl, f, hf, e⟩ := S.h.lift.top β
  replace e : _ = Polynomial.aeval (S.mulIdentity β) f := e
  rw [← polynomialIdentity_46 hf inf_le_left]
  refine (powLePowLeftSuccLeSuccLe (le_inf ?_ ?_)).trans (S.liftLeCard β)
  · refine (polynomialLeB f inf_le_left fun i hi => ?_).trans S.comapLeLift
    refine (Sub.monotoneLLe _ inf_le_right).trans (S.mulIdentityBound β i fun d hd d' h₁ h₂ β' => ?_)
    rcases eq_or_ne β' β with rfl | hβ
    · linarith [hd.1, (Nat.cast_le (α := ℝ)).2 hi]
    · exact (h₂ β' hβ).trans_le (hd.2 β')
  · rw [← e]
    have fieldLe :
        S.m.a.G.intermediateFieldGt
            {d | S.comapInProof d β ≤ S.submoduleInProof_35 ∧
              ∀ β', S.comapInProof d β' ≤ 2 * S.submoduleInProof_35} ≤
          S.m.a.G.intermediateFieldGt {d | S.comapInProof d β ≤ S.submoduleInProof_35} := by
      apply S.m.a.G.sBoundSubLe
      intro d hd _
      exact hd.1
    exact (Sub.monotoneLLe _ (inf_le_right.trans fieldLe)).trans (S.depComap β hJImpl)

private theorem subLeCard_5 (T : Finset (WittCoordinatePolynomials.elimInr dep)) :
    rank (Sub.subInProof_18 (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.submoduleInProof_35))) ⊥ ⊓
      S.m.a.G.intermediateFieldGt {d | (∀ β ∈ T, S.comapInProof d β ≤ S.submoduleInProof_35) ∧ ∀ β, S.comapInProof d β ≤ 2 * S.submoduleInProof_35}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep))) := by
  induction T using Finset.induction_on with
  | empty =>
    have bot : Sub.subInProof_18 (1 : S.m.N.toSubmoduleSystem.subalgebraEnd) (⊥ : S.m.N.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.aIdentity_4 _).ge.trans ((Sub.galoisConnectionSub _).l_u_le _))
    simp [bot, FiniteMassSubmoduleSystem.rank_bot]
  | insert β T hβ ih =>
    rw [subIdentity_6 (S.mulIdentity β ^ S.submoduleInProof_35), Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul,
      Finset.prod_insert hβ, mul_comm (MvPolynomial.X β ^ _), map_mul, ← mulIdentityEqMvPolynomial]
    refine add_le_add ((powLePowLeftSuccLeSuccLe (le_inf ?_ ?_)).trans ih) ((powLePowLeftSuccLeSuccLe (le_inf inf_le_right ?_)).trans (S.subLeCard_4 β))
    · refine (Sub.galoisConnectionSub _).le_u ?_
      rw [← Sub.mulIdentity_15]
      exact (Sub.galoisConnectionSub _).l_le inf_le_left
    · refine (Sub.monotoneLLe _ inf_le_right).trans
        (S.mulIdentityBound β _ fun d hd d' h₁ h₂ => ⟨fun β' h => ?_, fun β' => ?_⟩)
      · exact (h₂ β' (ne_of_mem_of_not_mem h hβ)).trans_le (hd.1 β' (Finset.mem_insert_of_mem h))
      · rcases eq_or_ne β' β with rfl | h
        · linarith [hd.1 β' (Finset.mem_insert_self _ _)]
        · exact (h₂ β' h).trans_le (hd.2 β')
    · exact inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.sBoundSubLe fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))

theorem kernel : rank (S.cardEqLinearMap ⊓ S.m.a.G.intermediateFieldGt {d | ∀ β, S.comapInProof d β ≤ S.submoduleInProof_35}) ≤
    5 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep)) := by
  refine le_trans (powLePowLeftSuccLeSuccLe (inf_le_inf_left _ (S.m.a.G.sBoundSubLe fun d hd _ => ?_)))
    ((S.subLeCard_5 Finset.univ).trans_eq ?_)
  · exact ⟨fun β _ => hd β, fun β => by linarith [hd β, Nat.cast_nonneg (α := ℝ) S.submoduleInProof_35]⟩
  · rw [Finset.card_univ]
    ring
end SubringGenEvalCanData

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
