module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.AckMembership
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.LamBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ} (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)

theorem arithmeticInitCondition {s : Sc} {𝒮 : FamImpl A n C₀ s} {j : ℕ} {B : boxInitCondition s n C₀ j} {G : A.M.F} {ε ε' D : ℝ}
    (h : InitCondition d 𝒮 B G ε D) (hε : ε ≤ ε') : InitCondition d 𝒮 B G ε' D := ⟨h.rat, h.lift.mono hε hε, h.off⟩
theorem ratMono {s : Sc} (hs : toAffinePoint_2 s) {𝒮 : FamImpl A n C₀ s} {j : ℕ} {B : boxInitCondition s n C₀ j} {y : A.M.F}
    {R R' D D' ε ε' : ℝ} (h : MvPolynomialSmallAevalIsLeftData d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    MvPolynomialSmallAevalIsLeftData d 𝒮 B y R' D' ε' :=
  have hl := mul_le_mul_of_nonneg_right hε hs.lamStrictBound.le
  ⟨h.rat.mono hR hD, h.hDistBound_3, h.shadow.mono hε fun _ ⟨yo, sh, range, isOpenMemTarget⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, isOpenMemTarget.trans hl⟩⟩

theorem resLam_3 {s : Sc} {p : Nat.Primes} (S : LamDenseIsDenseLamData (p := p) (A.res p) n s.lam s.subringMembership) {q q' : ℕ} [NeZero q]
    [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n) {y G : (A.res p).M.F}
    {yo : (MixedSampleSpace → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (isOpenMemTarget : dist y (S.evalEqZero_2 (yo B.X)) ≤ δ)
    (lift : ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.Y) → dist G (S.evalEqZero_2 (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • (y ⊞₂ hiN s.subringMembership s.lam • G)) (y ⊞₂ hiN s.subringMembership s.lam • G) ≤ e) :
    PderivGtCondition S.T s j (e + 2 * δ + 2 * (hiN s.subringMembership s.lam * ε)) q' yo := by
  set ϱ := hiN s.subringMembership s.lam
  have hX := coordInProof_3 hq B.naturalInProof_3
  have hY := locInProof_13 (coordInProof_3 hq' B.naturalInProof_2).1
  have close : ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.Y) → dist (y ⊞₂ ϱ • G) (S.evalEqZero_2 (yo B.X ⊞₂ ϱ • S.T.G j E)) ≤ δ + ϱ * ε := by
    intro E hE
    rw [S.coneIdentityMatrixEq, S.isometryDistEqEq]
    refine (distBound _ _ _ _).trans (add_le_add isOpenMemTarget ?_)
    rw [RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left (lift E hE) ϱ.2
  have box : ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.Y) → dist (yo (moveVar (B.g p) B.X) ⊞₂ ϱ • S.T.G j E) (yo B.X ⊞₂ ϱ • S.T.G j E) ≤
      e + 2 * δ + 2 * (ϱ * ε) := by
    intro E hE
    have hEImpl : FilterPrimesPrimesCondition s (moveVar (B.g p)⁻¹ E) (lieLeNorm B.Y) := by
      have := hE.locInProof hY (B.g p)⁻¹
      rwa [show moveVar (B.g p)⁻¹ (lieLeNorm B.Y) = lieLeNorm B.Y from
        congrArg lieLeNorm ((congrArg (moveVar (B.g p)⁻¹) (B.mvPolynomialInl_2 p).symm).trans (eIdentity _ _))] at this
    have existsMatrixFull : yo (moveVar (B.g p) B.X) ⊞₂ ϱ • S.T.G j E = B.g p • (yo B.X ⊞₂ ϱ • S.T.G j (moveVar (B.g p)⁻¹ E)) := by
      rw [isometrySmulLipschitzWithEq, smul_comm, eqv _ _ hX, (S.T.eqvReflSubmoduleMatrix j hj).eqv _ _ hEImpl.1, zIdentity_4]
    have h₁ := close _ hEImpl
    rw [← dist_smul (B.g p), dist_comm] at h₁
    rw [existsMatrixFull, ← S.distIdentity_8, S.appMapTopEq]
    linarith [close E hE, dist_triangle4 (B.g p • S.evalEqZero_2 (yo B.X ⊞₂ ϱ • S.T.G j (moveVar (B.g p)⁻¹ E)))
      (B.g p • (y ⊞₂ ϱ • G)) (y ⊞₂ ϱ • G) (S.evalEqZero_2 (yo B.X ⊞₂ ϱ • S.T.G j E))]
  intro X Y E hXY hE
  obtain ⟨g, hg⟩ := conj' (B.valuationIdentity_2 hq hq').1 hXY.1 fun c => ((B.valuationIdentity_2 hq hq').2 c).trans (hXY.2 c).symm
  obtain rfl : X = moveVar g B.X := funext fun ω => (congrArg Prod.fst (congrFun hg ω)).symm
  obtain rfl : Y = moveVar g B.Y := funext fun ω => (congrArg Prod.snd (congrFun hg ω)).symm
  have hEImpl : FilterPrimesPrimesCondition s (moveVar g⁻¹ E) (lieLeNorm B.Y) := eIdentity g (lieLeNorm B.Y) ▸ hE.locInProof (hY.locInProof g) g⁻¹
  have shift : (mvPolynomialPolynomial_2 (moveVar g B.X) fun ω => (p : ℕ) * lieLeNorm (moveVar g B.Y) ω) = moveVar g (moveVar (B.g p) B.X) := by
    rw [B.mvPolynomialInl]
    rfl
  have := box _ hEImpl
  rwa [← dist_smul g, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, smul_comm, eqv _ _ hX, eqv _ _ (hX.locInProof _), (S.T.eqvReflSubmoduleMatrix j hj).eqv _ _ hEImpl.1,
    zIdentity_4, ← shift] at this

include h₀
theorem mapsToIdentity : ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ), j < n → ∀ (B : boxInitCondition s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), InitCondition d 𝒮 B G ε' D' → MvPolynomialSmallAevalIsLeftData d 𝒮 B y R D ε → MatrixAlgCondition B y G ς e →
    EvalGtNcardCondition (ε + ε' + ς) fun p => ∃ yo, submoduleInProof_7 (𝒮 p).T j (ε * s.lam) yo ∧
      PderivGtCondition (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.logHeightLeFinrank_2 n C₀ (ex n j)) yo ∧
      dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [subIff_6, arithmeticSubIff_4 n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.depGt hG.lift).depGt move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, isOpenMemTarget⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.naturalInProof_2 (oneBound_19 n j) p
  have weight := mul_le_mul_of_nonneg_right hs.arithmeticLeLam (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (resLam_3 (𝒮 p) (s.leAddLeftLamIdentityLe n C₀ _) (s.leAddLeftLamIdentityLe n C₀ _) B hj.le sh.eqv isOpenMemTarget lift move).mono
    (by linarith), isOpenMemTarget⟩

include hA
theorem iterate (b : ℕ) (hb : 0 < b) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ),
    j < n → ∀ (B : boxInitCondition s n C₀ j) (G : A.M.F), InitCondition d 𝒮 B G (s.erImpl a) (s.lam ^ c) →
    ∃ y, MvPolynomialSmallAevalIsLeftData d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.erImpl b) ∧ MatrixAlgCondition B y G (s.erImpl b) (3 * (s.erImpl b * s.lam) + 1) := by
  obtain ⟨a₁, honeImpl⟩ := ackMembership (n := n) hA h₀ (b + (2 * b + 3))
  obtain ⟨a₂, hstepImpl⟩ := lamBound_26 (n := n) hA h₀ (b + (2 * b + 3))
  refine ⟨a₁ + a₂, fun c => ?_⟩
  obtain ⟨C₁, honeImpl⟩ := honeImpl c
  obtain ⟨C₂, hstepImpl⟩ := hstepImpl c
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [subIff_6, honeImpl, hstepImpl, aevalIdentity_9 1 (2 * b + 3), lamBound 1 (C₁ + C₂ + 2)]
    with s hs honeImpl hstepImpl hlam hJImpl 𝒮 j hj B G hG
  set ε := s.erImpl (b + (2 * b + 3)) with hε
  have hl := hs.lamStrictBound
  have ht := hs.t
  have hε0 : 0 < ε := hs.valuePos_4 _
  set M := ⌊2 * s.t ^ (2 * b + 2)⌋₊ + 1 with hM
  have hpowImpl : 1 ≤ s.t ^ (2 * b + 2) := one_le_pow₀ (by linarith)
  have hPowEqLtFloorAddOne : 2 * s.t ^ (2 * b + 2) < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have hCardLePow : (M : ℝ) ≤ s.t ^ (2 * b + 3) := by
    have := Nat.floor_le (a := 2 * s.t ^ (2 * b + 2)) (by linarith)
    rw [hM, pow_succ s.t (2 * b + 2)]
    push_cast
    nlinarith
  have normLeEval : ∀ i < M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₁ + i * s.lam ^ C₂ ≤ s.lam ^ (C₁ + C₂ + 2) ∧ (i + 1) * ε ≤ s.erImpl b := by
    intro i hi
    have hi₁ : (i : ℝ) + 1 ≤ s.t ^ (2 * b + 3) := le_trans (by exact_mod_cast hi) hCardLePow
    have hi₂ : (i : ℝ) ≤ s.lam := by linarith
    refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hi₁ hε0.le).trans_eq (hs.powIdentity_20 _ _)⟩
    · have h₁ : (i : ℝ) * (4 * s.lam * s.t) ≤ s.lam * (4 * s.lam * s.t) := by gcongr
      have h₂ : s.lam ^ 2 * (100 * s.t) ≤ s.lam ^ 2 * s.lam := by gcongr; nlinarith [hs.lam]
      linarith [hs.lamBound_7 (show 2 < 3 by omega), hs.oneLeLam 3]
    · have h₁ : (i : ℝ) * s.lam ^ C₂ ≤ s.lam ^ (C₂ + 1) := by rw [pow_succ']; gcongr
      linarith [hs.lamBound_8 (show C₁ < C₁ + C₂ + 2 by omega)    (show C₂ + 1 < C₁ + C₂ + 2 by omega)]
  have sq : s.erImpl b ^ 2 = s.erImpl (2 * b) := by rw [Sc.erImpl, Sc.erImpl, ← pow_mul, mul_comm]
  refine (existsValuationCondition (M := M) (N := fun y => radius y ^ 2) (N₀ := (s.t * s.lam) ^ 2)
    (κ := s.erImpl (2 * b) * s.lam ^ 2 / 2)
    (St := fun i y => MvPolynomialSmallAevalIsLeftData d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t)) (s.lam ^ C₁ + i * s.lam ^ C₂) ((i + 1) * ε))
    (ValuationCondition := fun y => MatrixAlgCondition B y G (s.erImpl b) (3 * (s.erImpl b * s.lam) + 1))
    (by have := hs.valuePos_4 (2 * b); positivity) (fun _ => sq_nonneg _) ?_ ?_ ?_).elim
    fun i ⟨hi, y, hy, move⟩ => ⟨y, ratMono hs hy (normLeEval i hi).1 (normLeEval i hi).2.1 (normLeEval i hi).2.2, move⟩
  · have h₁ : s.t ^ (2 * b + 2) * s.erImpl (2 * b) = s.t ^ 2 := by
      have := hs.powIdentity_20 (2 * b) 0
      rw [zero_add, Sc.erImpl, Sc.erImpl, pow_zero] at this
      rw [pow_add, mul_right_comm, Sc.erImpl, this, one_mul]
    have h₂ := mul_lt_mul_of_pos_right hPowEqLtFloorAddOne (half_pos (mul_pos (hs.valuePos_4 (2 * b)) (pow_pos hl 2)))
    refine lt_of_eq_of_lt ?_ h₂
    rw [mul_pow, ← h₁]
    ring
  · obtain ⟨y, hy, sqrtLog_7⟩ := honeImpl 𝒮 j hj B G (arithmeticInitCondition hG (hs.powLePowOfLeOneInvPosLe (by omega)))
    exact ⟨y, by simpa using hy, pow_le_pow_left₀ (valueNonneg _) sqrtLog_7 2⟩
  · intro i hi y hy sqrtLog_7
    obtain ⟨hR, hD, he⟩ := normLeEval i hi
    have hLamEqAbsLeOfSqLeSq : radius y ≤ s.t * s.lam := (abs_le_of_sq_le_sq' sqrtLog_7 (by positivity)).2
    obtain ⟨y', Ψ, hΨ, hy', sFiniteInProof, move⟩ := hstepImpl 𝒮 j hj B G y _ _ _ (arithmeticInitCondition hG (hs.powLePowOfLeOneInvPosLe (by omega))) hy hR
      (by linarith) (by linarith [hs.mulLeOne_2 hb]) (by nlinarith)
    rcases le_or_gt Ψ ((s.erImpl b * s.lam) ^ 2) with small | largeImpl
    · have : √Ψ ≤ s.erImpl b * s.lam := Real.sqrt_le_iff.2 ⟨(mul_pos (hs.valuePos_4 b) hl).le, small⟩
      exact .inl (EvalGtNcardCondition.mono move (hs.powLePowOfLeOneInvPosLe (by omega)) fun _ hp => hp.trans (by linarith))
    · refine .inr ⟨y', ratMono hs hy' ?_ ?_ ?_, ?_⟩
      iterate 3 exact le_of_eq (by push_cast; ring)
      rw [mul_pow, sq] at largeImpl
      linarith [mul_le_mul_of_nonneg_right (hs.mulBoundInProof_8 (show 2 * b < b + (2 * b + 3) by omega)) (sq_nonneg s.lam),
        mul_pos hε0 (pow_pos hl 2)]

theorem starIdentity {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCondition_3 d n C₀ j a c → KeepKeepData d n C₀ j a' C' := by
  obtain ⟨a, hitImpl⟩ := iterate (n := n) hA h₀ (a' + 1) a'.succ_pos
  refine ⟨a + (a' + 1), fun c => ?_⟩
  obtain ⟨C', hitImpl⟩ := hitImpl c
  refine ⟨C', fun h => ?_⟩
  filter_upwards [subIff_6, famZMod_3 h₀ h, hitImpl, mapsToIdentity (d := d) (n := n) h₀, oneLeLam_2 (a' + 1)]
    with s hs lamInProof_116 hitImpl hper one 𝒮
  obtain ⟨B, G, hG⟩ := lamInProof_116 𝒮
  obtain ⟨y, hy, move⟩ := hitImpl 𝒮 j hj B G (arithmeticInitCondition hG (hs.powLePowOfLeOneInvPosLe (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.addBound_26 a') hs.lamStrictBound.le
  refine ⟨B.naturalInProof_3, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (arithmeticInitCondition hG (hs.powLePowOfLeOneInvPosLe (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.addBound_26 a', hs.valuePos_4 (a' + 1)]) fun p ⟨yo, sh, hp, isOpenMemTarget⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), isOpenMemTarget.trans (by linarith)⟩⟩

end ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
