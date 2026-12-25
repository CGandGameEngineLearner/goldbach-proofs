module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.LowLam
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.SpanGtIndicatorIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.CommConstSmul
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.PrimePowerFiltrationSystemLow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.CardBound

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}
namespace PrimePowerFiltrationSystem
variable (S : PrimePowerFiltrationSystem D)

def gramEqDet (γ : ℝ → ℝ≥0) (n : ℕ) : Ultralimits.BotStepLinesCases W n := fun E a =>
  boxSum Finset.univ fun α => boxSum Finset.univ fun j : Fin n => a (α, j) • S.G γ n (j + 1) (E α)

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]
  {E : σ → MixedSampleSpace → ZMod (p ^ n)}

omit [W.IsDense] [DecidableEq σ] in
private theorem submoduleIdentity_36 (γ : ℝ → ℝ≥0) (E : σ → MixedSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) :
    S.gramEqDet γ n E a = boxSum Finset.univ fun α => S.aevalNeIdeal γ n (fun j => a (α, j)) (E α) := rfl

omit [W.IsDense] in
private theorem submoduleIdentityUnivUniqueGt (γ : ℝ → ℝ≥0) (E : MixedSampleSpace → ZMod (p ^ n)) (a : Unit × Fin n → ℝ≥0) :
    S.gramEqDet γ n (fun _ : Unit => E) a = S.aevalNeIdeal γ n (fun j => a ((), j)) E := by
  rw [submoduleIdentity_36, Finset.univ_unique, spanIdentity_8]

omit [W.IsDense] [DecidableEq σ] in
private theorem spanIdentityEq (γ : ℝ → ℝ≥0) (E : σ → MixedSampleSpace → ZMod (p ^ n)) (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) :
    S.gramEqDet γ n E (t • a) = t • S.gramEqDet γ n E a := by
  rw [submoduleIdentity_36, submoduleIdentity_36, spanIdentity_3]
  exact spanIdentity fun α _ => S.spanIdentityMulSmulEq γ t _ _

private theorem addIdentity_7 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    S.gramEqDet γ n E (a + b) = S.gramEqDet γ n E a ⊞₂ S.gramEqDet γ n E b := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.matrixEqZero_5 hE
  have valuationIdentity_2 := (iffCardSubmoduleIndep.1 hE).1
  rw [submoduleIdentity_36, submoduleIdentity_36, submoduleIdentity_36, ← flat.spanIdentity_5 (fun α _ => mem α _ (S.coneInProof_12 hγ (valuationIdentity_2 α) _))
    fun α _ => mem α _ (S.coneInProof_12 hγ (valuationIdentity_2 α) _)]
  exact spanIdentity fun α _ => S.addIdentity_119 hγ (valuationIdentity_2 α) _ _

theorem finsuppIdentity_3 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) (α : σ) (j : Fin n) :
    S.gramEqDet γ n E (Pi.single (α, j) 1) = S.G γ n (j + 1) (E α) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.matrixEqZero_5 hE
  have valuationIdentity_2 := (iffCardSubmoduleIndep.1 hE).1
  rw [submoduleIdentity_36, flat.spanIdentity_9 (Finset.mem_univ α) (mem α _ (S.coneInProof_12 hγ (valuationIdentity_2 α) _)) fun β _ e => by
    rw [← S.valueEqZero_95 γ (E β)]
    exact congrArg (S.aevalNeIdeal γ n · (E β)) (funext fun k => by simp [e]),
    S.addIdentity_106 hγ (valuationIdentity_2 α) j fun k e => by simp [e], Pi.single_eq_same, one_smul]

private theorem matrixIdentity_95 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (hE : IsUniformLocal fun ω α => E α ω) (a b : σ × Fin n → ℝ≥0) :
    conePairing (S.gramEqDet γ n E a) (S.gramEqDet γ' n E b) = ∑ x, ∑ y, (a x : ℝ) * Ultralimits.cardEqT σ n (weightInner p γ γ') x y * b y := by
  obtain ⟨ℒ, flat, mem, -, supportIdentity⟩ := S.matrixEqZero_5 hE
  have valuationIdentity_2 := (iffCardSubmoduleIndep.1 hE).1
  rw [submoduleIdentity_36, submoduleIdentity_36, flat.matrixIdentity_76 (fun α _ => mem α _ (S.coneInProof_12 hγ (valuationIdentity_2 α) _))
    fun α _ => mem α _ (S.coneInProof_12 hγ' (valuationIdentity_2 α) _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e =>
    supportIdentity α β _ _ e.symm (S.coneInProof_12 hγ (valuationIdentity_2 α) _) (S.coneInProof_12 hγ' (valuationIdentity_2 β) _), S.matrixEqMin_9 hγ hγ' (valuationIdentity_2 α)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem α (Finset.mem_univ α) fun β _ e => by
    simp [Ultralimits.cardEqT, e.symm]]
  simp [Ultralimits.cardEqT]

private theorem matrixConditionGt_2 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    IsPolarToInvariants (S.gramEqDet γ n E a) ∧ IsFixedByStabilizer (fun ω α => E α ω) (S.gramEqDet γ n E a) :=
  let ⟨_, flat, mem, hN, _⟩ := S.matrixEqZero_5 hE
  hN _ (flat.spanMembership fun α _ => mem α _ (S.coneInProof_12 hγ ((iffCardSubmoduleIndep.1 hE).1 α) _))

private theorem flatMemGt_2 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    S.gramEqDet γ n E a = S.gramEqDet γ n (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.matrixEqZero_5 hE
  exact flat.spanIdentity_19 (u := fun α => S.aevalNeIdeal γ n (fun j => a (α, j)) (E α)) i
    (fun α => mem α _ (S.coneInProof_12 hγ ((iffCardSubmoduleIndep.1 hE).1 α) _)) fun α hα => by
      rw [show (fun j => a (α, j)) = 0 from funext fun j => ha (α, j) hα, valueEqZero_95]

private theorem spanIdentity_52 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.gramEqDet γ n E a = (S.aevalNeIdeal γ n (fun j => a (α, j)) (E α) ⊞₂ S.aevalNeIdeal γ n (fun j => a (β, j)) (E β)) ⊞₂
      boxSum ((Finset.univ.erase α).erase β) fun δ => S.aevalNeIdeal γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.matrixEqZero_5 hE
  flat.spanIdentity_6 (u := fun δ => S.aevalNeIdeal γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.coneInProof_12 hγ ((iffCardSubmoduleIndep.1 hE).1 δ) _)

private theorem combIdentity_8 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) {α β : σ} (e : α ≠ β)
    (u : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (ha : ∀ m, Ultralimits.subMembership (fun j => a (α, j)) m ≤ Ultralimits.subMembership (fun j => a (β, j)) m) :
    S.gramEqDet γ n (Function.update E α fun ω => u * E α ω + χ * E β ω) a = S.gramEqDet γ n E a := by
  have two := IsDenseHjTheory.coordGt_2 hE e
  rw [S.spanIdentity_52 hγ (IsDenseHjTheory.updateGt_2 hE e u χ) e, S.spanIdentity_52 hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, S.submoduleInProof_261 hγ χ ha _ _ (by simpa using IsDenseHjTheory.updateGt two u 0),
    S.mulIdentity_272 hγ _ u (indepIff.1 two).1]
  refine congrArg _ (spanIdentity fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

private theorem spanGe_2 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (δ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, IsBoundedWeight p (δ α i)) ∧
      IsAsymptotic Ξ (S.gramEqDet γ n E a) (boxSum Finset.univ fun α => digitFiltration D n (δ α) (E α)) := by
  have valuationIdentity_2 := (iffCardSubmoduleIndep.1 hE).1
  have hp : 3 ≤ p := le_trans (by norm_num) S.seven_le
  cases n with
  | zero =>
    refine ⟨0, 0, fun _ _ => IsDenseHjTheory.constMeasure, iffDistMeasureHy.2 (spanIdentity fun α _ => ?_)⟩
    rw [digitFiltration, Finset.univ_eq_empty, spanEqZero, Finset.range_zero, spanEqZero]
  | succ m =>
    have one : ∀ α, natDegreeNeEval ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => funext fun ω => by
      simp [natDegreeNeEval, Matrix.one_apply]
    have zModEqOne_2 : ∀ α i, submoduleZMod_14 i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = digitAt p i ∘ E α := fun α i => by
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀ : digitAt p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [digitAt]
      have d₁ : digitAt p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [digitAt, ZMod.val_one]
      funext ω
      simp [submoduleZMod_14, natDegreeNeEval, Matrix.one_apply, apply_ite (digitAt p 0), d₀, d₁]
    choose δ coneAckMembershipNe isOpenMemTarget using fun α => S.matrixGe hγ (valuationIdentity_2 α) fun j => a (α, j)
    have := chartImpl hE 1 isUnit_one δ coneAckMembershipNe (fun α => S.aevalNeIdeal γ (m + 1) (fun j => a (α, j)) (E α))
      (fun α => by rw [one]; exact (S.eqvSpanIdentity_2 hγ _).eqv.aevalEqU (valuationIdentity_2 α)) (fun α => by rw [one]; exact isOpenMemTarget α) hp
    simp only [zModEqOne_2] at this
    exact ⟨_, δ, coneAckMembershipNe, this⟩

theorem spanGeDigits (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    SubMatrixLowRelEqCases (S.gramEqDet γ n E a) := by
  obtain ⟨Ξ, δ, hδ, isOpenMemTarget⟩ := S.spanGe_2 hγ hE a
  have digits := IsDenseHjTheory.zModGt hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => digitAt p q.2 ∘ E q.1) digits
  have outPrime := spanGtIndicatorIdentity_2 D (le_trans (by norm_num) S.seven_le) (E := fun q : σ × Fin n => digitAt p q.2 ∘ E q.1) digits
    (fun q => δ q.1 q.2) fun q => hδ _ _
  rw [flat.spanIdentity_15 fun q => mem _ q (hδ _ _)] at outPrime
  rw [spanIdentity (u := fun α => digitFiltration D n (δ α) (E α)) fun α _ =>
    flat.spanIdentity_38 fun i hi => mem _ (α, ⟨i, hi⟩) (hδ α i)] at isOpenMemTarget
  rwa [SubMatrixLowRelEqCases, isOpenMemTarget.castGtNeSec.1, isOpenMemTarget.castGtNeSec.2.1]

theorem lamInProof_3 (hγ : IsWindowRangeWeight p γ) (le : ∀ μ, γ μ ≤ lam) : Ultralimits.SubmoduleZModSmulOnePointData (S.gramEqDet γ n) (weightInner p γ γ) (weightMass p γ) lam where
  add _ a b hE := S.addIdentity_7 hγ hE a b
  smul E t a _ := S.spanIdentityEq γ E t a
  gram _ a b hE := S.matrixIdentity_95 hγ hγ hE a b
  sub _ i _ hE ha := S.flatMemGt_2 hγ hE i ha
  zMod_5 E a g hE := by
    rw [submoduleIdentity_36, spanIdentity_2]
    exact spanIdentity fun α _ => (S.eqvSpanIdentity_2 hγ _).eqv g _ ((iffCardSubmoduleIndep.1 hE).1 α)
  mvPolynomialDvdAeval E a α β u χ e hu hE ha := by
    obtain ⟨u, rfl⟩ := hu
    exact S.combIdentity_8 hγ hE a e u χ ha
  submoduleZMod_22 E Z f a hE ind ha := by
    rw [submoduleIdentityUnivUniqueGt, submoduleIdentityUnivUniqueGt]
    have eqv := (S.eqvSpanIdentity_2 hγ fun j => a ((), j)).eqv
    exact addIdentity_10 eqv ((S.lamGt_8 hγ le _).existsAddOfLeAddIdentityGt eqv (mul_le_of_le_one_right' ha)) hE ind f
  mod E E' a hE hEImpl := by
    rw [submoduleIdentityUnivUniqueGt, submoduleIdentityUnivUniqueGt]
    simpa using distLeAdd (S.eqvSpanIdentity_2 hγ _).eqv (valuationIffComap.1 (S.lamGt_8 hγ le fun j => a ((), j))) hE hEImpl
  submoduleZMod_45 E Z a hE ind := by
    have mem := S.coneInProof_12 hγ hE fun j => a ((), j)
    have sub := (S.coneMatrixCondition hE).2
    have prod := distIdentity_2 ind (sub _ mem).1 (matrixCondition hE.1) (sub _ (mem.box (S.coneInProof_10 E))).1 (sub _ mem).2
      (submoduleMatrix_3 hE.1) (submoduleMatrixIsClosed Z).1.zero (submoduleMatrix_3 ind.2.1)
    rw [Ultralimits.lab, one_smul, submoduleIdentityUnivUniqueGt, ← S.matrixIdentity_307 hγ hE]
    refine (congrArg _ (entropyFiltration_pair_and_orthogonal_of_indep ind).1).trans ?_
    simpa using prod.2.1
  yMembership _ _ _ _ := GaussianGeometry.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' :=
    (distIdentity_2 ind (S.matrixConditionGt_2 hγ hE a).1 (S.matrixConditionGt_2 hγ hE b).1 (S.addIdentity_7 hγ hE a b ▸ (S.matrixConditionGt_2 hγ hE _).1)
      (S.matrixConditionGt_2 hγ hE a).2 (S.matrixConditionGt_2 hγ hE b).2 hy.2 hy'.2).1
  mean _ a hE := (S.matrixConditionGt_2 hγ hE a).1.eNNRealLeBall
  tail _ a A hE := by
    obtain ⟨int, bound⟩ := (S.spanGeDigits hγ hE a).spanGtIndicatorIdentity 2
    refine (Ultralimits.CombToNNRealTheory.distLeIntegral _ A int).trans (bound.trans_eq ?_)
    norm_num [Nat.doubleFactorial]

theorem xIdentity_46 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) {x : W.M.F}
    (hx : Cone {y | ∃ α j, j ≤ n ∧ y = S.G γ n j (E α)} x) : ∃ a, x = S.gramEqDet γ n E a := by
  have zero : 0 = S.gramEqDet γ n E 0 := (spanEqZero_3 fun α _ => S.valueEqZero_95 γ (E α)).symm
  induction hx with
  | gen h =>
    obtain ⟨α, _ | j, hj, rfl⟩ := h
    · exact ⟨0, (S.valueEqZero_21 hγ ((iffCardSubmoduleIndep.1 hE).1 α)).trans zero⟩
    · exact ⟨_, (S.finsuppIdentity_3 hγ hE α ⟨j, hj⟩).symm⟩
  | zero => exact ⟨0, zero⟩
  | box _ _ ih ih' =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := ih'
    exact ⟨a + b, (S.addIdentity_7 hγ hE a b).symm⟩
  | smul c _ ih =>
    obtain ⟨a, rfl⟩ := ih
    exact ⟨c • a, (S.spanIdentityEq γ E c a).symm⟩

omit [Fintype σ] in
private theorem mulBoundInProof_152 {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) : Ultralimits.cardEqT σ n κ x y ≤ n * κ := by
  rw [Ultralimits.cardEqT]
  split_ifs
  · have : min (x.2 : ℕ) y.2 + 1 ≤ n := (min_le_left _ _).trans_lt x.2.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hκ
  · positivity

theorem distLeSum (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (hE : IsUniformLocal fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    dist (S.gramEqDet γ n E a) (S.gramEqDet γ' n E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * hasSumGtSum p γ γ' := by
  have nonneg : 0 ≤ hasSumGtSum p γ γ' := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have gram : ∀ x y, Ultralimits.cardEqT σ n (hasSumGtSum p γ γ') x y =
      Ultralimits.cardEqT σ n (weightInner p γ γ) x y + Ultralimits.cardEqT σ n (weightInner p γ' γ') x y - 2 * Ultralimits.cardEqT σ n (weightInner p γ γ') x y := fun x y => by
    simp only [Ultralimits.cardEqT, measurePrimeIdentity_3 hγ.1 hγ'.1]
    split_ifs <;> ring
  calc dist (S.gramEqDet γ n E a) (S.gramEqDet γ' n E a) ^ 2
      = ∑ x, ∑ y, (a x : ℝ) * Ultralimits.cardEqT σ n (hasSumGtSum p γ γ') x y * a y := by
        rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, S.matrixIdentity_95 hγ hγ hE, S.matrixIdentity_95 hγ' hγ' hE, S.matrixIdentity_95 hγ hγ' hE]
        simp only [gram, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ x, ∑ y, (a x : ℝ) * (n * hasSumGtSum p γ γ') * a y := by
        gcongr with x _ y _
        exact mulBoundInProof_152 nonneg x y
    _ = n * (∑ q, (a q : ℝ)) ^ 2 * hasSumGtSum p γ γ' := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring

private theorem combEqSpan {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, window η l ⊆ windowRange p) (𝒥 : ExpSymSubmoduleValuationSubringData W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, IsUniformLocal E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (windowIndicator η l) n (j + 1) E)
    (hE : IsUniformLocal fun ω α => E α ω) (w : σ × Λ × Fin n → ℝ≥0) :
    𝒥.comb E w = boxSum Finset.univ fun q => w q • S.G (windowIndicator η q.2.1) n (q.2.2 + 1) (E q.1) := by
  classical
  obtain ⟨ℒ, flat, mem, -⟩ := S.matrixEqZero_5 hE
  have single : ∀ (q : σ × Λ × Fin n) (t : ℝ≥0),
      𝒥.comb E (Pi.single q t) = t • S.G (windowIndicator η q.2.1) n (q.2.2 + 1) (E q.1) := fun ⟨α, l, j⟩ t => by
    rw [← h l j _ ((iffCardSubmoduleIndep.1 hE).1 α), show Pi.single (α, l, j) t = t • (Pi.single (α, l, j) 1 : _ → ℝ≥0) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], 𝒥.spanIdentityEq E t _ hE,
      𝒥.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => Pi.single_eq_of_ne
        (fun e => hq ⟨(), (congrArg Prod.fst e).symm⟩) _]
    congr 2
    funext q
    change (Pi.single (α, l, j) 1 : σ × Λ × Fin n → ℝ≥0) (α, q.2) = _
    simp [Pi.single_apply]
  have part : ∀ s : Finset (σ × Λ × Fin n), 𝒥.comb E (∑ q ∈ s, Pi.single q (w q)) =
      boxSum s fun q => w q • S.G (windowIndicator η q.2.1) n (q.2.2 + 1) (E q.1) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using 𝒥.spanIdentityEq E 0 0 hE
    | insert q s hq ih =>
      rw [Finset.sum_insert hq, 𝒥.addIdentity_7 E _ _ hE, ih, single, spanIdentity_4 flat hq fun q _ =>
        mem q.1 _ (S.wittVectorMemAdd (filterIndicatorBase (hΛ _ q.2.1.2)) _ _ _)]
  rw [← part, Finset.univ_sum_single]

theorem toNNRealIdentity_5 {η : ℝ} {Λ : Finset ℝ} (hΛ : ∀ l ∈ Λ, window η l ⊆ windowRange p) (𝒥 : ExpSymSubmoduleValuationSubringData W n η Λ)
    (h : ∀ (l : Λ) (j : Fin n) E, IsUniformLocal E → 𝒥.comb (fun _ : Unit => E)
      (fun q => open Classical in if q.2 = (l, j) then 1 else 0) = S.G (windowIndicator η l) n (j + 1) E)
    (hE : IsUniformLocal fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    Ultralimits.tendstoGtElimDistinct 𝒥 E a = S.gramEqDet (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) n E a := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.matrixEqZero_5 hE
  have valuationIdentity_2 := (iffCardSubmoduleIndep.1 hE).1
  have pf : ∀ l : Λ, IsWindowRangeWeight p (windowIndicator η l) := fun l => filterIndicatorBase (hΛ l l.2)
  have term : ∀ α (l : Λ) (j : Fin n) (t : ℝ≥0), t • S.G (windowIndicator η l) n (j + 1) (E α) ∈ ℒ := fun α l j t =>
    mem α _ (S.wittVectorMemAdd (pf l) t j _)
  rw [Ultralimits.tendstoGtElimDistinct, S.combEqSpan hΛ 𝒥 h hE, flat.spanIdentity_15 fun q : σ × Λ × Fin n => term q.1 q.2.1 q.2.2 _, gramEqDet]
  refine spanIdentity fun α _ => ?_
  rw [flat.spanIdentity_15 fun q : Λ × Fin n => term α q.1 q.2 _, flat.spanIdentity_33 fun l _ j _ => term α l j _]
  refine spanIdentity fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, S.sumEqSpan (fun (l : Λ) _ => (pf l).smul _) j.2 (valuationIdentity_2 α), spanIdentity_3]
  exact spanIdentity fun l _ => by rw [S.powIdentity_10 (pf l) _ j.2 (valuationIdentity_2 α), mul_smul]

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.PrimePowerModules
