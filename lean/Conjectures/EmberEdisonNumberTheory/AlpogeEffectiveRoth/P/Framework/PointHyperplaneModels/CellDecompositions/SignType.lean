module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.EtaleCoordinates

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {I : Type} [Fintype I]

def normLePow (Q θ : ℝ) : Set ℝ := {t | ∃ v : ℤ, Q * t + θ = v}
theorem icc_7 {Q : ℝ} (hQ : 0 < Q) (θ a b : ℝ) : (normLePow Q θ ∩ Set.Icc a b).Finite := by
  refine ((Set.finite_Icc ⌈Q * a + θ⌉ ⌊Q * b + θ⌋).image fun v : ℤ => (v - θ) / Q).subset ?_
  rintro t ⟨⟨v, hvImpl⟩, h₁, h₂⟩
  refine ⟨v, ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, ?_⟩
  · rw [← hvImpl]; gcongr
  · rw [← hvImpl]; gcongr
  · simp only [← hvImpl]; field_simp; ring

theorem stepBoundInProof_38 (y : M.F) (G : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ 1 ∧ ∑ t ∈ G, (val (y.step (t - δ)) - val (y.step t)) ≤ η := by
  have one : ∀ t, Tendsto (fun δ => val (y.step (t - δ)) - val (y.step t)) (𝓝[>] 0) (𝓝 0) := fun t => by
    refine tendsto_order.2 ⟨fun a ha => eventually_mem_nhdsWithin.mono fun δ hδ => ha.trans_le
      (sub_nonneg.2 (RealValuedLattice.strictMonotoneLe (y.anti (sub_le_self t (le_of_lt hδ))))), fun ε hε => ?_⟩
    have ballContinuousAt := CompleteRankLattice.isGLBGt (a := fun b : Set.Iio t => y.step b)
      (Antitone.directed_ge fun _ _ h => y.anti h)
    rw [iInf_subtype'', ← y.left] at ballContinuousAt
    obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := ballContinuousAt.exists_between (lt_add_of_pos_right _ hε)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 b.2)] with δ hδ
    linarith [RealValuedLattice.strictMonotoneLe (y.anti (show b.1 ≤ t - δ by linarith [hδ.2]))]
  have := (tendsto_finsetSum G fun t _ => one t).eventually_le_const (by simpa using hη)
  obtain ⟨δ, h, h'⟩ := (this.and (Ioc_mem_nhdsGT one_pos)).exists
  exact ⟨δ, h'.1, h'.2, h⟩

theorem SubalgebraEndIdemSupportIdentityData_3.sumBound_112 (F : SubalgebraEndIdemSupportIdentityData_3 M I) {J : Type} (G : Finset J) (A : J → Set I) :
    val (F.E {k | ∃ t ∈ G, k ∈ A t}) ≤ ∑ t ∈ G, val (F.E (A t)) := by
  classical
  induction G using Finset.induction_on with
  | empty => rw [F.botIdentity_26 (by simp), CompleteRankLattice.val_bot, Finset.sum_empty]
  | insert t G ht ih =>
    rw [Finset.sum_insert ht]
    refine le_trans (le_of_eq ?_) ((F.unionLeAdd _ _).trans (add_le_add le_rfl ih))
    congr 2
    ext k
    simp

def EtaleCoordinates.finitePlaceEqFinrank {e : BinaryForms.TopIntSmulSubData M} {α α' : M.F} {ϱ : ℕ} {Γ : Set ℝ} (C : EtaleCoordinates e α α' ϱ Γ I) (Γ₀ : Set ℝ) (δ : ℝ) :
    Set I := {k | ∃ t ∈ Γ₀, t - δ ≤ C.a k ∧ C.a k < t}
theorem asIdealIdentity (α α' : M.F) (ϱ : ℕ) {Γ₀ : Set ℝ} (h₀ : (Γ₀ ∩ Set.Icc (-ϱ : ℝ) (ϱ + 1)).Finite) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ (e : BinaryForms.TopIntSmulSubData M) (Γ : Set ℝ) (I : Type) [Fintype I] (C : EtaleCoordinates e α α' ϱ Γ I),
      Γ₀ ⊆ Γ → val (C.E (C.finitePlaceEqFinrank Γ₀ δ)) ≤ η := by
  obtain ⟨δ, hδ, hLe_2, h⟩ := stepBoundInProof_38 (α.truncate ϱ) h₀.toFinset hη
  refine ⟨δ, hδ, fun e Γ I _ C hΓ => le_trans ?_ h⟩
  refine le_trans (RealValuedLattice.strictMonotoneLe (SubalgebraEndIdemSupportIdentityData_3.stepIffWIdentityLe ?_)) ((C.sumBound_112 h₀.toFinset
    fun t => {k | t - δ ≤ C.a k} ∩ {k | t ≤ C.a k}ᶜ).trans (Finset.sum_le_sum fun t ht => ?_))
  · rintro k ⟨t, ht, h₁, h₂⟩
    have := C.invMulCancelMulInvCancMem k
    exact ⟨t, h₀.mem_toFinset.2 ⟨ht, by linarith [this.1], by linarith [this.2]⟩, h₁, h₂.not_ge⟩
  · rw [C.interEqSub (A := {k | t - δ ≤ C.a k}) (B := {k | t ≤ C.a k}) fun k hk => (sub_le_self t hδ.le).trans hk,
      C.good t (hΓ (h₀.mem_toFinset.1 ht).1)]
    exact sub_le_sub_right (RealValuedLattice.strictMonotoneLe (C.le _)) _

variable {p : ℕ} [Fact p.Prime] {α α' : M.F} (h : L2Filtration.IsOpposite α α')
theorem powStrictBound_2 (p : ℕ) [Fact p.Prime] (j : ℕ) : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
theorem supportMonomialEqStep_2 (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) (u : ℤ) :
    (supportMonomial_3 p h j θ ϱ).z.step u = (α.truncate ϱ).step ((u - θ) / p ^ j) := by
  have hp := powStrictBound_2 p j
  have hp' : (p : ℝ≥0) ^ j ≠ 0 := by exact_mod_cast hp.ne'
  rw [supportMonomialEqZIdentity, roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity, L2Filtration.stepIdentity, L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof hp']
  simp only [sub_zero, div_one, Int.ceil_intCast, one_mul, zero_add, NNReal.coe_natCast, NNReal.coe_pow,
    div_le_iff₀ hp]
  have key : ∀ v : ℤ, (u - θ ≤ v ↔ (u : ℝ) ≤ v) := fun v =>
    ⟨fun h => Int.cast_le.2 (Int.lt_add_one_iff.1 (by exact_mod_cast (by linarith [hθ.2] : (u : ℝ) < v + 1))),
      fun h => by linarith [hθ.1]⟩
  have e₁ := key (-(ϱ * p ^ j : ℕ))
  have e₂ := key (ϱ * p ^ j : ℕ)
  push_cast at e₁ e₂ ⊢
  simp only [neg_mul, e₁, e₂]

namespace EtaleCoordinates
variable {e : BinaryForms.TopIntSmulSubData M} {ϱ : ℕ} {Γ : Set ℝ} (C : EtaleCoordinates e α α' ϱ Γ I)
theorem inlConditionGtPow (h₁ : L2Filtration.PairingsCancelOnSteps e.z e.z' α) (h₂ : L2Filtration.PairingsCancelOnSteps e.z e.z' α') (j : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : normLePow (p ^ j) θ ⊆ Γ) :
    C.InlCondition (supportMonomial_3 p h j θ ϱ) fun k => ⌊p ^ j * C.a k + θ⌋ := by
  have hp := powStrictBound_2 p j
  refine C.inlCondition_5 (fun u => ?_)
    (C.intermediateFieldAlgebraicNumbers _ (supportMonomial_15 h j θ ϱ e.topInProof h₁ h₂).2 (supportMonomial_6 h j θ ϱ).2)
  rw [supportMonomialEqStep_2 h j hθ, ← C.good _ (hΓ ⟨u, by field_simp; ring⟩)]
  simp only [Int.le_floor, div_le_iff₀' hp, sub_le_iff_le_add]
theorem comapBoundZeroLeOneLe {S : M.Sub Unit} (hS : L2Filtration.PairingsCancelAt e.z e.z' S) : C.finrankIdentityLowRange C.m S := fun n =>
  iffSubSubalgebraEnd.1 (iffSubEnd.2 (C.comapBound n S hS))
theorem inlConditionGt {c : BinaryForms.TopIntSmulSubData M} {cs : ℤ → BinaryForms.TopIntSmulSubData M} (hc : SupportMonomialComapBoundStepStep e c cs) {f : ℤ → I → ℤ}
    (hf : ∀ k, C.InlCondition (cs (C.m k)) (f (C.m k))) : C.InlCondition c fun k => f (C.m k) k := fun a =>
  ⟨C.sIdentity_37 (C.comapBoundZeroLeOneLe (hc.comapBound.1 a)) (A := fun m => {k | a ≤ f m k}) fun k => by
      rw [C.iteratedPreimageEqStep, (hc.eq _ a).1, (hf k a).1],
    C.sIdentity_37 (C.comapBoundZeroLeOneLe (hc.comapBound.2 a)) (A := fun m => {k | a ≤ -f m k}) fun k => by
      rw [C.iteratedPreimageEqStep, (hc.eq _ a).2, (hf k a).2]⟩
end EtaleCoordinates

def signType (r : ℕ) (θ b : ℝ) : ℤ := min ⌊r * Int.fract b + θ⌋ (r - 1)
theorem addEqFract (r : ℕ) (θ b : ℝ) : ⌊r * b + θ⌋ = r * ⌊b⌋ + ⌊r * Int.fract b + θ⌋ := by
  rw [← Int.floor_intCast_add]
  congr 1
  push_cast
  rw [← add_assoc, ← mul_add, Int.floor_add_fract]
theorem signTypeNonneg {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : 0 ≤ θ) (b : ℝ) : 0 ≤ signType r θ b ∧ signType r θ b < r :=
  ⟨le_min (Int.floor_nonneg.2 (add_nonneg (mul_nonneg r.cast_nonneg (Int.fract_nonneg b)) hθ)) (by omega),
    (min_le_right _ _).trans_lt (by omega)⟩
theorem addEqSignType_3 {r : ℕ} {θ b : ℝ} (h : r * Int.fract b + θ < r) : ⌊r * b + θ⌋ = r * ⌊b⌋ + signType r θ b := by
  have : ⌊r * Int.fract b + θ⌋ < r := Int.floor_lt.2 (by exact_mod_cast h)
  rw [addEqFract, signType, min_eq_left (by omega)]
theorem addEqSignType_2 {r : ℕ} (hr : 0 < r) (b : ℝ) : ⌊r * b + 0⌋ = r * ⌊b⌋ + signType r 0 b :=
  addEqSignType_3 (by rw [add_zero]; exact mul_lt_of_lt_one_right (Nat.cast_pos.2 hr) (Int.fract_lt_one b))
theorem fractEqV {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (h : signType r θ b < signType r θ b') :
    ∃ s, Int.fract b < s ∧ s ≤ Int.fract b' ∧ ∃ v : ℤ, r * s + θ = v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ : ⌊r * Int.fract b + θ⌋ < signType r θ b' := by unfold signType at h ⊢; omega
  have h₂ : signType r θ b' ≤ ⌊r * Int.fract b' + θ⌋ := min_le_left _ _
  refine ⟨(signType r θ b' - θ) / r, ?_, ?_, signType r θ b', by field_simp; ring⟩
  · rw [lt_div_iff₀' hr']; linarith [Int.floor_lt.1 h₁]
  · rw [div_le_iff₀' hr']; linarith [Int.le_floor.1 h₂]
theorem fractBound {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (h : signType r θ b' ≤ signType r θ b) : Int.fract b' - 2 / r ≤ Int.fract b := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ := Int.le_floor.1 (h.trans (min_le_left _ _))
  have h₂ : r * Int.fract b' - 1 ≤ signType r θ b' := by
    rw [signType, Int.cast_min]
    refine le_min (by linarith [Int.lt_floor_add_one (r * Int.fract b' + θ), hθ.1]) ?_
    push_cast
    nlinarith [Int.fract_lt_one b']
  rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hr', mul_add, mul_div_cancel₀ _ hr'.ne']
  linarith [hθ.2]

namespace EtaleCoordinates
variable {e : BinaryForms.TopIntSmulSubData M} {ϱ : ℕ} {Γ Γ₀ : Set ℝ} (C : EtaleCoordinates e α α' ϱ Γ I) {N : ℝ} {δ : ℝ}
theorem kMembership_8 (hN : 1 ≤ N) (hδ : 0 ≤ δ) {k : I} {s : ℝ} (h₁ : Int.fract (N * C.a k) < s)
    (h₂ : s - δ ≤ Int.fract (N * C.a k)) (h₃ : (⌊N * C.a k⌋ + s) / N ∈ Γ₀) : k ∈ C.finitePlaceEqFinrank Γ₀ δ := by
  have hN' : 0 < N := by linarith
  have := Int.floor_add_fract (N * C.a k)
  refine ⟨_, h₃, ?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀' hN']; nlinarith
  · rw [lt_div_iff₀' hN']; linarith
theorem signTypeIdentity_4 (hN : 1 ≤ N) {r r' : ℕ} (hr : 0 < r) (hr' : 0 < r') {θ θ' : ℤ → ℝ}
    (hIcoMembership : ∀ m, θ' m ∈ Set.Ico (0 : ℝ) 1) (hΓ : ∀ k, normLePow (N * r) (θ (C.m k)) ⊆ Γ₀) (hδ : 2 / (r' : ℝ) ≤ δ) :
    ∀ k ∉ C.finitePlaceEqFinrank Γ₀ δ, ∀ l, C.m l = C.m k →
      signType r' (θ' (C.m l)) (N * C.a l) ≤ signType r' (θ' (C.m k)) (N * C.a k) →
      signType r (θ (C.m l)) (N * C.a l) ≤ signType r (θ (C.m k)) (N * C.a k) := by
  intro k hk l e h
  rw [e] at h ⊢
  refine not_lt.1 fun lt => hk ?_
  obtain ⟨s, h₁, h₂, v, hvImpl⟩ := fractEqV hr lt
  refine C.kMembership_8 hN (le_trans (by positivity) hδ) h₁ (by linarith [fractBound hr' (hIcoMembership _) h])
    (hΓ k ⟨r * ⌊N * C.a k⌋ + v, ?_⟩)
  have : N ≠ 0 := by positivity
  push_cast
  rw [← hvImpl]; field_simp; ring
theorem addEqSignType (hN : 1 ≤ N) {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : normLePow N 0 ⊆ Γ₀)
    (hδ : 2 / (r : ℝ) ≤ δ) {k : I} (hk : k ∉ C.finitePlaceEqFinrank Γ₀ δ) :
    ⌊r * (N * C.a k) + θ⌋ = r * ⌊N * C.a k⌋ + signType r θ (N * C.a k) := by
  refine addEqSignType_3 (not_le.1 fun h => hk ?_)
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  refine C.kMembership_8 hN (le_trans (by positivity) hδ) (Int.fract_lt_one _) ?_ (hΓ ⟨⌊N * C.a k⌋ + 1, ?_⟩)
  · rw [div_le_iff₀ hr'] at hδ
    nlinarith [hθ.2]
  · have : N ≠ 0 := by positivity
    push_cast; field_simp; ring
theorem powBoundInProof_187 (f : ℕ) (k : I) : |⌊(p : ℝ) ^ f * C.a k⌋| ≤ (ϱ * p ^ f : ℕ) := by
  have hp := powStrictBound_2 p f
  refine abs_le.2 ⟨Int.le_floor.2 ?_, Int.cast_le (R := ℝ).1 ((Int.floor_le _).trans ?_)⟩ <;> push_cast <;>
    nlinarith [(C.invMulCancelMulInvCancMem k).1, (C.invMulCancelMulInvCancMem k).2]
theorem inlConditionGtSignType (h₁ : L2Filtration.PairingsCancelOnSteps e.z e.z' α) (h₂ : L2Filtration.PairingsCancelOnSteps e.z e.z' α') (f i : ℕ)
    (hΓ : normLePow (p ^ (f + i)) 0 ⊆ Γ) : C.InlCondition (supportMonomial_3 p h (f + i) 0 ϱ) fun k =>
      (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + signType (p ^ i) 0 (p ^ f * C.a k) := by
  convert C.inlConditionGtPow h h₁ h₂ (f + i) ⟨le_rfl, one_pos⟩ hΓ using 2 with k
  rw [← addEqSignType_2 (pow_pos (Fact.out : p.Prime).pos i)]
  congr 1
  push_cast; ring
end EtaleCoordinates
theorem powGe_3 (p : ℕ) [Fact p.Prime] {δ : ℝ} (hδ : 0 < δ) : ∃ i₀, ∀ i ≥ i₀, 2 / ((p ^ i : ℕ) : ℝ) ≤ δ := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have := ((tendsto_pow_atTop_atTop_of_one_lt hp).const_div_atTop 2).eventually_le_const hδ
  simpa using this
theorem powInclusion (p f i : ℕ) : normLePow (p ^ f) 0 ⊆ normLePow (p ^ (f + i)) 0 := by
  rintro t ⟨v, hvImpl⟩
  refine ⟨p ^ i * v, ?_⟩
  push_cast
  rw [← hvImpl]; ring
end ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
