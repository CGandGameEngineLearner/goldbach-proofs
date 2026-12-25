module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SubringLamCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
open RadialMetricAction ENNRealIsDenseTheory

structure PairFilterLogUpdateCommData (s : Sc) (m q q' : ℕ) [NeZero m] [NeZero q] [NeZero q'] : Prop where
  two : 2 ≤ q
  vIdentity_2 : 2 ≤ q'
  mulEqCard : ∀ X : MixedSampleSpace → ZMod q, IsUniformLocal X → ∃ E : MixedSampleSpace → ZMod m, IsUniformLocal E ∧ eventProbability (fun ω => E ω ≠ submoduleInProof_2 m (lieLeNorm X) ω) ≤ 2 * s.J⁻¹ ^ 5
  subMemQ : ∀ Y : MixedSampleSpace → ZMod q', IsUniformLocal Y → ∃ E : MixedSampleSpace → ZMod m, IsUniformLocal E ∧ eventProbability (fun ω => E ω ≠ submoduleInProof_2 m (lieLeNorm Y) ω) ≤ 2 * s.J⁻¹ ^ 5
  wrap : (6 * q' : ℝ) / q ≤ s.J⁻¹ ^ 5
  share : 8 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4

theorem shareInProof {q : ℕ} (X : MixedSampleSpace → ZMod q) : IsDeterminedBy (lieLeNorm X) X := by traceDivisibilityY

section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
abbrev submoduleZMod_4 (v : ℕ) : MixedSampleSpace → ZMod q := moveVar (B.g v) B.X
omit [NeZero q] [NeZero q'] in
theorem submoduleZMod_62 {Δ : Type} {Z : MixedSampleSpace → Δ} (hX : IsDeterminedBy B.X Z) (hY : IsDeterminedBy B.Y Z) (v : ℕ) : IsDeterminedBy (submoduleZMod_4 B v) Z :=
  fun ω ω' e => by simp only [submoduleZMod_4, B.mvPolynomialInl, mvPolynomialPolynomial_2, lieLeNorm, hX ω ω' e, hY ω ω' e]
omit [NeZero q] [NeZero q'] in
theorem submoduleZMod_47 (v : ℕ) : IsDeterminedBy (pairVariables B.X B.Y) (pairVariables B.Y (submoduleZMod_4 B v)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  simp only [submoduleZMod_4, B.mvPolynomialInl, mvPolynomialPolynomial_2, lieLeNorm, e₁, add_left_inj] at e₂
  exact Prod.ext e₂ e₁
omit [NeZero q] [NeZero q'] in
theorem smulMono {X : Type} [MulAction mixedRenamingGroup X] {z : X} (hz : IsFixedByStabilizer (pairVariables B.X B.Y) z) (v : ℕ) :
    IsFixedByStabilizer (pairVariables B.X B.Y) (B.g v • z) := (hz.smul (B.g v)).mono
  (zInProof (submoduleZMod_62 B (submoduleInjective _ _) (submoduleInjective_2 _ _) v) 
    (zInProof_2 (fun ω ω' e => (congrFun (B.mvPolynomialInl_2 v) ω).trans (e.trans (congrFun (B.mvPolynomialInl_2 v) ω').symm)) (submoduleInjective_2 _ _)))
omit [NeZero q] [NeZero q'] in
theorem submoduleZModIdentity_6 {g : mixedRenamingGroup} {X₀ : MixedSampleSpace → ZMod q} (hX : moveVar g B.X = fun ω => B.X ω + X₀ ω) (hY : moveVar g B.Y = B.Y)
    (v : ℕ) : moveVar g (submoduleZMod_4 B v) = fun ω => submoduleZMod_4 B v ω + X₀ ω := funext fun ω => by
  have e₁ : B.X (g.1.symm ω) = B.X ω + X₀ ω := congrFun hX ω
  have e₂ : B.Y (g.1.symm ω) = B.Y ω := congrFun hY ω
  rw [submoduleZMod_4, B.mvPolynomialInl]
  simp only [moveVar, Function.comp_apply, mvPolynomialPolynomial_2, lieLeNorm, e₁, e₂]
  ring

variable (h : PairFilterLogUpdateCommData s m q q')
include h
theorem PairFilterLogUpdateCommData.submoduleZMod_18 (v : ℕ) : IsUniformLocal (pairVariables (submoduleZMod_4 B v) B.Y) := by
  have := (B.valuationIdentity_2 h.two h.vIdentity_2).locInProof (B.g v)
  rwa [show moveVar (B.g v) (pairVariables B.X B.Y) = pairVariables (submoduleZMod_4 B v) (moveVar (B.g v) B.Y) from rfl, B.mvPolynomialInl_2] at this
theorem PairFilterLogUpdateCommData.powNonneg : 0 ≤ s.J⁻¹ ^ 5 := le_trans (by positivity) h.wrap
theorem PairFilterLogUpdateCommData.submoduleZModLePow {v : ℕ} (hvImpl : v ≤ 6) :
    eventProbability (fun ω => lieLeNorm (submoduleZMod_4 B v) ω ≠ lieLeNorm B.X ω + v * lieLeNorm B.Y ω) ≤ s.J⁻¹ ^ 5 := by
  obtain ⟨eqvInProof_51, -, i⟩ := indepIff.1 (B.valuationIdentity_2 h.two h.vIdentity_2)
  rw [submoduleZMod_4, B.mvPolynomialInl]
  refine (ArithmeticProofFramework.ResidueGeometry.submoduleZModLePow eqvInProof_51 (indepInProof_2 i (by traceDivisibilityY)) (m := 6 * q') fun ω => ?_).trans h.wrap
  rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
  exact mul_le_mul (by exact_mod_cast hvImpl) (qBound _ ω) (abs_nonneg _) (by norm_num)
theorem PairFilterLogUpdateCommData.submoduleLePow_3 {E₁ E₂ : MixedSampleSpace → ZMod m} {a b : ℝ} (h₁ : eventProbability (fun ω => E₁ ω ≠ submoduleInProof_2 m (lieLeNorm B.X) ω) ≤ a)
    (h₂ : eventProbability (fun ω => E₂ ω ≠ submoduleInProof_2 m (lieLeNorm B.Y) ω) ≤ b) {v : ℕ} (hvImpl : v ≤ 6) :
    eventProbability (fun ω => isHomogeneousMemAlgebraMap E₁ E₂ v ω ≠ submoduleInProof_2 m (lieLeNorm (submoduleZMod_4 B v)) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  addBound_5 (addBound_10 h₁ h₂) (h.submoduleZModLePow B hvImpl) fun ω e e' => by
    simp only [not_or, not_not, submoduleInProof_2] at e e' ⊢
    simp [isHomogeneousMemAlgebraMap, e.1, e.2, e']
theorem PairFilterLogUpdateCommData.submoduleLePow {E E₂ : MixedSampleSpace → ZMod m} {a b : ℝ} (h₁ : eventProbability (fun ω => E ω ≠ submoduleInProof_2 m (lieLeNorm (submoduleZMod_4 B 6)) ω) ≤ a)
    (h₂ : eventProbability (fun ω => E₂ ω ≠ submoduleInProof_2 m (lieLeNorm B.Y) ω) ≤ b) :
    eventProbability (fun ω => isHomogeneousMemAlgebraMap E E₂ (-6) ω ≠ submoduleInProof_2 m (lieLeNorm B.X) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  addBound_5 (addBound_10 h₁ h₂) (h.submoduleZModLePow B le_rfl) fun ω e e' => by
    simp only [not_or, not_not, submoduleInProof_2] at e e' ⊢
    simp [isHomogeneousMemAlgebraMap, e.1, e.2, e']
theorem PairFilterLogUpdateCommData.submoduleZModLoc {E : MixedSampleSpace → ZMod m} {v : ℕ} (hE : FilterPrimesPrimesCondition s E (lieLeNorm (submoduleZMod_4 B v))) : FilterPrimesPrimesCondition s (moveVar (B.g v)⁻¹ E) (lieLeNorm B.X) := by
  have := hE.locInProof ((indepIff.1 (h.submoduleZMod_18 B v)).1.1.rootSharpMordellConjecture (shareInProof _)) (B.g v)⁻¹
  rwa [show moveVar (B.g v)⁻¹ (lieLeNorm (submoduleZMod_4 B v)) = lieLeNorm (moveVar (B.g v)⁻¹ (submoduleZMod_4 B v)) from rfl, zIdentity_8] at this
theorem PairFilterLogUpdateCommData.locInProof_22 : Loc (lieLeNorm B.Y) := (B.valuationIdentity_2 h.two h.vIdentity_2).1.rootSharpMordellConjecture (by traceDivisibilityY)
theorem PairFilterLogUpdateCommData.locBox {E : MixedSampleSpace → ZMod m} (hE : FilterPrimesPrimesCondition s E (lieLeNorm B.Y)) (v : ℕ) : FilterPrimesPrimesCondition s (moveVar (B.g v)⁻¹ E) (lieLeNorm B.Y) := by
  have := hE.locInProof (h.locInProof_22 B) (B.g v)⁻¹
  rwa [show moveVar (B.g v)⁻¹ (lieLeNorm B.Y) = lieLeNorm (moveVar (B.g v)⁻¹ B.Y) from rfl,
    show moveVar (B.g v)⁻¹ B.Y = B.Y from (congrArg _ (B.mvPolynomialInl_2 v).symm).trans (zIdentity_8 _ _)] at this
end Box

theorem revertNeZeroLe (v : Fin 3) : toNNRealSubmodule v ≤ 6 := by revert v; decide
theorem powBoundInProof_59 {s : Sc} {m : ℕ} [NeZero m] {E E' : MixedSampleSpace → ZMod m} {V : MixedSampleSpace → ℤ} (h : FilterPrimesPrimesCondition s E V) (h' : FilterPrimesPrimesCondition s E' V) :
    eventProbability (fun ω => E ω ≠ E' ω) ≤ 2 * s.J⁻¹ ^ 4 :=
  two_mul (s.J⁻¹ ^ 4) ▸ addBound_5 h.2 h'.2 fun _ e e' => not_not.2 ((not_not.1 e).trans (not_not.1 e').symm)
theorem locInProof_7 {s : Sc} {m : ℕ} [NeZero m] {E : MixedSampleSpace → ZMod m} {V : MixedSampleSpace → ℤ} (h : FilterPrimesPrimesCondition s E V) {Δ : Type}
    {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) (hV : IsDeterminedBy V Z) {g : mixedRenamingGroup} (hg : moveVar g Z = Z) : FilterPrimesPrimesCondition s (moveVar g E) V :=
  vIdentity hg hV ▸ h.locInProof (hZImpl.rootSharpMordellConjecture hV) g

theorem arithmeticSubIff_9 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ p : submoduleInProof_12 C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [cBound 7] with s hJImpl p
  exact_mod_cast (hJImpl.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem arithmeticSubIff_10 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ p : submoduleInProof_12 C₀ s.J,
    SubringLamCondition ((p.1 : ℕ) ^ n) s.lam s.subringMembership (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [lamBound_2, nLeLam 1, evalEqDep (n * (C₀ + 1)), aevalIdentity_9 1 2, cLeLam 80, cBound 2] with
    s ⟨ht, htlImpl, hLamEqDivEqMulInv⟩ binEntropyBound hn hl h80 hJImpl p
  have hJ0Impl : 0 < s.J := by linarith
  have hAlgebraMapNeZero : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have hMatrixZModMemAevalIdentity : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) :=
          Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  have existsNeZeroInjective : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * s.t) := by gcongr
      _ ≤ s.t ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨hAlgebraMapNeZero.le, by unfold Sc.subringMembership; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, existsNeZeroInjective⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith [show Real.log s.J = s.t from rfl]))
      (inv_le_one_of_one_le₀ (by linarith [show Real.log s.J = s.t from rfl]))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := binEntropyBound _ _ (by positivity) share (existsNeZeroInjective.trans (by linarith))
    rw [Sc.tiImpl, pow_one, pow_one, ← le_div_iff₀' hAlgebraMapNeZero] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
theorem mulLeLam_2 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    PairFilterLogUpdateCommData s ((p.1 : ℕ) ^ n) (s.logHeightLeFinrank_2 n C₀ k') (s.logHeightLeFinrank_2 n C₀ k) := by
  filter_upwards [arithmeticSubIff n (C₀ := C₀) (by omega), mulLePow_2 n (C₀ := C₀) (by omega), cBound 18] with
    s mulEqCard ⟨_, _, base⟩ hJImpl p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.algebraMapIdentity n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.algebraMapIdentity n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have powBoundInProof_65 : ∀ i, 1 ≤ i → s.algebraMapIdentity n C₀ ≤ s.logHeightLeFinrank_2 n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.leAddLeftLamIdentityLe _ _ _, s.leAddLeftLamIdentityLe _ _ _, fun X hX => (mulEqCard _ X (powBoundInProof_65 k' (by omega)) hX).2 p,
    fun Y hY => (mulEqCard _ Y (powBoundInProof_65 k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.logHeightLeFinrank_2 n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.logHeightLeFinrank_2, Sc.logHeightLeFinrank_2]
    push_cast
    have pow : (1 : ℝ) ≤ s.algebraMapIdentity n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.algebraMapIdentity n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.algebraMapIdentity n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.algebraMapIdentity n C₀ : ℝ) ^ k * s.algebraMapIdentity n C₀ := by gcongr
      _ ≤ (s.algebraMapIdentity n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)

end ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
