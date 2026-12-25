module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Box

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
open RadialMetricAction

structure toAffinePoint_2 (s : Sc) : Prop where
  t : 100 ≤ s.t
  lam : 100 * s.t ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem subIff_6 : ∀ᶠ s : Sc in subIff_2, toAffinePoint_2 s := by
  filter_upwards [evalEqDep 100, aevalIdentity_9 100 2, lamBound_2] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩

namespace toAffinePoint_2
variable {s : Sc} (h : toAffinePoint_2 s)
include h
theorem valuePos_5 : 0 < s.t := by linarith [h.t]
theorem mulLePow_10 : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
theorem factorialBound : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.mulLePow_10]
theorem logBound_2 : 1 ≤ s.lam := by linarith [h.factorialBound]
theorem lamStrictBound : 0 < s.lam := by linarith [h.factorialBound]
theorem valuePos_4 (a : ℕ) : 0 < s.erImpl a := pow_pos (inv_pos.2 h.valuePos_5) a
theorem valuePos_21 (c : ℕ) : 0 < s.tiImpl c := pow_pos (inv_pos.2 h.lamStrictBound) c
theorem powLePowOfLeOneInvPosLe {a b : ℕ} (hab : a ≤ b) : s.erImpl b ≤ s.erImpl a :=
  pow_le_pow_of_le_one (inv_pos.2 h.valuePos_5).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem powLePowOfLeOneInvPosLe_2 {a b : ℕ} (hab : a ≤ b) : s.tiImpl b ≤ s.tiImpl a :=
  pow_le_pow_of_le_one (inv_pos.2 h.lamStrictBound).le (inv_le_one_of_one_le₀ h.logBound_2) hab
theorem oneBound_14 (c : ℕ) : s.tiImpl c ≤ 1 := h.powLePowOfLeOneInvPosLe_2 (Nat.zero_le c)
theorem lamEqOne : s.lam * s.tiImpl 1 = 1 := by rw [Sc.tiImpl, pow_one, mul_inv_cancel₀ h.lamStrictBound.ne']
theorem powIdentity_20 (r a : ℕ) : s.t ^ r * s.erImpl (a + r) = s.erImpl a := by
  rw [Sc.erImpl, Sc.erImpl, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.valuePos_5.ne', one_pow, mul_one]
theorem addBound_26 (a : ℕ) : 100 * s.erImpl (a + 1) ≤ s.erImpl a := by
  rw [← h.powIdentity_20 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.valuePos_4 _).le
theorem mulBoundInProof_8 {a b : ℕ} (hab : a < b) : 100 * s.erImpl b ≤ s.erImpl a :=
  le_trans (mul_le_mul_of_nonneg_left (h.powLePowOfLeOneInvPosLe hab) (by norm_num)) (h.addBound_26 a)
theorem mulLeOne_2 {a : ℕ} (ha : 0 < a) : 100 * s.erImpl a ≤ 1 := h.mulBoundInProof_8 ha
theorem derivIdealSheafIterate_pow_le {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.logBound_2 hab
theorem lamBound_7 {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.factorialBound (pow_pos h.lamStrictBound a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.derivIdealSheafIterate_pow_le hab
theorem oneLeLam (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.logBound_2
theorem lamBound_8 {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.lamBound_7 ha, h.lamBound_7 hb, h.oneLeLam m]
theorem lamBound_10 : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.lamStrictBound]
theorem powBoundInProof_52 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.logBound_2.trans h.J) three_ne_zero
theorem powBoundInProof_72 : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.logBound_2]
end toAffinePoint_2

theorem logBound_62 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ k ≤ m,
    400 * Real.log (s.algebraMapIdentity n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [mulLePow_2 n h, evalEqDep (400 * ((m + 1) * ((n + 4) * C₀ + 21))), evalEqDep 1] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.algebraMapIdentity n C₀ := by
    have := Real.log_le_self (x := s.algebraMapIdentity n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.logSubIff at this
    linarith
  have hpowImpl : (1 : ℝ) ≤ s.algebraMapIdentity n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.algebraMapIdentity n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algebraMapIdentity n C₀ ^ (m + 1) :=
    calc ((s.algebraMapIdentity n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algebraMapIdentity n C₀ * s.algebraMapIdentity n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.algebraMapIdentity n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.algebraMapIdentity n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.logSubIff n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.logSubIff
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem oneBound_58 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, 1 ≤ s.algebraMapIdentity n C₀ := by
  filter_upwards [mulLePow_2 n h, evalEqDep 1] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.logSubIff, h0, Nat.cast_zero, Real.log_zero] at this
  linarith

theorem existsEpsilonMono {C₀ : ℕ} {J ε : ℝ} {α : submoduleInProof_12 C₀ J → Type*} [∀ p, Nonempty (α p)] {Q : ∀ p, α p → Prop}
    (h : EvalGtNcardCondition ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, EvalGtNcardCondition ε fun p => Q p (f p) :=
  ⟨fun p => Classical.epsilon (Q p), h.mono le_rfl fun _ hp => Classical.epsilon_spec hp⟩

theorem coordInProof_3 {q : ℕ} [NeZero q] (hq : 2 ≤ q) (l : ℕ) : IsUniformLocal (coordVar q l) :=
  (coordGt hq (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (uniqueApplySymmApply (Equiv.funUnique Unit _))
theorem locInProof_13 {q : ℕ} {X : MixedSampleSpace → ZMod q} (h : Loc X) : Loc (lieLeNorm X) := h.comp fun x => (x.val : ℤ)
theorem qBound {q : ℕ} [NeZero q] (X : MixedSampleSpace → ZMod q) (ω : MixedSampleSpace) : |(lieLeNorm X ω : ℝ)| ≤ q := by
  rw [lieLeNorm, Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt _).le
theorem indepEquiv {q : ℕ} [NeZero q] {X : MixedSampleSpace → ZMod q} {V : MixedSampleSpace → ℤ} (hX : IsUniformLocal X) (hi : Indep X V) : IsUniformLocal (mvPolynomialPolynomial_2 X V) :=
  (Indep.mvPolynomialDvdAeval hX hi fun v => Equiv.addRight (v : ZMod q)).1
theorem eIdentity {Γ : Type} (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar g⁻¹ (moveVar g Z) = Z :=
  funext fun ω => congrArg Z (g.1.symm_apply_apply ω)
theorem zIdentity_4 {Γ : Type} (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar g (moveVar g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
theorem mDistinct (q : ℕ) (m : MixedAlphabetIndex) : ∃ l, m ≠ coordIndex q l :=
  (iNotMem q {m}).imp fun _ h e => h (Finset.mem_singleton.2 e.symm)

theorem existsValuationCondition {Y : Type*} {St : ℕ → Y → Prop} {ValuationCondition : Y → Prop} {N : Y → ℝ} {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → ValuationCondition y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ ValuationCondition y := by
  by_contra none
  have sFiniteInProof : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i hi
    induction i with
    | zero => simpa using start
    | succ i ih =>
      obtain ⟨y, hy, indepInProof_45⟩ := ih (by omega)
      have : 0 ≤ (i : ℝ) * κ := by positivity
      rcases step i hi y hy (by linarith) with good | ⟨y', hy', hN'⟩
      · exact absurd ⟨i, hi, y, hy, good⟩ none
      · exact ⟨y', hy', by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := sFiniteInProof M le_rfl
  linarith [hN y]

end ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
