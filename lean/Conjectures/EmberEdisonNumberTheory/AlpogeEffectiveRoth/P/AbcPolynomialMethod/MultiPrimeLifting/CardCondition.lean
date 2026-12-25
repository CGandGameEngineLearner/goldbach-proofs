import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.SubringMembershipScale

namespace ExplicitBounds

def ExplicitBoundsCondition_21 : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → OutParamAbsLeScaleClass Q x w → w ≤ w' →
  OutParamAbsLeScaleClass Q x w'

def ExplicitBoundsCondition_26 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [OutParamAbsLeScaleClass Q x w]
  [OutParamAbsLeScaleClass Q y w'], OutParamAbsLeScaleClass Q (x * y) (w + w')

def MaxCondition_37 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [OutParamAbsLeScaleClass Q x w]
  [OutParamAbsLeScaleClass Q y w'], OutParamAbsLeScaleClass Q (x + y) (max w w' + 1)

def ExplicitBoundsCondition_14 : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [OutParamAbsLeScaleClass Q x w],
  OutParamAbsLeScaleClass Q (x ^ k) (k * w)

def ExplicitBoundsCondition_22 : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [OutParamAbsLeScaleClass Q x w],
  OutParamAbsLeScaleClass Q (√x) ((w + 1) / 2)

def ExplicitBoundsCondition_32 : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], OutParamAbsLeScaleClass Q (k : ℝ) k

def CardCondition_54 : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ),
  1 ≤ Q → (s.card : ℝ) ≤ Q ^ k → (∀ i ∈ s, OutParamAbsLeScaleClass Q (f i) w) → OutParamAbsLeScaleClass Q (∑ i ∈ s, f i) (k + w)

theorem absLeZpowLeZpowRight : ExplicitBoundsCondition_21 := fun _ _ _ _ hQ hx hw =>
  ⟨hx.abs_le.trans (zpow_le_zpow_right₀ hQ hw)⟩

theorem zeroLtOneTransLe_2 : ExplicitBoundsCondition_26 := by
  intro Q x y w w' hQ hx hy
  have hAevalGtElim : 0 < Q := zero_lt_one.trans_le hQ.out
  refine ⟨?_⟩
  rw [abs_mul, zpow_add₀ hAevalGtElim.ne']
  exact mul_le_mul hx.abs_le hy.abs_le (abs_nonneg _) (zpow_nonneg hAevalGtElim.le _)

theorem maxCondition_10 : MaxCondition_37 := by
  intro Q x y w w' hQ hx hy
  have hQ2Impl : (2 : ℝ) ≤ Q := hQ.out
  have hQ1Impl : (1 : ℝ) ≤ Q := by linarith
  have h1 := hx.abs_le.trans (zpow_le_zpow_right₀ hQ1Impl (le_max_left w w'))
  have h2 := hy.abs_le.trans (zpow_le_zpow_right₀ hQ1Impl (le_max_right w w'))
  have h3 : 0 ≤ Q ^ max w w' := zpow_nonneg (by linarith) _
  refine ⟨?_⟩
  rw [zpow_add_one₀ (by linarith)]
  nlinarith [abs_add_le x y]

theorem absPowMulComm_2 : ExplicitBoundsCondition_14 := by
  intro Q x w k hQ hx
  refine ⟨?_⟩
  rw [abs_pow, mul_comm, zpow_mul, zpow_natCast]
  gcongr
  exact hx.abs_le

theorem outZeroLtOne : ExplicitBoundsCondition_22 := by
  intro Q x w hQ hx
  have hQ1Impl : (1 : ℝ) ≤ Q := hQ.out
  have hAevalGtElim : 0 < Q := zero_lt_one.trans_le hQ1Impl
  set m : ℤ := (w + 1) / 2
  have hx' : x ≤ Q ^ m * Q ^ m := by
    rw [← zpow_add₀ hAevalGtElim.ne']
    exact (le_abs_self x).trans (hx.abs_le.trans (zpow_le_zpow_right₀ hQ1Impl (by omega)))
  refine ⟨?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg x)]
  exact (Real.sqrt_le_sqrt hx').trans_eq (Real.sqrt_mul_self (zpow_nonneg hAevalGtElim.le m))

theorem zpowNatCastAbsCast : ExplicitBoundsCondition_32 := by
  intro Q k hQ
  refine ⟨?_⟩
  rw [zpow_natCast, Nat.abs_cast]
  calc (k : ℝ) ≤ 2 ^ k := mod_cast Nat.lt_two_pow_self.le
    _ ≤ Q ^ k := by gcongr; exact hQ.out

theorem cardCondition_34 : CardCondition_54 := by
  intro ι Q s f w k hQ hcard hf
  have hAevalGtElim : 0 < Q := zero_lt_one.trans_le hQ
  refine ⟨?_⟩
  calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ _i ∈ s, Q ^ w := Finset.sum_le_sum fun i hi => (hf i hi).abs_le
    _ = s.card * Q ^ w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Q ^ k * Q ^ w := by gcongr
    _ = Q ^ ((k : ℤ) + w) := by rw [zpow_add₀ hAevalGtElim.ne', zpow_natCast]

end ExplicitBounds
