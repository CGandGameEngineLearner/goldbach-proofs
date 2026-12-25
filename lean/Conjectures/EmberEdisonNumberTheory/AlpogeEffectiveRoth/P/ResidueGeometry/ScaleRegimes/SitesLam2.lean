import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.GoodLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.IocFilter
import Mathlib.Analysis.SpecialFunctions.Log.Basic

section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.ScaleRegime
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

class subringInProof where
  m : ℕ
  al : ℕ
  be : ℕ
  t : ℝ
  hAddLeAl : m + 4 ≤ al
  hBeBound : 530 ≤ be
def subringInProof.T [K : subringInProof] : ℝ := 10 ^ 6 * ((K.m : ℝ) + 1) ^ 3
def sumIffAeval [K : subringInProof] (_s : Sc) : ℝ := K.t
def subringMembership [subringInProof] (s : Sc) : ℝ := (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ 2
def erImpl [subringInProof] (s : Sc) (a : ℕ) : ℝ := (Arithmetic.ScaleRegime.sumIffAeval s)⁻¹ ^ a
def subringInProof.SubringLamCondition [K : subringInProof] (s : Sc) : Prop := subringInProof.T ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ∧ (Arithmetic.ScaleRegime.sumIffAeval s) ^ K.al ≤ s.lam ∧ s.lam ^ K.be ≤ s.J ∧ Real.log s.J ≤ (Arithmetic.ScaleRegime.sumIffAeval s)
def subIff_2 [subringInProof] : Filter Sc := 𝓟 {s | subringInProof.SubringLamCondition s}
class Bd [K : subringInProof] (x : ℝ) : Prop where
  le : x ≤ K.m

variable [K : subringInProof]

theorem iffSubIffSubring {p : Sc → Prop} : (∀ᶠ s in subIff_2, p s) ↔ ∀ s : Sc, subringInProof.SubringLamCondition s → p s := eventually_principal
theorem addBound_30 : (1 : ℝ) ≤ (K.m : ℝ) + 1 := le_add_of_nonneg_left K.m.cast_nonneg
theorem xLeSubring_3 {x : ℝ} (h : x ≤ 10 ^ 6 * ((K.m : ℝ) + 1)) : x ≤ subringInProof.T :=
  h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ addBound_30 (by norm_num)) (by norm_num))
theorem xLeSubring {x : ℝ} (h : x ≤ 10 ^ 6) : x ≤ subringInProof.T := xLeSubring_3 (by linarith [addBound_30 (K := K)])

theorem mvPolynomialInProof_3 {p : Prop} (h : K.m + 4 ≤ K.al → 530 ≤ K.be → p) : p := h K.hAddLeAl K.hBeBound

section Sites
variable (x : ℝ) [hx : Bd x]
theorem xLeSubring_2 : x ≤ subringInProof.T := xLeSubring_3 (by linarith [hx.le, addBound_30 (K := K)])
theorem mulLeSubring_2 : 2 * x ≤ subringInProof.T := xLeSubring_3 (by linarith [hx.le, addBound_30 (K := K)])
theorem mulLeSubring : 8 * x ≤ subringInProof.T := xLeSubring_3 (by linarith [hx.le, addBound_30 (K := K)])
theorem addLeSubring_5 : 6 + 6 * x ≤ subringInProof.T := xLeSubring_3 (by linarith [hx.le, addBound_30 (K := K)])
theorem addLeSubring_6 : 2 * x + 2 ≤ subringInProof.T := xLeSubring_3 (by linarith [hx.le, addBound_30 (K := K)])
end Sites
section Nat
variable (n : ℕ) [hn : Bd (n : ℝ)]
theorem addLeSubring : (n : ℝ) + 1 ≤ subringInProof.T := xLeSubring_3 (by linarith [hn.le, addBound_30 (K := K)])
variable (C₀ : ℕ) [hC : Bd (C₀ : ℝ)]
theorem mulLeSubring_3 {x y : ℝ} (hx : x ≤ 400 * (2 * n + 52)) (hy₀ : 0 ≤ y) (hy : y ≤ (n + 4) * C₀ + 23) : x * y ≤ subringInProof.T := by
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : x ≤ 20800 * ((K.m : ℝ) + 1) := by linarith [hn.le]
  have h₂ : ((n : ℝ) + 4) * C₀ ≤ (K.m + 4) * K.m := mul_le_mul (by linarith [hn.le]) hC.le C₀.cast_nonneg (by linarith)
  have h₃ : y ≤ 23 * ((K.m : ℝ) + 1) ^ 2 := by nlinarith [mul_nonneg hm hm]
  calc x * y ≤ 20800 * ((K.m : ℝ) + 1) * (23 * ((K.m : ℝ) + 1) ^ 2) := mul_le_mul h₁ h₃ hy₀ (by positivity)
    _ = 478400 * ((K.m : ℝ) + 1) ^ 3 := by ring
    _ ≤ subringInProof.T := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
theorem addLeSubring_2 : (n : ℝ) * (C₀ + 1) ≤ subringInProof.T :=
  mulLeSubring_3 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
    (by nlinarith [n.cast_nonneg (α := ℝ), C₀.cast_nonneg (α := ℝ)])
theorem addLeSubring_7 : ((n : ℝ) + 4) * C₀ + 21 ≤ subringInProof.T :=
  (one_mul _).symm.trans_le (mulLeSubring_3 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith))
theorem addLeSubring_4 : (2 * (n : ℝ) + 52) * ((n + 4) * C₀ + 21) ≤ subringInProof.T :=
  mulLeSubring_3 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
theorem addLeSubring_3 : (n : ℝ) * ((n + 4) * C₀ + 22) ≤ subringInProof.T :=
  mulLeSubring_3 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
end Nat

theorem subringInProof.SubringLamCondition.powLeLam {s : Sc} (h : subringInProof.SubringLamCondition s) {a : ℕ} (ha : a ≤ K.al) : (Arithmetic.ScaleRegime.sumIffAeval s) ^ a ≤ s.lam :=
  (pow_le_pow_right₀ ((xLeSubring (by norm_num)).trans h.1) ha).trans h.2.1
theorem subringInProof.SubringLamCondition.lamBound_13 {s : Sc} (h : subringInProof.SubringLamCondition s) {a : ℕ} (ha : a ≤ K.be) : s.lam ^ a ≤ s.J :=
  (pow_le_pow_right₀ (by simpa using h.powLeLam (Nat.zero_le _)) ha).trans h.2.2.1
theorem subIffSubring : ∀ᶠ s : Sc in subIff_2, subringInProof.SubringLamCondition s := iffSubIffSubring.2 fun _ h => h
theorem logLeArithmetic : ∀ᶠ s : Sc in subIff_2, Real.log s.J ≤ (Arithmetic.ScaleRegime.sumIffAeval s) := subIffSubring.mono fun _ h => h.2.2.2
theorem evalEqDep (c : ℝ) (hc : c ≤ subringInProof.T) : ∀ᶠ s : Sc in subIff_2, c ≤ (Arithmetic.ScaleRegime.sumIffAeval s) := subIffSubring.mono fun _ h => hc.trans h.1
theorem aevalIdentity_9 (c : ℝ) (a : ℕ) (hT : c ≤ subringInProof.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in subIff_2, c * (Arithmetic.ScaleRegime.sumIffAeval s) ^ a ≤ s.lam := by
  filter_upwards [evalEqDep c hT, evalEqDep 0 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)), subIffSubring] with s hc h0 h
  calc c * (Arithmetic.ScaleRegime.sumIffAeval s) ^ a ≤ (Arithmetic.ScaleRegime.sumIffAeval s) * (Arithmetic.ScaleRegime.sumIffAeval s) ^ a := by gcongr
    _ = (Arithmetic.ScaleRegime.sumIffAeval s) ^ (a + 1) := by ring
    _ ≤ s.lam := h.powLeLam ha
theorem cLeLam (c : ℝ) (hT : c ≤ subringInProof.T) : ∀ᶠ s : Sc in subIff_2, c ≤ s.lam := by simpa using aevalIdentity_9 c 0 hT (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
theorem lamBound (c : ℝ) (a : ℕ) (hT : c ≤ subringInProof.T) (ha : a + 1 ≤ K.be) : ∀ᶠ s : Sc in subIff_2, c * s.lam ^ a ≤ s.J := by
  filter_upwards [cLeLam c hT, cLeLam 0 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)), subIffSubring] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.lamBound_13 ha
theorem cBound (c : ℝ) (hT : c ≤ subringInProof.T) : ∀ᶠ s : Sc in subIff_2, c ≤ s.J := by simpa using lamBound c 0 hT (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
theorem lamBound_2 : ∀ᶠ s : Sc in subIff_2, 2 ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ∧ (Arithmetic.ScaleRegime.sumIffAeval s) ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [evalEqDep 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)), subIffSubring] with s h2 h
  exact ⟨h2, by simpa using h.powLeLam (a := 1) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)), by simpa using h.lamBound_13 (a := 1) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))⟩
theorem powBoundInProof_322 (n : ℕ) [hn : Bd (n : ℝ)] : ∀ᶠ s : Sc in subIff_2, 2 ^ (n + 3) ≤ s.J := by
  have : n ≤ K.m := by exact_mod_cast hn.le
  filter_upwards [lamBound_2, subIffSubring] with s ⟨h2, _, hJImpl⟩ h
  exact (pow_le_pow_left₀ (by norm_num) h2 _).trans ((h.powLeLam (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))).trans hJImpl)
omit K in
private theorem powBoundInProof_160 {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
theorem powBoundInProof_19 (c : ℝ) (b a : ℕ) (hT : c ≤ subringInProof.T) : ∀ᶠ s : Sc in subIff_2, c * (Arithmetic.ScaleRegime.sumIffAeval s) ^ b * (Arithmetic.ScaleRegime.erImpl s) (a + b + 1) ≤ (Arithmetic.ScaleRegime.erImpl s) a := by
  filter_upwards [evalEqDep c hT, evalEqDep 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s hc h1
  exact powBoundInProof_160 (one_pos.trans_le h1) hc b a
theorem lamBound_4 (c : ℝ) (b a : ℕ) (hT : c ≤ subringInProof.T) : ∀ᶠ s : Sc in subIff_2, c * s.lam ^ b * s.tiImpl (a + b + 1) ≤ s.tiImpl a := by
  filter_upwards [cLeLam c hT, cLeLam 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s hc h1
  exact powBoundInProof_160 (one_pos.trans_le h1) hc b a
theorem mulBoundInProof_7 (c : ℝ) (a : ℕ) (hT : c ≤ subringInProof.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in subIff_2, c * s.tiImpl 1 ≤ (Arithmetic.ScaleRegime.erImpl s) a := by
  filter_upwards [aevalIdentity_9 c a hT ha, evalEqDep 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)), cLeLam 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s hc ht hl
  have addBoundCls : 0 < (Arithmetic.ScaleRegime.sumIffAeval s) ^ a := by positivity
  rw [Sc.tiImpl, Arithmetic.ScaleRegime.erImpl, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) addBoundCls, one_mul]
  exact hc
theorem antitoneStrictBound : ∀ᶠ s : Sc in subIff_2, (∀ a, 0 < (Arithmetic.ScaleRegime.erImpl s) a) ∧ Antitone (Arithmetic.ScaleRegime.erImpl s) ∧ (∀ a, 0 < s.tiImpl a) ∧ Antitone s.tiImpl := by
  filter_upwards [evalEqDep 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)), cLeLam 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s ht hl
  refine ⟨fun a => by unfold Arithmetic.ScaleRegime.erImpl; positivity, fun a b hab => ?_, fun a => by unfold Sc.tiImpl; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
theorem mulLePow_2 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) [Bd (n : ℝ)] : ∀ᶠ s : Sc in subIff_2, 20 ≤ s.logSubIff n C₀ ∧
    s.logSubIff n C₀ ≤ ((n + 4) * C₀ + 21) * (Arithmetic.ScaleRegime.sumIffAeval s) ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.algebraMapIdentity n C₀ := by
  filter_upwards [cBound 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)), powBoundInProof_322 n, logLeArithmetic, cBound 3 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s h2 hn hLogIdentity_9 h3
  set N := (n + 4) * C₀ + 20 with hN
  have hJImpl : 0 < s.J := by linarith
  have hJEqVolume : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have hlowImpl : s.J ^ N ≤ s.algebraMapIdentity n C₀ := Nat.le_ceil _
  have hupImpl : (s.algebraMapIdentity n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.algebraMapIdentity n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ hlowImpl⟩
  · have one : 1 ≤ Real.log s.J := (Real.le_log_iff_exp_le hJImpl).2 (by linarith [Real.exp_one_lt_d9])
    have hLeAddLeftIdentity_2 : (20 : ℝ) ≤ N := by exact_mod_cast Nat.le_add_left _ _
    calc (20 : ℝ) ≤ (N : ℝ) * Real.log s.J := hLeAddLeftIdentity_2.trans (le_mul_of_one_le_right N.cast_nonneg one)
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.logSubIff n C₀ := Real.log_le_log (by positivity) hlowImpl
  · calc s.logSubIff n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) hupImpl
      _ = ((n + 4) * C₀ + 21) * Real.log s.J := by rw [Real.log_pow, hN]; push_cast; ring
      _ ≤ ((n + 4) * C₀ + 21) * (Arithmetic.ScaleRegime.sumIffAeval s) := mul_le_mul_of_nonneg_left hLogIdentity_9 (by positivity)
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
theorem powBoundInProof_30 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, s.J ^ 9 ≤ instProperSpaceMatrix C₀ s.J := by
  filter_upwards [cBound (361 ^ 2) (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s hJImpl
  have h1 : 1 ≤ s.J := le_trans (by norm_num) hJImpl
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : UltrafilterTendstoAtTopRepData.iocFilter m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq1Impl, hq2Impl⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast hq1Impl)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq2Impl
    linarith
  have hTendstoEqBy : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (UltrafilterTendstoAtTopRepData.powLeIocFilter hJImpl hTendstoEqBy).trans (by exact_mod_cast Finset.card_le_card hsub)
theorem valuePos_13 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, 0 < instProperSpaceMatrix C₀ s.J := by
  filter_upwards [powBoundInProof_30 h, cBound 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs

end Arithmetic.ScaleRegime
