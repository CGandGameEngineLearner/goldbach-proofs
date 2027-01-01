
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.BruhatSchwartz
import Mathlib.MeasureTheory.Integral.Prod


noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped Classical

namespace LFInfra.TateFourier

variable {F : Type*} [Field F] [TopologicalSpace F] [MeasurableSpace F]

namespace Datum
variable (D : Datum F) {f g : F → ℂ}

/-- Positive kernel, self-dual normalization. -/
def FT (f : F → ℂ) (y : F) : ℂ := ∫ x, f x * D.ψ (x * y) ∂D.μ

theorem FT_smul (z : ℂ) (f : F → ℂ) : D.FT (z • f) = z • D.FT f := by
  funext y
  simp only [FT, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

variable [IsTopologicalRing F]

theorem psi_lc : IsLocallyConstant D.ψ := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro a
  filter_upwards [(D.cell_open a 0).mem_nhds (D.cell_self a 0)] with x hx
  calc
    D.ψ x = D.ψ (x - a + a) := by rw [sub_add_cancel]
    _ = D.ψ a := by rw [AddChar.map_add_eq_mul, D.trivial _ hx, one_mul]

variable [BorelSpace F]

theorem FT_sum {ι : Type*} (s : Finset ι) (f : ι → F → ℂ) (hf : ∀ i ∈ s, Test (f i)) :
    D.FT (∑ i ∈ s, f i) = ∑ i ∈ s, D.FT (f i) := by
  let := D.haar
  funext y
  simp only [FT, Finset.sum_apply, Finset.sum_mul]
  exact integral_finsetSum _ fun i hi =>
    ((hf i hi).mul (D.psi_lc.comp_continuous (continuous_id.mul continuous_const))).integrable

theorem FT_sub (hf : Test f) (hg : Test g) : D.FT (f - g) = D.FT f - D.FT g := by
  let := D.haar
  funext y
  simp only [FT, Pi.sub_apply, sub_mul]
  have h : IsLocallyConstant (fun x => D.ψ (x * y)) :=
    D.psi_lc.comp_continuous (continuous_id.mul continuous_const)
  exact integral_sub (hf.mul h).integrable (hg.mul h).integrable

omit [IsTopologicalRing F] in
theorem integral_basic_zero (n : ℤ) :
    (∫ x, D.basic 0 n x ∂D.μ) = D.Q ^ (-n) := by
  rw [basic, D.cell_zero, integral_indicator (D.opened n).measurableSet,
    setIntegral_const, Complex.real_smul, mul_one]
  exact D.vol n

theorem FT_ball (n : ℤ) (y : F) :
    D.FT (D.basic 0 n) y = D.Q ^ (-n) * D.basic 0 (-n) y := by
  let := D.haar
  rw [D.basic_apply 0 (-n), sub_zero]
  by_cases h : y ∈ D.B (-n)
  · simp only [h, ↓reduceIte, mul_one]
    rw [ ← D.integral_basic_zero n, FT]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ D.B n
    · rw [(D.annihilator _ _).mpr h x hx, mul_one]
    · simp [D.basic_apply, hx]
  · simp only [h, ↓reduceIte, mul_zero]
    have hw := mt (D.annihilator n y).mp h
    push Not at hw
    obtain ⟨t,ht,he⟩ := hw
    have eq : D.ψ (t*y) * D.FT (D.basic 0 n) y = D.FT (D.basic 0 n) y := by
      unfold FT
      rw [← integral_const_mul, ← integral_add_left_eq_self
        (μ := D.μ) (fun x => D.basic 0 n x * D.ψ (x*y)) t]
      apply integral_congr_ae
      filter_upwards with x
      simp only [D.basic_apply, sub_zero, (D.B n).add_mem_cancel_left ht, add_mul, AddChar.map_add_eq_mul]
      ring
    exact Classical.byContradiction fun hn => he ((mul_eq_right₀ hn).mp eq)

theorem FT_basic (a : F) (n : ℤ) (y : F) :
    D.FT (D.basic a n) y = D.Q ^ (-n) * D.ψ (a * y) * D.basic 0 (-n) y := by
  let := D.haar
  calc
    _ = D.ψ (a * y) * D.FT (D.basic 0 n) y := by
      unfold FT
      rw [← integral_add_left_eq_self (μ := D.μ)
        (fun x => D.basic a n x * D.ψ (x*y)) a, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [D.basic_apply, add_sub_cancel_left, sub_zero, add_mul, AddChar.map_add_eq_mul]
      ring
    _ = _ := by rw [D.FT_ball]; ring

theorem integral_basic (a : F) (n : ℤ) : (∫ x, D.basic a n x ∂D.μ) = D.Q ^ (-n) := by
  simpa [FT, D.basic_apply, AddChar.map_zero_eq_one] using D.FT_basic a n 0

theorem inversion_basic (a : F) (n : ℤ) (x : F) :
    D.FT (D.FT (D.basic a n)) x = D.basic a n (-x) := by
  calc
    _ = D.Q ^ (-n) * D.FT (D.basic 0 (-n)) (a+x) := by
      rw [FT, FT, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      rw [D.FT_basic, mul_add, mul_comm y a, AddChar.map_add_eq_mul]
      ring
    _ = _ := by
      rw [D.FT_ball, neg_neg, ← mul_assoc, ← zpow_add₀ D.Q_ne, neg_add_cancel,
        zpow_zero, one_mul, D.basic_apply, D.basic_apply, sub_zero,
        show -x - a = -(a+x) by ring, AddSubgroup.neg_mem_iff]

variable [T2Space F]

theorem FT_basic_test (a : F) (n : ℤ) : Test (D.FT (D.basic a n)) := by
  have h : IsLocallyConstant (fun y => D.ψ (a*y)) :=
    D.psi_lc.comp_continuous (continuous_const.mul continuous_id)
  convert ((D.basic_test 0 (-n)).mul h).smul (D.Q ^ (-n)) using 1
  funext y
  rw [D.FT_basic, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
  ring

theorem FT_test (hf : Test f) : Test (D.FT f) := by
  obtain ⟨n,s,h⟩ := D.decompose hf
  rw [h, D.FT_sum _ _ (fun a _ => (D.basic_test a n).smul _)]
  apply Test.sum
  intro a _
  rw [D.FT_smul]
  exact (D.FT_basic_test _ _).smul _

theorem inversion (hf : Test f) (x : F) : D.FT (D.FT f) x = f (-x) := by
  obtain ⟨n,s,h⟩ := D.decompose hf
  have hs : ∀ a ∈ s, Test (f a • D.basic a n) := fun a _ => (D.basic_test a n).smul _
  rw [h, D.FT_sum _ _ hs, D.FT_sum _ _ (fun a ha => D.FT_test (hs a ha))]
  simp only [Finset.sum_apply, D.FT_smul, Pi.smul_apply, D.inversion_basic]

omit [T2Space F] in
theorem parseval [SecondCountableTopology F] (hf : Test f) (hg : Test g) :
    (∫ x, f x * D.FT g x ∂D.μ) = ∫ y, D.FT f y * g y ∂D.μ := by
  let := D.haar
  let : SigmaFinite D.μ := by
    refine ⟨⟨⟨fun n => D.B (-(n : ℤ)), fun _ => mem_univ _,
      fun _ => (D.compact _).measure_lt_top, eq_univ_of_forall fun x => ?_⟩⟩⟩
    exact mem_iUnion.mpr ⟨(D.v x).natAbs, D.mem.mpr (.inr (by omega))⟩
  let K := fun x y => f x * D.ψ (x*y) * g y
  have hc : Continuous (uncurry K) :=
    ((hf.1.continuous.comp continuous_fst).mul
      (D.psi_lc.continuous.comp (continuous_fst.mul continuous_snd))).mul
      (hg.1.continuous.comp continuous_snd)
  have hs : HasCompactSupport (uncurry K) := by
    refine HasCompactSupport.intro ((show IsCompact (tsupport f) from hf.2).prod
      (show IsCompact (tsupport g) from hg.2)) ?_
    rintro ⟨x,y⟩ h
    by_cases hx : f x = 0
    · simp [K,hx]
    have hy : g y = 0 := Classical.byContradiction fun hy =>
      h ⟨subset_tsupport f hx, subset_tsupport g hy⟩
    simp [K,hy]
  calc
    _ = ∫ x, ∫ y, K x y ∂D.μ ∂D.μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [FT, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      dsimp [K]
      rw [mul_comm y x]
      ring
    _ = ∫ y, ∫ x, K x y ∂D.μ ∂D.μ :=
      integral_integral_swap (hc.integrable_of_hasCompactSupport hs)
    _ = _ := by simp only [K, integral_mul_const, FT]

end Datum

end LFInfra.TateFourier
