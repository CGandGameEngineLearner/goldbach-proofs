
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.ShellIntegral


noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped Classical

namespace LFInfra.TateFourier

variable {F : Type*} [Field F] [TopologicalSpace F] [MeasurableSpace F]

namespace Datum
variable (D : Datum F) {f g : F → ℂ}

variable {χ : F →*₀ ℂ} {c : ℤ} {R : Finset F}

theorem scaled_cell (k c : ℤ) (x a : F) :
    x - D.p ^ k * a ∈ D.B (k+c) ↔ D.p ^ (-k) * x - a ∈ D.B c := by
  have he := D.shift (-k) c (x - D.p ^ k * a)
  rw [mul_sub, ← mul_assoc, ← zpow_add₀ D.hp, neg_add_cancel, zpow_zero, one_mul,
    show c - -k = k+c by omega] at he
  exact he.symm

theorem scaled_congr {x a : F} {k : ℤ} (ha : a ∈ D.U) (hc : 1 ≤ c)
    (he : x - D.p ^ k * a ∈ D.B (k+c)) : x ∈ D.shell k := by
  apply (D.scale_unit _ _).mp
  have hm := (D.scaled_cell _ _ _ _).mp he
  have hb := D.shell_add (i := 0) ha (D.mono (by omega : 0+1 ≤ c) hm)
  rwa [add_sub_cancel] at hb

/-- The unit character on a shell is the sum of its packets at conductor level. -/
theorem wave_sum (hχ : Primitive D.B D.U χ c) (hr : Residues D.B D.U c R) (k : ℤ) :
    D.wave χ k = ∑ a ∈ R, χ a • D.basic (D.p ^ k * a) (k+c) := by
  funext x
  rw [Finset.sum_apply]
  by_cases hx : x ∈ D.shell k
  · have hu := (D.scale_unit k x).mpr hx
    obtain ⟨a,ha,he⟩ := hr.cover _ hu
    rw [Finset.sum_eq_single_of_mem a ha]
    · rw [D.wave_at _ hx, hχ.congr _ hu a (hr.unit _ ha) he]
      simp [D.basic_apply, (D.scaled_cell _ _ _ _).mpr he]
    · intro b hb hne
      have hm : x - D.p ^ k * b ∉ D.B (k+c) := by
        intro h
        have hs := (D.scaled_cell _ _ _ _).mp h
        exact hne (hr.uniq _ hb _ ha (by simpa using (D.B c).sub_mem he hs))
      simp [D.basic_apply,hm]
  · rw [D.wave_off _ hx]
    symm
    refine Finset.sum_eq_zero fun a ha => ?_
    have h : x - D.p ^ k * a ∉ D.B (k+c) :=
      fun he => hx (D.scaled_congr (hr.unit _ ha) hχ.pos he)
    simp [D.basic_apply,h]

variable [IsTopologicalRing F] [T2Space F]

theorem wave_test (hχ : Primitive D.B D.U χ c) (hr : Residues D.B D.U c R) (k : ℤ) :
    Test (D.wave χ k) := by
  rw [D.wave_sum hχ hr]
  exact Test.sum _ fun a _ => (D.basic_test _ _).smul _

variable [BorelSpace F]

theorem wave_transform (hχ : Primitive D.B D.U χ c) (hr : Residues D.B D.U c R)
    (k : ℤ) (y : F) :
    D.FT (D.wave (dual χ) k) y =
      D.Q ^ (-(k+c)) * gauss R χ D.ψ (D.p ^ k * y) * D.basic 0 (-(k+c)) y := by
  rw [D.wave_sum (D.dual_primitive hχ) hr,
    D.FT_sum _ _ (fun a _ => (D.basic_test _ _).smul _), Finset.sum_apply,
    gauss, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [D.FT_smul, Pi.smul_apply, smul_eq_mul, dual_apply, D.FT_basic, mul_comm (D.p ^ k) a,
    mul_assoc a]
  ring

/-- Exact ramified Fourier transform. With the positive kernel it is
the inverse-character Gauss sum that multiplies the original wave. -/
theorem FT_wave (hχ : Primitive D.B D.U χ c) (hr : Residues D.B D.U c R)
    (k : ℤ) :
    D.FT (D.wave (dual χ) k) =
      (D.Q ^ (-k-c) * gauss R χ D.ψ (D.p ^ (-c))) • D.wave χ (-k-c) := by
  funext y
  rw [D.wave_transform hχ hr, show -(k+c) = -k-c by omega, Pi.smul_apply, smul_eq_mul,
    D.basic_apply, sub_zero]
  by_cases hy : y ∈ D.B (-k-c)
  · have hz : D.p ^ k * y ∈ D.B (-c) := by
      rw [D.shift, show -c-k = -k-c by omega]
      exact hy
    have he : D.p ^ k * y ∈ D.B (-c+1) ↔ y ∈ D.B (-k-c+1) := by
      rw [D.shift, show -c+1-k = -k-c+1 by omega]
    have hm : D.p ^ c * (D.p ^ k * y) = D.p ^ (-(-k-c)) * y := by
      rw [← mul_assoc, ← zpow_add₀ D.hp, show c+k = -(-k-c) by omega]
    have hu : D.p ^ k * y ∉ D.B (-c+1) → D.p ^ c * (D.p ^ k * y) ∈ D.U := by
      rw [hm, D.scale_unit]
      exact fun h => ⟨hy, mt he.mpr h⟩
    rw [hr.gauss_eval hχ (fun _ hx => hx.1) (fun _ hx _ hy => D.mul_unit hx hy)
      (fun _ hx => D.inv_unit hx) (fun h => (D.unit_iff.mp h).1 rfl) D.mul_B
      D.trivial D.hp (D.power _) hz hu, ite_eq_left hy, mul_one]
    by_cases ht : y ∈ D.B (-k-c+1)
    · rw [ite_eq_left (he.mpr ht), D.wave_off _ (show y ∉ D.shell (-k-c) from fun h => h.2 ht),
        mul_zero, mul_zero]
    · rw [ite_eq_right (mt he.mp ht), hm, D.wave_at _ (show y ∈ D.shell (-k-c) from ⟨hy,ht⟩)]
      ring
  · rw [ite_eq_right hy, D.wave_off _ (show y ∉ D.shell (-k-c) from fun h => hy h.1),
      mul_zero, mul_zero]

theorem ramified_tail (hχ : Primitive D.B D.U χ c) (hr : Residues D.B D.U c R)
    (hf : Test f) : Series.Tail (D.coeff χ f) 0 := by
  have hz (k : ℤ) : D.coeff χ (fun _ => 1) k = 0 := by
    have h := congrFun (D.FT_wave (D.dual_primitive hχ) hr k) 0
    have he : (0 : F) ∉ D.shell (-k-c) := fun hx => (D.shell_iff.mp hx).1 rfl
    simp only [dual_dual, Pi.smul_apply, D.wave_off _ he, smul_zero, FT, mul_zero,
      AddChar.map_zero_eq_one, mul_one] at h
    simp [coeff, pair, h]
  simpa using D.coeff_tail χ hf 0 hz

theorem ramified_coeff (hχ : Primitive D.B D.U χ c) (hr : Residues D.B D.U c R)
    (hf : Test f) (k : ℤ) :
    D.coeff (dual χ) (D.FT f) k =
      D.Q ^ k * gauss R χ D.ψ (D.p ^ (-c)) * D.coeff χ f (-k-c) := by
  rw [coeff, D.pair_FT hf (D.wave_test (D.dual_primitive hχ) hr k),
    D.FT_wave hχ hr, D.pair_smul, coeff]
  ring

omit [T2Space F] in
theorem newvector_coeff (hχ : Primitive D.B D.U χ c) :
    D.coeff χ (D.basic 1 c) =
      fun k => if k = 0 then D.Q ^ (-c) / D.mass else 0 := by
  have hu (x : F) (hm : x - 1 ∈ D.B c) : x ∈ D.U := by
    have hb := D.shell_add (i := 0) D.one_unit (D.mono (by have := hχ.pos; omega : 0+1 ≤ c) hm)
    simpa [U] using hb
  funext k
  by_cases hk : k = 0
  · subst k
    have he : D.pair (D.basic 1 c) (D.wave χ 0) = D.Q ^ (-c) := by
      rw [pair, ← D.integral_basic 1 c]
      apply integral_congr_ae
      filter_upwards with x
      by_cases h : x - 1 ∈ D.B c
      · rw [D.wave_at _ (hu x h), neg_zero, zpow_zero, one_mul,
          hχ.congr _ (hu x h) 1 D.one_unit h, map_one, mul_one]
      · simp [D.basic_apply,h]
    simp [coeff,he,div_eq_mul_inv,mul_comm]
  · have he (x : F) : D.basic 1 c x * D.wave χ k x = 0 := by
      by_cases h : x - 1 ∈ D.B c
      · have hn : x ∉ D.shell k := fun hx => hk
          ((D.shell_iff.mp hx).2.symm.trans (D.unit_iff.mp (hu x h)).2)
        rw [D.wave_off _ hn, mul_zero]
      · simp [D.basic_apply,h]
    simp [coeff,pair,he,hk]

omit [T2Space F] in
theorem zeta_newvector (hχ : Primitive D.B D.U χ c) (u : ℂ) :
    D.zeta χ (D.basic 1 c) u = D.Q ^ (-c) / D.mass := by
  rw [zeta, D.newvector_coeff hχ, Series.Z_delta]

/-- A direct calculation of every dual shell for the principal-unit test. -/
theorem newvector_dual_coeff (hχ : Primitive D.B D.U χ c) (hr : Residues D.B D.U c R)
    (k : ℤ) :
    D.coeff (dual χ) (D.FT (D.basic 1 c)) k =
      if k = -c then D.Q ^ (-c) * gauss R χ D.ψ (D.p ^ (-c)) *
        (D.Q ^ (-c) / D.mass) else 0 := by
  rw [D.ramified_coeff hχ hr (D.basic_test _ _), D.newvector_coeff hχ]
  by_cases he : k = -c
  · simp [he]
  · simp [he, show -k-c ≠ 0 by omega]

end Datum

end LFInfra.TateFourier
