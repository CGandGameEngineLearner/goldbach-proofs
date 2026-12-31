import Conjectures.TriangleLogSaving.Da09.Defs
import Conjectures.TriangleLogSaving.Gv03.Progress

-- Adapted from our accepted DC05 Prime.lean.
-- Our verified GV03 progression bound uses GRH by Levent Alpöge with Claude.
open Finset Filter Real
open scoped Classical
noncomputable section
namespace Lad

private theorem roomP (C : ℝ) (hc : 0 < C) :
    ∀ᶠ U : ℝ in atTop, 1024 ≤ U ∧ 1 ≤ log U ∧
      (8*C+1) * 4^12 * (log U)^14 ≤ √U := by
  let D := (8*C+1) * 4^12
  have hd : 0 < D := by unfold D; positivity
  have he := (isLittleO_pow_exp_pos_mul_atTop 14 (show (0:ℝ) < 1/2 by norm_num)).bound
    (show 0 < D⁻¹ by positivity)
  filter_upwards [eventually_ge_atTop 1024, tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually he] with U hu hl h
  refine ⟨hu, hl, ?_⟩
  have hp : 0 < U := by linarith
  have h0 : 0 ≤ log U := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 14), abs_of_pos (exp_pos _)] at h
  rw [show 1/2 * log U = log U / 2 by ring, Real.exp_half, Real.exp_log hp] at h
  exact (le_inv_mul_iff₀ hd).mp h

theorem prime : ∀ᶠ Z : ℕ in atTop, ∀ U u : ℝ, 100 ≤ U → (Z:ℝ) ≤ U^4 → U ≤ u → u ≤ 2*U → u ≤ Z →
    |(∑ p ∈ box Z U u, log p) - (u-U)| ≤ U/(log Z)^12 := by
  obtain ⟨C, hc, H⟩ := CellP.progress
  obtain ⟨M, hm⟩ := eventually_atTop.1 (roomP C hc)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (M^4))]
    with Z hz U u hU hZ hu hu' huz
  have hp : 0 < U := by linarith
  obtain ⟨hl, hL, hr⟩ := hm U (by
    by_contra! hh
    exact (pow_lt_pow_left₀ hh hp.le (by decide : 4 ≠ 0)).not_ge (hz.trans hZ))
  let n := ⌈2*U⌉₊
  have hn : 2*U ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) ≤ 4*U := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2*U by positivity)
    unfold n
    linarith
  have hnn : 1024 ≤ n := by exact_mod_cast (show (1024:ℝ) ≤ n by linarith)
  have hle := Nat.ceil_le_ceil hu
  have h := H n 1 0 ⌈U⌉₊ ⌈u⌉₊ hnn (by decide) (by omega) (by simp) hle (Nat.ceil_le_ceil hu')
  have eq : box Z U u = (Ico ⌈U⌉₊ ⌈u⌉₊).filter Nat.Prime := by
    ext p
    simp only [box, mem_filter, mem_Icc, mem_Ico, Nat.ceil_le, Nat.lt_ceil]
    constructor
    · exact fun a => ⟨a.2.2, a.2.1⟩
    · rintro ⟨⟨a,b⟩,c⟩
      exact ⟨⟨c.two_le, by exact_mod_cast (b.le.trans huz)⟩,c,a,b⟩
  simp only [Nat.mod_one, Finset.filter_true, Nat.totient_one, Nat.cast_one, div_one,
    Nat.cast_sub hle, CellP.tw, CellP.tau, show 4 = 2*2 from rfl, pow_mul,
    Real.sq_sqrt (Real.log_nonneg (show (1:ℝ) ≤ n by linarith))] at h
  rw [eq, sum_filter]
  have hlN : log n ≤ 2 * log U := by
    have := log_le_log (show 0 < (n:ℝ) by linarith) (show (n:ℝ) ≤ U^2 by nlinarith)
    simpa [Real.log_pow] using this
  have hs : √(n:ℝ) ≤ 2*√U := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hp.le]⟩
  have hlog : 0 < log Z := log_pos (by linarith)
  have hz' : log Z ≤ 4 * log U := by
    simpa [Real.log_pow] using log_le_log (show 0 < (Z:ℝ) by linarith) hZ
  have hbig : 1 ≤ (log U)^2 * √U :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (one_le_sqrt.mpr (by linarith))
  have hb : C * log n ^ 2 * √(n:ℝ) ≤ C * (2*log U)^2 * (2*√U) := by
    have := log_nonneg (show (1:ℝ) ≤ n by linarith)
    gcongr
  apply (le_div_iff₀ (by positivity : 0 < log Z ^ 12)).mpr
  calc
    _ ≤ ((8*C+1) * (log U)^2 * √U) * (4*log U)^12 := by
      gcongr
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2, Nat.le_ceil u, Nat.le_ceil U,
        Nat.ceil_lt_add_one hp.le, Nat.ceil_lt_add_one (hp.le.trans hu)]
    _ = ((8*C+1) * 4^12 * (log U)^14) * √U := by ring
    _ ≤ √U * √U := by gcongr
    _ = U := Real.mul_self_sqrt hp.le

end Lad
