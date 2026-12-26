import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.NuclearSpectral
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.EntireFactor
section
-- Adapted from Deligne1977HyperKloostermanKl3PrimeBound/EntireFactor by @yanshaokai 63445203fd.

/- Adapted from Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/EntireFactor.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

open Filter Topology

namespace GammaDwork

variable {p : ℕ} [Fact p.Prime]

section EntireVanishingOrder

noncomputable def oneSubInvX (z : ℂ_[p]) : PowerSeries ℂ_[p] :=
  1 - PowerSeries.C z⁻¹ * PowerSeries.X

@[simp]
lemma coeff_oneSubInvX_zero (z : ℂ_[p]) : PowerSeries.coeff 0 (oneSubInvX z) = 1 := by
  simp [oneSubInvX, PowerSeries.coeff_zero_eq_constantCoeff]

@[simp]
lemma coeff_oneSubInvX_one (z : ℂ_[p]) : PowerSeries.coeff 1 (oneSubInvX z) = -z⁻¹ := by
  simp [oneSubInvX]

lemma coeff_oneSubInvX_of_two_le (z : ℂ_[p]) {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.coeff n (oneSubInvX z) = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k =>
      simp [oneSubInvX]

lemma coeff_oneSubInvX_mul_zero (z : ℂ_[p]) (f : PowerSeries ℂ_[p]) :
    PowerSeries.coeff 0 (oneSubInvX z * f) = PowerSeries.coeff 0 f := by
  simp [oneSubInvX, PowerSeries.coeff_zero_eq_constantCoeff]

lemma coeff_oneSubInvX_mul_succ (z : ℂ_[p]) (f : PowerSeries ℂ_[p]) (n : ℕ) :
    PowerSeries.coeff (n + 1) (oneSubInvX z * f) =
      PowerSeries.coeff (n + 1) f - z⁻¹ * PowerSeries.coeff n f := by
  rw [oneSubInvX, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul]

lemma oneSubInvX_ne_zero (z : ℂ_[p]) : oneSubInvX z ≠ 0 := by
  intro h
  have h0 := congrArg (PowerSeries.coeff 0) h
  rw [coeff_oneSubInvX_zero, map_zero] at h0
  exact one_ne_zero h0

@[simp]
lemma derivative_oneSubInvX (z : ℂ_[p]) :
    PowerSeries.derivative (oneSubInvX z) = -PowerSeries.C z⁻¹ := by
  rw [oneSubInvX, map_sub, PowerSeries.derivative_one, zero_sub, Derivation.leibniz,
    PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul,
    mul_zero, add_zero, mul_one]

lemma isPadicEntire_coeff_oneSubInvX (z : ℂ_[p]) :
    IsPadicEntire p (fun n => PowerSeries.coeff n (oneSubInvX z)) := by
  intro R hR
  refine ⟨max 1 (‖z⁻¹‖ * R), le_max_of_le_left zero_le_one, fun n => ?_⟩
  dsimp only
  rcases n with _ | _ | k
  · simp [coeff_oneSubInvX_zero]
  · simp only [Nat.zero_add, coeff_oneSubInvX_one, norm_neg, pow_one]
    exact le_max_right _ _
  · rw [coeff_oneSubInvX_of_two_le z (by omega), norm_zero, zero_mul]
    exact le_max_of_le_left zero_le_one

lemma evalEntire_coeff_oneSubInvX {z : ℂ_[p]} (hz : z ≠ 0) :
    evalEntire (fun n => PowerSeries.coeff n (oneSubInvX z)) z = 0 := by
  rw [evalEntire_def]
  have hsupp : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) →
      PowerSeries.coeff n (oneSubInvX z) * z ^ n = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [coeff_oneSubInvX_of_two_le z (by omega), zero_mul]
  rw [tsum_eq_sum hsupp]
  simp [coeff_oneSubInvX_zero, coeff_oneSubInvX_one, inv_mul_cancel₀ hz]

lemma isPadicEntire_coeff_oneSubInvX_pow (z : ℂ_[p]) (m : ℕ) :
    IsPadicEntire p (fun n => PowerSeries.coeff n (oneSubInvX z ^ m)) := by
  induction m with
  | zero =>
    intro R _
    refine ⟨1, zero_le_one, fun n => ?_⟩
    cases n with
    | zero => simp
    | succ k => simp [PowerSeries.coeff_one]
  | succ m ih =>
    rw [pow_succ']
    have hmul := (isPadicEntire_coeff_oneSubInvX z).mul ih
    have hmk1 : PowerSeries.mk (fun n => PowerSeries.coeff n (oneSubInvX z)) = oneSubInvX z := by
      ext n; rw [PowerSeries.coeff_mk]
    have hmk2 : PowerSeries.mk (fun n => PowerSeries.coeff n (oneSubInvX z ^ m)) =
        oneSubInvX z ^ m := by
      ext n; rw [PowerSeries.coeff_mk]
    simpa only [hmk1, hmk2] using hmul

lemma evalEntire_coeff_oneSubInvX_pow_succ {z : ℂ_[p]} (hz : z ≠ 0) (m : ℕ) :
    evalEntire (fun n => PowerSeries.coeff n (oneSubInvX z ^ (m + 1))) z = 0 := by
  rw [pow_succ']
  have hmk1 : PowerSeries.mk (fun n => PowerSeries.coeff n (oneSubInvX z)) = oneSubInvX z := by
    ext n; rw [PowerSeries.coeff_mk]
  have hmk2 : PowerSeries.mk (fun n => PowerSeries.coeff n (oneSubInvX z ^ m)) =
      oneSubInvX z ^ m := by
    ext n; rw [PowerSeries.coeff_mk]
  have heq : (fun n => PowerSeries.coeff n (oneSubInvX z * oneSubInvX z ^ m)) =
      (fun n => PowerSeries.coeff n
        (PowerSeries.mk (fun n => PowerSeries.coeff n (oneSubInvX z)) *
          PowerSeries.mk (fun n => PowerSeries.coeff n (oneSubInvX z ^ m)))) := by
    ext n; rw [hmk1, hmk2]
  rw [heq, evalEntire_mul (isPadicEntire_coeff_oneSubInvX z)
    (isPadicEntire_coeff_oneSubInvX_pow z m) z, evalEntire_coeff_oneSubInvX hz, zero_mul]

lemma isPadicEntire_rescale {g : ℕ → ℂ_[p]} (hg : IsPadicEntire p g) (q : ℂ_[p]) :
    IsPadicEntire p (fun n => q ^ n * g n) := by
  intro R hR
  by_cases hq : q = 0
  · refine ⟨‖g 0‖, norm_nonneg _, fun n => ?_⟩
    cases n with
    | zero => simp
    | succ k => simp [hq]
  · have hqR : 0 < ‖q‖ * R := mul_pos (norm_pos_iff.mpr hq) hR
    obtain ⟨C, hCnn, hC⟩ := hg (‖q‖ * R) hqR
    refine ⟨C, hCnn, fun n => ?_⟩
    dsimp only
    rw [norm_mul, norm_pow, mul_right_comm, ← mul_pow, mul_comm]
    exact hC n

lemma evalEntire_rescale {g : ℕ → ℂ_[p]} (q z : ℂ_[p]) :
    evalEntire (fun n => q ^ n * g n) z = evalEntire g (q * z) := by
  rw [evalEntire_def, evalEntire_def]
  refine tsum_congr fun n => ?_
  rw [mul_pow]; ring

lemma isPadicEntire_poly (P : Polynomial ℂ_[p]) :
    IsPadicEntire p (fun n => PowerSeries.coeff n P.toPowerSeries) := by
  intro R hR
  let s : Finset ℕ := Finset.range (P.natDegree + 1)
  let B : ℝ := ∑ k ∈ s, ‖P.coeff k‖ * R ^ k
  refine ⟨B, Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _),
    fun n => ?_⟩
  dsimp only
  rw [Polynomial.coeff_coe]
  by_cases hn : n ∈ s
  · exact Finset.single_le_sum (f := fun k => ‖P.coeff k‖ * R ^ k)
      (fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)) hn
  · have hgt : P.natDegree < n := by
      simp only [s, Finset.mem_range, not_lt] at hn; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, norm_zero, zero_mul]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)

lemma evalEntire_poly (P : Polynomial ℂ_[p]) (z : ℂ_[p]) :
    evalEntire (fun n => PowerSeries.coeff n P.toPowerSeries) z = P.eval z := by
  rw [evalEntire_def]
  have hsupp : ∀ n : ℕ, n ∉ Finset.range (P.natDegree + 1) →
      PowerSeries.coeff n P.toPowerSeries * z ^ n = 0 := by
    intro n hn
    have hgt : P.natDegree < n := by simp only [Finset.mem_range, not_lt] at hn; omega
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  rw [tsum_eq_sum hsupp, Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_coe]

lemma exists_entire_div_oneSubInvX {g : ℕ → ℂ_[p]} (hg : IsPadicEntire p g)
    {z : ℂ_[p]} (hz : z ≠ 0) (hzero : evalEntire g z = 0) :
    ∃ d : ℕ → ℂ_[p], IsPadicEntire p d ∧
      PowerSeries.mk g = oneSubInvX z * PowerSeries.mk d := by
  have hsumm : ∀ n : ℕ, Summable (fun k : ℕ => g (n + 1 + k) * z ^ (k + 1)) := by
    intro n
    let R : ℝ := 2 * ‖z‖ + 1
    have hRpos : 0 < R := by positivity
    obtain ⟨C, hCnn, hC⟩ := hg R hRpos
    have hratio : ‖z‖ / R ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hRpos (by norm_num : (0 : ℝ) < 2)]
      linarith [norm_nonneg z]
    have hgeom : Summable (fun k : ℕ => (C / R ^ n) * ((1 : ℝ) / 2) ^ (k + 1)) := by
      have h0 : Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ k) :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      have h1 : Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ (k + 1)) :=
        (h0.mul_right ((1 : ℝ) / 2)).congr fun k => (pow_succ _ _).symm
      exact h1.mul_left (C / R ^ n)
    refine Summable.of_norm_bounded hgeom fun k => ?_
    have hbound := hC (n + 1 + k)
    have hRpow : 0 < R ^ (n + 1 + k) := pow_pos hRpos _
    have hgn : ‖g (n + 1 + k)‖ ≤ C / R ^ (n + 1 + k) := (le_div_iff₀ hRpow).mpr hbound
    rw [norm_mul, norm_pow]
    calc
      ‖g (n + 1 + k)‖ * ‖z‖ ^ (k + 1)
          ≤ (C / R ^ (n + 1 + k)) * ‖z‖ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hgn (pow_nonneg (norm_nonneg z) _)
      _ = (C / R ^ n) * (‖z‖ / R) ^ (k + 1) := by
            have hpow : R ^ (n + 1 + k) = R ^ n * R ^ (k + 1) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow, div_pow]; field_simp [hRpos.ne']
      _ ≤ (C / R ^ n) * (1 / 2 : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (div_nonneg (norm_nonneg z) hRpos.le) hratio _)
              (div_nonneg hCnn (pow_nonneg hRpos.le n))
  let d : ℕ → ℂ_[p] := fun n => -∑' k : ℕ, g (n + 1 + k) * z ^ (k + 1)
  have hd_ent : IsPadicEntire p d := by
    intro R hR
    let R₁ : ℝ := max R (‖z‖ + 1)
    have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hR (le_max_left _ _)
    have hR_le : R ≤ R₁ := le_max_left _ _
    have hz_le : ‖z‖ ≤ R₁ := le_trans (by linarith) (le_max_right R _)
    obtain ⟨C, hCnn, hC⟩ := hg R₁ hR₁_pos
    refine ⟨C, hCnn, fun n => ?_⟩
    have hts : ‖d n‖ ≤ C / R₁ ^ n := by
      simp only [d, norm_neg]
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
        (div_nonneg hCnn (pow_nonneg hR₁_pos.le n)) fun k => ?_
      rw [le_div_iff₀ (pow_pos hR₁_pos n), norm_mul, norm_pow]
      calc
        ‖g (n + 1 + k)‖ * ‖z‖ ^ (k + 1) * R₁ ^ n
            ≤ ‖g (n + 1 + k)‖ * R₁ ^ (k + 1) * R₁ ^ n := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg z) hz_le _) (norm_nonneg _))
                (pow_nonneg hR₁_pos.le n)
        _ = ‖g (n + 1 + k)‖ * R₁ ^ (n + 1 + k) := by
              rw [mul_assoc, ← pow_add]; congr 2; omega
        _ ≤ C := hC (n + 1 + k)
    calc
      ‖d n‖ * R ^ n ≤ (C / R₁ ^ n) * R₁ ^ n :=
        mul_le_mul hts (pow_le_pow_left₀ hR.le hR_le n) (pow_nonneg hR.le n)
          (div_nonneg hCnn (pow_nonneg hR₁_pos.le n))
      _ = C := div_mul_cancel₀ C (pow_ne_zero n hR₁_pos.ne')
  refine ⟨d, hd_ent, ?_⟩
  ext n
  cases n with
  | zero =>
    rw [coeff_oneSubInvX_mul_zero, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hsplit := (hg.summable_eval z).tsum_eq_zero_add
    rw [← evalEntire_def, hzero, pow_zero, mul_one] at hsplit
    have hshift : (∑' k : ℕ, g (0 + 1 + k) * z ^ (k + 1)) =
        ∑' k : ℕ, g (k + 1) * z ^ (k + 1) :=
      tsum_congr fun k => by simp only [zero_add, add_comm 1 k]
    simp only [d, hshift]
    exact eq_neg_of_add_eq_zero_left hsplit.symm
  | succ n =>
    rw [coeff_oneSubInvX_mul_succ, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hpeel := (hsumm n).tsum_eq_zero_add
    have hshift : (∑' k : ℕ, g (n + 1 + (k + 1)) * z ^ (k + 1 + 1)) =
        z * ∑' k : ℕ, g (n + 1 + 1 + k) * z ^ (k + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have hi : n + 1 + (k + 1) = n + 1 + 1 + k := by omega
      rw [hi, pow_succ']; ring
    simp only [d]
    rw [hpeel, hshift, add_zero, pow_one]
    have hc1 : z⁻¹ * (g (n + 1) * z) = g (n + 1) := by
      rw [mul_left_comm, inv_mul_cancel₀ hz, mul_one]
    have hc2 : z⁻¹ * (z * ∑' k : ℕ, g (n + 1 + 1 + k) * z ^ (k + 1)) =
        ∑' k : ℕ, g (n + 1 + 1 + k) * z ^ (k + 1) := by
      rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    rw [mul_neg, mul_add, hc1, hc2]
    ring

def IsPadicEntire.toTateDisk {g : ℕ → ℂ_[p]} (hg : IsPadicEntire p g) (r : PosReal) :
    TateDisk p r :=
  TateDisk.ofFun g <| by
    obtain ⟨C, hCnn, hC⟩ := hg (2 * r.1) (mul_pos (by norm_num) r.2)
    refine squeeze_zero (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg r.2.le k))
      (fun k => ?_)
      (show Tendsto (fun k : ℕ => C * (1 / 2 : ℝ) ^ k) atTop (nhds 0) by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul C)
    have h1 := hC k
    rw [mul_pow] at h1
    calc
      ‖g k‖ * r.1 ^ k = (‖g k‖ * (2 ^ k * r.1 ^ k)) * (1 / 2 : ℝ) ^ k := by
        rw [one_div, inv_pow]; field_simp
      _ ≤ C * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)

@[simp]
lemma IsPadicEntire.toTateDisk_coeff {g : ℕ → ℂ_[p]} (hg : IsPadicEntire p g) (r : PosReal)
    (k : ℕ) : (hg.toTateDisk r).coeff k = g k :=
  rfl

lemma IsPadicEntire.toPowerSeries_toTateDisk {g : ℕ → ℂ_[p]} (hg : IsPadicEntire p g)
    (r : PosReal) : TateDisk.toPowerSeries (hg.toTateDisk r) = PowerSeries.mk g := by
  ext k; rfl

lemma norm_oneSubInvX_tateDisk {z : ℂ_[p]} (hz : z ≠ 0) :
    let r : PosReal := ⟨2 * ‖z‖, mul_pos (by norm_num) (norm_pos_iff.mpr hz)⟩
    ‖(1 - z⁻¹ • TateDisk.T : TateDisk p r)‖ = 2 := by
  intro r
  let f : TateDisk p r := 1 - z⁻¹ • TateDisk.T
  have hf0 : f.coeff 0 = 1 := by
    change (1 : TateDisk p r).coeff 0 - z⁻¹ * (TateDisk.T : TateDisk p r).coeff 0 = 1
    simp [TateDisk.coeff_one, TateDisk.coeff_T]
  have hf1 : f.coeff 1 = -z⁻¹ := by
    change (1 : TateDisk p r).coeff 1 - z⁻¹ * (TateDisk.T : TateDisk p r).coeff 1 = -z⁻¹
    simp [TateDisk.coeff_one, TateDisk.coeff_T]
  have hf_ge : ∀ k : ℕ, 2 ≤ k → f.coeff k = 0 := by
    intro k hk
    change (1 : TateDisk p r).coeff k - z⁻¹ * (TateDisk.T : TateDisk p r).coeff k = 0
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    simp [TateDisk.coeff_one, TateDisk.coeff_T, h0, h1]
  refine le_antisymm ?_ ?_
  · refine (TateDisk.norm_le_iff (by norm_num)).mpr fun k => ?_
    rcases k with _ | _ | k
    · rw [hf0, norm_one, pow_zero, mul_one]; norm_num
    · rw [hf1, norm_neg, norm_inv, pow_one]
      have : ‖z‖⁻¹ * (2 * ‖z‖) = 2 := by field_simp [(norm_pos_iff.mpr hz).ne']
      exact le_of_eq this
    · rw [hf_ge (k + 2) (by omega), norm_zero, zero_mul]; norm_num
  · have h1 := TateDisk.term_le_norm f 1
    rw [hf1, norm_neg, norm_inv, pow_one] at h1
    have h2 : ‖z‖⁻¹ * (2 * ‖z‖) = 2 := by field_simp [(norm_pos_iff.mpr hz).ne']
    exact h2.symm.le.trans h1

lemma pow_two_le_norm_of_oneSubInvX_pow_mul {g h : ℕ → ℂ_[p]}
    (hg : IsPadicEntire p g) (hh : IsPadicEntire p h) (hh0 : h 0 = 1)
    {z : ℂ_[p]} (hz : z ≠ 0) {m : ℕ}
    (heq : PowerSeries.mk g = oneSubInvX z ^ m * PowerSeries.mk h) :
    (2 : ℝ) ^ m ≤
      ‖hg.toTateDisk ⟨2 * ‖z‖, mul_pos (by norm_num) (norm_pos_iff.mpr hz)⟩‖ := by
  let r : PosReal := ⟨2 * ‖z‖, mul_pos (by norm_num) (norm_pos_iff.mpr hz)⟩
  let lin : TateDisk p r := 1 - z⁻¹ • TateDisk.T
  have hps_lin : TateDisk.toPowerSeries lin = oneSubInvX z := by
    ext k
    have hck : PowerSeries.coeff k (TateDisk.toPowerSeries lin) = lin.coeff k :=
      PowerSeries.coeff_mk k lin.coeff
    rw [hck]
    rcases k with _ | _ | k
    · rw [coeff_oneSubInvX_zero]
      change (1 : TateDisk p r).coeff 0 - z⁻¹ * (TateDisk.T : TateDisk p r).coeff 0 = 1
      simp [TateDisk.coeff_one, TateDisk.coeff_T]
    · rw [coeff_oneSubInvX_one]
      change (1 : TateDisk p r).coeff 1 - z⁻¹ * (TateDisk.T : TateDisk p r).coeff 1 = -z⁻¹
      simp [TateDisk.coeff_one, TateDisk.coeff_T]
    · rw [coeff_oneSubInvX_of_two_le z (by omega)]
      change (1 : TateDisk p r).coeff (k + 2) -
        z⁻¹ * (TateDisk.T : TateDisk p r).coeff (k + 2) = 0
      simp [TateDisk.coeff_one, TateDisk.coeff_T]
  have htd_eq : hg.toTateDisk r = lin ^ m * hh.toTateDisk r := by
    apply TateDisk.toPowerSeries_injective
    rw [map_mul, map_pow, hps_lin, hg.toPowerSeries_toTateDisk, hh.toPowerSeries_toTateDisk, heq]
  have hnorm_pow : ∀ k : ℕ, ‖lin ^ k‖ = ‖lin‖ ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      have h1 : ‖(1 : TateDisk p r)‖ ≤ 1 := (TateDisk.norm_le_iff zero_le_one).mpr fun n => by
        cases n with
        | zero => simp [TateDisk.coeff_one]
        | succ m => simp [TateDisk.coeff_one]
      have h2 : (1 : ℝ) ≤ ‖(1 : TateDisk p r)‖ := by
        have ht := TateDisk.term_le_norm (1 : TateDisk p r) 0
        rw [TateDisk.coeff_one, ite_eq_left rfl, norm_one, pow_zero, mul_one] at ht
        exact ht
      exact le_antisymm h1 h2
    | succ k ih => rw [pow_succ, pow_succ, TateDisk.norm_mul_eq, ih]
  have hh_ge : (1 : ℝ) ≤ ‖hh.toTateDisk r‖ := by
    have ht := TateDisk.term_le_norm (hh.toTateDisk r) 0
    rw [hh.toTateDisk_coeff, hh0, norm_one, pow_zero, mul_one] at ht
    exact ht
  rw [htd_eq, TateDisk.norm_mul_eq, hnorm_pow, norm_oneSubInvX_tateDisk hz]
  exact le_mul_of_one_le_right (by positivity) hh_ge

theorem exists_vanishingOrder {g : ℕ → ℂ_[p]} (hg : IsPadicEntire p g) (hg0 : g 0 = 1)
    {z : ℂ_[p]} (hz : z ≠ 0) :
    ∃ (m : ℕ) (h : ℕ → ℂ_[p]), IsPadicEntire p h ∧ h 0 = 1 ∧ evalEntire h z ≠ 0 ∧
      PowerSeries.mk g = oneSubInvX z ^ m * PowerSeries.mk h := by
  let r : PosReal := ⟨2 * ‖z‖, mul_pos (by norm_num) (norm_pos_iff.mpr hz)⟩
  let M : ℕ := Nat.ceil ‖hg.toTateDisk r‖
  have hstep : ∀ B : ℕ, ∀ (m : ℕ) (h : ℕ → ℂ_[p]),
      IsPadicEntire p h → h 0 = 1 →
      PowerSeries.mk g = oneSubInvX z ^ m * PowerSeries.mk h →
      m + B = M + 1 →
      ∃ (m' : ℕ) (h' : ℕ → ℂ_[p]), IsPadicEntire p h' ∧ h' 0 = 1 ∧
        evalEntire h' z ≠ 0 ∧
        PowerSeries.mk g = oneSubInvX z ^ m' * PowerSeries.mk h' := by
    intro B
    induction B with
    | zero =>
      intro m h hh hh0 heq hmB
      exfalso
      have hpow : (2 : ℝ) ^ m ≤ ‖hg.toTateDisk r‖ :=
        pow_two_le_norm_of_oneSubInvX_pow_mul hg hh hh0 hz heq
      have h2m : (m : ℝ) < (2 : ℝ) ^ m := by
        exact_mod_cast Nat.lt_two_pow_self (n := m)
      have hceil : ‖hg.toTateDisk r‖ ≤ (M : ℝ) := Nat.le_ceil _
      have hm_eq : m = M + 1 := by omega
      rw [hm_eq] at h2m hpow
      push_cast at h2m
      linarith
    | succ B ih =>
      intro m h hh hh0 heq hmB
      by_cases hzero : evalEntire h z = 0
      · obtain ⟨d, hd_ent, hd_eq⟩ := exists_entire_div_oneSubInvX hh hz hzero
        have hd0 : d 0 = 1 := by
          have h0 := congrArg (PowerSeries.coeff 0) hd_eq
          rw [coeff_oneSubInvX_mul_zero, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hh0] at h0
          exact h0.symm
        have heq' : PowerSeries.mk g = oneSubInvX z ^ (m + 1) * PowerSeries.mk d := by
          rw [heq, hd_eq, ← mul_assoc, ← pow_succ]
        exact ih (m + 1) d hd_ent hd0 heq' (by omega)
      · exact ⟨m, h, hh, hh0, hzero, heq⟩
  exact hstep (M + 1) 0 g hg hg0 (by simp) (by omega)

lemma vanishingOrder_unique {g h₁ h₂ : ℕ → ℂ_[p]}
    (hh₁ : IsPadicEntire p h₁) (hh₂ : IsPadicEntire p h₂)
    {z : ℂ_[p]} (hz : z ≠ 0) {m₁ m₂ : ℕ}
    (hne₁ : evalEntire h₁ z ≠ 0) (hne₂ : evalEntire h₂ z ≠ 0)
    (heq₁ : PowerSeries.mk g = oneSubInvX z ^ m₁ * PowerSeries.mk h₁)
    (heq₂ : PowerSeries.mk g = oneSubInvX z ^ m₂ * PowerSeries.mk h₂) :
    m₁ = m₂ := by
  by_contra hne
  have hlt_contra : ∀ {a b : ℕ} {f₁ f₂ : ℕ → ℂ_[p]},
      IsPadicEntire p f₂ → evalEntire f₁ z ≠ 0 → a < b →
      oneSubInvX z ^ a * PowerSeries.mk f₁ = oneSubInvX z ^ b * PowerSeries.mk f₂ →
      False := by
    intro a b f₁ f₂ hf₂ hne1 hab heq
    have hpow : oneSubInvX z ^ b = oneSubInvX z ^ a * oneSubInvX z ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_of_le hab.le]
    rw [hpow, mul_assoc] at heq
    have hcancel : PowerSeries.mk f₁ = oneSubInvX z ^ (b - a) * PowerSeries.mk f₂ :=
      mul_left_cancel₀ (pow_ne_zero a (oneSubInvX_ne_zero z)) heq
    have hpos : ∃ k : ℕ, b - a = k + 1 := ⟨b - a - 1, by omega⟩
    obtain ⟨k, hk⟩ := hpos
    rw [hk] at hcancel
    have hmk : PowerSeries.mk (fun j => PowerSeries.coeff j (oneSubInvX z ^ (k + 1))) =
        oneSubInvX z ^ (k + 1) := by ext j; rw [PowerSeries.coeff_mk]
    have hf1_eq : f₁ = fun n => PowerSeries.coeff n
        (PowerSeries.mk (fun j => PowerSeries.coeff j (oneSubInvX z ^ (k + 1))) *
          PowerSeries.mk f₂) := by
      ext n
      rw [hmk, ← hcancel, PowerSeries.coeff_mk]
    apply hne1
    rw [hf1_eq, evalEntire_mul (isPadicEntire_coeff_oneSubInvX_pow z (k + 1)) hf₂ z,
      evalEntire_coeff_oneSubInvX_pow_succ hz k, zero_mul]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_contra hh₂ hne₁ hlt (heq₁.symm.trans heq₂)
  · exact hlt_contra hh₁ hne₂ hgt (heq₂.symm.trans heq₁)

theorem vanishingOrder_lt_of_poly_mul_eq {g h₁ h₂ : ℕ → ℂ_[p]}
    (hh₁ : IsPadicEntire p h₁) (hh₂ : IsPadicEntire p h₂)
    {q z₀ : ℂ_[p]} (hq : q ≠ 0) (hz₀ : z₀ ≠ 0)
    {m₁ m₂ : ℕ}
    (_hne₁ : evalEntire h₁ z₀ ≠ 0) (hne₂ : evalEntire h₂ (q * z₀) ≠ 0)
    (heq₁ : PowerSeries.mk g = oneSubInvX z₀ ^ m₁ * PowerSeries.mk h₁)
    (heq₂ : PowerSeries.mk g = oneSubInvX (q * z₀) ^ m₂ * PowerSeries.mk h₂)
    {P Q : Polynomial ℂ_[p]} (hP : P.eval z₀ ≠ 0) (hQ : Q.eval z₀ = 0)
    (hrel : P.toPowerSeries * PowerSeries.rescale q (PowerSeries.mk g) =
      Q.toPowerSeries * PowerSeries.mk g) :
    m₁ < m₂ := by
  have hresc_lin : PowerSeries.rescale q (oneSubInvX (q * z₀)) = oneSubInvX z₀ := by
    ext n
    rw [PowerSeries.coeff_rescale]
    rcases n with _ | _ | k
    · simp [coeff_oneSubInvX_zero]
    · simp only [Nat.zero_add, pow_one, coeff_oneSubInvX_one, mul_inv, mul_neg]
      rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]
    · rw [coeff_oneSubInvX_of_two_le (q * z₀) (by omega),
        coeff_oneSubInvX_of_two_le z₀ (by omega), mul_zero]
  have hresc_g : PowerSeries.rescale q (PowerSeries.mk g) =
      oneSubInvX z₀ ^ m₂ * PowerSeries.mk (fun n => q ^ n * h₂ n) := by
    rw [heq₂, map_mul, map_pow, hresc_lin]
    congr 1
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hQ_dvd : Polynomial.X - Polynomial.C z₀ ∣ Q := Polynomial.dvd_iff_isRoot.mpr hQ
  obtain ⟨Q₀, hQ₀⟩ := hQ_dvd
  let Q₁ : Polynomial ℂ_[p] := Polynomial.C (-z₀) * Q₀
  have hQ_fac : Q.toPowerSeries = oneSubInvX z₀ * Q₁.toPowerSeries := by
    have hpoly : Q = (1 - Polynomial.C z₀⁻¹ * Polynomial.X) * Q₁ := by
      rw [hQ₀]
      simp only [Q₁]
      have hlin : Polynomial.X - Polynomial.C z₀ =
          (1 - Polynomial.C z₀⁻¹ * Polynomial.X) * Polynomial.C (-z₀) := by
        rw [sub_mul, one_mul, mul_assoc, mul_comm Polynomial.X, ← mul_assoc, ← map_mul,
          mul_neg, inv_mul_cancel₀ hz₀]
        simp only [map_neg, map_one]
        ring
      rw [hlin, mul_assoc]
    rw [hpoly, Polynomial.coe_mul]
    congr 1
    simp [oneSubInvX]
  rw [hresc_g, heq₁, hQ_fac] at hrel
  by_contra hle
  push Not at hle
  have hpow : oneSubInvX z₀ ^ (m₁ + 1) =
      oneSubInvX z₀ ^ m₂ * oneSubInvX z₀ ^ (m₁ + 1 - m₂) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hrel' : oneSubInvX z₀ ^ m₂ *
        (P.toPowerSeries * PowerSeries.mk (fun n => q ^ n * h₂ n)) =
      oneSubInvX z₀ ^ m₂ *
        (oneSubInvX z₀ ^ (m₁ + 1 - m₂) * (Q₁.toPowerSeries * PowerSeries.mk h₁)) := by
    calc
      oneSubInvX z₀ ^ m₂ * (P.toPowerSeries * PowerSeries.mk (fun n => q ^ n * h₂ n))
          = P.toPowerSeries *
              (oneSubInvX z₀ ^ m₂ * PowerSeries.mk (fun n => q ^ n * h₂ n)) := by
            ring
      _ = oneSubInvX z₀ * Q₁.toPowerSeries *
            (oneSubInvX z₀ ^ m₁ * PowerSeries.mk h₁) := hrel
      _ = oneSubInvX z₀ ^ (m₁ + 1) * (Q₁.toPowerSeries * PowerSeries.mk h₁) := by
            rw [pow_succ']; ring
      _ = oneSubInvX z₀ ^ m₂ *
            (oneSubInvX z₀ ^ (m₁ + 1 - m₂) * (Q₁.toPowerSeries * PowerSeries.mk h₁)) := by
            rw [hpow]; ring
  have hcancel := mul_left_cancel₀ (pow_ne_zero m₂ (oneSubInvX_ne_zero z₀)) hrel'
  have hpos : ∃ k : ℕ, m₁ + 1 - m₂ = k + 1 := ⟨m₁ - m₂, by omega⟩
  obtain ⟨k, hk⟩ := hpos
  rw [hk] at hcancel
  have hlhs_eval : evalEntire (fun n => PowerSeries.coeff n
        (P.toPowerSeries * PowerSeries.mk (fun n => q ^ n * h₂ n))) z₀ =
      P.eval z₀ * evalEntire h₂ (q * z₀) := by
    have hmkP : PowerSeries.mk (fun j => PowerSeries.coeff j P.toPowerSeries) =
        P.toPowerSeries := by ext j; rw [PowerSeries.coeff_mk]
    have heq : (fun n => PowerSeries.coeff n
          (P.toPowerSeries * PowerSeries.mk (fun n => q ^ n * h₂ n))) =
        (fun n => PowerSeries.coeff n
          (PowerSeries.mk (fun j => PowerSeries.coeff j P.toPowerSeries) *
            PowerSeries.mk (fun n => q ^ n * h₂ n))) := by
      ext n; rw [hmkP]
    rw [heq, evalEntire_mul (isPadicEntire_poly P) (isPadicEntire_rescale hh₂ q) z₀,
      evalEntire_poly P z₀, evalEntire_rescale]
  have hrhs_eval : evalEntire (fun n => PowerSeries.coeff n
        (oneSubInvX z₀ ^ (k + 1) * (Q₁.toPowerSeries * PowerSeries.mk h₁))) z₀ = 0 := by
    have hmkQ : PowerSeries.mk (fun j => PowerSeries.coeff j Q₁.toPowerSeries) =
        Q₁.toPowerSeries := by ext j; rw [PowerSeries.coeff_mk]
    have hent_prod : IsPadicEntire p
        (fun n => PowerSeries.coeff n (Q₁.toPowerSeries * PowerSeries.mk h₁)) := by
      have heq : (fun n => PowerSeries.coeff n (Q₁.toPowerSeries * PowerSeries.mk h₁)) =
          (fun n => PowerSeries.coeff n
            (PowerSeries.mk (fun j => PowerSeries.coeff j Q₁.toPowerSeries) *
              PowerSeries.mk h₁)) := by
        ext n; rw [hmkQ]
      rw [heq]
      exact (isPadicEntire_poly Q₁).mul hh₁
    have hmk1 : PowerSeries.mk (fun j => PowerSeries.coeff j (oneSubInvX z₀ ^ (k + 1))) =
        oneSubInvX z₀ ^ (k + 1) := by ext j; rw [PowerSeries.coeff_mk]
    have hmk2 : PowerSeries.mk
        (fun j => PowerSeries.coeff j (Q₁.toPowerSeries * PowerSeries.mk h₁)) =
        Q₁.toPowerSeries * PowerSeries.mk h₁ := by ext j; rw [PowerSeries.coeff_mk]
    have heq : (fun n => PowerSeries.coeff n
          (oneSubInvX z₀ ^ (k + 1) * (Q₁.toPowerSeries * PowerSeries.mk h₁))) =
        (fun n => PowerSeries.coeff n
          (PowerSeries.mk (fun j => PowerSeries.coeff j (oneSubInvX z₀ ^ (k + 1))) *
            PowerSeries.mk
              (fun j => PowerSeries.coeff j (Q₁.toPowerSeries * PowerSeries.mk h₁)))) := by
      ext n; rw [hmk1, hmk2]
    rw [heq, evalEntire_mul (isPadicEntire_coeff_oneSubInvX_pow z₀ (k + 1)) hent_prod z₀,
      evalEntire_coeff_oneSubInvX_pow_succ hz₀ k, zero_mul]
  have hzero : P.eval z₀ * evalEntire h₂ (q * z₀) = 0 := by
    rw [← hlhs_eval, hcancel, hrhs_eval]
  exact mul_ne_zero hP hne₂ hzero

end EntireVanishingOrder

end GammaDwork

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.RieszMultiplicity
section
-- Adapted from Deligne1977HyperKloostermanKl3PrimeBound/RieszMultiplicity by @yanshaokai 63445203fd.

/- Adapted from Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/RieszMultiplicity.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

open Filter Topology

namespace GammaDwork

variable {p : ℕ} [Fact p.Prime]

section FiniteRankProjection

lemma exists_eval_det_ne_zero {K : Type*} [Field K] {I : Type*} :
    ∀ (d : ℕ) (v : Fin d → I → K), LinearIndependent K v →
      ∃ idx : Fin d → I, (Matrix.of fun r c : Fin d => v c (idx r)).det ≠ 0
  | 0, _, _ => ⟨Fin.elim0, by simp⟩
  | d + 1, v, hv => by
    have hv' : LinearIndependent K (fun c : Fin d => v c.castSucc) :=
      hv.comp Fin.castSucc (Fin.castSucc_injective d)
    obtain ⟨idx', hdet'⟩ := exists_eval_det_ne_zero d (fun c => v c.castSucc) hv'
    let M' : Matrix (Fin d) (Fin d) K := Matrix.of fun r c => v c.castSucc (idx' r)
    have hunit : IsUnit M'.det := isUnit_iff_ne_zero.mpr hdet'
    let α : Fin d → K := M'⁻¹.mulVec (fun r => v (Fin.last d) (idx' r))
    have hM'α : M'.mulVec α = fun r => v (Fin.last d) (idx' r) := by
      simp only [α, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M' hunit, Matrix.one_mulVec]
    let w : I → K := v (Fin.last d) - ∑ c : Fin d, α c • v c.castSucc
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hlin : v (Fin.last d) = ∑ c : Fin d, α c • v c.castSucc := sub_eq_zero.mp hw0
      let g : Fin (d + 1) → K := Fin.snoc (fun c => -α c) 1
      have hcomb : ∑ i ∈ (Finset.univ : Finset (Fin (d + 1))), g i • v i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [g, Fin.snoc_castSucc, Fin.snoc_last, one_smul, neg_smul,
          Finset.sum_neg_distrib, hlin, neg_add_cancel]
      have hlast : g (Fin.last d) = 0 :=
        linearIndependent_iff'.mp hv Finset.univ g hcomb (Fin.last d) (Finset.mem_univ _)
      simp only [g, Fin.snoc_last] at hlast
      exact one_ne_zero hlast
    have hex : ∃ i₀ : I, w i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hw_ne (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    let idx : Fin (d + 1) → I := Fin.snoc idx' i₀
    refine ⟨idx, ?_⟩
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) K := Matrix.of fun r c => v c (idx r)
    let U : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
      Matrix.of fun r c =>
        if r = c then 1
        else if c = Fin.last d then
          Fin.lastCases 0 (fun r' => -α r') r
        else 0
    have hU_upper : U.BlockTriangular id := by
      intro r c hrc
      change r > c at hrc
      have hne : r ≠ c := ne_of_gt hrc
      have hc_ne : c ≠ Fin.last d := by
        intro hc
        rw [hc] at hrc
        exact not_lt_of_ge (Fin.le_last r) hrc
      simp [U, hne, hc_ne]
    have hU_det : U.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hU_upper]
      exact Finset.prod_eq_one fun r _ => by simp [U]
    let MU : Matrix (Fin (d + 1)) (Fin (d + 1)) K := M * U
    have hMU_cast : ∀ (r c : Fin d), MU r.castSucc c.castSucc = M' r c := by
      intro r c
      change (M * U) r.castSucc c.castSucc = M' r c
      rw [Matrix.mul_apply, Finset.sum_eq_single c.castSucc]
      · simp [M, U, M', idx]
      · intro k _ hkc
        have hc_ne : c.castSucc ≠ Fin.last d := Fin.castSucc_ne_last c
        simp [U, hkc, hc_ne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hMU_last_cast : ∀ r : Fin d, MU r.castSucc (Fin.last d) = 0 := by
      intro r
      change (M * U) r.castSucc (Fin.last d) = 0
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hsum : (∑ k : Fin d, M r.castSucc k.castSucc * U k.castSucc (Fin.last d)) =
          -(M'.mulVec α r) := by
        rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hne : k.castSucc ≠ Fin.last d := Fin.castSucc_ne_last k
        simp only [M, M', U, Matrix.of_apply, idx, Fin.snoc_castSucc, hne, ↓reduceIte,
          Fin.lastCases_castSucc]
        ring
      have hlast : M r.castSucc (Fin.last d) * U (Fin.last d) (Fin.last d) =
          v (Fin.last d) (idx' r) := by
        simp [M, U, idx]
      rw [hsum, hlast, hM'α]
      ring
    have hMU_last_last : MU (Fin.last d) (Fin.last d) = w i₀ := by
      change (M * U) (Fin.last d) (Fin.last d) = w i₀
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hsum : (∑ k : Fin d, M (Fin.last d) k.castSucc * U k.castSucc (Fin.last d)) =
          -∑ k : Fin d, α k * v k.castSucc i₀ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hne : k.castSucc ≠ Fin.last d := Fin.castSucc_ne_last k
        simp only [M, U, Matrix.of_apply, idx, Fin.snoc_last, hne, ↓reduceIte,
          Fin.lastCases_castSucc]
        ring
      have hlast : M (Fin.last d) (Fin.last d) * U (Fin.last d) (Fin.last d) =
          v (Fin.last d) i₀ := by
        simp [M, U, idx]
      rw [hsum, hlast]
      simp only [w, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hMU_det : MU.det = M'.det * w i₀ := by
      rw [Matrix.det_succ_column MU (Fin.last d)]
      rw [Finset.sum_eq_single (Fin.last d)]
      · simp only [Fin.val_last, hMU_last_last]
        have hsign : (-1 : K) ^ (d + d) = 1 := by
          rw [← two_mul, pow_mul, neg_one_sq, one_pow]
        have hsub : MU.submatrix (Fin.last d).succAbove (Fin.last d).succAbove = M' := by
          ext r c
          simp only [Matrix.submatrix_apply, Fin.succAbove_last]
          exact hMU_cast r c
        rw [hsign, hsub]
        ring
      · intro r _ hr
        obtain ⟨r', rfl⟩ := Fin.exists_castSucc_eq.mpr hr
        rw [hMU_last_cast r', mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdet_eq : M.det = MU.det := by
      simp only [MU, Matrix.det_mul, hU_det, mul_one]
    rw [hdet_eq, hMU_det]
    exact mul_ne_zero hdet' hi₀

theorem exists_nuclear_proj {I : Type*} {w : I → PosReal}
    (E : Submodule ℂ_[p] (WeightedC0 p I w)) [FiniteDimensional ℂ_[p] E] :
    ∃ (P : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w)
      (ι : WeightedC0 p (Fin (Module.finrank ℂ_[p] E)) (fun _ => PosReal.one) →L[ℂ_[p]]
        WeightedC0 p I w)
      (π : WeightedC0 p I w →L[ℂ_[p]]
        WeightedC0 p (Fin (Module.finrank ℂ_[p] E)) (fun _ => PosReal.one)),
      IsNuclear P ∧ P.comp P = P ∧ ι.comp π = P ∧
        π.comp ι = ContinuousLinearMap.id ℂ_[p]
          (WeightedC0 p (Fin (Module.finrank ℂ_[p] E)) (fun _ => PosReal.one)) ∧
        (∀ x, P x ∈ E) ∧ (∀ x ∈ E, P x = x) := by
  let d := Module.finrank ℂ_[p] E
  let b : Module.Basis (Fin d) ℂ_[p] E := Module.finBasis ℂ_[p] E
  have hv_lin :
      LinearIndependent ℂ_[p] (fun c : Fin d => fun i : I => (b c : WeightedC0 p I w) i) := by
    rw [linearIndependent_iff']
    intro s g hg c hc
    have hvec : ∑ k ∈ s, g k • b k = 0 := by
      apply Subtype.ext
      apply WeightedC0.ext
      intro i
      have h1 := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero, WeightedC0.zero_apply]
      have hsum := map_sum (WeightedC0.coordCLM (w := w) i)
        (fun k => ((g k • b k : E) : WeightedC0 p I w)) s
      simpa only [WeightedC0.coordCLM_apply, SetLike.val_smul, WeightedC0.smul_apply] using
        hsum.trans h1
    exact linearIndependent_iff'.mp b.linearIndependent s g hvec c hc
  obtain ⟨idx, hdet⟩ := exists_eval_det_ne_zero d _ hv_lin
  let M : Matrix (Fin d) (Fin d) ℂ_[p] := Matrix.of fun r c => (b c : WeightedC0 p I w) (idx r)
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let Cι : ℝ := ∑ c : Fin d, ‖(b c : WeightedC0 p I w)‖
  let ι : WeightedC0 p (Fin d) (fun _ => PosReal.one) →L[ℂ_[p]] WeightedC0 p I w :=
    WeightedC0.mkCLM (fun c => (b c : WeightedC0 p I w)) Cι
      (Finset.sum_nonneg fun c _ => norm_nonneg _)
      (fun c => by
        change ‖(b c : WeightedC0 p I w)‖ ≤ Cι * 1; rw [mul_one]
        exact Finset.single_le_sum (f := fun k => ‖(b k : WeightedC0 p I w)‖)
          (fun k _ => norm_nonneg _) (Finset.mem_univ c))
  have hι_apply : ∀ a : WeightedC0 p (Fin d) (fun _ => PosReal.one),
      ι a = ∑ c : Fin d, a c • (b c : WeightedC0 p I w) := by
    intro a
    change (∑' c : Fin d, a c • (b c : WeightedC0 p I w)) = _
    exact tsum_fintype _
  let Cπ : ℝ := ∑ c : Fin d, ∑ r : Fin d, ‖M⁻¹ c r‖ * (w (idx r)).1⁻¹
  have hCπ_nn : 0 ≤ Cπ :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun r _ =>
      mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (w (idx r)).2.le)
  let πLin : WeightedC0 p I w →ₗ[ℂ_[p]] WeightedC0 p (Fin d) (fun _ => PosReal.one) :=
    { toFun := fun x =>
        ⟨fun c => ∑ r : Fin d, M⁻¹ c r * x (idx r), by
          rw [Filter.cofinite_eq_bot_iff.mpr inferInstance]
          exact tendsto_bot⟩
      map_add' := fun x y => by
        apply WeightedC0.ext
        intro c
        change (∑ r : Fin d, M⁻¹ c r * (x (idx r) + y (idx r))) =
          (∑ r : Fin d, M⁻¹ c r * x (idx r)) + ∑ r : Fin d, M⁻¹ c r * y (idx r)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      map_smul' := fun a x => by
        apply WeightedC0.ext
        intro c
        change (∑ r : Fin d, M⁻¹ c r * (a * x (idx r))) =
          a * ∑ r : Fin d, M⁻¹ c r * x (idx r)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring }
  let π : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p (Fin d) (fun _ => PosReal.one) :=
    πLin.mkContinuous Cπ fun x => by
      refine (WeightedC0.norm_le_iff (mul_nonneg hCπ_nn (norm_nonneg x))).mpr fun c => ?_
      change ‖∑ r : Fin d, M⁻¹ c r * x (idx r)‖ * 1 ≤ Cπ * ‖x‖; rw [mul_one]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg hCπ_nn (norm_nonneg x)) fun r _ => ?_
      rw [norm_mul]
      have hx : ‖x (idx r)‖ ≤ (w (idx r)).1⁻¹ * ‖x‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ (w (idx r)).2]
        exact WeightedC0.term_le_norm x (idx r)
      have hterm : ‖M⁻¹ c r‖ * (w (idx r)).1⁻¹ ≤ Cπ :=
        le_trans
          (Finset.single_le_sum (fun k _ => mul_nonneg (norm_nonneg _)
            (inv_nonneg.mpr (w (idx k)).2.le)) (Finset.mem_univ r))
          (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j _ =>
            mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (w (idx j)).2.le)) (Finset.mem_univ c))
      calc
        ‖M⁻¹ c r‖ * ‖x (idx r)‖ ≤ ‖M⁻¹ c r‖ * ((w (idx r)).1⁻¹ * ‖x‖) :=
          mul_le_mul_of_nonneg_left hx (norm_nonneg _)
        _ = (‖M⁻¹ c r‖ * (w (idx r)).1⁻¹) * ‖x‖ := by ring
        _ ≤ Cπ * ‖x‖ := mul_le_mul_of_nonneg_right hterm (norm_nonneg x)
  have hπι : π.comp ι = ContinuousLinearMap.id ℂ_[p]
      (WeightedC0 p (Fin d) (fun _ => PosReal.one)) := by
    apply ContinuousLinearMap.ext
    intro a
    apply WeightedC0.ext
    intro c
    change (∑ r : Fin d, M⁻¹ c r * (ι a) (idx r)) = a c
    rw [hι_apply]
    have hcoord : ∀ r : Fin d, (∑ k : Fin d, a k • (b k : WeightedC0 p I w)) (idx r) =
        ∑ k : Fin d, a k * M r k := fun r => by
      have h := map_sum (WeightedC0.coordCLM (w := w) (idx r))
        (fun k : Fin d => a k • (b k : WeightedC0 p I w)) Finset.univ
      simpa only [WeightedC0.coordCLM_apply, WeightedC0.smul_apply, M, Matrix.of_apply] using h
    have hsum : ∀ r : Fin d, (∑ k : Fin d, a k • (b k : WeightedC0 p I w)) (idx r) =
        ∑ k : Fin d, M r k * a k := fun r => by
      rw [hcoord r]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    simp_rw [hsum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin d, (∑ r : Fin d, M⁻¹ c r * (M r k * a k)) =
        (if c = k then (1 : ℂ_[p]) else 0) * a k := by
      intro k
      have hmul : (∑ r : Fin d, M⁻¹ c r * M r k) = if c = k then 1 else 0 := by
        have h := congrFun (congrFun (Matrix.nonsing_inv_mul M hunit) c) k
        simpa only [Matrix.mul_apply, Matrix.one_apply] using h
      rw [← hmul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring
    simp only [hinner, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  let P : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := ι.comp π
  have hP_nuc : IsNuclear P := (IsNuclear.of_finite π).comp_left ι
  have hP_idem : P.comp P = P := by
    calc
      P.comp P = ι.comp ((π.comp ι).comp π) := rfl
      _ = ι.comp ((ContinuousLinearMap.id ℂ_[p]
            (WeightedC0 p (Fin d) (fun _ => PosReal.one))).comp π) := by rw [hπι]
      _ = P := rfl
  have hP_mem : ∀ x, P x ∈ E := by
    intro x
    change ι (π x) ∈ E
    rw [hι_apply]
    exact Submodule.sum_mem E fun c _ => Submodule.smul_mem E _ (b c).2
  have hP_fix : ∀ x ∈ E, P x = x := by
    intro x hx
    let xe : E := ⟨x, hx⟩
    let a : WeightedC0 p (Fin d) (fun _ => PosReal.one) :=
      ⟨fun c => b.repr xe c, by
        rw [Filter.cofinite_eq_bot_iff.mpr inferInstance]
        exact tendsto_bot⟩
    have hιa : ι a = x := by
      rw [hι_apply]
      have hsum := b.sum_repr xe
      have hval := congrArg Subtype.val hsum
      change ∑ c : Fin d, b.repr xe c • (b c : WeightedC0 p I w) = x
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hval
    calc
      P x = ι (π (ι a)) := by rw [hιa]; rfl
      _ = ι ((π.comp ι) a) := rfl
      _ = ι a := by rw [hπι]; rfl
      _ = x := hιa
  exact ⟨P, ι, π, hP_nuc, hP_idem, rfl, hπι, hP_mem, hP_fix⟩

end FiniteRankProjection

section BlockFactorization

private lemma block_upper_pow_split {A : Type*} [Ring A] {P Q u : A}
    (hPP : P * P = P) (hQQ : Q * Q = Q) (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (hsplit : u = P * (u * P) + P * (u * Q) + Q * (u * Q)) :
    ∀ k : ℕ, 1 ≤ k → ∃ R : A,
      u ^ k = (P * (u * P)) ^ k + R + (Q * (u * Q)) ^ k ∧ P * R = R ∧ R * Q = R := by
  let u₁ : A := P * (u * P)
  let u₁₂ : A := P * (u * Q)
  let u₂ : A := Q * (u * Q)
  have hPu1 : P * u₁ = u₁ := by simp only [u₁, ← mul_assoc, hPP]
  have hPu12 : P * u₁₂ = u₁₂ := by simp only [u₁₂, ← mul_assoc, hPP]
  have hQu2 : Q * u₂ = u₂ := by simp only [u₂, ← mul_assoc, hQQ]
  have hu2Q : u₂ * Q = u₂ := by simp only [u₂, mul_assoc, hQQ]
  have hPu1_pow : ∀ n : ℕ, 1 ≤ n → P * u₁ ^ n = u₁ ^ n := by
    intro n hn
    cases n with
    | zero => omega
    | succ m => rw [pow_succ', ← mul_assoc, hPu1]
  have hQu2_pow : ∀ n : ℕ, 1 ≤ n → Q * u₂ ^ n = u₂ ^ n := by
    intro n hn
    cases n with
    | zero => omega
    | succ m => rw [pow_succ', ← mul_assoc, hQu2]
  have hu2_powQ : ∀ n : ℕ, 1 ≤ n → u₂ ^ n * Q = u₂ ^ n := by
    intro n hn
    cases n with
    | zero => omega
    | succ m => rw [pow_succ, mul_assoc, hu2Q]
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨u₁₂, by simpa only [zero_add, pow_one] using hsplit, hPu12, ?_⟩
      simp only [u₁₂, mul_assoc, hQQ]
    | succ m =>
      obtain ⟨R, hR_eq, hPR, hRQ⟩ := ih (Nat.succ_le_succ (Nat.zero_le m))
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have ha : u₁ * u₂ ^ (m + 1) = 0 := by
        rw [← hQu2_pow (m + 1) hm1]
        calc
          P * (u * P) * (Q * u₂ ^ (m + 1)) = P * u * (P * Q) * u₂ ^ (m + 1) := by
            simp only [mul_assoc]
          _ = 0 := by rw [hPQ, mul_zero, zero_mul]
      have hb : u₁₂ * u₁ ^ (m + 1) = 0 := by
        rw [← hPu1_pow (m + 1) hm1]
        calc
          P * (u * Q) * (P * u₁ ^ (m + 1)) = P * u * (Q * P) * u₁ ^ (m + 1) := by
            simp only [mul_assoc]
          _ = 0 := by rw [hQP, mul_zero, zero_mul]
      have hc : u₁₂ * R = 0 := by
        rw [← hPR]
        calc
          P * (u * Q) * (P * R) = P * u * (Q * P) * R := by simp only [mul_assoc]
          _ = 0 := by rw [hQP, mul_zero, zero_mul]
      have hd : u₂ * u₁ ^ (m + 1) = 0 := by
        rw [← hPu1_pow (m + 1) hm1]
        calc
          Q * (u * Q) * (P * u₁ ^ (m + 1)) = Q * u * (Q * P) * u₁ ^ (m + 1) := by
            simp only [mul_assoc]
          _ = 0 := by rw [hQP, mul_zero, zero_mul]
      have he : u₂ * R = 0 := by
        rw [← hPR]
        calc
          Q * (u * Q) * (P * R) = Q * u * (Q * P) * R := by simp only [mul_assoc]
          _ = 0 := by rw [hQP, mul_zero, zero_mul]
      refine ⟨u₁ * R + u₁₂ * u₂ ^ (m + 1), ?_, ?_, ?_⟩
      · calc
          u ^ (m + 2) = u * u ^ (m + 1) := pow_succ' u (m + 1)
          _ = (u₁ + u₁₂ + u₂) * (u₁ ^ (m + 1) + R + u₂ ^ (m + 1)) := by
            rw [hR_eq]
            conv_lhs => arg 1; rw [hsplit]
          _ = u₁ * u₁ ^ (m + 1) + (u₁ * R + u₁₂ * u₂ ^ (m + 1)) + u₂ * u₂ ^ (m + 1) := by
            rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
              ha, hb, hc, hd, he]
            abel
          _ = u₁ ^ (m + 2) + (u₁ * R + u₁₂ * u₂ ^ (m + 1)) + u₂ ^ (m + 2) := by
            rw [← pow_succ' u₁ (m + 1), ← pow_succ' u₂ (m + 1)]
      · rw [mul_add, ← mul_assoc, hPu1, ← mul_assoc, hPu12]
      · rw [add_mul, mul_assoc u₁ R Q, hRQ, mul_assoc u₁₂ (u₂ ^ (m + 1)) Q, hu2_powQ (m + 1) hm1]

private lemma add_pow_of_orth {A : Type*} [Ring A] {a b : A}
    (hab : a * b = 0) (hba : b * a = 0) :
    ∀ k : ℕ, 1 ≤ k → (a + b) ^ k = a ^ k + b ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [pow_succ', ih (Nat.succ_le_succ (Nat.zero_le m)), add_mul, mul_add, mul_add]
      have ha : a * b ^ (m + 1) = 0 := by rw [pow_succ', ← mul_assoc, hab, zero_mul]
      have hb : b * a ^ (m + 1) = 0 := by rw [pow_succ', ← mul_assoc, hba, zero_mul]
      rw [ha, hb, add_zero, zero_add, ← pow_succ', ← pow_succ']

lemma det_one_sub_X_smul_of_nilpotent {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ_[p])
    {z : ℂ_[p]} (hz : z ≠ 0) {r : ℕ} (hnilp : (1 - z • A) ^ r = 0) :
    ((1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ_[p])) -
      (PowerSeries.X : PowerSeries ℂ_[p]) • A.map PowerSeries.C).det =
      oneSubInvX z ^ d := by
  let N : Matrix (Fin d) (Fin d) ℂ_[p] := 1 - z • A
  have hA : A = z⁻¹ • (1 - N) := by
    simp only [N, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have htr_pow : ∀ k : ℕ, 1 ≤ k → Matrix.trace (A ^ k) = (d : ℂ_[p]) * z⁻¹ ^ k := by
    intro k _
    rw [hA, smul_pow, Matrix.trace_smul, smul_eq_mul]
    have hcomm : Commute (-N) (1 : Matrix (Fin d) (Fin d) ℂ_[p]) := Commute.one_right (-N)
    have htr_one_sub : Matrix.trace ((1 - N) ^ k) = (d : ℂ_[p]) := by
      have h1N : (1 : Matrix (Fin d) (Fin d) ℂ_[p]) - N = -N + 1 := by abel
      rw [h1N, hcomm.add_pow, Matrix.trace_sum, Finset.sum_eq_single 0]
      · simp [Matrix.trace_one]
      · intro j _ hj0
        have hjpos : 1 ≤ j := Nat.pos_of_ne_zero hj0
        have hNj : IsNilpotent ((-N) ^ j) := by
          refine ⟨r, ?_⟩
          rw [← pow_mul, mul_comm, pow_mul]
          have hneg : (-N) ^ r = (-1 : ℂ_[p]) ^ r • N ^ r := by
            rw [← neg_one_smul ℂ_[p] N, smul_pow]
          rw [hneg, hnilp, smul_zero, zero_pow (Nat.ne_of_gt hjpos)]
        rw [one_pow, mul_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ_[p], Matrix.trace_smul,
          (Matrix.isNilpotent_trace_of_isNilpotent hNj).eq_zero, smul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h
    rw [htr_one_sub, mul_comm]
  let S : PowerSeries ℂ_[p] :=
    PowerSeries.mk fun k => if k = 0 then 0 else (d : ℂ_[p]) * z⁻¹ ^ k
  have hS_eq : (PowerSeries.mk fun k => if k = 0 then 0 else Matrix.trace (A ^ k)) = S := by
    ext k
    simp only [S, PowerSeries.coeff_mk]
    split_ifs with hk
    · rfl
    · exact htr_pow k (Nat.pos_of_ne_zero hk)
  have hode1 : PowerSeries.X * PowerSeries.derivative
      ((1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ_[p])) -
        (PowerSeries.X : PowerSeries ℂ_[p]) • A.map PowerSeries.C).det =
      -S * ((1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ_[p])) -
        (PowerSeries.X : PowerSeries ℂ_[p]) • A.map PowerSeries.C).det := by
    rw [← hS_eq]
    exact X_mul_derivative_det_one_sub_X_smul A
  have hode2 : PowerSeries.X * PowerSeries.derivative (oneSubInvX z ^ d) =
      -S * oneSubInvX z ^ d := by
    have hderiv_lin : PowerSeries.derivative (oneSubInvX z) = -PowerSeries.C z⁻¹ :=
      derivative_oneSubInvX z
    have hderiv_pow : PowerSeries.derivative (oneSubInvX z ^ d) =
        (d : PowerSeries ℂ_[p]) * oneSubInvX z ^ (d - 1) *
          PowerSeries.derivative (oneSubInvX z) := by
      cases d with
      | zero => simp
      | succ d' =>
        rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
        ring
    have hgeo : oneSubInvX z * S = PowerSeries.C ((d : ℂ_[p]) * z⁻¹) * PowerSeries.X := by
      ext n
      cases n with
      | zero =>
        rw [coeff_oneSubInvX_mul_zero, PowerSeries.coeff_mk, ite_eq_left rfl]
        simp [PowerSeries.coeff_zero_eq_constantCoeff]
      | succ m =>
        rw [coeff_oneSubInvX_mul_succ, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        cases m with
        | zero =>
          simp [S, PowerSeries.coeff_mk]
        | succ k =>
          simp only [S, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte, pow_succ']
          simp
          ring
    cases d with
    | zero =>
      simp only [pow_zero, PowerSeries.derivative_one, mul_zero]
      have hS0 : S = 0 := by
        ext k; simp [S, PowerSeries.coeff_mk]
      rw [hS0, neg_zero, zero_mul]
    | succ d' =>
      rw [hderiv_pow, hderiv_lin, Nat.add_sub_cancel]
      have hcast : ((d' + 1 : ℕ) : PowerSeries ℂ_[p]) * (-PowerSeries.C z⁻¹) =
          -PowerSeries.C (((d' + 1 : ℕ) : ℂ_[p]) * z⁻¹) := by
        rw [map_mul, map_natCast]; ring
      calc
        PowerSeries.X * (((d' + 1 : ℕ) : PowerSeries ℂ_[p]) * oneSubInvX z ^ d' *
            (-PowerSeries.C z⁻¹))
            = -(PowerSeries.C (((d' + 1 : ℕ) : ℂ_[p]) * z⁻¹) * PowerSeries.X) *
                oneSubInvX z ^ d' := by
              rw [mul_right_comm ((d' + 1 : ℕ) : PowerSeries ℂ_[p]), hcast]; ring
        _ = -(oneSubInvX z * S) * oneSubInvX z ^ d' := by rw [← hgeo]
        _ = -S * oneSubInvX z ^ (d' + 1) := by rw [pow_succ']; ring
  have hc1 : PowerSeries.constantCoeff
      ((1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ_[p])) -
        (PowerSeries.X : PowerSeries ℂ_[p]) • A.map PowerSeries.C).det = 1 := by
    rw [RingHom.map_det (PowerSeries.constantCoeff (R := ℂ_[p]))]
    have hm : PowerSeries.constantCoeff.mapMatrix
        ((1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ_[p])) -
          (PowerSeries.X : PowerSeries ℂ_[p]) • A.map PowerSeries.C) = 1 := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, PowerSeries.constantCoeff_X, zero_mul,
        sub_zero]
      split_ifs <;> simp
    rw [hm, Matrix.det_one]
  have hc2 : PowerSeries.constantCoeff (oneSubInvX z ^ d) = 1 := by
    rw [map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_oneSubInvX_zero, one_pow]
  exact fredholm_eq_of_X_mul_derivative_eq hc1 hc2 hode1 hode2

private lemma fredholmDet_proj_conj_eq {I : Type*} [DecidableEq I] {w : I → PosReal} {d : ℕ}
    {u P : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w}
    {ι : WeightedC0 p (Fin d) (fun _ => PosReal.one) →L[ℂ_[p]] WeightedC0 p I w}
    {π : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p (Fin d) (fun _ => PosReal.one)}
    (E : Submodule ℂ_[p] (WeightedC0 p I w))
    (hιπ : ι.comp π = P)
    (hπι : π.comp ι = ContinuousLinearMap.id ℂ_[p]
      (WeightedC0 p (Fin d) (fun _ => PosReal.one)))
    (hP_mem : ∀ x, P x ∈ E) (hP_fix : ∀ x ∈ E, P x = x)
    (hinv : ∀ x ∈ E, u x ∈ E) {z : ℂ_[p]} (hz : z ≠ 0) {r : ℕ}
    (hnilp : ∀ x ∈ E,
      ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r) x = 0) :
    fredholmDet (P.comp (u.comp P)) = oneSubInvX z ^ d := by
  let v : WeightedC0 p (Fin d) (fun _ => PosReal.one) →L[ℂ_[p]]
      WeightedC0 p (Fin d) (fun _ => PosReal.one) := π.comp (u.comp ι)
  have hu₁_conj : P.comp (u.comp P) = ι.comp (v.comp π) := by
    calc
      P.comp (u.comp P) = (ι.comp π).comp (u.comp (ι.comp π)) := by rw [hιπ]
      _ = ι.comp ((π.comp (u.comp ι)).comp π) := rfl
  have hdet_u₁_v : fredholmDet (P.comp (u.comp P)) = fredholmDet v := by
    rw [hu₁_conj]
    have hvπ_nuc : IsNuclear (v.comp π) := IsNuclear.of_finite (v.comp π)
    calc
      fredholmDet (ι.comp (v.comp π)) = fredholmDet ((v.comp π).comp ι) :=
        (fredholmDet_comp_comm hvπ_nuc ι).symm
      _ = fredholmDet (v.comp (π.comp ι)) := rfl
      _ = fredholmDet v := by rw [hπι, ContinuousLinearMap.comp_id]
  have hv_trunc : (truncProj (Finset.univ : Finset (Fin d))).comp v = v := by
    apply ContinuousLinearMap.ext
    intro a
    apply WeightedC0.ext
    intro c
    change (truncProj Finset.univ (v a)) c = (v a) c
    rw [truncProj_apply, ite_eq_left (Finset.mem_univ c)]
  let A : Matrix (Fin d) (Fin d) ℂ_[p] := fun i j => matrixEntry v i j
  have hdet_v_A : fredholmDet v =
      ((1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ_[p])) -
        (PowerSeries.X : PowerSeries ℂ_[p]) • A.map PowerSeries.C).det := by
    rw [← hv_trunc, fredholmDet_truncProj_comp Finset.univ v]
    let e : (Finset.univ : Finset (Fin d)) ≃ Fin d := Equiv.subtypeUnivEquiv Finset.mem_univ
    have hsub : ((1 : Matrix (Finset.univ : Finset (Fin d)) (Finset.univ : Finset (Fin d))
          (PowerSeries ℂ_[p])) -
        (PowerSeries.X : PowerSeries ℂ_[p]) •
          (principalMatrix v Finset.univ).map PowerSeries.C) =
        ((1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ_[p])) -
          (PowerSeries.X : PowerSeries ℂ_[p]) • A.map PowerSeries.C).submatrix e e := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.one_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        Matrix.map_apply, Matrix.map_apply, principalMatrix_apply]
      simp only [A, e, Equiv.subtypeUnivEquiv_apply, Subtype.ext_iff]
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hι_mem : ∀ a, ι a ∈ E := fun a => by
    have : ι a = P (ι a) := by
      rw [← hιπ]
      change ι a = ι ((π.comp ι) a)
      rw [hπι]; rfl
    rw [this]
    exact hP_mem (ι a)
  let idW := ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w)
  let idV := ContinuousLinearMap.id ℂ_[p] (WeightedC0 p (Fin d) (fun _ => PosReal.one))
  have hι_inter : ∀ m : ℕ, ∀ a,
      ι (((idV - z • v) ^ m) a) = ((idW - z • u) ^ m) (ι a) := by
    intro m
    induction m with
    | zero => intro a; rfl
    | succ m ih =>
      intro a
      rw [pow_succ', pow_succ']
      change ι ((idV - z • v) (((idV - z • v) ^ m) a)) = _
      rw [sub_apply, ContinuousLinearMap.id_apply, smul_apply, map_sub, map_smul, ih]
      have hιv : ∀ y, ι (v y) = P (u (ι y)) := fun y => by
        rw [← hιπ]; rfl
      rw [hιv, ih]
      have hmem : ((idW - z • u) ^ m) (ι a) ∈ E := by
        clear ih
        induction m with
        | zero => exact hι_mem a
        | succ k ihk =>
          rw [pow_succ']
          change (idW - z • u) (((idW - z • u) ^ k) (ι a)) ∈ E
          exact Submodule.sub_mem E ihk (Submodule.smul_mem E z (hinv _ ihk))
      rw [hP_fix _ (hinv _ hmem)]
      rfl
  have hv_nilp : (idV - z • v) ^ r = 0 := by
    apply ContinuousLinearMap.ext
    intro a
    have h1 := hnilp (ι a) (hι_mem a)
    rw [← hι_inter r a] at h1
    have h2 := congrArg π h1
    rw [map_zero] at h2
    have h3 : (π.comp ι) (((idV - z • v) ^ r) a) = 0 := h2
    rw [hπι, ContinuousLinearMap.id_apply] at h3
    rw [h3]; rfl
  have hA_nilp : (1 - z • A) ^ r = 0 := by
    have hmat_pow : ∀ k : ℕ, ∀ i j : Fin d,
        (((1 - z • A) ^ k) i j) = matrixEntry ((idV - z • v) ^ k) i j := by
      intro k
      induction k with
      | zero =>
        intro i j
        rw [pow_zero, pow_zero, Matrix.one_apply, matrixEntry_def]
        change (if i = j then (1 : ℂ_[p]) else 0) =
          (WeightedC0.single (w := fun _ => PosReal.one) j 1) i
        rw [WeightedC0.single_apply, eq_comm]
      | succ k ih =>
        intro i j
        rw [pow_succ', pow_succ', Matrix.mul_apply]
        change _ = matrixEntry ((idV - z • v).comp ((idV - z • v) ^ k)) i j
        rw [matrixEntry_comp, tsum_fintype]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [ih t j]
        congr 1
        rw [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
        simp only [A, matrixEntry_def, sub_apply, idV, ContinuousLinearMap.id_apply, smul_apply,
          WeightedC0.sub_apply, WeightedC0.smul_apply, WeightedC0.single_apply]
    ext i j
    rw [hmat_pow r i j, hv_nilp, matrixEntry_def]
    simp
  rw [hdet_u₁_v, hdet_v_A, det_one_sub_X_smul_of_nilpotent A hz hA_nilp]

private lemma fredholmDet_block_split {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u P : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w}
    (hu : IsNuclear u) (hP_nuc : IsNuclear P) (hP_idem : P.comp P = P)
    (hPuP : ∀ x, P (u (P x)) = u (P x)) :
    let Q := ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - P
    IsNuclear (Q.comp (u.comp Q)) ∧
      fredholmDet u = fredholmDet (P.comp (u.comp P)) * fredholmDet (Q.comp (u.comp Q)) := by
  let Q : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w :=
    ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - P
  have hPQ : P.comp Q = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [Q, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, zero_apply, map_sub]
    have hPP := congrArg (fun T => T x) hP_idem
    simp only [ContinuousLinearMap.comp_apply] at hPP
    rw [hPP, sub_self]
  have hQP : Q.comp P = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [Q, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, zero_apply]
    have hPP := congrArg (fun T => T x) hP_idem
    simp only [ContinuousLinearMap.comp_apply] at hPP
    rw [hPP, sub_self]
  have hQQ : Q.comp Q = Q := by
    apply ContinuousLinearMap.ext
    intro x
    have h1 := congrArg (fun T => T x) hQP
    simp only [Q, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, zero_apply] at h1 ⊢
    rw [map_sub, h1, sub_zero]
  let u₁ : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := P.comp (u.comp P)
  let u₂ : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := Q.comp (u.comp Q)
  let u₁₂ : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := P.comp (u.comp Q)
  have hu_split : u = u₁ + u₁₂ + u₂ := by
    apply ContinuousLinearMap.ext
    intro x
    have hx : x = P x + Q x := by
      change x = P x + (x - P x)
      abel
    have hux : u x = u (P x) + u (Q x) := by conv_lhs => rw [hx]; rw [map_add]
    have hPux : u (P x) = P (u (P x)) := (hPuP x).symm
    have hQux : u (Q x) = P (u (Q x)) + Q (u (Q x)) := by
      change u (Q x) = P (u (Q x)) + (u (Q x) - P (u (Q x)))
      abel
    have hval : u x = (u₁ + u₁₂ + u₂) x := by
      change u x = P (u (P x)) + P (u (Q x)) + Q (u (Q x))
      conv_lhs => rw [hux, hPux, hQux]
      abel
    exact hval
  have hu₁_nuc : IsNuclear u₁ := (hu.comp_left P).comp_right P
  have hu₂_nuc : IsNuclear u₂ := (hu.comp_left Q).comp_right Q
  have h12_orth : u₁.comp u₂ = 0 := by
    calc
      u₁.comp u₂ = P.comp (u.comp ((P.comp Q).comp (u.comp Q))) := rfl
      _ = 0 := by rw [hPQ, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
            ContinuousLinearMap.comp_zero]
  have h21_orth : u₂.comp u₁ = 0 := by
    calc
      u₂.comp u₁ = Q.comp (u.comp ((Q.comp P).comp (u.comp P))) := rfl
      _ = 0 := by rw [hQP, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
            ContinuousLinearMap.comp_zero]
  have hpow_split : ∀ k : ℕ, 1 ≤ k →
      ∃ R : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w,
        u ^ k = u₁ ^ k + R + u₂ ^ k ∧ P.comp R = R ∧ R.comp Q = R :=
    block_upper_pow_split (A := WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w)
      hP_idem hQQ hPQ hQP hu_split
  have htr_eq : ∀ k : ℕ, 1 ≤ k →
      nuclearTrace (u ^ k) = nuclearTrace ((u₁ + u₂) ^ k) := by
    intro k hk
    obtain ⟨R, hR_eq, hPR, hRQ⟩ := hpow_split k hk
    have hR_nuc : IsNuclear R := by
      have : R = P.comp R := hPR.symm
      rw [this]
      exact hP_nuc.comp_right R
    have htrR : nuclearTrace R = 0 := by
      have hfac : R = P.comp (R.comp Q) := by rw [hRQ, hPR]
      rw [hfac, nuclearTrace_comp_comm hP_nuc (R.comp Q)]
      have hzero : (R.comp Q).comp P = 0 := by
        calc
          (R.comp Q).comp P = R.comp (Q.comp P) := rfl
          _ = 0 := by rw [hQP, ContinuousLinearMap.comp_zero]
      rw [hzero, nuclearTrace_zero]
    have hpow_sum : (u₁ + u₂) ^ k = u₁ ^ k + u₂ ^ k := add_pow_of_orth (A := WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) h12_orth h21_orth k hk

    rw [hR_eq, hpow_sum, nuclearTrace_add ((hu₁_nuc.pow hk).add hR_nuc) (hu₂_nuc.pow hk),
      nuclearTrace_add (hu₁_nuc.pow hk) hR_nuc, htrR, add_zero,
      nuclearTrace_add (hu₁_nuc.pow hk) (hu₂_nuc.pow hk)]
  refine ⟨hu₂_nuc, ?_⟩
  rw [fredholmDet_eq_of_trace_pow_eq hu (hu₁_nuc.add hu₂_nuc) htr_eq,
    fredholmDet_add_of_mul_zero hu₁_nuc hu₂_nuc h12_orth h21_orth]

theorem exists_fredholmDet_factor_of_invariant {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u)
    (E : Submodule ℂ_[p] (WeightedC0 p I w)) [FiniteDimensional ℂ_[p] E]
    (hinv : ∀ x ∈ E, u x ∈ E) {z : ℂ_[p]} (hz : z ≠ 0) {r : ℕ}
    (hnilp : ∀ x ∈ E,
      ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r) x = 0) :
    ∃ (P : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w),
      P.comp P = P ∧ (∀ x, P x ∈ E) ∧ (∀ x ∈ E, P x = x) ∧
      IsNuclear ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - P).comp
        (u.comp (ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - P))) ∧
      fredholmDet u = oneSubInvX z ^ (Module.finrank ℂ_[p] E) *
        fredholmDet ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - P).comp
          (u.comp (ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - P))) := by
  obtain ⟨P, ι, π, hP_nuc, hP_idem, hιπ, hπι, hP_mem, hP_fix⟩ := exists_nuclear_proj E
  have hPuP : ∀ x, P (u (P x)) = u (P x) := fun x => hP_fix _ (hinv _ (hP_mem x))
  obtain ⟨hu₂_nuc, hdet_split⟩ := fredholmDet_block_split hu hP_nuc hP_idem hPuP
  have hdet_u₁ : fredholmDet (P.comp (u.comp P)) = oneSubInvX z ^ (Module.finrank ℂ_[p] E) :=
    fredholmDet_proj_conj_eq E hιπ hπι hP_mem hP_fix hinv hz hnilp
  refine ⟨P, hP_idem, hP_mem, hP_fix, hu₂_nuc, ?_⟩
  rw [hdet_split, hdet_u₁]

end BlockFactorization

section RieszAndIntertwining

noncomputable def genEigenspace {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (z : ℂ_[p]) (r : ℕ) :
    Submodule ℂ_[p] (WeightedC0 p I w) :=
  LinearMap.ker (((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r).toLinearMap)

@[simp]
lemma mem_genEigenspace {I : Type*} {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} {z : ℂ_[p]} {r : ℕ}
    {x : WeightedC0 p I w} :
    x ∈ genEigenspace u z r ↔
      ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r) x = 0 :=
  Iff.rfl

@[simp]
lemma genEigenspace_zero {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (z : ℂ_[p]) :
    genEigenspace u z 0 = ⊥ := by
  ext x
  simp [mem_genEigenspace]

lemma genEigenspace_mono {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (z : ℂ_[p])
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    genEigenspace u z r₁ ≤ genEigenspace u z r₂ := by
  intro x hx
  rw [mem_genEigenspace] at hx ⊢
  have hsplit : (ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r₂ =
      ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ (r₂ - r₁)).comp
        ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r₁) := by
    let T : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w :=
      ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u
    change T ^ r₂ = T ^ (r₂ - r₁) * T ^ r₁
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [hsplit, ContinuousLinearMap.comp_apply, hx, map_zero]

lemma u_mem_genEigenspace {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (z : ℂ_[p]) (r : ℕ)
    {x : WeightedC0 p I w} (hx : x ∈ genEigenspace u z r) :
    u x ∈ genEigenspace u z r := by
  rw [mem_genEigenspace] at hx ⊢
  have hcomm : Commute (ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) u := by
    change (1 - z • u) * u = u * (1 - z • u)
    rw [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  have hcomm_pow := hcomm.pow_left r
  have happ := congrArg (fun T => T x) hcomm_pow
  change ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r) (u x) =
    u (((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r) x) at happ
  rw [happ, hx, map_zero]

lemma genEigenspace_stabilize {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (z : ℂ_[p]) {R : ℕ}
    (hstab : genEigenspace u z R = genEigenspace u z (R + 1)) :
    ∀ k : ℕ, R ≤ k → genEigenspace u z k = genEigenspace u z R := by
  intro k hk
  induction k with
  | zero =>
    have hR0 : R = 0 := by omega
    rw [hR0]
  | succ k ih =>
    by_cases hRk : R ≤ k
    · refine le_antisymm ?_ (genEigenspace_mono u z hk)
      intro x hx
      rw [mem_genEigenspace] at hx
      let T := ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u
      have hTx : T x ∈ genEigenspace u z k := by
        rw [mem_genEigenspace]
        change (T ^ k) (T x) = 0
        have : (T ^ k) (T x) = (T ^ (k + 1)) x := by rw [pow_succ]; rfl
        rw [this]; exact hx
      rw [ih hRk, mem_genEigenspace] at hTx
      have hxR1 : x ∈ genEigenspace u z (R + 1) := by
        rw [mem_genEigenspace]
        change (T ^ (R + 1)) x = 0
        have : (T ^ (R + 1)) x = (T ^ R) (T x) := by rw [pow_succ]; rfl
        rw [this]; exact hTx
      rwa [← hstab] at hxR1
    · have hEq : k + 1 = R := by omega
      rw [hEq]

lemma finrank_le_vanishingOrder_of_invariant {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u)
    {z : ℂ_[p]} (hz : z ≠ 0) {m : ℕ} {h : ℕ → ℂ_[p]}
    (_hh : IsPadicEntire p h) (hne : evalEntire h z ≠ 0)
    (hdet : fredholmDet u = oneSubInvX z ^ m * PowerSeries.mk h)
    (E : Submodule ℂ_[p] (WeightedC0 p I w)) [FiniteDimensional ℂ_[p] E]
    (hinv : ∀ x ∈ E, u x ∈ E) {r : ℕ} (hsub : E ≤ genEigenspace u z r) :
    Module.finrank ℂ_[p] E ≤ m := by
  obtain ⟨P, _, _, _, hu₂_nuc, hfac⟩ :=
    exists_fredholmDet_factor_of_invariant hu E hinv hz fun x hx => hsub hx
  by_contra hgt
  push Not at hgt
  let d := Module.finrank ℂ_[p] E
  let u₂ := (ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - P).comp
    (u.comp (ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - P))
  have heq : oneSubInvX z ^ m * PowerSeries.mk h =
      oneSubInvX z ^ d * fredholmDet u₂ :=
    hdet.symm.trans hfac
  have hpow : oneSubInvX z ^ d = oneSubInvX z ^ m * oneSubInvX z ^ (d - m) := by
    rw [← pow_add, Nat.add_sub_of_le hgt.le]
  rw [hpow, mul_assoc] at heq
  have hcancel := mul_left_cancel₀ (pow_ne_zero m (oneSubInvX_ne_zero z)) heq
  have hpos : ∃ k : ℕ, d - m = k + 1 := ⟨d - m - 1, by omega⟩
  obtain ⟨k, hk⟩ := hpos
  rw [hk] at hcancel
  have hmk : PowerSeries.mk (fun j => PowerSeries.coeff j (oneSubInvX z ^ (k + 1))) =
      oneSubInvX z ^ (k + 1) := by ext j; rw [PowerSeries.coeff_mk]
  have hmk2 : PowerSeries.mk (fredholmCoeff u₂) = fredholmDet u₂ := by
    ext j; rw [PowerSeries.coeff_mk, coeff_fredholmDet]
  have hh_eq : h = fun n => PowerSeries.coeff n
      (PowerSeries.mk (fun j => PowerSeries.coeff j (oneSubInvX z ^ (k + 1))) *
        PowerSeries.mk (fredholmCoeff u₂)) := by
    ext n
    rw [hmk, hmk2, ← hcancel, PowerSeries.coeff_mk]
  apply hne
  rw [hh_eq, evalEntire_mul (isPadicEntire_coeff_oneSubInvX_pow z (k + 1))
    hu₂_nuc.isPadicEntire_fredholmCoeff z, evalEntire_coeff_oneSubInvX_pow_succ hz k, zero_mul]

lemma finiteDimensional_genEigenspace_and_finrank_le {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u)
    {z : ℂ_[p]} (hz : z ≠ 0) {m : ℕ} {h : ℕ → ℂ_[p]}
    (hh : IsPadicEntire p h) (hne : evalEntire h z ≠ 0)
    (hdet : fredholmDet u = oneSubInvX z ^ m * PowerSeries.mk h) (r : ℕ) :
    FiniteDimensional ℂ_[p] (genEigenspace u z r) ∧
      Module.finrank ℂ_[p] (genEigenspace u z r) ≤ m := by
  classical
  have hbound_lin :
      ∀ (v : Fin (m + 1) → genEigenspace u z r), ¬ LinearIndependent ℂ_[p] v := by
    intro v hv
    let S : Finset (WeightedC0 p I w) :=
      (Finset.univ : Finset (Fin (m + 1))).biUnion fun a =>
        (Finset.range r).image fun j => (u ^ j) (v a).1
    let E : Submodule ℂ_[p] (WeightedC0 p I w) :=
      Submodule.span ℂ_[p] (S : Set (WeightedC0 p I w))
    have hE_fd : FiniteDimensional ℂ_[p] E :=
      FiniteDimensional.span_of_finite ℂ_[p] S.finite_toSet
    have hE_sub : E ≤ genEigenspace u z r := by
      rw [Submodule.span_le]
      intro x hx
      simp only [Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨a, j, hj, rfl⟩ := hx
      clear hE_fd hj
      induction j with
      | zero => rw [pow_zero]; exact (v a).2
      | succ j ihj =>
        rw [pow_succ']
        exact u_mem_genEigenspace u z r ihj
    have hE_inv : ∀ x ∈ E, u x ∈ E := by
      intro x hx
      have hgen : ∀ y ∈ (S : Set (WeightedC0 p I w)), u y ∈ E := by
        intro y hy
        simp only [Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_range] at hy
        obtain ⟨a, j, hj, rfl⟩ := hy
        have hstep : u ((u ^ j) (v a).1) = (u ^ (j + 1)) (v a).1 := by rw [pow_succ']; rfl
        rw [hstep]
        by_cases hj1 : j + 1 < r
        · refine Submodule.subset_span ?_
          simp only [Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image, Finset.mem_range]
          exact ⟨a, j + 1, hj1, rfl⟩
        · have hjeq : j + 1 = r := by omega
          rw [hjeq]
          have hnil :
              ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r) (v a).1 = 0 :=
            (v a).2
          let T0 : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := -(z • u)
          have hcomm : Commute T0 (1 : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) :=
            Commute.one_right _
          have hbin : (ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r =
              ∑ k ∈ Finset.range (r + 1),
                ((r.choose k : ℂ_[p]) * (-z) ^ k) • (u ^ k) := by
            have hsub : ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u = T0 + 1 := by
              change (1 : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) - z • u = -(z • u) + 1
              abel
            rw [hsub, hcomm.add_pow]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hpow : T0 ^ k = (-z) ^ k • u ^ k := by
              change (-(z • u)) ^ k = _
              rw [← neg_smul, smul_pow]
            rw [one_pow, mul_one, hpow, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ_[p],
              smul_smul]
          rw [hbin, Finset.sum_range_succ] at hnil
          simp only [Nat.choose_self, Nat.cast_one, one_mul, add_apply,
            sum_apply, smul_apply] at hnil
          have hpow_eq : (u ^ r) (v a).1 =
              -((-z) ^ r)⁻¹ • ∑ k ∈ Finset.range r,
                ((r.choose k : ℂ_[p]) * (-z) ^ k) • (u ^ k) (v a).1 := by
            have hnz : (-z) ^ r ≠ 0 := pow_ne_zero r (neg_ne_zero.mpr hz)
            have h1 : (-z) ^ r • (u ^ r) (v a).1 =
                -∑ k ∈ Finset.range r,
                  ((r.choose k : ℂ_[p]) * (-z) ^ k) • (u ^ k) (v a).1 :=
              eq_neg_of_add_eq_zero_right hnil
            calc
              (u ^ r) (v a).1 = ((-z) ^ r)⁻¹ • ((-z) ^ r • (u ^ r) (v a).1) := by
                rw [smul_smul, inv_mul_cancel₀ hnz, one_smul]
              _ = -((-z) ^ r)⁻¹ • ∑ k ∈ Finset.range r,
                    ((r.choose k : ℂ_[p]) * (-z) ^ k) • (u ^ k) (v a).1 := by
                rw [h1, smul_neg, neg_smul]
          rw [hpow_eq]
          refine Submodule.smul_mem E _ (Submodule.sum_mem E fun k hk =>
            Submodule.smul_mem E _ (Submodule.subset_span ?_))
          simp only [Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image, Finset.mem_range]
          exact ⟨a, k, Finset.mem_range.mp hk, rfl⟩
      have hle : E ≤ Submodule.comap u.toLinearMap E := by
        rw [Submodule.span_le]
        exact hgen
      exact hle hx
    have hmem_v : ∀ a : Fin (m + 1), (v a).1 ∈ E := by
      intro a
      cases r with
      | zero =>
        have h0 : (v a).1 = 0 := (v a).2
        rw [h0]; exact E.zero_mem
      | succ r' =>
        refine Submodule.subset_span ?_
        simp only [Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_range]
        exact ⟨a, 0, Nat.zero_lt_succ r', rfl⟩
    let wv : Fin (m + 1) → E := fun a => ⟨(v a).1, hmem_v a⟩
    have hwv_lin : LinearIndependent ℂ_[p] wv := by
      rw [linearIndependent_iff'] at hv ⊢
      intro s g hg a ha
      apply hv s g _ a ha
      apply Subtype.ext
      simpa only [wv, Submodule.coe_sum, SetLike.val_smul,
        ZeroMemClass.coe_zero] using congrArg Subtype.val hg
    have hcard_le : m + 1 ≤ Module.finrank ℂ_[p] E := by
      have := hwv_lin.fintype_card_le_finrank
      simpa only [Fintype.card_fin] using this
    have hle_m := finrank_le_vanishingOrder_of_invariant hu hz hh hne hdet E hE_inv hE_sub
    omega
  have hfd : FiniteDimensional ℂ_[p] (genEigenspace u z r) := by
    by_contra hnot
    have hinf : Cardinal.aleph0 ≤ Module.rank ℂ_[p] (genEigenspace u z r) := by
      rw [← not_lt, Module.rank_lt_aleph0_iff]
      exact hnot
    have hcard : ((m + 1 : ℕ) : Cardinal) ≤ Module.rank ℂ_[p] (genEigenspace u z r) :=
      le_trans (Cardinal.natCast_lt_aleph0 (n := m + 1)).le hinf
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hcard
    exact hbound_lin v hv
  refine ⟨hfd, ?_⟩
  exact finrank_le_vanishingOrder_of_invariant hu hz hh hne hdet (genEigenspace u z r)
    (fun _ hx => u_mem_genEigenspace u z r hx) le_rfl

theorem finrank_genEigenspace_eq_vanishingOrder {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u)
    {z : ℂ_[p]} (hz : z ≠ 0) {m : ℕ} {h : ℕ → ℂ_[p]}
    (hh : IsPadicEntire p h) (hne : evalEntire h z ≠ 0)
    (hdet : fredholmDet u = oneSubInvX z ^ m * PowerSeries.mk h) :
    FiniteDimensional ℂ_[p] (genEigenspace u z m) ∧
      Module.finrank ℂ_[p] (genEigenspace u z m) = m ∧
      ∀ k : ℕ, m ≤ k → genEigenspace u z k = genEigenspace u z m := by
  have hfd_all : ∀ r : ℕ, FiniteDimensional ℂ_[p] (genEigenspace u z r) ∧
      Module.finrank ℂ_[p] (genEigenspace u z r) ≤ m :=
    fun r => finiteDimensional_genEigenspace_and_finrank_le hu hz hh hne hdet r
  have hex_stab : ∃ R ≤ m, genEigenspace u z R = genEigenspace u z (R + 1) := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ k : ℕ, k ≤ m + 1 →
        k ≤ Module.finrank ℂ_[p] (genEigenspace u z k) := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt : genEigenspace u z k < genEigenspace u z (k + 1) :=
          lt_of_le_of_ne (genEigenspace_mono u z (Nat.le_succ k)) (hno k (by omega))
        have hfd1 := (hfd_all (k + 1)).1
        have hdim_lt : Module.finrank ℂ_[p] (genEigenspace u z k) <
            Module.finrank ℂ_[p] (genEigenspace u z (k + 1)) :=
          Submodule.finrank_lt_finrank_of_lt hlt
        have := ih (by omega)
        omega
    have hm1 := hstrict (m + 1) le_rfl
    have hle := (hfd_all (m + 1)).2
    omega
  obtain ⟨R, hRm, hRstab⟩ := hex_stab
  have hstab_all : ∀ k : ℕ, m ≤ k → genEigenspace u z k = genEigenspace u z m := by
    intro k hk
    rw [genEigenspace_stabilize u z hRstab k (hRm.trans hk),
      genEigenspace_stabilize u z hRstab m hRm]
  have hfd_m : FiniteDimensional ℂ_[p] (genEigenspace u z m) := (hfd_all m).1
  have hle_m : Module.finrank ℂ_[p] (genEigenspace u z m) ≤ m := (hfd_all m).2
  refine ⟨hfd_m, ?_, hstab_all⟩
  by_contra hne_d
  have hlt_m : Module.finrank ℂ_[p] (genEigenspace u z m) < m := lt_of_le_of_ne hle_m hne_d
  obtain ⟨P, _, hP_mem, hP_fix, hu₂_nuc, hfac⟩ :=
    exists_fredholmDet_factor_of_invariant hu (genEigenspace u z m)
      (fun _ hx => u_mem_genEigenspace u z m hx) hz (fun _ hx => hx)
  let d := Module.finrank ℂ_[p] (genEigenspace u z m)
  let Q := ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - P
  let u₂ := Q.comp (u.comp Q)
  have heq : oneSubInvX z ^ d * fredholmDet u₂ = oneSubInvX z ^ m * PowerSeries.mk h :=
    hfac.symm.trans hdet
  have hpow : oneSubInvX z ^ m = oneSubInvX z ^ d * oneSubInvX z ^ (m - d) := by
    rw [← pow_add, Nat.add_sub_of_le hlt_m.le]
  rw [hpow, mul_assoc] at heq
  have hcancel := mul_left_cancel₀ (pow_ne_zero d (oneSubInvX_ne_zero z)) heq
  have hpos : ∃ k : ℕ, m - d = k + 1 := ⟨m - d - 1, by omega⟩
  obtain ⟨k, hk⟩ := hpos
  rw [hk] at hcancel
  have hu₂_zero : evalEntire (fredholmCoeff u₂) (z⁻¹)⁻¹ = 0 := by
    rw [inv_inv]
    have hmk : PowerSeries.mk (fun j => PowerSeries.coeff j (oneSubInvX z ^ (k + 1))) =
        oneSubInvX z ^ (k + 1) := by ext j; rw [PowerSeries.coeff_mk]
    have hcoeff : fredholmCoeff u₂ = fun n => PowerSeries.coeff n
        (PowerSeries.mk (fun j => PowerSeries.coeff j (oneSubInvX z ^ (k + 1))) *
          PowerSeries.mk h) := by
      ext n
      rw [hmk, ← hcancel, coeff_fredholmDet]
    rw [hcoeff, evalEntire_mul (isPadicEntire_coeff_oneSubInvX_pow z (k + 1)) hh z,
      evalEntire_coeff_oneSubInvX_pow_succ hz k, zero_mul]
  obtain ⟨y, hy_ne, hy_eig⟩ :=
    exists_eigenvector_of_evalEntire_fredholmDet_eq_zero hu₂_nuc (inv_ne_zero hz) hu₂_zero
  have hzy : z • u₂ y = y := by
    rw [hy_eig, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have hPy : P y = 0 := by
    have hPQ : P (Q (u (Q y))) = 0 := by
      change P (u (Q y) - P (u (Q y))) = 0
      rw [map_sub, hP_fix (P (u (Q y))) (hP_mem _), sub_self]
    rw [← hzy, map_smul]
    change z • P (Q (u (Q y))) = 0
    rw [hPQ, smul_zero]
  have hQy : Q y = y := by
    simp only [Q, sub_apply, ContinuousLinearMap.id_apply, hPy, sub_zero]
  let T := ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u
  have hQ_step : Q (T y) = 0 := by
    simp only [T, sub_apply, ContinuousLinearMap.id_apply, smul_apply, map_sub, map_smul, hQy]
    have : Q (u y) = u₂ y := by
      change Q (u y) = Q (u (Q y))
      rw [hQy]
    rw [this, hzy, sub_self]
  have hstep_mem : T y ∈ genEigenspace u z m := by
    have hP_eq : T y = P (T y) := by
      have hq : T y - P (T y) = 0 := hQ_step
      exact sub_eq_zero.mp hq
    rw [hP_eq]
    exact hP_mem _
  have hy_mem1 : y ∈ genEigenspace u z (m + 1) := by
    rw [mem_genEigenspace]
    have hstep : (T ^ (m + 1)) y = (T ^ m) (T y) := by
      rw [pow_succ]; rfl
    change (T ^ (m + 1)) y = 0
    rw [hstep]
    exact hstep_mem
  rw [hstab_all (m + 1) (Nat.le_succ m)] at hy_mem1
  have hy0 : y = 0 := by rw [← hP_fix y hy_mem1, hPy]
  exact hy_ne hy0

theorem exists_intertwining_eigenvector_of_poly_mul_fredholmDet_eq
    {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u)
    (L : WeightedC0 p I w →ₗ[ℂ_[p]] WeightedC0 p I w)
    {q z₀ : ℂ_[p]} (hq : q ≠ 0) (hz₀ : z₀ ≠ 0)
    (hinter : ∀ v, u (L v) = q • L (u v))
    {P Q : Polynomial ℂ_[p]} (hP : P.eval z₀ ≠ 0) (hQ : Q.eval z₀ = 0)
    (hrel : P.toPowerSeries * fredholmDet (q • u) = Q.toPowerSeries * fredholmDet u) :
    ∃ v : WeightedC0 p I w, v ≠ 0 ∧ L v = 0 ∧ u v = (q * z₀)⁻¹ • v := by
  classical
  have hg_ent := hu.isPadicEntire_fredholmCoeff
  have hg0 : fredholmCoeff u 0 = 1 := fredholmCoeff_zero u
  obtain ⟨m₁, h₁, hh₁, _, hne₁, heq₁⟩ := exists_vanishingOrder hg_ent hg0 hz₀
  obtain ⟨m₂, h₂, hh₂, _, hne₂, heq₂⟩ :=
    exists_vanishingOrder hg_ent hg0 (mul_ne_zero hq hz₀)
  have hmk : PowerSeries.mk (fredholmCoeff u) = fredholmDet u := by
    ext n; rw [PowerSeries.coeff_mk, coeff_fredholmDet]
  have hrel' : P.toPowerSeries * PowerSeries.rescale q (PowerSeries.mk (fredholmCoeff u)) =
      Q.toPowerSeries * PowerSeries.mk (fredholmCoeff u) := by
    rw [hmk, ← fredholmDet_smul q u]
    exact hrel
  have hm_lt : m₁ < m₂ :=
    vanishingOrder_lt_of_poly_mul_eq hh₁ hh₂ hq hz₀ hne₁ hne₂ heq₁ heq₂ hP hQ hrel'
  have hdet₁ : fredholmDet u = oneSubInvX z₀ ^ m₁ * PowerSeries.mk h₁ := by
    rw [← hmk]; exact heq₁
  have hdet₂ : fredholmDet u = oneSubInvX (q * z₀) ^ m₂ * PowerSeries.mk h₂ := by
    rw [← hmk]; exact heq₂
  obtain ⟨hfd₁, hfin₁, hstab₁⟩ :=
    finrank_genEigenspace_eq_vanishingOrder hu hz₀ hh₁ hne₁ hdet₁
  obtain ⟨hfd₂, hfin₂, _⟩ :=
    finrank_genEigenspace_eq_vanishingOrder hu (mul_ne_zero hq hz₀) hh₂ hne₂ hdet₂
  let idW := ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w)
  have hL_pow : ∀ k : ℕ, ∀ v : WeightedC0 p I w,
      ((idW - z₀ • u) ^ k) (L v) = L (((idW - (q * z₀) • u) ^ k) v) := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [pow_succ', pow_succ']
      change (idW - z₀ • u) (((idW - z₀ • u) ^ k) (L v)) =
        L ((idW - (q * z₀) • u) (((idW - (q * z₀) • u) ^ k) v))
      rw [ih]
      set x := ((idW - (q * z₀) • u) ^ k) v
      simp only [sub_apply, idW, ContinuousLinearMap.id_apply, smul_apply, map_sub, map_smul,
        hinter x, smul_smul]
      rw [mul_comm z₀ q]
  let Lres : genEigenspace u (q * z₀) m₂ →ₗ[ℂ_[p]] genEigenspace u z₀ m₁ :=
    { toFun := fun v =>
        ⟨L v.1, by
          rw [← hstab₁ m₂ hm_lt.le, mem_genEigenspace]
          refine (hL_pow m₂ v.1).trans ?_
          have hv2 :
              ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - (q * z₀) • u) ^ m₂) v.1 = 0 :=
            mem_genEigenspace.mp v.2
          rw [hv2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add L x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul L c x.1) }
  have hnot_inj : ¬ Function.Injective Lres := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hfin₁, hfin₂] at hle
    omega
  have hker_ne : LinearMap.ker Lres ≠ ⊥ := by
    intro hbot
    exact hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨v₀, hv₀_ker, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hLv₀ : L v₀.1 = 0 := congrArg Subtype.val hv₀_ker
  have hv₀_val_ne : v₀.1 ≠ 0 := fun h => hv₀_ne (Subtype.ext h)
  let T : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := idW - (q * z₀) • u
  have hTm₂ : (T ^ m₂) v₀.1 = 0 := v₀.2
  let S : Finset ℕ := (Finset.range m₂).filter fun k => (T ^ k) v₀.1 ≠ 0
  have h0S : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range, pow_zero]
    exact ⟨by omega, hv₀_val_ne⟩
  let k : ℕ := S.max' ⟨0, h0S⟩
  have hkS : k ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hk_lt : k < m₂ := Finset.mem_range.mp (Finset.mem_filter.mp hkS).1
  have hTk_ne : (T ^ k) v₀.1 ≠ 0 := (Finset.mem_filter.mp hkS).2
  have hTk1_zero : (T ^ (k + 1)) v₀.1 = 0 := by
    by_cases hkm : k + 1 < m₂
    · by_contra hne
      have hmem : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkm, hne⟩
      have hle := Finset.le_max' S (k + 1) hmem
      omega
    · have heq : k + 1 = m₂ := by omega
      rw [heq]; exact hTm₂
  let v : WeightedC0 p I w := (T ^ k) v₀.1
  refine ⟨v, hTk_ne, ?_, ?_⟩
  · have h1 := hL_pow k v₀.1
    rw [hLv₀, map_zero] at h1
    exact h1.symm
  · have hTv : T v = 0 := by
      have : T v = (T ^ (k + 1)) v₀.1 := by rw [pow_succ']; rfl
      rw [this]; exact hTk1_zero
    have hsub : v - (q * z₀) • u v = 0 := hTv
    have heq : (q * z₀) • u v = v := (sub_eq_zero.mp hsub).symm
    calc
      u v = ((q * z₀)⁻¹ * (q * z₀)) • u v := by
        rw [inv_mul_cancel₀ (mul_ne_zero hq hz₀), one_smul]
      _ = (q * z₀)⁻¹ • ((q * z₀) • u v) := mul_smul _ _ _
      _ = (q * z₀)⁻¹ • v := by rw [heq]

end RieszAndIntertwining

end GammaDwork

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.DiskFrobenius
section
-- Adapted from Deligne1977HyperKloostermanKl3PrimeBound/DiskFrobenius by @yanshaokai 63445203fd.

/- Adapted from Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/DiskFrobenius.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section

namespace GammaDwork

open Filter Topology
open scoped BigOperators Matrix

abbrev DiskVec (p N : ℕ) [Fact p.Prime] (r : PosReal) : Type :=
  WeightedC0 p (Fin N × ℕ) (fun ik => PosReal.pow r ik.2)

section DiskVecAndFrob

variable {p N : ℕ} [Fact p.Prime] {r : PosReal}

lemma posReal_le_pow {r : PosReal} (hr : 1 < r.1) {q : ℕ} (hq : 1 ≤ q) :
    r.1 ≤ (PosReal.pow r q).1 := by
  simpa only [PosReal.pow_val, pow_one] using pow_le_pow_right₀ hr.le hq

lemma diskVec_coord_tendsto_zero (v : DiskVec p N r) (i : Fin N) :
    Tendsto (fun k : ℕ => ‖v (i, k)‖ * r.1 ^ k) atTop (nhds 0) := by
  have hinj : Function.Injective (fun k : ℕ => (i, k)) := fun _ _ h => (Prod.mk.inj h).2
  have hcomp : Tendsto (fun k : ℕ => (i, k)) cofinite cofinite := hinj.tendsto_cofinite
  simpa only [Nat.cofinite_eq_atTop, PosReal.pow_val, WeightedC0.toFun_eq_coe,
    Function.comp_def] using v.tendsto_zero.comp hcomp

lemma diskVec_of_tateDisk_tendsto_zero (f : Fin N → TateDisk p r) :
    Tendsto (fun ik : Fin N × ℕ => ‖(f ik.1).coeff ik.2‖ * (PosReal.pow r ik.2).1)
      cofinite (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let S : Set (Fin N × ℕ) :=
    ⋃ i : Fin N, ({i} : Set (Fin N)) ×ˢ { k : ℕ | ε ≤ ‖(f i).coeff k‖ * r.1 ^ k }
  have hS_fin : S.Finite := Set.finite_iUnion fun i =>
    (Set.finite_singleton i).prod
      (WeightedC0.finite_ge_of_tendsto_zero (f i).toWeighted hε)
  filter_upwards [hS_fin.compl_mem_cofinite] with ik hik
  rw [Real.dist_eq, sub_zero, PosReal.pow_val,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg r.2.le _))]
  exact lt_of_not_ge fun hge => hik (Set.mem_iUnion.mpr ⟨ik.1, rfl, hge⟩)

def diskVecEquiv : DiskVec p N r ≃ₗ[ℂ_[p]] (Fin N → TateDisk p r) where
  toFun v i := TateDisk.ofFun (fun k => v (i, k)) (diskVec_coord_tendsto_zero v i)
  invFun f := ⟨fun ik => (f ik.1).coeff ik.2, diskVec_of_tateDisk_tendsto_zero f⟩
  left_inv _ := WeightedC0.ext fun _ => rfl
  right_inv _ := funext fun _ => TateDisk.ext fun _ => rfl
  map_add' _ _ := funext fun _ => TateDisk.ext fun _ => rfl
  map_smul' _ _ := funext fun _ => TateDisk.ext fun _ => rfl

@[simp] lemma coeff_diskVecEquiv (v : DiskVec p N r) (i : Fin N) (k : ℕ) :
    (diskVecEquiv v i).coeff k = v (i, k) := rfl

@[simp] lemma diskVecEquiv_symm_apply (f : Fin N → TateDisk p r) (i : Fin N) (k : ℕ) :
    (diskVecEquiv.symm f) (i, k) = (f i).coeff k := rfl

lemma norm_diskVecEquiv_le (v : DiskVec p N r) (i : Fin N) :
    ‖diskVecEquiv v i‖ ≤ ‖v‖ :=
  (TateDisk.norm_le_iff (norm_nonneg v)).mpr fun k => WeightedC0.term_le_norm v (i, k)

lemma norm_diskVecEquiv_symm_le (f : Fin N → TateDisk p r) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i, ‖f i‖ ≤ C) : ‖diskVecEquiv.symm f‖ ≤ C :=
  (WeightedC0.norm_le_iff hC).mpr fun ik => (TateDisk.term_le_norm (f ik.1) ik.2).trans (hf ik.1)

lemma norm_diskVecEquiv_symm_le_sum (f : Fin N → TateDisk p r) :
    ‖diskVecEquiv.symm f‖ ≤ ∑ i : Fin N, ‖f i‖ :=
  norm_diskVecEquiv_symm_le f (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun i =>
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

def diskFrobPreCLM (q : ℕ) (hq : 2 ≤ q) (M : Matrix (Fin N) (Fin N) (TateDisk p r)) :
    DiskVec p N r →L[ℂ_[p]] DiskVec p N (PosReal.pow r q) :=
  let L : DiskVec p N r →ₗ[ℂ_[p]] DiskVec p N (PosReal.pow r q) :=
    { toFun := fun v => diskVecEquiv.symm fun i =>
        TateDisk.U q (by omega) (∑ j : Fin N, M i j * diskVecEquiv v j)
      map_add' := fun v w => by
        apply diskVecEquiv.injective
        funext i
        apply TateDisk.ext
        intro k
        simp only [LinearEquiv.apply_symm_apply, map_add, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun c v => by
        apply diskVecEquiv.injective
        funext i
        apply TateDisk.ext
        intro k
        simp only [LinearEquiv.apply_symm_apply, map_smul, Pi.smul_apply, mul_smul_comm,
          ← Finset.smul_sum, RingHom.id_apply] }
  let C : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖
  L.mkContinuous C fun v => by
    have hC : 0 ≤ C :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine norm_diskVecEquiv_symm_le _ (mul_nonneg hC (norm_nonneg v)) fun i => ?_
    refine (TateDisk.norm_U_le q (by omega) _).trans ?_
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hC (norm_nonneg v)) fun j _ => ?_
    rw [TateDisk.norm_mul_eq]
    have hMij : ‖M i j‖ ≤ C :=
      le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j))
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ i))
    exact mul_le_mul hMij (norm_diskVecEquiv_le v j) (norm_nonneg _) hC

@[simp] lemma diskVecEquiv_diskFrobPreCLM (q : ℕ) (hq : 2 ≤ q)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (v : DiskVec p N r) (i : Fin N) :
    diskVecEquiv (diskFrobPreCLM q hq M v) i =
      TateDisk.U q (by omega) (∑ j : Fin N, M i j * diskVecEquiv v j) :=
  congrFun (diskVecEquiv.apply_symm_apply _) i

def diskRestrictCLM (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.1) :
    DiskVec p N (PosReal.pow r q) →L[ℂ_[p]] DiskVec p N r :=
  weightInclusionCLM zero_le_one fun ik => by
    simp only [PosReal.pow_val, one_mul]
    exact pow_le_pow_left₀ r.2.le (posReal_le_pow hr (by omega)) ik.2

@[simp] lemma diskRestrictCLM_apply (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.1)
    (v : DiskVec p N (PosReal.pow r q)) (ik : Fin N × ℕ) :
    diskRestrictCLM q hq hr v ik = v ik := rfl

lemma isNuclear_diskRestrictCLM (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.1) :
    IsNuclear (diskRestrictCLM (p := p) (N := N) q hq hr) := by
  refine isNuclear_weightInclusionCLM zero_le_one _ ?_
  set ρ : ℝ := r.1 / r.1 ^ q
  have hρ_nn : 0 ≤ ρ := div_nonneg r.2.le (pow_nonneg r.2.le q)
  have hρ_lt : ρ < 1 := (div_lt_one (pow_pos r.2 q)).mpr
    (by simpa only [pow_one] using pow_lt_pow_right₀ hr (by omega : 1 < q))
  have hpow : Tendsto (fun k : ℕ => ρ ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
  let B : Set (Fin N × ℕ) := (Set.univ : Set (Fin N)) ×ˢ Set.Iio K
  have hB_fin : B.Finite := Set.finite_univ.prod (Set.finite_lt_nat K)
  filter_upwards [hB_fin.compl_mem_cofinite] with ik hik
  have hge : K ≤ ik.2 := le_of_not_gt fun hlt => hik ⟨Set.mem_univ _, hlt⟩
  have hval : (PosReal.pow r ik.2).1 / (PosReal.pow (PosReal.pow r q) ik.2).1 = ρ ^ ik.2 := by
    simp only [PosReal.pow_val, ρ, div_pow]
  rw [hval]
  exact hK ik.2 hge

def diskFrobCLM (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.1)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) :
    DiskVec p N r →L[ℂ_[p]] DiskVec p N r :=
  (diskRestrictCLM q hq hr).comp (diskFrobPreCLM q hq M)

@[simp] lemma diskVecEquiv_diskFrobCLM (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.1)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (v : DiskVec p N r) (i : Fin N) :
    diskVecEquiv (diskFrobCLM q hq hr M v) i =
      TateDisk.restrict (posReal_le_pow hr (by omega))
        (TateDisk.U q (by omega) (∑ j : Fin N, M i j * diskVecEquiv v j)) :=
  TateDisk.ext fun _ => rfl

theorem isNuclear_diskFrobCLM (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.1)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) :
    IsNuclear (diskFrobCLM q hq hr M) :=
  (isNuclear_diskRestrictCLM q hq hr).comp_right (diskFrobPreCLM q hq M)

end DiskVecAndFrob

section IteratedMatrixAndTrace

variable {p N : ℕ} [Fact p.Prime]

def frobMatIter {r : PosReal} (hr : 1 < r.1) (q : ℕ)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) :
    ℕ → (z : ℂ_[p]) → ‖z‖ ≤ 1 → Matrix (Fin N) (Fin N) ℂ_[p]
  | 0, _, _ => 1
  | m + 1, z, hz =>
      M.map (TateDisk.eval (z ^ (q ^ m)) (by
        calc ‖z ^ (q ^ m)‖ = ‖z‖ ^ (q ^ m) := norm_pow _ _
          _ ≤ 1 ^ (q ^ m) := pow_le_pow_left₀ (norm_nonneg _) hz _
          _ = 1 := one_pow _
          _ ≤ r.1 := hr.le)) * frobMatIter hr q M m z hz

@[simp] lemma frobMatIter_zero {r : PosReal} (hr : 1 < r.1) (q : ℕ)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    frobMatIter hr q M 0 z hz = 1 := rfl

@[simp] lemma frobMatIter_succ {r : PosReal} (hr : 1 < r.1) (q : ℕ)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (m : ℕ) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    frobMatIter hr q M (m + 1) z hz =
      M.map (TateDisk.eval (z ^ (q ^ m)) (by
        calc ‖z ^ (q ^ m)‖ = ‖z‖ ^ (q ^ m) := norm_pow _ _
          _ ≤ 1 ^ (q ^ m) := pow_le_pow_left₀ (norm_nonneg _) hz _
          _ = 1 := one_pow _
          _ ≤ r.1 := hr.le)) * frobMatIter hr q M m z hz := rfl

lemma frobMatIter_succ_right {r : PosReal} (hr : 1 < r.1) (q : ℕ)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (m : ℕ) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    frobMatIter hr q M (m + 1) z hz =
      frobMatIter hr q M m (z ^ q)
        (by rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg z) hz q).trans_eq (one_pow q)) *
        M.map (TateDisk.eval z (hz.trans hr.le)) := by
  induction m with
  | zero =>
    simp only [frobMatIter_succ, frobMatIter_zero, pow_zero, pow_one, Matrix.mul_one,
      Matrix.one_mul]
  | succ m ih =>
    rw [frobMatIter_succ, ih, ← Matrix.mul_assoc, frobMatIter_succ]
    congr 2
    ext i j
    simp only [Matrix.map_apply]
    change (∑' k : ℕ, (M i j).coeff k * (z ^ q ^ (m + 1)) ^ k) =
      ∑' k : ℕ, (M i j).coeff k * ((z ^ q) ^ q ^ m) ^ k
    rw [← pow_mul, ← pow_succ']

def iterRadius (r : PosReal) (q m : ℕ) : PosReal :=
  ⟨r.1 ^ (((q ^ (m - 1) : ℕ) : ℝ)⁻¹), Real.rpow_pos_of_pos r.2 _⟩

@[simp] lemma iterRadius_val (r : PosReal) (q m : ℕ) :
    (iterRadius r q m).1 = r.1 ^ (((q ^ (m - 1) : ℕ) : ℝ)⁻¹) := rfl

lemma one_lt_iterRadius {r : PosReal} (hr : 1 < r.1) {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    1 < (iterRadius r q m).1 :=
  Real.one_lt_rpow hr (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pow_pos (by omega))))

lemma iterRadius_le {r : PosReal} (hr : 1 < r.1) {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    (iterRadius r q m).1 ≤ r.1 := by
  have h1 : (1 : ℝ) ≤ ((q ^ (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow (m - 1) q (by omega)
  calc (iterRadius r q m).1 = r.1 ^ (((q ^ (m - 1) : ℕ) : ℝ)⁻¹) := rfl
    _ ≤ r.1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr.le (inv_le_one_of_one_le₀ h1)
    _ = r.1 := Real.rpow_one r.1

lemma iterRadius_succ_le {r : PosReal} (hr : 1 < r.1) {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    (iterRadius r q (m + 1)).1 ≤ (iterRadius r q m).1 := by
  have hpos : (0 : ℝ) < ((q ^ (m - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  have hle : ((q ^ (m - 1) : ℕ) : ℝ) ≤ ((q ^ m : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.sub_le m 1)
  simpa only [iterRadius_val, Nat.add_sub_cancel] using
    Real.rpow_le_rpow_of_exponent_le hr.le (inv_anti₀ hpos hle)

lemma iterRadius_succ_pow_le {r : PosReal} {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    (PosReal.pow (iterRadius r q (m + 1)) (q ^ m)).1 ≤ r.1 := by
  have hqm : ((q ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero m (by omega))
  have heq : (PosReal.pow (iterRadius r q (m + 1)) (q ^ m)).1 = r.1 := by
    simp only [PosReal.pow_val, iterRadius_val, Nat.add_sub_cancel, ← Real.rpow_natCast,
      ← Real.rpow_mul r.2.le, inv_mul_cancel₀ hqm, Real.rpow_one]
  exact heq.le

lemma iterRadius_pow_le {r : PosReal} (hr : 1 < r.1) {q : ℕ} (hq : 1 ≤ q) {m j : ℕ}
    (hj : j < m) : (PosReal.pow (iterRadius r q m) (q ^ j)).1 ≤ r.1 := by
  have hqm_pos : (0 : ℝ) < ((q ^ (m - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  have hle : ((q ^ j : ℕ) : ℝ) ≤ ((q ^ (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : j ≤ m - 1)
  have hexp : ((q ^ (m - 1) : ℕ) : ℝ)⁻¹ * ((q ^ j : ℕ) : ℝ) ≤ 1 := by
    rw [inv_mul_eq_div, div_le_one hqm_pos]
    exact hle
  simp only [PosReal.pow_val, iterRadius_val, ← Real.rpow_natCast, ← Real.rpow_mul r.2.le]
  calc r.1 ^ (((q ^ (m - 1) : ℕ) : ℝ)⁻¹ * ((q ^ j : ℕ) : ℝ))
      ≤ r.1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr.le hexp
    _ = r.1 := Real.rpow_one r.1

def frobMatDisk {r : PosReal} (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.1)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) :
    (m : ℕ) → Matrix (Fin N) (Fin N) (TateDisk p (iterRadius r q m))
  | 0 => 1
  | m + 1 =>
      M.map ((TateDisk.frob (q ^ m) (Nat.pow_pos (by omega))).comp
        (TateDisk.restrict (iterRadius_succ_pow_le (by omega) m))) *
        (frobMatDisk q hq hr M m).map (TateDisk.restrict (iterRadius_succ_le hr (by omega) m))

@[simp] lemma frobMatDisk_zero {r : PosReal} (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.1)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) :
    frobMatDisk q hq hr M 0 = 1 := rfl

lemma frobMatDisk_succ {r : PosReal} (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.1)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (m : ℕ) :
    frobMatDisk q hq hr M (m + 1) =
      M.map ((TateDisk.frob (q ^ m) (Nat.pow_pos (by omega))).comp
        (TateDisk.restrict (iterRadius_succ_pow_le (by omega) m))) *
        (frobMatDisk q hq hr M m).map (TateDisk.restrict (iterRadius_succ_le hr (by omega) m)) :=
  rfl

private lemma eval_frob {r₁ : PosReal} (k : ℕ) (hk : 0 < k)
    (z : ℂ_[p]) (hz : ‖z‖ ≤ r₁.1) (f : TateDisk p (PosReal.pow r₁ k)) :
    TateDisk.eval z hz (TateDisk.frob k hk f) =
      TateDisk.eval (z ^ k) (by
        rw [norm_pow, PosReal.pow_val]
        exact pow_le_pow_left₀ (norm_nonneg z) hz k) f := by
  change ∑' n : ℕ, (TateDisk.frob k hk f).coeff n * z ^ n = ∑' m : ℕ, f.coeff m * (z ^ k) ^ m
  have hinj : Function.Injective (fun m : ℕ => k * m) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hk h
  rw [← hinj.tsum_eq (f := fun n : ℕ => (TateDisk.frob k hk f).coeff n * z ^ n)]
  · refine tsum_congr fun m => ?_
    rw [TateDisk.coeff_frob, ite_eq_left (dvd_mul_right k m),
      Nat.mul_div_cancel_left m hk, pow_mul]
  · intro n hn
    by_cases hd : k ∣ n
    · obtain ⟨m, rfl⟩ := hd; exact ⟨m, rfl⟩
    · simp [TateDisk.coeff_frob, hd] at hn

private lemma eval_restrict {r₁ r₂ : PosReal} (h : r₁.1 ≤ r₂.1)
    (z : ℂ_[p]) (hz : ‖z‖ ≤ r₁.1) (f : TateDisk p r₂) :
    TateDisk.eval z hz (TateDisk.restrict h f) = TateDisk.eval z (hz.trans h) f := rfl

lemma eval_frobMatDisk {r : PosReal} (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.1)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (m : ℕ) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1)
    (i j : Fin N) :
    TateDisk.eval z (hz.trans (one_lt_iterRadius hr (by omega) m).le)
        (frobMatDisk q hq hr M m i j) =
      frobMatIter hr q M m z hz i j := by
  induction m generalizing i j with
  | zero =>
    simp only [frobMatDisk_zero, frobMatIter_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    rw [frobMatDisk_succ, frobMatIter_succ, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply,
      AlgHom.comp_apply, eval_frob, eval_restrict, eval_restrict, ih l j]

private lemma coeff_mul_eq_coeff_frob_mul {r ρ : PosReal} (q : ℕ) (hq : 0 < q)
    (hρ : (PosReal.pow ρ q).1 ≤ r.1) (a b : TateDisk p r) (c : TateDisk p ρ)
    (hc : ∀ k, b.coeff k = c.coeff (q * k)) (k : ℕ) :
    (a * b).coeff k =
      (TateDisk.frob q hq (TateDisk.restrict hρ a) * c).coeff (q * k) := by
  have h := congrArg (fun f : TateDisk p (PosReal.pow ρ q) => f.coeff k)
    (TateDisk.U_frob_mul q hq (TateDisk.restrict hρ a) c)
  rw [TateDisk.coeff_U] at h
  refine Eq.trans ?_ h.symm
  simp only [TateDisk.coeff_mul]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [TateDisk.coeff_restrict, TateDisk.coeff_U, hc]

private lemma coeff_diskFrobCLM_apply {r : PosReal} (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.1)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (u : DiskVec p N r) (i : Fin N) (k : ℕ) :
    (diskVecEquiv (diskFrobCLM q hq hr M u) i).coeff k =
      (∑ j : Fin N, M i j * diskVecEquiv u j).coeff (q * k) := by
  rw [diskVecEquiv_diskFrobCLM, TateDisk.coeff_restrict, TateDisk.coeff_U]

private lemma coeff_mulVec_restrict {r ρ : PosReal} (h : ρ.1 ≤ r.1)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (v : Fin N → TateDisk p r) (i : Fin N) (k : ℕ) :
    ((M.map (TateDisk.restrict h) *ᵥ fun j => TateDisk.restrict h (v j)) i).coeff k =
      (∑ j : Fin N, M i j * v j).coeff k := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [Matrix.map_apply, TateDisk.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [TateDisk.coeff_mul, TateDisk.coeff_restrict]

private lemma coeff_mulVec_eq_coeff_frob_mulVec {r ρ : PosReal} (q : ℕ) (hq : 0 < q)
    (hρ : (PosReal.pow ρ q).1 ≤ r.1) (M : Matrix (Fin N) (Fin N) (TateDisk p r))
    (u : Fin N → TateDisk p r) (v : Fin N → TateDisk p ρ)
    (h : ∀ j k, (u j).coeff k = (v j).coeff (q * k)) (i : Fin N) (k : ℕ) :
    ((M *ᵥ u) i).coeff k =
      ((M.map ((TateDisk.frob q hq).comp (TateDisk.restrict hρ)) *ᵥ v) i).coeff (q * k) := by
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.map_apply, AlgHom.comp_apply, TateDisk.coeff_sum]
  exact Finset.sum_congr rfl fun j _ => coeff_mul_eq_coeff_frob_mul q hq hρ (M i j) (u j) (v j) (h j) k

private lemma coeff_frobMatDisk_succ {r : PosReal} (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.1)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (m : ℕ) (u v : Fin N → TateDisk p r)
    (hcoeff : ∀ j n, (u j).coeff n =
      (∑ l : Fin N, frobMatDisk q hq hr M m j l *
        TateDisk.restrict (iterRadius_le hr (by omega) m) (v l)).coeff (q ^ m * n))
    (i : Fin N) (k : ℕ) :
    (∑ j : Fin N, M i j * u j).coeff (q * k) =
      (∑ j : Fin N, frobMatDisk q hq hr M (m + 1) i j *
        TateDisk.restrict (iterRadius_le hr (by omega) (m + 1)) (v j)).coeff
        (q ^ (m + 1) * k) := by
  let ρ := iterRadius r q (m + 1)
  let A : Matrix (Fin N) (Fin N) (TateDisk p ρ) :=
    M.map ((TateDisk.frob (q ^ m) (Nat.pow_pos (by omega))).comp
      (TateDisk.restrict (iterRadius_succ_pow_le (by omega) m)))
  let hρ := iterRadius_succ_le hr (by omega : 1 ≤ q) m
  let B : Matrix (Fin N) (Fin N) (TateDisk p ρ) :=
    (frobMatDisk q hq hr M m).map (TateDisk.restrict hρ)
  let w (l : Fin N) : TateDisk p ρ :=
    TateDisk.restrict (iterRadius_le hr (by omega) (m + 1)) (v l)
  let w₀ (l : Fin N) : TateDisk p (iterRadius r q m) :=
    TateDisk.restrict (iterRadius_le hr (by omega) m) (v l)
  have hg (j : Fin N) (n : ℕ) : (u j).coeff n = ((B *ᵥ w) j).coeff (q ^ m * n) := by
    have hw : (fun l => TateDisk.restrict hρ (w₀ l)) = w :=
      funext fun l => TateDisk.ext fun _ => rfl
    rw [← hw]
    exact (hcoeff j n).trans
      (coeff_mulVec_restrict hρ (frobMatDisk q hq hr M m) w₀ j (q ^ m * n)).symm
  have hindex : q ^ m * (q * k) = q ^ (m + 1) * k := by rw [← mul_assoc, ← pow_succ]
  calc
    _ = ((M *ᵥ u) i).coeff (q * k) := rfl
    _ = ((A *ᵥ (B *ᵥ w)) i).coeff (q ^ m * (q * k)) :=
      coeff_mulVec_eq_coeff_frob_mulVec (q ^ m) (Nat.pow_pos (by omega))
        (iterRadius_succ_pow_le (by omega) m) M u (B *ᵥ w) hg i (q * k)
    _ = ((A *ᵥ (B *ᵥ w)) i).coeff (q ^ (m + 1) * k) :=
      congrArg (fun n => ((A *ᵥ (B *ᵥ w)) i).coeff n) hindex
    _ = ((frobMatDisk q hq hr M (m + 1) *ᵥ w) i).coeff (q ^ (m + 1) * k) := by
      rw [Matrix.mulVec_mulVec, frobMatDisk_succ]
    _ = _ := rfl

theorem coeff_diskFrobCLM_pow {r : PosReal} (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.1)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (m : ℕ) (v : DiskVec p N r) (i : Fin N)
    (k : ℕ) :
    (diskVecEquiv (((diskFrobCLM q hq hr M) ^ m) v) i).coeff k =
      (∑ j : Fin N, frobMatDisk q hq hr M m i j *
        TateDisk.restrict (iterRadius_le hr (by omega) m) (diskVecEquiv v j)).coeff
        (q ^ m * k) := by
  induction m generalizing i k with
  | zero =>
    rw [pow_zero, pow_zero, one_mul, frobMatDisk_zero]
    change (diskVecEquiv v i).coeff k =
      (∑ j : Fin N, (1 : Matrix (Fin N) (Fin N) _) i j *
        TateDisk.restrict (iterRadius_le hr (by omega) 0) (diskVecEquiv v j)).coeff k
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  | succ m ih =>
    let F := diskFrobCLM q hq hr M
    have hpow : (F ^ (m + 1)) v = F ((F ^ m) v) := by
      rw [pow_succ']; rfl
    calc
      _ = (diskVecEquiv (F ((F ^ m) v)) i).coeff k :=
        congrArg (fun u : DiskVec p N r => (diskVecEquiv u i).coeff k) hpow
      _ = (∑ j : Fin N, M i j * diskVecEquiv ((F ^ m) v) j).coeff (q * k) :=
        coeff_diskFrobCLM_apply q hq hr M ((F ^ m) v) i k
      _ = _ := coeff_frobMatDisk_succ q hq hr M m (diskVecEquiv ((F ^ m) v)) (diskVecEquiv v) ih i k

theorem matrixEntry_diskFrobCLM_pow_diag {r : PosReal} (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.1)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) (m : ℕ) (i : Fin N) (k : ℕ) :
    matrixEntry ((diskFrobCLM q hq hr M) ^ m) (i, k) (i, k) =
      (frobMatDisk q hq hr M m i i).coeff ((q ^ m - 1) * k) := by
  rw [matrixEntry_def]
  change (diskVecEquiv (((diskFrobCLM q hq hr M) ^ m) (WeightedC0.single (i, k) 1)) i).coeff k = _
  rw [coeff_diskFrobCLM_pow q hq hr M m]
  have hsingle : ∀ j : Fin N,
      TateDisk.restrict (iterRadius_le hr (by omega) m)
          (diskVecEquiv (WeightedC0.single (i, k) (1 : ℂ_[p])) j) =
        if j = i then (TateDisk.T : TateDisk p (iterRadius r q m)) ^ k else 0 := by
    intro j
    apply TateDisk.ext; intro n
    rw [TateDisk.coeff_restrict, coeff_diskVecEquiv, WeightedC0.single_apply]
    by_cases hji : j = i
    · subst hji; simp [TateDisk.coeff_T_pow]
    · have hne : (j, n) ≠ (i, k) := fun h => hji (Prod.mk.inj h).1
      rw [ite_eq_right hne, ite_eq_right hji, TateDisk.coeff_zero]
  simp_rw [hsingle, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i), TateDisk.coeff_mul]
  have hadd : (q ^ m - 1) * k + k = q ^ m * k := by
    calc (q ^ m - 1) * k + k = (q ^ m - 1 + 1) * k := by ring
      _ = q ^ m * k := by rw [Nat.sub_add_cancel (Nat.one_le_pow m q (by omega))]
  rw [Finset.sum_eq_single ((q ^ m - 1) * k, k)]
  · simp [TateDisk.coeff_T_pow]
  · intro ab hab hne
    have hsum := Finset.mem_antidiagonal.mp hab
    have h2 : ab.2 ≠ k := fun hk => hne (Prod.ext (by omega) hk)
    simp [TateDisk.coeff_T_pow, h2]
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hadd) hnot

theorem exists_isPrimitiveRoot_padicComplex {K : ℕ} (hK : 1 ≤ K) :
    ∃ ζ : ℂ_[p], IsPrimitiveRoot ζ K := by
  have hne : (K : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : NeZero (K : ℂ_[p]) := ⟨hne⟩
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] K

lemma norm_pow_le_one_of_isPrimitiveRoot {K : ℕ} (hK : 1 ≤ K) {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ K) (t : ℕ) : ‖ζ ^ t‖ ≤ 1 := by
  have h1 : ‖ζ‖ ^ K = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
  have hnorm : ‖ζ‖ = 1 := by
    rcases lt_trichotomy ‖ζ‖ 1 with hlt | heq | hgt
    · have := pow_lt_one₀ (norm_nonneg ζ) hlt (by omega : K ≠ 0)
      linarith
    · exact heq
    · have := one_lt_pow₀ hgt (by omega : K ≠ 0)
      linarith
  rw [norm_pow, hnorm, one_pow]

lemma one_le_pow_sub_one {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) : 1 ≤ q ^ m - 1 := by
  have h2 : 2 ≤ q ^ m := by
    calc 2 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm
  omega

private lemma sum_eval_primitiveRoot {r₁ : PosReal} (hr₁ : 1 < r₁.1) {K : ℕ} (hK : 1 ≤ K)
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ K) (f : TateDisk p r₁) :
    ∑ t : Fin K, TateDisk.eval (ζ ^ t.1)
        ((norm_pow_le_one_of_isPrimitiveRoot hK hζ t.1).trans hr₁.le) f =
      (K : ℂ_[p]) * ∑' k : ℕ, f.coeff (K * k) := by
  have hsum : ∀ t : Fin K, Summable fun n : ℕ => f.coeff n * (ζ ^ t.1) ^ n := fun t =>
    TateDisk.summable_eval (ζ ^ t.1) ((norm_pow_le_one_of_isPrimitiveRoot hK hζ t.1).trans hr₁.le) f
  have hswap : (∑ t : Fin K, ∑' n : ℕ, f.coeff n * (ζ ^ t.1) ^ n) =
      ∑' n : ℕ, ∑ t : Fin K, f.coeff n * (ζ ^ t.1) ^ n :=
    (Summable.tsum_finsetSum fun t _ => hsum t).symm
  change (∑ t : Fin K, ∑' n : ℕ, f.coeff n * (ζ ^ t.1) ^ n) = _
  rw [hswap]
  have hgeom : ∀ n : ℕ, (∑ t : Fin K, f.coeff n * (ζ ^ t.1) ^ n) =
      if K ∣ n then (K : ℂ_[p]) * f.coeff n else 0 := by
    intro n
    rw [← Finset.mul_sum]
    have hpow : (∑ t : Fin K, (ζ ^ t.1) ^ n) = ∑ j ∈ Finset.range K, (ζ ^ n) ^ j := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (ζ ^ j) ^ n)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul, mul_comm, pow_mul]
    rw [hpow]
    by_cases hd : K ∣ n
    · rw [ite_eq_left hd]
      have hzn : ζ ^ n = 1 := (hζ.pow_eq_one_iff_dvd n).mpr hd
      simp [hzn, mul_comm]
    · rw [ite_eq_right hd]
      have hne : ζ ^ n - 1 ≠ 0 := sub_ne_zero.mpr (mt (hζ.pow_eq_one_iff_dvd n).mp hd)
      have hmul : (∑ j ∈ Finset.range K, (ζ ^ n) ^ j) * (ζ ^ n - 1) = 0 := by
        rw [geom_sum_mul, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
      rw [(mul_eq_zero.mp hmul).resolve_right hne, mul_zero]
  simp_rw [hgeom]
  have hinj : Function.Injective (fun k : ℕ => K * k) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0 < K) h
  rw [← hinj.tsum_eq (f := fun n : ℕ => if K ∣ n then (K : ℂ_[p]) * f.coeff n else 0)]
  · rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [ite_eq_left (dvd_mul_right K k)]
  · intro n hn
    by_cases hd : K ∣ n
    · obtain ⟨k, rfl⟩ := hd; exact ⟨k, rfl⟩
    · simp [hd] at hn

theorem sum_trace_frobMatIter_eq {r : PosReal} (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.1)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ (q ^ m - 1)) :
    ∑ t : Fin (q ^ m - 1), Matrix.trace
        (frobMatIter hr q M m (ζ ^ t.1)
          (norm_pow_le_one_of_isPrimitiveRoot (one_le_pow_sub_one hq hm) hζ t.1)) =
      ((q ^ m - 1 : ℕ) : ℂ_[p]) * nuclearTrace ((diskFrobCLM q hq hr M) ^ m) := by
  have hK : 1 ≤ q ^ m - 1 := one_le_pow_sub_one hq hm
  have hrm : 1 < (iterRadius r q m).1 := one_lt_iterRadius hr (by omega) m
  have htr_eval :
      (∑ t : Fin (q ^ m - 1), Matrix.trace
        (frobMatIter hr q M m (ζ ^ t.1) (norm_pow_le_one_of_isPrimitiveRoot hK hζ t.1))) =
      ∑ i : Fin N, ∑ t : Fin (q ^ m - 1),
        TateDisk.eval (ζ ^ t.1)
          ((norm_pow_le_one_of_isPrimitiveRoot hK hζ t.1).trans hrm.le)
          (frobMatDisk q hq hr M m i i) := by
    simp_rw [Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    exact (eval_frobMatDisk q hq hr M m (ζ ^ t.1)
      (norm_pow_le_one_of_isPrimitiveRoot hK hζ t.1) i i).symm
  rw [htr_eval]
  simp_rw [sum_eval_primitiveRoot hrm hK hζ, ← Finset.mul_sum]
  congr 1
  have hsum_diag : Summable fun ik : Fin N × ℕ =>
      matrixEntry ((diskFrobCLM q hq hr M) ^ m) ik ik :=
    ((isNuclear_diskFrobCLM q hq hr M).pow hm).summable_diag
  rw [nuclearTrace_def, hsum_diag.tsum_prod' (fun i =>
    hsum_diag.comp_injective fun _ _ h => (Prod.mk.inj h).2), tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => tsum_congr fun k => ?_
  exact (matrixEntry_diskFrobCLM_pow_diag q hq hr M m i k).symm

theorem sum_trace_frobMatIter_eq_sub {r : PosReal} (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.1)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ (q ^ m - 1)) :
    ∑ t : Fin (q ^ m - 1), Matrix.trace
        (frobMatIter hr q M m (ζ ^ t.1)
          (norm_pow_le_one_of_isPrimitiveRoot (one_le_pow_sub_one hq hm) hζ t.1)) =
      nuclearTrace (((q : ℂ_[p]) • diskFrobCLM q hq hr M) ^ m) -
        nuclearTrace ((diskFrobCLM q hq hr M) ^ m) := by
  rw [sum_trace_frobMatIter_eq q hq hr M hm hζ, smul_pow, nuclearTrace_smul,
    Nat.cast_sub (Nat.one_le_pow m q (by omega)), Nat.cast_pow, Nat.cast_one]
  ring

end IteratedMatrixAndTrace

section FredholmQuotient

variable {p : ℕ} [Fact p.Prime]

theorem mul_fredholmDet_smul_eq_fredholmDet {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u) (c : ℂ_[p])
    {F : PowerSeries ℂ_[p]} (hF0 : PowerSeries.constantCoeff F = 1)
    (hFode : PowerSeries.X * PowerSeries.derivative F =
      PowerSeries.mk (fun m => if m = 0 then 0 else
        nuclearTrace ((c • u) ^ m) - nuclearTrace (u ^ m)) * F) :
    F * fredholmDet (c • u) = fredholmDet u := by
  let S_u : PowerSeries ℂ_[p] :=
    PowerSeries.mk fun m => if m = 0 then 0 else nuclearTrace (u ^ m)
  let S_cu : PowerSeries ℂ_[p] :=
    PowerSeries.mk fun m => if m = 0 then 0 else nuclearTrace ((c • u) ^ m)
  have hS_sub : PowerSeries.mk (fun m => if m = 0 then 0 else
      nuclearTrace ((c • u) ^ m) - nuclearTrace (u ^ m)) = S_cu - S_u := by
    ext m; simp only [S_cu, S_u, map_sub, PowerSeries.coeff_mk]
    split_ifs <;> simp
  have hc_det : ∀ v : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w,
      PowerSeries.constantCoeff (fredholmDet v) = 1 := fun v => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_fredholmDet, fredholmCoeff_zero]
  refine fredholm_eq_of_X_mul_derivative_eq (by rw [map_mul, hF0, hc_det, mul_one]) (hc_det u) ?_
    (X_mul_derivative_fredholmDet hu)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
  have h1 : PowerSeries.X * (F * PowerSeries.derivative (fredholmDet (c • u))) =
      F * (PowerSeries.X * PowerSeries.derivative (fredholmDet (c • u))) := by ring
  have h2 : PowerSeries.X * (fredholmDet (c • u) * PowerSeries.derivative F) =
      fredholmDet (c • u) * (PowerSeries.X * PowerSeries.derivative F) := by ring
  rw [h1, h2, X_mul_derivative_fredholmDet (hu.smul c), hFode, hS_sub]
  change F * (-S_cu * fredholmDet (c • u)) + fredholmDet (c • u) * ((S_cu - S_u) * F) =
    -S_u * (F * fredholmDet (c • u))
  ring

theorem momentSeries_mul_fredholmDet_eq {N q : ℕ} {r : PosReal}
    (hq : 2 ≤ q) (hr : 1 < r.1) (M : Matrix (Fin N) (Fin N) (TateDisk p r))
    {F : PowerSeries ℂ_[p]} {a : ℕ → ℂ_[p]}
    (hF0 : PowerSeries.constantCoeff F = 1)
    (hFode : PowerSeries.X * PowerSeries.derivative F =
      PowerSeries.mk (fun m => if m = 0 then 0 else a m) * F)
    (ha : ∀ (m : ℕ) (hm : 1 ≤ m), ∃ (ζ : ℂ_[p]) (hζ : IsPrimitiveRoot ζ (q ^ m - 1)),
      a m = ∑ t : Fin (q ^ m - 1), Matrix.trace
        (frobMatIter hr q M m (ζ ^ t.1)
          (norm_pow_le_one_of_isPrimitiveRoot (one_le_pow_sub_one hq hm) hζ t.1))) :
    F * fredholmDet ((q : ℂ_[p]) • diskFrobCLM q hq hr M) =
      fredholmDet (diskFrobCLM q hq hr M) := by
  refine mul_fredholmDet_smul_eq_fredholmDet (isNuclear_diskFrobCLM q hq hr M) (q : ℂ_[p]) hF0 ?_
  rw [hFode]
  congr 1
  ext m
  simp only [PowerSeries.coeff_mk]
  split_ifs with hm0
  · rfl
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    obtain ⟨ζ, hζ, ham⟩ := ha m hm
    rw [ham, sum_trace_frobMatIter_eq_sub q hq hr M hm hζ]

end FredholmQuotient

section IntertwiningAndEigenvector

variable {p N : ℕ} [Fact p.Prime] {r : PosReal}

def diffOpDisk (A : Matrix (Fin N) (Fin N) (TateDisk p r)) :
    DiskVec p N r →ₗ[ℂ_[p]] DiskVec p N r :=
  let L : (Fin N → TateDisk p r) →ₗ[ℂ_[p]] (Fin N → TateDisk p r) :=
    { toFun := fun f i => TateDisk.D (f i) + ∑ j : Fin N, A i j * f j
      map_add' := fun f g => funext fun i => by
        simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
        abel
      map_smul' := fun c f => funext fun i => by
        simp only [Pi.smul_apply, map_smul, mul_smul_comm, ← Finset.smul_sum, smul_add,
          RingHom.id_apply] }
  diskVecEquiv.symm.toLinearMap.comp (L.comp diskVecEquiv.toLinearMap)

@[simp] lemma diskVecEquiv_diffOpDisk (A : Matrix (Fin N) (Fin N) (TateDisk p r))
    (v : DiskVec p N r) (i : Fin N) :
    diskVecEquiv (diffOpDisk A v) i =
      TateDisk.D (diskVecEquiv v i) + ∑ j : Fin N, A i j * diskVecEquiv v j :=
  congrFun (diskVecEquiv.apply_symm_apply _) i

private lemma D_restrict {r₁ r₂ : PosReal} (h : r₁.1 ≤ r₂.1) (f : TateDisk p r₂) :
    TateDisk.D (TateDisk.restrict h f) = TateDisk.restrict h (TateDisk.D f) :=
  TateDisk.ext fun _ => rfl

theorem diskFrobCLM_intertwine (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.1)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r))
    (G : Matrix (Fin N) (Fin N) (TateDisk p (PosReal.pow r q)))
    (hode : ∀ i j : Fin N,
      TateDisk.D (M i j) +
          (q : ℂ_[p]) • ∑ k : Fin N, TateDisk.frob q (by omega) (G i k) * M k j =
        ∑ k : Fin N, M i k * TateDisk.restrict (posReal_le_pow hr (by omega)) (G k j))
    (v : DiskVec p N r) :
    let G_r := G.map (TateDisk.restrict (posReal_le_pow hr (by omega)))
    diskFrobCLM q hq hr M (diffOpDisk G_r v) =
      (q : ℂ_[p]) • diffOpDisk G_r (diskFrobCLM q hq hr M v) := by
  intro G_r
  apply diskVecEquiv.injective
  funext i
  set f : Fin N → TateDisk p r := diskVecEquiv v
  set hle := posReal_le_pow hr (by omega : 1 ≤ q)
  rw [diskVecEquiv_diskFrobCLM, map_smul, Pi.smul_apply, diskVecEquiv_diffOpDisk,
    smul_add, diskVecEquiv_diskFrobCLM, D_restrict, ← map_smul, TateDisk.D_U]
  have hterm2 :
      (q : ℂ_[p]) • ∑ k : Fin N, G_r i k * diskVecEquiv (diskFrobCLM q hq hr M v) k =
        TateDisk.restrict hle
          (TateDisk.U q (by omega)
            ((q : ℂ_[p]) • ∑ k : Fin N,
              TateDisk.frob q (by omega) (G i k) * ∑ j : Fin N, M k j * f j)) := by
    simp_rw [diskVecEquiv_diskFrobCLM, G_r, Matrix.map_apply, ← map_mul, ← map_sum, ← map_smul]
    congr 1
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (TateDisk.U_frob_mul q (by omega) (G i k) _).symm
  rw [hterm2, ← map_add, ← map_add]
  congr 2
  have hlhs : (∑ j : Fin N, M i j * diskVecEquiv (diffOpDisk G_r v) j) =
      (∑ j : Fin N, M i j * TateDisk.D (f j)) +
        ∑ j : Fin N, (∑ k : Fin N, M i k * G_r k j) * f j := by
    simp_rw [diskVecEquiv_diffOpDisk, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
  have hrhs : TateDisk.D (∑ j : Fin N, M i j * f j) +
      (q : ℂ_[p]) • ∑ k : Fin N,
        TateDisk.frob q (by omega) (G i k) * ∑ j : Fin N, M k j * f j =
      (∑ j : Fin N, M i j * TateDisk.D (f j)) +
        ∑ j : Fin N,
          (TateDisk.D (M i j) +
            (q : ℂ_[p]) • ∑ k : Fin N, TateDisk.frob q (by omega) (G i k) * M k j) * f j := by
    have hswap :
        (q : ℂ_[p]) • ∑ k : Fin N,
            TateDisk.frob q (by omega) (G i k) * ∑ j : Fin N, M k j * f j =
          ∑ j : Fin N,
            ((q : ℂ_[p]) • ∑ k : Fin N, TateDisk.frob q (by omega) (G i k) * M k j) * f j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
    rw [map_sum, hswap]
    simp_rw [TateDisk.D_mul, add_mul, Finset.sum_add_distrib]
    abel
  rw [hlhs, hrhs]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [G_r, Matrix.map_apply]
  rw [hode i j]

lemma evalZero_mulVec_of_frob_eigen (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.1)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r)) {v : Fin N → TateDisk p r} {μ : ℂ_[p]}
    (heig : ∀ i : Fin N,
      TateDisk.restrict (posReal_le_pow hr (by omega))
          (TateDisk.U q (by omega) (∑ j : Fin N, M i j * v j)) =
        μ • v i) :
    (M.map TateDisk.evalZero) *ᵥ (fun i => TateDisk.evalZero (v i)) =
      μ • (fun i => TateDisk.evalZero (v i)) := by
  funext i
  have h0 := congrArg TateDisk.evalZero (heig i)
  rw [TateDisk.evalZero_apply, TateDisk.coeff_restrict, TateDisk.coeff_U, mul_zero,
    ← TateDisk.evalZero_apply, map_sum, map_smul] at h0
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_mul, Pi.smul_apply] using h0

theorem exists_tateDisk_horizontal_frob_eigenvector (q : ℕ) (hq : 2 ≤ q) (hr : 1 < r.1)
    (M : Matrix (Fin N) (Fin N) (TateDisk p r))
    (G : Matrix (Fin N) (Fin N) (TateDisk p (PosReal.pow r q)))
    (hode : ∀ i j : Fin N,
      TateDisk.D (M i j) +
          (q : ℂ_[p]) • ∑ k : Fin N, TateDisk.frob q (by omega) (G i k) * M k j =
        ∑ k : Fin N, M i k * TateDisk.restrict (posReal_le_pow hr (by omega)) (G k j))
    {F : PowerSeries ℂ_[p]}
    (hdet : F * fredholmDet ((q : ℂ_[p]) • diskFrobCLM q hq hr M) =
      fredholmDet (diskFrobCLM q hq hr M))
    {P Q : Polynomial ℂ_[p]} (hQF : Q.toPowerSeries * F = P.toPowerSeries)
    {z₀ : ℂ_[p]} (hz₀ : z₀ ≠ 0) (hQ : Q.eval z₀ = 0) (hP : P.eval z₀ ≠ 0) :
    let G_r := G.map (TateDisk.restrict (posReal_le_pow hr (by omega)))
    ∃ v : Fin N → TateDisk p r,
      v ≠ 0 ∧
      (∀ i : Fin N, TateDisk.D (v i) + ∑ j : Fin N, G_r i j * v j = 0) ∧
      (∀ i : Fin N,
        TateDisk.restrict (posReal_le_pow hr (by omega))
            (TateDisk.U q (by omega) (∑ j : Fin N, M i j * v j)) =
          ((q : ℂ_[p]) * z₀)⁻¹ • v i) ∧
      (M.map TateDisk.evalZero) *ᵥ (fun i => TateDisk.evalZero (v i)) =
        ((q : ℂ_[p]) * z₀)⁻¹ • (fun i => TateDisk.evalZero (v i)) := by
  intro G_r
  have hq_ne : (q : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrel : P.toPowerSeries * fredholmDet ((q : ℂ_[p]) • diskFrobCLM q hq hr M) =
      Q.toPowerSeries * fredholmDet (diskFrobCLM q hq hr M) := by
    calc P.toPowerSeries * fredholmDet ((q : ℂ_[p]) • diskFrobCLM q hq hr M)
        = (Q.toPowerSeries * F) * fredholmDet ((q : ℂ_[p]) • diskFrobCLM q hq hr M) := by
          rw [← hQF]
      _ = Q.toPowerSeries * (F * fredholmDet ((q : ℂ_[p]) • diskFrobCLM q hq hr M)) :=
          mul_assoc _ _ _
      _ = Q.toPowerSeries * fredholmDet (diskFrobCLM q hq hr M) := by rw [hdet]
  obtain ⟨w, hw_ne, hLw, huw⟩ := exists_intertwining_eigenvector_of_poly_mul_fredholmDet_eq
    (isNuclear_diskFrobCLM q hq hr M) (diffOpDisk G_r) hq_ne hz₀
    (diskFrobCLM_intertwine q hq hr M G hode) hP hQ hrel
  refine ⟨diskVecEquiv w, ?_, ?_, ?_, ?_⟩
  · intro hv0
    exact hw_ne (diskVecEquiv.injective (hv0.trans (map_zero diskVecEquiv).symm))
  · intro i
    have hi := congrArg (fun x => diskVecEquiv x i) hLw
    simpa only [diskVecEquiv_diffOpDisk, map_zero, Pi.zero_apply] using hi
  · intro i
    have hi := congrArg (fun x => diskVecEquiv x i) huw
    simpa only [diskVecEquiv_diskFrobCLM, map_smul, Pi.smul_apply] using hi
  · refine evalZero_mulVec_of_frob_eigen q hq hr M fun i => ?_
    have hi := congrArg (fun x => diskVecEquiv x i) huw
    simpa only [diskVecEquiv_diskFrobCLM, map_smul, Pi.smul_apply] using hi

end IntertwiningAndEigenvector

end GammaDwork

end

end
