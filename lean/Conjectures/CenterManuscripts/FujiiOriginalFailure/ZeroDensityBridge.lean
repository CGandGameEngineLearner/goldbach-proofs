import Conjectures.CenterManuscripts.FujiiOriginalFailure.StrongPNT
import Conjectures.CenterManuscripts.FujiiOriginalFailure.VerticalDecay
import Conjectures.CenterManuscripts.FujiiOriginalFailure.ZeroResidues
import Conjectures.CenterManuscripts.FujiiOriginalFailure.LogDeriv
import Conjectures.CenterManuscripts.FujiiOriginalFailure.RealZero

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Filter Set Metric Complex
open scoped Topology BigOperators

namespace Fujii


theorem beta_eventually_ne_zero (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, chi4.LFunction w ≠ 0 :=
  ((analyticAt_beta z).eventually_eq_zero_or_eventually_ne_zero).resolve_left
    (fun h ↦ beta_order_finite z (analyticOrderAt_eq_top.mpr h))

private theorem beta_nonzeros_codiscrete : {z : ℂ | chi4.LFunction z ≠ 0} ∈ codiscrete ℂ :=
  mem_codiscrete_iff_forall_mem_nhdsNE.mpr beta_eventually_ne_zero


theorem betaZeros_closed_discrete :
    IsClosed {z : ℂ | chi4.LFunction z = 0} ∧ IsDiscrete {z : ℂ | chi4.LFunction z = 0} :=
  compl_mem_codiscrete_iff.mp beta_nonzeros_codiscrete


theorem betaZeros_finite_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    {z ∈ K | chi4.LFunction z = 0}.Finite := by
  have h := hK.finite_sdiff_of_mem_codiscreteWithin
    ((codiscreteWithin_mono (subset_univ K)) beta_nonzeros_codiscrete)
  exact h.subset (fun z hz ↦ ⟨hz.1, fun hn ↦ hn hz.2⟩)


theorem betaZeros_finite_rectangle (a b t u : ℝ) :
    {z : ℂ | (z.re ∈ Icc a b ∧ z.im ∈ Icc t u) ∧ chi4.LFunction z = 0}.Finite := by
  apply betaZeros_finite_of_isCompact
    (K := Complex.equivRealProdCLM ⁻¹' (Icc a b ×ˢ Icc t u))
  exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)


instance stripZeroDiscreteTopology : DiscreteTopology StripZero :=
  (isDiscrete_iff_discreteTopology (s := {z : ℂ |
    0 < z.re ∧ z.re < 1 ∧ chi4.LFunction z = 0})).mp
    (betaZeros_closed_discrete.2.mono (fun _ h ↦ h.2.2))


instance stripZeroCountable : Countable StripZero :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

private theorem finite_stripZero_window (t u : ℝ) :
    {ρ : StripZero | ρ.val.im ∈ Icc t u}.Finite := by
  have h := (betaZeros_finite_rectangle 0 1 t u).preimage
    (f := fun ρ : StripZero ↦ ρ.val) Subtype.val_injective.injOn
  exact h.subset (fun ρ hρ ↦ ⟨⟨⟨ρ.property.1.le, ρ.property.2.1.le⟩, hρ⟩, ρ.property.2.2⟩)


def stripZerosIn (t u : ℝ) : Finset StripZero := (finite_stripZero_window t u).toFinset

@[simp] theorem mem_stripZerosIn {ρ : StripZero} {t u : ℝ} :
    ρ ∈ stripZerosIn t u ↔ ρ.val.im ∈ Icc t u := Set.Finite.mem_toFinset _


def betaZeroCount (t u : ℝ) : ℕ := ∑ ρ ∈ stripZerosIn t u, zeroMultiplicity ρ


theorem card_stripZerosIn_le (t u : ℝ) : (stripZerosIn t u).card ≤ betaZeroCount t u := by
  calc (stripZerosIn t u).card = ∑ _ρ ∈ stripZerosIn t u, 1 := by simp
    _ ≤ betaZeroCount t u := Finset.sum_le_sum (fun ρ _ ↦ zeroMultiplicity_pos ρ)

open LeanLab.PNTPort.DirichletZF

private def center (T : ℝ) : ℂ := (3 : ℂ) / 2 + I * T
private def stretch (T : ℝ) (w : ℂ) : ℂ := (4 / 3 : ℂ) * w + center T
private def diskBeta (T : ℝ) (w : ℂ) : ℂ := chi4.LFunction (stretch T w) / chi4.LFunction (center T)

private theorem center_ne (T : ℝ) : chi4.LFunction (center T) ≠ 0 := by
  simpa [fShift, center] using fShift_zero_ne chi4 T

private theorem stretch_analytic (T : ℝ) (w : ℂ) : AnalyticAt ℂ (stretch T) w := by
  unfold stretch
  exact (analyticAt_const.mul analyticAt_id).add analyticAt_const

private theorem stretch_injective (T : ℝ) : Function.Injective (stretch T) := by
  intro z w h
  exact mul_left_cancel₀ (by norm_num : (4 / 3 : ℂ) ≠ 0) (add_right_cancel h)

private theorem diskBeta_analytic (T : ℝ) (w : ℂ) : AnalyticAt ℂ (diskBeta T) w :=
  ((analyticAt_beta _).comp (stretch_analytic T w)).div_const

private theorem diskBeta_order (T : ℝ) (w : ℂ) :
    analyticOrderNatAt (diskBeta T) w = analyticOrderNatAt chi4.LFunction (stretch T w) := by
  have hd : HasDerivAt (stretch T) (4 / 3 : ℂ) w := by
    change HasDerivAt (fun z : ℂ ↦ (4 / 3 : ℂ) * z + center T) (4 / 3 : ℂ) w
    convert ((hasDerivAt_id w).const_mul (4 / 3 : ℂ)).add_const (center T) using 1 <;> simp
  change analyticOrderNatAt (fun z ↦ (chi4.LFunction ∘ stretch T) z / chi4.LFunction (center T)) w = _
  rw [analyticOrderNatAt_fun_div_const (center_ne T)
    ((analyticAt_beta _).comp (stretch_analytic T w))]
  exact congrArg ENat.toNat (analyticOrderAt_comp_of_deriv_ne_zero (f := chi4.LFunction)
    (stretch_analytic T w) (by rw [hd.deriv]; norm_num))

private theorem diskBeta_finite (T : ℝ) : (SetOfZeros 1 (diskBeta T)).Finite := by
  have hC : Continuous (stretch T) := continuous_iff_continuousAt.mpr
    (fun w ↦ (stretch_analytic T w).continuousAt)
  have h := (betaZeros_finite_of_isCompact ((isCompact_closedBall (0 : ℂ) 1).image hC)).preimage
    (f := stretch T) (stretch_injective T).injOn
  refine h.subset (fun w hw ↦ ⟨⟨w, mem_closedBall_zero_iff.mpr hw.1, rfl⟩, ?_⟩)
  exact (div_eq_zero_iff.mp hw.2).resolve_right (center_ne T)



def betaUnitMajorant (T : ℝ) : ℝ := Real.log (16 * Z * (|T| + 3)) / Real.log (15 / 14)

private theorem diskBeta_bound (T : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 15 / 16) :
    ‖diskBeta T w‖ ≤ 16 * Z * (|T| + 3) := by
  let v := (4 / 3 : ℂ) * w
  have hv : ‖v‖ ≤ 5 / 4 := by
    simp only [v, norm_mul, norm_div, Complex.norm_ofNat] at *
    linarith
  have hre : 1 / 4 ≤ (stretch T w).re := by
    have h := (abs_le.mp (Complex.abs_re_le_norm v)).1
    have hc : (center T).re = 3 / 2 := by simp [center]
    change 1 / 4 ≤ (v + center T).re
    rw [add_re, hc]; linarith
  have hs : ‖stretch T w‖ ≤ |T| + 3 := by
    have hc : ‖center T‖ ≤ 3 / 2 + |T| := by
      simpa [center, norm_div, norm_mul] using norm_add_le ((3 : ℂ) / 2) (I * (T : ℂ))
    exact (norm_add_le v (center T)).trans (by linarith)
  have hp : 0 < (stretch T w).re := lt_of_lt_of_le (by norm_num) hre
  have hn : ‖chi4.LFunction (stretch T w)‖ ≤ 16 * (|T| + 3) := by
    refine (norm_LFunction_le chi4_ne_one hp).trans ((div_le_iff₀ hp).mpr ?_)
    have := mul_le_mul_of_nonneg_left hre (show 0 ≤ 16 * (|T| + 3) by positivity)
    push_cast; linarith
  have hden := (div_le_iff₀ Z_pos).mp (norm_LFunction_ge chi4 T)
  change 1 ≤ ‖chi4.LFunction (center T)‖ * Z at hden
  rw [diskBeta, norm_div, div_le_iff₀ (norm_pos_iff.mpr (center_ne T))]
  calc ‖chi4.LFunction (stretch T w)‖ ≤ 16 * (|T| + 3) := hn
    _ ≤ 16 * (|T| + 3) * (‖chi4.LFunction (center T)‖ * Z) :=
      le_mul_of_one_le_right (by positivity) hden
    _ = _ := by ring

private def diskCoord (T : ℝ) (ρ : StripZero) : ℂ := (ρ.val - center T) / (4 / 3 : ℂ)

private theorem stretch_diskCoord (T : ℝ) (ρ : StripZero) : stretch T (diskCoord T ρ) = ρ.val := by
  unfold stretch diskCoord
  ring

private theorem diskCoord_in_inner (hRH : RH4) (T : ℝ) (ρ : StripZero)
    (hρ : ρ ∈ stripZerosIn (T - 1 / 2) (T + 1 / 2)) : ‖diskCoord T ρ‖ ≤ 7 / 8 := by
  have hi := mem_stripZerosIn.mp hρ
  have him : |ρ.val.im - T| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hre : (ρ.val - center T).re = -1 := by simp [center, re_stripZero hRH ρ]; norm_num
  have hsq := Complex.sq_norm (ρ.val - center T)
  rw [Complex.normSq_apply, hre, show (ρ.val - center T).im = ρ.val.im - T by simp [center]] at hsq
  have hnorm : ‖ρ.val - center T‖ ≤ 7 / 6 := by
    nlinarith [sq_nonneg (‖ρ.val - center T‖ - 7 / 6),
      mul_nonneg (sub_nonneg.mpr (abs_le.mp him).2) (sub_nonneg.mpr (abs_le.mp him).1)]
  rw [diskCoord, norm_div, norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
  linarith


theorem betaZeroCount_unit_le (hRH : RH4) (T : ℝ) :
    (betaZeroCount (T - 1 / 2) (T + 1 / 2) : ℝ) ≤ betaUnitMajorant T := by
  classical
  let D := (finiteSetOfZeros_mono (by norm_num : (7 / 8 : ℝ) < 1) (diskBeta_finite T)).toFinset
  have hJ := ZerosBound (by norm_num : (0 : ℝ) < 7 / 8) (by norm_num : (7 / 8 : ℝ) < 1)
    (by norm_num : (7 / 8 : ℝ) < 15 / 16) (by norm_num : (15 / 16 : ℝ) < 1)
    (fun w _ ↦ diskBeta_analytic T w) (by simp [diskBeta, stretch, center_ne T])
    (diskBeta_finite T) (fun _ hw ↦ diskBeta_bound T hw)
  have hinj : Function.Injective (diskCoord T) := by
    intro ρ ρ' he
    apply Subtype.ext
    simpa only [stretch_diskCoord] using congrArg (stretch T) he
  have hle : betaZeroCount (T - 1 / 2) (T + 1 / 2) ≤ ∑ w ∈ D, analyticOrderNatAt (diskBeta T) w := by
    apply Finset.sum_le_sum_of_injOn (diskCoord T) hinj.injOn
    · intro w hw
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hw
      apply (Set.Finite.mem_toFinset _).mpr
      exact ⟨diskCoord_in_inner hRH T ρ hρ, by simp [diskBeta, stretch_diskCoord, ρ.property.2.2]⟩
    · intro ρ _
      rw [diskBeta_order, stretch_diskCoord]; rfl
    · exact fun _ _ _ ↦ Nat.zero_le _
  calc (betaZeroCount (T - 1 / 2) (T + 1 / 2) : ℝ) ≤ (∑ w ∈ D, analyticOrderNatAt (diskBeta T) w : ℕ) :=
        Nat.cast_le.mpr hle
    _ ≤ _ := by
      convert hJ using 1
      unfold betaUnitMajorant
      rw [show (15 / 16 : ℝ) / (7 / 8) = 15 / 14 by norm_num]
      ring

open Finset

private theorem betaUnitMajorant_mono {s t : ℝ} (h : |s| ≤ |t|) : betaUnitMajorant s ≤ betaUnitMajorant t := by
  unfold betaUnitMajorant
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  exact Real.log_le_log (mul_pos (mul_pos (by norm_num) Z_pos) (by positivity))
    (mul_le_mul_of_nonneg_left (by linarith only [h]) (mul_pos (by norm_num) Z_pos).le)

private theorem betaZeroCount_le_add (a b c : ℝ) :
    betaZeroCount a c ≤ betaZeroCount a b + betaZeroCount b c := by
  classical
  let S := stripZerosIn a b
  let U := stripZerosIn b c
  have hsub : stripZerosIn a c ⊆ S ∪ U := by
    intro ρ hρ
    have hw := mem_stripZerosIn.mp hρ
    rcases le_total ρ.val.im b with h | h
    · exact mem_union_left _ (mem_stripZerosIn.mpr ⟨hw.1, h⟩)
    · exact mem_union_right _ (mem_stripZerosIn.mpr ⟨h, hw.2⟩)
  have hu : (∑ ρ ∈ S ∪ U, zeroMultiplicity ρ) + (∑ ρ ∈ S ∩ U, zeroMultiplicity ρ) =
      betaZeroCount a b + betaZeroCount b c := sum_union_inter
  exact (sum_le_sum_of_subset (f := zeroMultiplicity) hsub).trans (hu ▸ Nat.le_add_right _ _)

private theorem betaZeroCount_grid_le (hRH : RH4) (a m : ℝ) (n : ℕ)
    (hc : ∀ j : ℕ, j ≤ n → |a + j + 1 / 2| ≤ |m|) :
    (betaZeroCount a (a + n + 1) : ℝ) ≤ ((n : ℝ) + 1) * betaUnitMajorant m := by
  have hunit (j : ℕ) (hj : j ≤ n) : (betaZeroCount (a + j) (a + j + 1) : ℝ) ≤ betaUnitMajorant m := by
    have h := (betaZeroCount_unit_le hRH (a + j + 1 / 2)).trans (betaUnitMajorant_mono (hc j hj))
    rwa [show a + j + 1 / 2 - 1 / 2 = a + j by ring, show a + j + 1 / 2 + 1 / 2 = a + j + 1 by ring] at h
  induction n with
  | zero => simpa using hunit 0 le_rfl
  | succ n ih =>
    have hold := ih (fun j hj ↦ hc j (Nat.le_succ_of_le hj)) (fun j hj ↦ hunit j (Nat.le_succ_of_le hj))
    have hnew := hunit (n + 1) le_rfl
    have hsplit := (Nat.cast_le (α := ℝ)).mpr (betaZeroCount_le_add a (a + n + 1) (a + n + 1 + 1))
    push_cast at hnew hsplit ⊢
    rw [← add_assoc a (n : ℝ) 1] at hnew ⊢
    linarith only [hold, hnew, hsplit]


theorem betaZeroCount_truncated_le (hRH : RH4) {H : ℝ} (hH : 0 ≤ H) :
    (betaZeroCount (-H) H : ℝ) ≤ (2 * H + 1) * betaUnitMajorant (H + 1 / 2) := by
  let n := ⌊2 * H⌋₊
  have hfloor : (n : ℝ) ≤ 2 * H := Nat.floor_le (by positivity)
  have hcover : 2 * H < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hc (j : ℕ) (hj : j ≤ n) : |-H + (j : ℝ) + 1 / 2| ≤ |H + 1 / 2| := by
    rw [abs_of_nonneg (a := H + 1 / 2) (by positivity)]
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) j], by linarith⟩
  have hsub : stripZerosIn (-H) H ⊆ stripZerosIn (-H) (-H + n + 1) := by
    intro ρ hρ
    have hw := mem_stripZerosIn.mp hρ
    exact mem_stripZerosIn.mpr ⟨hw.1, by linarith only [hw.2, hcover]⟩
  have hB : 0 ≤ betaUnitMajorant (H + 1 / 2) := (Nat.cast_nonneg _).trans (betaZeroCount_unit_le hRH _)
  calc (betaZeroCount (-H) H : ℝ) ≤ (betaZeroCount (-H) (-H + n + 1) : ℝ) :=
        Nat.cast_le.mpr (sum_le_sum_of_subset (f := zeroMultiplicity) hsub)
    _ ≤ ((n : ℝ) + 1) * betaUnitMajorant (H + 1 / 2) := betaZeroCount_grid_le hRH _ _ _ hc
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hfloor]) hB



def betaLogCountConstant : ℝ :=
  (1 + (Real.log (32 * Z) + Real.log (15 / 14)) / Real.log 2) / Real.log (15 / 14)

theorem betaLogCountConstant_pos : 0 < betaLogCountConstant := by
  have hZ := Real.log_pos (show 1 < 32 * Z by linarith only [one_le_Z])
  have hL := Real.log_pos (show (1 : ℝ) < 15 / 14 by norm_num)
  have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  unfold betaLogCountConstant
  positivity

private theorem betaUnitMajorant_add_one_le_log {s t : ℝ} (hs : |s| + 3 ≤ 2 * (2 + |t|)) :
    betaUnitMajorant s + 1 ≤ betaLogCountConstant * Real.log (2 + |t|) := by
  let b := Real.log (32 * Z)
  let l := Real.log (15 / 14 : ℝ)
  let x := Real.log (2 + |t|)
  have hl : 0 < l := Real.log_pos (by norm_num)
  have hb : 0 < b := Real.log_pos (by linarith only [one_le_Z])
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : Real.log 2 ≤ x := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hlog : Real.log (16 * Z * (|s| + 3)) ≤ b + x := by
    dsimp only [b, x]
    rw [← Real.log_mul (mul_pos (by norm_num) Z_pos).ne' (show 2 + |t| ≠ 0 by positivity)]
    apply Real.log_le_log (mul_pos (mul_pos (by norm_num) Z_pos) (by positivity))
    calc 16 * Z * (|s| + 3) ≤ 16 * Z * (2 * (2 + |t|)) := mul_le_mul_of_nonneg_left hs (mul_pos (by norm_num) Z_pos).le
      _ = _ := by ring
  have hconst : b + l ≤ (b + l) / Real.log 2 * x := by
    calc b + l = (b + l) / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ h2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (div_nonneg (add_pos hb hl).le h2.le)
  change Real.log (16 * Z * (|s| + 3)) / l + 1 ≤ (1 + (b + l) / Real.log 2) / l * x
  rw [div_mul_eq_mul_div, le_div_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne', one_mul, add_mul, one_mul]
  linarith only [hlog, hconst]


theorem betaZeroCount_truncated_le_log (hRH : RH4) {H : ℝ} (hH : 0 ≤ H) :
    (betaZeroCount (-H) H : ℝ) ≤ (2 * H + 1) * betaLogCountConstant * Real.log (2 + H) := by
  have hs : |H + 1 / 2| + 3 ≤ 2 * (2 + |H|) := by
    rw [abs_of_nonneg (a := H + 1 / 2) (by positivity), abs_of_nonneg hH]
    linarith
  have h := betaUnitMajorant_add_one_le_log hs
  rw [abs_of_nonneg hH] at h
  rw [mul_assoc]
  exact (betaZeroCount_truncated_le hRH hH).trans
    (mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity))

open scoped ComplexConjugate



theorem exists_height_away_from_stripZeros (A : ℝ) :
    ∃ T ∈ Icc (A + 1 / 4) (A + 3 / 4), ∀ ρ : StripZero,
      1 / (4 * (((stripZerosIn A (A + 1)).card : ℝ) + 1)) ≤ |T - ρ.val.im| := by
  classical
  let S := stripZerosIn A (A + 1)
  let k := S.card
  let d : ℝ := 1 / (4 * ((k : ℝ) + 1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hscale : 4 * ((k : ℝ) + 1) * d = 1 := by
    dsimp [d]; field_simp
  have hdle : d ≤ 1 / 4 := by
    dsimp [d]; rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  let height (i : Fin (k + 1)) : ℝ := A + 1 / 4 + 2 * d * i.val
  have inside (i : Fin (k + 1)) : height i ∈ Icc (A + 1 / 4) (A + 3 / 4) := by
    have hi : (i.val : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    constructor
    · dsimp [height]; linarith only [mul_nonneg (show 0 ≤ 2*d by positivity) (Nat.cast_nonneg (α := ℝ) i.val)]
    · dsimp [height]; linarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*d by positivity), hscale, hd]
  have apart {i j : Fin (k + 1)} (hij : i < j) : 2 * d ≤ height j - height i := by
    have hn : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    dsimp [height]; linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*d by positivity)]
  obtain ⟨i, hfree⟩ : ∃ i : Fin (k + 1), ∀ ρ ∈ S, d ≤ |height i - ρ.val.im| := by
    by_contra! h
    choose f hmem hnear using h
    let g (i : Fin (k + 1)) : ↥S := ⟨f i, hmem i⟩
    have collision {i j : Fin (k + 1)} (hij : i < j) (he : f i = f j) : False := by
      have hi := (abs_lt.mp (hnear i)).1
      rw [he] at hi
      linarith only [hi, (abs_lt.mp (hnear j)).2, apart hij]
    have hinj : Function.Injective g := by
      intro i j he
      have hf : f i = f j := congrArg Subtype.val he
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (collision hij hf).elim
      · rfl
      · exact (collision hji hf.symm).elim
    have hcard := Fintype.card_le_of_injective g hinj
    exact Nat.not_succ_le_self k (by simpa only [Fintype.card_fin, Fintype.card_coe] using hcard)
  refine ⟨height i, inside i, fun ρ ↦ ?_⟩
  change d ≤ |height i - ρ.val.im|
  by_cases hρ : ρ ∈ S
  · exact hfree ρ hρ
  · rcases lt_or_ge ρ.val.im A with hlo | hlo
    · linarith only [hdle, (inside i).1, hlo, le_abs_self (height i - ρ.val.im)]
    · have hhi : A + 1 < ρ.val.im := lt_of_not_ge (fun hu ↦ hρ (mem_stripZerosIn.mpr ⟨hlo, hu⟩))
      linarith only [hdle, (inside i).2, hhi, neg_le_abs (height i - ρ.val.im)]

private def conjugateStripZero (ρ : StripZero) : StripZero := by
  refine ⟨conj ρ.val, by simpa using ρ.property.1, by simpa using ρ.property.2.1, ?_⟩
  have hs : chi4 ^ 2 = 1 := (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).sq_eq_one
  rw [LFunction_conj chi4_ne_one hs, ρ.property.2.2, map_zero]



theorem exists_beta_avoiding_height (hRH : RH4) (A : ℝ) :
    ∃ T ∈ Icc (A + 1 / 4) (A + 3 / 4), ∀ ρ : StripZero,
      let d := 1 / (4 * (betaUnitMajorant (A + 1 / 2) + 1))
      d ≤ |T - ρ.val.im| ∧ d ≤ |-T - ρ.val.im| := by
  obtain ⟨T, hT, hfree⟩ := exists_height_away_from_stripZeros A
  have hcnt := betaZeroCount_unit_le hRH (A + 1 / 2)
  rw [show A + 1 / 2 - 1 / 2 = A by ring, show A + 1 / 2 + 1 / 2 = A + 1 by ring] at hcnt
  have hk := (Nat.cast_le (α := ℝ)).mpr (card_stripZerosIn_le A (A + 1))
  have hrad := one_div_le_one_div_of_le (show 0 < 4 * (((stripZerosIn A (A + 1)).card : ℝ) + 1) by positivity)
    (show 4 * (((stripZerosIn A (A + 1)).card : ℝ) + 1) ≤ 4 * (betaUnitMajorant (A + 1 / 2) + 1) by linarith only [hk, hcnt])
  refine ⟨T, hT, fun ρ ↦ ⟨hrad.trans (hfree ρ), ?_⟩⟩
  have h := hrad.trans (hfree (conjugateStripZero ρ))
  change _ ≤ |T - (conj ρ.val).im| at h
  rwa [conj_im, show T - -ρ.val.im = -(-T - ρ.val.im) by ring, abs_neg] at h


theorem exists_beta_avoiding_height_log (hRH : RH4) (A : ℝ) :
    ∃ T ∈ Icc (A + 1 / 4) (A + 3 / 4), ∀ ρ : StripZero,
      let d := 1 / (4 * betaLogCountConstant * Real.log (2 + |T|))
      d ≤ |T - ρ.val.im| ∧ d ≤ |-T - ρ.val.im| := by
  obtain ⟨T, hT, hgap⟩ := exists_beta_avoiding_height hRH A
  have hdiff : |A + 1 / 2 - T| ≤ 1 / 4 := abs_le.mpr
    ⟨by linarith only [hT.2], by linarith only [hT.1]⟩
  have hc : |A + 1 / 2| ≤ 1 / 4 + |T| := by
    calc |A + 1 / 2| = |(A + 1 / 2 - T) + T| := by rw [sub_add_cancel]
      _ ≤ |A + 1 / 2 - T| + |T| := abs_add_le _ _
      _ ≤ _ := add_le_add hdiff le_rfl
  have hlog := betaUnitMajorant_add_one_le_log (s := A + 1 / 2) (t := T)
    (by linarith only [hc, abs_nonneg T])
  have hB : 0 ≤ betaUnitMajorant (A + 1 / 2) := (Nat.cast_nonneg _).trans (betaZeroCount_unit_le hRH _)
  have hr := one_div_le_one_div_of_le (show 0 < 4 * (betaUnitMajorant (A + 1 / 2) + 1) by positivity)
    (show 4 * (betaUnitMajorant (A + 1 / 2) + 1) ≤ 4 * betaLogCountConstant * Real.log (2 + |T|) by
      linarith only [hlog])
  exact ⟨T, hT, fun ρ ↦ ⟨hr.trans (hgap ρ).1, hr.trans (hgap ρ).2⟩⟩



theorem exists_beta_avoiding_truncations (hRH : RH4) :
    ∃ T : ℕ → ℝ, StrictMono T ∧ Tendsto T atTop atTop ∧ ∀ n : ℕ,
      T n ∈ Icc ((n : ℝ) + 1 / 4) ((n : ℝ) + 3 / 4) ∧
      ∀ s : ℂ, s.im = T n ∨ s.im = -T n → ∀ (ρ : StripZero) (u : ℝ),
        1 / (4 * betaLogCountConstant * Real.log (2 + |T n|)) ≤ ‖s - (ρ.val - (u : ℂ))‖ := by
  choose T hT hgap using fun n : ℕ ↦ exists_beta_avoiding_height_log hRH n
  have hmono : StrictMono T := strictMono_nat_of_lt_succ fun n ↦ by
    have hn := (hT (n + 1)).1
    push_cast at hn
    linarith only [hn, (hT n).2]
  have hlim : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun (n : ℕ) ↦ (show (n : ℝ) ≤ T n by linarith only [(hT n).1])) tendsto_natCast_atTop_atTop
  refine ⟨T, hmono, hlim, fun n ↦ ⟨hT n, fun s hs ρ u ↦ ?_⟩⟩
  have h : 1 / (4 * betaLogCountConstant * Real.log (2 + |T n|)) ≤ |s.im - ρ.val.im| := by
    rcases hs with hs | hs
    · rw [hs]; exact (hgap n ρ).1
    · rw [hs]; exact (hgap n ρ).2
  exact h.trans (by simpa using Complex.abs_im_le_norm (s - (ρ.val - (u : ℂ))))



def betaDiskErrorConstant : ℝ :=
  16 * (61/64)^2 / (61/64-60/64)^3 +
    1 / (((63/64)^2 / (62/64) - 62/64) * Real.log (63/62))

def betaDiskCountConstant : ℝ := 1 / Real.log (63/61)

private theorem stretch_re_ge_sixth (T : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    1/6 ≤ (stretch T w).re := by
  have hr := (abs_le.mp (Complex.abs_re_le_norm w)).1
  have he : (stretch T w).re = 4/3*w.re + 3/2 := by simp [stretch,center]
  rw [he]; linarith

private theorem diskBeta_bound_full (T : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖diskBeta T w‖ ≤ 24 * Z * (|T| + 3) := by
  have hr := stretch_re_ge_sixth T hw
  have hp : 0 < (stretch T w).re := by linarith
  have hc : ‖center T‖ ≤ 3/2 + |T| := by
    simpa [center, norm_div, norm_mul] using norm_add_le ((3:ℂ)/2) (I*(T:ℂ))
  have hv : ‖(4/3:ℂ)*w‖ ≤ 4/3 := by simpa [norm_mul, norm_div] using (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 4/3))
  have hs : ‖stretch T w‖ ≤ |T|+3 := (norm_add_le _ _).trans (by linarith)
  have hn : ‖chi4.LFunction (stretch T w)‖ ≤ 24*(|T|+3) := by
    refine (norm_LFunction_le chi4_ne_one hp).trans ((div_le_iff₀ hp).mpr ?_)
    have := mul_le_mul_of_nonneg_left hr (show 0 ≤ 24*(|T|+3) by positivity)
    push_cast; linarith
  have hden := (div_le_iff₀ Z_pos).mp (norm_LFunction_ge chi4 T)
  change 1 ≤ ‖chi4.LFunction (center T)‖ * Z at hden
  rw [diskBeta, norm_div, div_le_iff₀ (norm_pos_iff.mpr (center_ne T))]
  calc _ ≤ 24*(|T|+3) := hn
       _ ≤ 24*(|T|+3)*(‖chi4.LFunction (center T)‖*Z) := le_mul_of_one_le_right (by positivity) hden
       _ = _ := by ring



theorem beta_logDeriv_wide {σ t η : ℝ} (hσ : σ ∈ Set.Icc (1/4) (11/4)) (hη : 0 < η)
    (hsep : ∀ ρ : StripZero, η ≤ ‖vertical σ t - ρ.val‖) :
    ‖logDeriv chi4.LFunction (vertical σ t)‖ ≤
      ((3/4)*betaDiskErrorConstant + betaDiskCountConstant/η) * Real.log (24*Z*(|t|+3)) := by
  let s := vertical σ t
  let z : ℂ := (s - center t)/(4/3:ℂ)
  let g := diskBeta t
  let B := 24*Z*(|t|+3)
  let S := (finiteSetOfZeros_mono (by norm_num : (61/64:ℝ) < 1) (diskBeta_finite t)).toFinset
  have hz_eq : stretch t z = s := by dsimp [stretch,z]; ring
  have hzreal : s - center t = ((σ - 3/2 : ℝ):ℂ) := by dsimp [s,vertical,center]; push_cast; ring
  have hz : ‖z‖ ≤ 60/64 := by
    rw [show z = (s-center t)/(4/3:ℂ) from rfl, norm_div, hzreal, Complex.norm_real, Real.norm_eq_abs]
    norm_num [norm_div]; apply (div_le_iff₀ (by norm_num)).mpr; apply abs_le.mpr; constructor <;> linarith [hσ.1,hσ.2]
  have toStrip (w : ℂ) (hw : ‖w‖ ≤ 1) (hgw : g w = 0) :
      ∃ ρ : StripZero, ρ.val = stretch t w := by
    have hβ := (div_eq_zero_iff.mp hgw).resolve_right (center_ne t)
    have hr : 0 < (stretch t w).re := lt_of_lt_of_le (by norm_num) (stretch_re_ge_sixth t hw)
    have hi : (stretch t w).re < 1 := lt_of_not_ge fun h ↦
      DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4 (Or.inl chi4_ne_one) h hβ
    exact ⟨⟨_,hr,hi,hβ⟩,rfl⟩
  have hgz : g z ≠ 0 := by
    intro h
    obtain ⟨ρ,hρ⟩ := toStrip z (hz.trans (by norm_num)) h
    have := hsep ρ; change η ≤ ‖s - ρ.val‖ at this; rw [hρ,hz_eq,sub_self,norm_zero] at this; linarith
  have sep (w : ℂ) (hw : w ∈ S) : η*(3/4) ≤ ‖z-w‖ := by
    have hzw : ‖w‖ ≤ 61/64 ∧ g w = 0 := (Set.Finite.mem_toFinset _).mp hw
    obtain ⟨ρ,hρ⟩ := toStrip w (hzw.1.trans (by norm_num)) hzw.2
    have hdiff : s - ρ.val = (4/3:ℂ)*(z-w) := by rw [hρ,← hz_eq]; unfold stretch; ring
    have h := hsep ρ; change η ≤ ‖s - ρ.val‖ at h
    rw [hdiff,norm_mul] at h; norm_num [norm_div] at h; linarith
  have hB : 1 < B := by dsimp [B]; nlinarith only [one_le_Z, abs_nonneg t, mul_nonneg Z_pos.le (abs_nonneg t)]
  have hA : AnalyticOnNhd ℂ g (closedBall 0 1) := fun w _ ↦ diskBeta_analytic t w
  have hg0 : g 0 = 1 := by simp [g,diskBeta,stretch,center_ne t]
  have hgB : ∀ w : ℂ, ‖w‖ ≤ 63/64 → ‖g w‖ ≤ B := fun w hw ↦ diskBeta_bound_full t (hw.trans (by norm_num))
  have key := FinalBound hB (by norm_num : (0:ℝ)<60/64) (by norm_num : (60/64:ℝ)<61/64)
    (by norm_num : (61/64:ℝ)<1) (by norm_num : (61/64:ℝ)<62/64) (by norm_num : (62/64:ℝ)<63/64)
    (by norm_num : (63/64:ℝ)<1) hA hg0 (diskBeta_finite t) hgB
    (show z ∈ closedBall (0:ℂ) (60/64) \ SetOfZeros (62/64) g from ⟨mem_closedBall_zero_iff.mpr hz,fun h ↦ hgz h.2⟩)
  let P := ∑ w ∈ S, (analyticOrderNatAt g w : ℂ)/(z-w)
  have hk : ‖deriv g z/g z-P‖ ≤ betaDiskErrorConstant * Real.log B := by
    convert key using 2 <;> norm_num [betaDiskErrorConstant]
  have hj := ZerosBound (by norm_num : (0:ℝ)<61/64) (by norm_num : (61/64:ℝ)<1)
    (by norm_num : (61/64:ℝ)<63/64) (by norm_num : (63/64:ℝ)<1) hA hg0 (diskBeta_finite t) hgB
  have hcount : (∑ w ∈ S, (analyticOrderNatAt g w:ℝ)) ≤ betaDiskCountConstant * Real.log B := by
    push_cast at hj; convert hj using 2 <;> norm_num [betaDiskCountConstant]
  have hd : 0 < η*(3/4) := by positivity
  have hP : ‖P‖ ≤ betaDiskCountConstant*Real.log B/(η*(3/4)) := by
    apply (norm_sum_le _ _).trans
    calc (∑ w ∈ S, ‖(analyticOrderNatAt g w:ℂ)/(z-w)‖) ≤ ∑ w ∈ S, (analyticOrderNatAt g w:ℝ)/(η*(3/4)) := by
          apply Finset.sum_le_sum; intro w hw; rw [norm_div,Complex.norm_natCast]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd (sep w hw)
      _ ≤ _ := by rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hcount hd.le
  have hstretch : HasDerivAt (stretch t) (4/3:ℂ) z := by
    convert ((hasDerivAt_id z).const_mul (4/3:ℂ)).add_const (center t) using 1 <;> first | (funext x; rfl) | simp
  have hder := (((analyticAt_beta (stretch t z)).differentiableAt.hasDerivAt.comp z hstretch).div_const (chi4.LFunction (center t))).deriv
  have hlog : deriv g z / g z = (4/3:ℂ)*logDeriv chi4.LFunction s := by
    change deriv (fun w ↦ (chi4.LFunction ∘ stretch t) w / chi4.LFunction (center t)) z / g z = _
    rw [hder]; dsimp [g,diskBeta]; rw [hz_eq]; change _ = (4/3:ℂ)*(deriv chi4.LFunction s/chi4.LFunction s); field_simp [center_ne t]
  have hnorm : (4/3)*‖logDeriv chi4.LFunction s‖ ≤ betaDiskErrorConstant*Real.log B + betaDiskCountConstant*Real.log B/(η*(3/4)) := by
    have h := (norm_add_le (deriv g z/g z-P) P).trans (add_le_add hk hP)
    rw [sub_add_cancel,hlog,norm_mul] at h; simpa [norm_div] using h
  change ‖logDeriv chi4.LFunction s‖ ≤ _ * Real.log B
  calc _ ≤ (3/4)*(betaDiskErrorConstant*Real.log B + betaDiskCountConstant*Real.log B/(η*(3/4))) := by linarith
       _ = _ := by ring

end Fujii
